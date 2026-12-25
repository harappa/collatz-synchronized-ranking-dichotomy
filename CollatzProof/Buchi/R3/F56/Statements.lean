/-
Statements for the return map and for the most-significant-digit results. The main statements are not proved here (statements only).
However, the non-vacuity of the statements (the hypotheses can be satisfied simultaneously) and the derivation of the original theorems as corollaries
are proved here as `theorem`s / `example`s (no `sorry`).

Reused definitions:
* `T` (`LemmaB.lean`), `RelRecognizedBy` (`Order.lean`, least-significant-digit alignment),
* `TopShort.RelRecognizedTop` (`TopShort.lean`, most-significant-digit alignment, `def:top`),
* `AutoWFAcc.IsReturn` (`AutoWFAcc.lean`, the return time of `def:acc`).
-/
import CollatzProof.Buchi.AutoWFAcc
import CollatzProof.Buchi.AutoWFWindow
import CollatzProof.Buchi.TopShortCheck

namespace Collatz.Buchi.R3.F56

open Collatz.Buchi

/-! ## Common definitions -/

/-- "`≺` descends along `T_D`" (the statement of `def:acc` in the accompanying paper, without the hypothesis `D ⊇ odd numbers`):
if `n ∈ D`, `n > 2`, and `j` is a return time of `n` to `D`, then `T^j(n) ≺ n`. Nothing is imposed at points without a return time. -/
def DescRet (D : Set ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ n, n ∈ D → 2 < n → ∀ j, AutoWFAcc.IsReturn D n j → R (T^[j] n) n

/-- (H$_D$): if `z ∈ D`, `s ≥ 1`, `T^s z ∈ D`, and `T^s z > 2`, then `T^s z ≺ z`. -/
def HD (D : Set ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ z s, z ∈ D → 1 ≤ s → T^[s] z ∈ D → 2 < T^[s] z → R (T^[s] z) z

/-- `D` is a union of residue classes modulo `2^c` (the same form as the hypothesis `hper` of `def:acc` in the accompanying paper). -/
def ClassUnion (D : Set ℕ) (c : ℕ) : Prop := ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D

/-- `D` contains the class `d0 + 2^c ℕ` (the hypothesis of `thm1_stmt`). -/
def ContainsClass (D : Set ℕ) (c d0 : ℕ) : Prop := ∀ m, d0 + 2 ^ c * m ∈ D

/-- The set `D` is automatic in base `k` (`{dig_k(n) | n ∈ D}` is regular). The digit sequences are read with `Nat.digits`
(from the least significant digit). The reversal of a regular language is regular, so the reading direction does not matter. -/
def SetAutomatic.{v} (k : ℕ) (D : Set ℕ) : Prop :=
  ∃ (σ : Type v) (_ : Fintype σ) (M : DFA ℕ σ), ∀ n, Nat.digits k n ∈ M.accepts ↔ n ∈ D

/-! ### The outer graph $G_{\mathrm{out}}(D)$ and the types T0–T2

The vertices are the classes `s < 2^c` outside `D`. An edge `s → u` means `u ≡ T(s) (mod 2^{c-1})` (`T(s) mod 2^{c-1}` is determined by `s mod 2^c`).
This is isomorphic to the induced subgraph of the de Bruijn graph $B(2,c)$ with the vertices of `D` removed (a class is sent to the parity word of its first `c`
steps). The parity `s % 2` of a vertex `s` is the parity of a step. Walks and cycles are vertex sequences `p : ℕ → ℕ` with a length `L`. -/

/-- An edge of the outer graph. -/
def OutEdge (D : Set ℕ) (c s u : ℕ) : Prop :=
  s < 2 ^ c ∧ u < 2 ^ c ∧ s ∉ D ∧ u ∉ D ∧ T s % 2 ^ (c - 1) = u % 2 ^ (c - 1)

/-- A walk `p 0 → p 1 → ⋯ → p L` of length `L`. -/
def OutWalk (D : Set ℕ) (c L : ℕ) (p : ℕ → ℕ) : Prop := ∀ i, i < L → OutEdge D c (p i) (p (i + 1))

/-- A cycle of length `L ≥ 1`. -/
def OutCycle (D : Set ℕ) (c L : ℕ) (p : ℕ → ℕ) : Prop := 1 ≤ L ∧ p L = p 0 ∧ OutWalk D c L p

/-- The number `q` of odd steps of a walk (the number of odd vertices among `p 0, …, p (L-1)`). -/
def oddCount (L : ℕ) (p : ℕ → ℕ) : ℕ := ((Finset.range L).filter (fun i => p i % 2 = 1)).card

/-- Expanding: the stretch $3^q/2^L > 1$. -/
def Expanding (L : ℕ) (p : ℕ → ℕ) : Prop := 2 ^ L < 3 ^ oddCount L p

/-- Contracting: the stretch $3^q/2^L < 1$. -/
def Contracting (L : ℕ) (p : ℕ → ℕ) : Prop := 3 ^ oddCount L p < 2 ^ L

/-- Reachability in the outer graph (including length 0). -/
def OutReach (D : Set ℕ) (c : ℕ) : ℕ → ℕ → Prop := Relation.ReflTransGen (OutEdge D c)

/-- T0: there is no cycle. -/
def TypeT0 (D : Set ℕ) (c : ℕ) : Prop := ∀ L p, ¬ OutCycle D c L p

/-- T1: every cycle is contracting (includes T0). -/
def TypeT1 (D : Set ℕ) (c : ℕ) : Prop := ∀ L p, OutCycle D c L p → Contracting L p

/-- T2 (a): no walk passes through both an expanding cycle and a contracting cycle (neither reaches the other). -/
def TypeT2a (D : Set ℕ) (c : ℕ) : Prop :=
  ∀ L p L' p', OutCycle D c L p → Expanding L p → OutCycle D c L' p' → Contracting L' p' →
    ¬ OutReach D c (p 0) (p' 0) ∧ ¬ OutReach D c (p' 0) (p 0)

/-- T2 (b): every strongly connected component containing an expanding cycle is a single simple cycle. Among the edges leaving a vertex `p i` of the cycle,
the only one whose target can return to `p 0` (lies in the same strongly connected component) is the edge to the next vertex `p (i+1)` of the cycle. -/
def TypeT2b (D : Set ℕ) (c : ℕ) : Prop :=
  ∀ L p, OutCycle D c L p → Expanding L p →
    ∀ i, i < L → ∀ u, OutEdge D c (p i) u → OutReach D c u (p 0) → u = p (i + 1)

/-- The union of T0, T1, T2 (the hypothesis of `thm2_stmt`). -/
def TypeT012 (D : Set ℕ) (c : ℕ) : Prop := TypeT1 D c ∨ (TypeT2a D c ∧ TypeT2b D c)

/-! ## Least-significant-digit alignment: the return map -/

/-- **`thm1_stmt`**: odd base `k ≥ 3`, `D ⊇ d0 + 2^c ℕ` (`D` need not be automatic),
`≺` automatic in base `k` with least-significant-digit alignment, transitive, and well-founded. Then (H$_D$) fails. -/
def thm1_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 3 ≤ k → k % 2 = 1 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, 1 ≤ c → d0 < 2 ^ c → ContainsClass D c d0 → ¬ HD D R

/-- **`thm2_stmt`**: `k = 2^e k'` (`e ≥ 1`, `k' ≥ 3` odd), `D` a nonempty union of classes modulo `2^c` (`c ≥ 1`) of type T0, T1, or T2.
`≺` automatic in base `k` with least-significant-digit alignment,
transitive, and well-founded. Then (H$_D$) fails. -/
def thm2_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k e k' : ℕ}, 1 ≤ e → 3 ≤ k' → k' % 2 = 1 → k = 2 ^ e * k' →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, 1 ≤ c → ClassUnion D c → D.Nonempty → TypeT012 D c → ¬ HD D R

/-- **`thm3_stmt`**: `k = 2^e` (`e ≥ 1`),
`D` a nonempty union of classes modulo `2^c` (`c ≥ 1`) of type T1. `≺` automatic in base `k` with
least-significant-digit alignment, transitive, and well-founded. Then (H$_D$) fails (no condition on `log₂ ρ(D)`). -/
def thm3_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, 1 ≤ c → ClassUnion D c → D.Nonempty → TypeT1 D c → ¬ HD D R

/-- **`thm0_stmt`** (the form for type T0, derived here not from the prior result (W) but from `autoWF_window` of this library):
every base `k ≥ 2`, `D` a nonempty union of classes modulo `2^c` of type T0.
`≺` automatic in base `k` with least-significant-digit alignment, transitive, and well-founded. Then (H$_D$) fails
(not descending along `T_D` is a corollary via `descHD`). Transitivity is needed for the transitivity of `≺_D ∪ (D × D^c)` and
for the hypothesis of `thm:window`. -/
def thm0_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, 1 ≤ c → ClassUnion D c → D.Nonempty → TypeT0 D c → ¬ HD D R

/-- **The form of the even-numbers result (`q4even_stmt`) with an extra class hypothesis** (least-significant-digit version): every
base `k ≥ 2`, `D ⊇ even numbers`, `D ⊇ (2^c - 1) + 2^c ℕ` (equivalently: `ν₂(n+1) < c` outside `D`). Automaticity of `D` is not needed.
The part for bases `2^e` is covered by prior work (by a reduction from a theorem there). The base-`2^e` part of this statement is
a special case of that prior result with the extra class hypothesis `D ⊇ (2^c - 1) + 2^c ℕ`, not a range reached independently here.
The part for bases that are not powers of 2 is contained in `q4even_stmt` (without the extra class hypothesis). -/
def q4evenBdd_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, (∀ n, n % 2 = 0 → n ∈ D) → ContainsClass D c (2 ^ c - 1) →
        ¬ DescRet D R

/-- The original statement of the even-numbers result (bases that are not powers of 2 only): `D` is automatic in base `k` and contains all even numbers.
`≺` automatic in base `k` with least-significant-digit alignment, transitive, and well-founded. Then `≺` does not descend along `T_D`. -/
def q4even_paper_stmt.{u, v} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → (¬ ∃ e, k = 2 ^ e) →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ}, SetAutomatic.{v} k D → (∀ n, n % 2 = 0 → n ∈ D) → ¬ DescRet D R

/-- The strong form of the even-numbers result (automaticity of `D` dropped; it can be dropped by `q4even_of_thm12`: by the upward closure of (H$_D$)
it reduces to `D' = 2ℕ`). -/
def q4even_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → (¬ ∃ e, k = 2 ^ e) →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ}, (∀ n, n % 2 = 0 → n ∈ D) → ¬ DescRet D R

/-- The chain (`lem:acc-chain` of the accompanying paper without `D ⊇ odd numbers`): if `≺` is transitive and descends along `T_D`, then (H$_D$). -/
def descHD_stmt : Prop :=
  ∀ (D : Set ℕ) (R : ℕ → ℕ → Prop), (∀ x y z, R x y → R y z → R x z) → DescRet D R → HD D R

/-! ## Most-significant-digit alignment -/

/-- **`wtop_stmt`** (the most-significant-digit form of `thm:window`, every base `k ≥ 2`): `≺` is recognized by a DFA in base `k` with
most-significant-digit alignment, transitive, and well-founded. For every `B` and `r ≥ 1` there is an `x` with `T^i x > B` (`0 ≤ i ≤ r`) and
`T^d x ⊀ x` for every `1 ≤ d ≤ r`. -/
def wtop_stmt.{u} : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ (B r : ℕ), 1 ≤ r → ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x

/-- **`btop_stmt`** (every base `k ≥ 2`): `D` is a union of classes modulo `2^c` containing all odd numbers (`def:acc`).
`≺` is recognized by a DFA in base `k` with most-significant-digit alignment, transitive, and well-founded. Then `≺` does not descend along `T_D`. -/
def btop_stmt.{u} : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, ClassUnion D c → (∀ n, n % 2 = 1 → n ∈ D) → ¬ DescRet D R

/-- **The form of `btop_stmt` widened by a short route**: every base `k ≥ 2`, `D ⊇ d0 + 2^c ℕ`
(`D` arbitrary), `≺` recognized with most-significant-digit alignment and well-founded. Then (H$_D$) fails. Transitivity is not assumed
((H$_D$) gives the descent directly, so the chain `rel_iter_chain` of `prop_top` is not needed).
Not descending along `T_D` follows by adding transitivity and using `descHD` (`btop_of_btopGen`, `q4evenTop_of_btopGen`). -/
def btopGen_stmt.{u} : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, ContainsClass D c d0 → ¬ HD D R

/-- **The widened most-significant-digit form of the even-numbers result** (every base `k ≥ 2`, `D ⊇ even numbers`, no automaticity of `D`). **Relies on
`btopGen_stmt`**: the restricted form `q4evenTop_paper_stmt` is for bases that are not powers of 2 with automatic `D`,
and does not cover the bases `2^e`. -/
def q4evenTop_stmt.{u} : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ}, (∀ n, n % 2 = 0 → n ∈ D) → ¬ DescRet D R

/-- **The leading-digit even-numbers result in the restricted form**: bases that are not powers of 2, `D` automatic in base `k`
and containing all even numbers, leading-digit alignment, transitive, well-founded ⇒ no descent along `T_D`. -/
def q4evenTop_paper_stmt.{u, v} : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → (¬ ∃ e, k = 2 ^ e) →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ}, SetAutomatic.{v} k D → (∀ n, n % 2 = 0 → n ∈ D) → ¬ DescRet D R

/-! ## Check 1: the hypotheses can be satisfied simultaneously (non-vacuity) -/

/-- An automaton accepting nothing (it recognizes the empty relation with either alignment). -/
def emptyDFA (α : Type) : DFA α Unit where
  step _ _ := ()
  start := ()
  accept := ∅

lemma empty_recognized (k : ℕ) : RelRecognizedBy k (fun _ _ => False) (emptyDFA (ℕ × ℕ)) := by
  intro y x
  simp [DFA.mem_accepts, emptyDFA]

lemma empty_recognizedTop (k : ℕ) :
    TopShort.RelRecognizedTop k (fun _ _ => False) (emptyDFA (Option ℕ × Option ℕ)) := by
  intro y x
  simp [DFA.mem_accepts, emptyDFA]

lemma empty_trans : ∀ x y z : ℕ, (fun _ _ : ℕ => False) x y → (fun _ _ : ℕ => False) y z →
    (fun _ _ : ℕ => False) x z := fun _ _ _ h _ => h

lemma empty_wf : WellFounded (fun _ _ : ℕ => False) := ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩

/-- The length comparison `len y < len x` (`TopShortCheck.len_recognized`) is recognized with most-significant-digit alignment and is nonempty. -/
example (k : ℕ) : ∃ (A : DFA (Option ℕ × Option ℕ) Bool),
    TopShort.RelRecognizedTop k (fun y x => (Nat.digits k y).length < (Nat.digits k x).length) A :=
  ⟨_, TopShort.len_recognized k⟩

/-- A union of classes containing all odd numbers is of type T1 (the outer vertices are even only; the stretch of a cycle is `1/2^L`). -/
theorem typeT1_of_odd {D : Set ℕ} {c : ℕ} (hodd : ∀ n, n % 2 = 1 → n ∈ D) : TypeT1 D c := by
  rintro L p ⟨hL, -, hw⟩
  have h0 : oddCount L p = 0 := by
    unfold oddCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi hpi
    exact (hw i (Finset.mem_range.mp hi)).2.2.1 (hodd _ hpi)
  unfold Contracting
  rw [h0, pow_zero]
  exact Nat.one_lt_two_pow (by omega)

/-- The set of even numbers (`c = 1`) is of type T2 (the outside is the class 1 only; its self-loop is expanding) and not of type T1. -/
theorem evens_T2 : TypeT2a {n | n % 2 = 0} 1 ∧ TypeT2b {n | n % 2 = 0} 1 ∧
    ¬ TypeT1 {n | n % 2 = 0} 1 := by
  have hv : ∀ s u, OutEdge {n | n % 2 = 0} 1 s u → s = 1 ∧ u = 1 := by
    rintro s u ⟨hs, hu, hsD, huD, -⟩
    simp only [Set.mem_ofPred_eq] at hsD huD
    norm_num at hs hu
    omega
  have hall : ∀ L p, OutCycle {n | n % 2 = 0} 1 L p → ∀ i, i < L → p i = 1 := fun L p hc i hi =>
    (hv _ _ (hc.2.2 i hi)).1
  have hcnt : ∀ L p, OutCycle {n | n % 2 = 0} 1 L p → oddCount L p = L := by
    intro L p hc
    unfold oddCount
    rw [Finset.filter_true_of_mem (fun i hi => by rw [hall L p hc i (Finset.mem_range.mp hi)]),
      Finset.card_range]
  refine ⟨?_, ?_, ?_⟩
  · intro L p L' p' _ _ hc' hcon
    exfalso
    unfold Contracting at hcon
    rw [hcnt L' p' hc'] at hcon
    exact absurd hcon (not_lt.mpr (Nat.pow_le_pow_left (by norm_num) _))
  · intro L p hc _ i hi u hu _
    rw [(hv _ _ hu).2, (hv _ _ (hc.2.2 i hi)).2]
  · intro h
    have hcyc : OutCycle {n | n % 2 = 0} 1 1 (fun _ => 1) := by
      refine ⟨le_rfl, rfl, fun i _ => ?_⟩
      exact ⟨by norm_num, by norm_num, by simp, by simp, by simp [Nat.mod_one]⟩
    have := h 1 _ hcyc
    unfold Contracting at this
    rw [hcnt 1 _ hcyc] at this
    norm_num at this

/-- The hypotheses of `thm1_stmt`–`thm3_stmt`, `btop_stmt`, `wtop_stmt` are simultaneously satisfiable (the empty relation, the odd numbers, the even numbers). -/
example : RelRecognizedBy 3 (fun _ _ => False) (emptyDFA (ℕ × ℕ)) ∧
    ContainsClass {n | n % 2 = 0} 1 0 ∧ ClassUnion {n | n % 2 = 0} 1 ∧
    ({n | n % 2 = 0} : Set ℕ).Nonempty ∧ TypeT012 {n | n % 2 = 0} 1 ∧
    TypeT1 {n | n % 2 = 1} 1 ∧ ¬ HD {n | n % 2 = 0} (fun _ _ => False) := by
  refine ⟨empty_recognized 3, fun m => by simp, fun n => by simp, ⟨0, rfl⟩,
    Or.inr ⟨evens_T2.1, evens_T2.2.1⟩, typeT1_of_odd (fun n h => h), ?_⟩
  intro h
  -- `z = 8`, `s = 1`, `T 8 = 4` is even and greater than 2
  exact h 8 1 (by simp) le_rfl (by simp [T]) (by simp [T])

/-! ## Check 2: the original theorems follow as corollaries -/

lemma isReturn_univ {n j : ℕ} (h : AutoWFAcc.IsReturn Set.univ n j) : j = 1 := by
  obtain ⟨h1, -, hmin⟩ := h
  by_contra hne
  exact hmin 1 le_rfl (by omega) (Set.mem_univ _)

lemma descRet_univ {R : ℕ → ℕ → Prop} (hdesc : ∀ n, 2 < n → R (T n) n) : DescRet Set.univ R := by
  intro n _ hn j hj
  rw [isReturn_univ hj]
  exact hdesc n hn

/-- `prop_top` from `wtop_stmt` (`B = 2`, `r = 1`). -/
theorem prop_top_of_wtop (hW : wtop_stmt.{u}) {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ} (hA : TopShort.RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n := by
  intro hdesc
  obtain ⟨x, hx, hd⟩ := hW hk hA htrans hwf 2 1 le_rfl
  exact hd 1 le_rfl le_rfl (hdesc x (by simpa using hx 0 (by omega)))

/-- `prop_top` from `btop_stmt` (`D = ℕ`, `c = 0`). -/
theorem prop_top_of_btop (hB : btop_stmt.{u}) {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ} (hA : TopShort.RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n := fun hdesc =>
  hB hk hA htrans hwf (D := Set.univ) (c := 0) (fun n => by simp) (fun n _ => Set.mem_univ n)
    (descRet_univ hdesc)

/-- `btop_stmt` from the widened form `btopGen_stmt` and the chain (`D ⊇ odd numbers` contains the class `1 + 2ℕ`). -/
theorem btop_of_btopGen (hG : btopGen_stmt.{u}) (hC : descHD_stmt) : btop_stmt.{u} := by
  intro σ _ k hk R A hA htrans hwf D c _ hodd hdesc
  exact hG hk hA hwf (c := 1) (d0 := 1) (fun m => hodd _ (by omega))
    (hC D R htrans hdesc)

/-- `q4evenTop_stmt` from the widened form `btopGen_stmt` and the chain (every base `k ≥ 2`; `D ⊇ even numbers` contains the class `0 + 2ℕ`). -/
theorem q4evenTop_of_btopGen (hG : btopGen_stmt.{u}) (hC : descHD_stmt) : q4evenTop_stmt.{u} := by
  intro σ _ k hk R A hA htrans hwf D heven hdesc
  exact hG hk hA hwf (c := 1) (d0 := 0) (fun m => heven _ (by omega))
    (hC D R htrans hdesc)

/-- The conclusion of `autoWF_acc_odd` (odd bases) from `thm1_stmt` and the chain. -/
theorem acc_odd_of_thm1 (h1 : thm1_stmt.{u}) (hC : descHD_stmt) {τ : Type u} [Fintype τ] {k : ℕ}
    (hk3 : 3 ≤ k) (hodd_k : k % 2 = 1) {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}
    (hN : RelRecognizedBy k R N) (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, AutoWFAcc.IsReturn D n j → R (T^[j] n) n := fun hdesc =>
  h1 hk3 hodd_k hN htrans hwf (c := 1) (d0 := 1) le_rfl (by norm_num)
    (fun m => hodd _ (by omega)) (hC D R htrans hdesc)

lemma classUnion_succ {D : Set ℕ} {c : ℕ} (h : ClassUnion D c) : ClassUnion D (c + 1) := by
  intro n
  rw [h n, h (n % 2 ^ (c + 1)), Nat.mod_mod_of_dvd n (pow_dvd_pow 2 (Nat.le_succ c))]

/-- The conclusion of `autoWF_acc_pow2` (bases `2^e`) from `thm3_stmt` and the chain. -/
theorem acc_pow2_of_thm3 (h3 : thm3_stmt.{u}) (hC : descHD_stmt) {τ : Type u} [Fintype τ] {e : ℕ}
    (he : 1 ≤ e) {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, AutoWFAcc.IsReturn D n j → R (T^[j] n) n := fun hdesc =>
  h3 he hN htrans hwf (c := c + 1) (by omega) (classUnion_succ hper) ⟨1, hodd 1 rfl⟩
    (typeT1_of_odd hodd) (hC D R htrans hdesc)

/-- The conclusion of `autoWF_acc` for even bases that are not powers of 2, from `thm2_stmt` and the chain. -/
theorem acc_even_of_thm2 (h2 : thm2_stmt.{u}) (hC : descHD_stmt) {τ : Type u} [Fintype τ]
    {k e k' : ℕ} (he : 1 ≤ e) (hk' : 3 ≤ k') (hk'o : k' % 2 = 1) (hkk : k = 2 ^ e * k')
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}
    (hN : RelRecognizedBy k R N) (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, AutoWFAcc.IsReturn D n j → R (T^[j] n) n := fun hdesc =>
  h2 he hk' hk'o hkk hN htrans hwf (c := c + 1) (by omega) (classUnion_succ hper)
    ⟨1, hodd 1 rfl⟩ (Or.inl (typeT1_of_odd hodd)) (hC D R htrans hdesc)

/-- Proof of the chain statement `descHD_stmt` (a copy of `AutoWFAccAux.chain`, taking the return time not from `D ⊇ odd numbers` but from
"since `T^s z ∈ D`, there is a least time `≥ 1` in `D`"). -/
theorem descHD : descHD_stmt := by
  intro D R htrans hdesc z s
  induction s using Nat.strong_induction_on generalizing z with
  | _ s ih =>
  intro hz hs hsD h2
  have hz2 : 2 < z := by
    simpa using AutoWFAccAux.gt_two_of_later h2 0 (Nat.zero_le _)
  classical
  have hex : ∃ j, 1 ≤ j ∧ T^[j] z ∈ D := ⟨s, hs, hsD⟩
  obtain ⟨hj1, hjD⟩ := Nat.find_spec hex
  have hjs : Nat.find hex ≤ s := Nat.find_min' hex ⟨hs, hsD⟩
  have hret : AutoWFAcc.IsReturn D z (Nat.find hex) :=
    ⟨hj1, hjD, fun i hi1 hij hiD => Nat.find_min hex hij ⟨hi1, hiD⟩⟩
  have hR := hdesc z hz hz2 _ hret
  rcases Nat.eq_or_lt_of_le hjs with heq | hlt
  · rw [← heq]; exact hR
  · have e : T^[s] z = T^[s - Nat.find hex] (T^[Nat.find hex] z) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    have h1 := ih (s - Nat.find hex) (by omega) (T^[Nat.find hex] z) hjD (by omega)
      (by rw [← e]; exact hsD) (by rw [← e]; exact h2)
    rw [← e] at h1
    exact htrans _ _ _ h1 hR

/-- Upward closure of (H$_D$): if `D' ⊆ D`, then (H$_{D'}$) follows from (H$_D$). -/
lemma HD_mono {D D' : Set ℕ} {R : ℕ → ℕ → Prop} (hsub : D' ⊆ D) (h : HD D R) : HD D' R :=
  fun z s hz hs hsD h2 => h z s (hsub hz) hs (hsub hsD) h2

/-- Decomposition of a base that is not a power of 2: odd `k ≥ 3`, or `k = 2^e k'` (`e ≥ 1`, `k' ≥ 3` odd). -/
lemma notpow2_cases {k : ℕ} (hk : 2 ≤ k) (hnp : ¬ ∃ e, k = 2 ^ e) :
    (3 ≤ k ∧ k % 2 = 1) ∨ ∃ e k', 1 ≤ e ∧ 3 ≤ k' ∧ k' % 2 = 1 ∧ k = 2 ^ e * k' := by
  obtain ⟨e, k', hk'odd, hkk⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
  have hk'1 : k' ≠ 1 := by
    rintro rfl
    exact hnp ⟨e, by rw [hkk, mul_one]⟩
  have hk'3 : 3 ≤ k' := by
    obtain ⟨m, hm⟩ := hk'odd
    have : k' ≠ 0 := by rintro rfl; simp at hkk; omega
    omega
  have hk'o : k' % 2 = 1 := Nat.odd_iff.mp hk'odd
  rcases Nat.eq_zero_or_pos e with rfl | he
  · left; rw [pow_zero, one_mul] at hkk; subst hkk; exact ⟨hk'3, hk'o⟩
  · right; exact ⟨e, k', he, hk'3, hk'o, hkk⟩

/-- `q4even_stmt` (the even-numbers result: bases not powers of 2, no automaticity) follows from `thm1_stmt`, `thm2_stmt` and the chain (`D' = 2ℕ`, `c = 1`, `d0 = 0`). -/
theorem q4even_of_thm12 (h1 : thm1_stmt.{u}) (h2 : thm2_stmt.{u}) (hC : descHD_stmt) :
    q4even_stmt.{u} := by
  intro τ _ k hk hnp R N hN htrans hwf D heven hdesc
  have hH : HD {n | n % 2 = 0} R := HD_mono (fun n hn => heven n hn) (hC D R htrans hdesc)
  rcases notpow2_cases hk hnp with ⟨hk3, hko⟩ | ⟨e, k', he, hk'3, hk'o, hkk⟩
  · exact h1 hk3 hko hN htrans hwf (c := 1) (d0 := 0) le_rfl (by norm_num)
      (fun m => by simp) hH
  · exact h2 he hk'3 hk'o hkk hN htrans hwf (D := {n | n % 2 = 0}) (c := 1) le_rfl
      (fun n => by simp) ⟨0, rfl⟩
      (Or.inr ⟨evens_T2.1, evens_T2.2.1⟩) hH

/-- The original statement `q4even_paper_stmt` from the strong form. -/
theorem q4even_paper_of (h : q4even_stmt.{u}) : q4even_paper_stmt.{u, v} := by
  intro τ _ k hk hnp R N hN htrans hwf D _ heven
  exact h hk hnp hN htrans hwf heven

/-- Check that the strong form of `btop_stmt` (no automaticity of `D`, no union of classes, every base `k ≥ 2`) follows from the widened form `btopGen_stmt`:
any `D ⊇ odd numbers`. -/
example (hG : btopGen_stmt.{u}) (hC : descHD_stmt) {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ} (hA : TopShort.RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} (hodd : ∀ n, n % 2 = 1 → n ∈ D) : ¬ DescRet D R := fun hdesc =>
  hG hk hA hwf (c := 1) (d0 := 1) (fun m => hodd _ (by omega)) (hC D R htrans hdesc)

/-! ## Additional checks -/

/-- The leading-digit even-numbers result in the restricted form (`q4evenTop_paper_stmt`) follows from the widened form (using neither automaticity nor the base restriction). -/
theorem q4evenTop_paper_of (h : q4evenTop_stmt.{u}) : q4evenTop_paper_stmt.{u, v} := by
  intro σ _ k hk _ R A hA htrans hwf D _ heven
  exact h hk hA htrans hwf heven

/-- The most-significant-digit Syracuse version (a corollary of `btop_stmt`): from `btop_stmt` with `D` = the odd numbers, `c = 1`. -/
theorem syr_top_of_btop (hB : btop_stmt.{u}) {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ} (hA : TopShort.RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, n % 2 = 1 → 3 ≤ n → R (AutoWFAcc.syr n) n := fun hsyr =>
  hB hk hA htrans hwf (D := {m | m % 2 = 1}) (c := 1) (fun n => by simp) (fun _ hn => hn)
    (fun n hn h2 j hj => AutoWFAccAux.syr_desc hsyr n hn h2 j hj)

/-- The union of the even numbers and the class `2^c - 1` is of type T0 (`c ≥ 1`): for an edge `s → u` from an outer vertex `s` (odd, `s ≢ -1 (mod 2^c)`),
if `2^j ∣ u + 1` (`j ≤ c - 1`) then `2^{j+1} ∣ s + 1`. Induction on `j` along a cycle gives `2^c ∣ p 0 + 1`, a contradiction. -/
lemma edge_dvd {s u c j : ℕ} (hs : s % 2 = 1) (hT : T s % 2 ^ (c - 1) = u % 2 ^ (c - 1))
    (hj : j ≤ c - 1) (hu : 2 ^ j ∣ u + 1) : 2 ^ (j + 1) ∣ s + 1 := by
  have hdj : 2 ^ j ∣ 2 ^ (c - 1) := pow_dvd_pow 2 hj
  have h1 : T s % 2 ^ j = u % 2 ^ j := by
    rw [← Nat.mod_mod_of_dvd (T s) hdj, ← Nat.mod_mod_of_dvd u hdj, hT]
  have h2 : 2 ^ j ∣ T s + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, h1, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hu
  obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t + 1 := ⟨s / 2, by omega⟩
  have hTs : T (2 * t + 1) + 1 = 3 * (t + 1) := by
    unfold T
    split_ifs with h <;> omega
  rw [hTs] at h2
  have h3 : 2 ^ j ∣ t + 1 :=
    (Nat.Coprime.pow_left j (by norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h2
  rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, pow_succ, mul_comm (2 ^ j) 2]
  exact Nat.mul_dvd_mul_left 2 h3

theorem typeT0_evens_neg {c : ℕ} (hc : 1 ≤ c) :
    TypeT0 {n | n % 2 = 0 ∨ n % 2 ^ c = 2 ^ c - 1} c := by
  rintro L p ⟨hL, hLp, hw⟩
  have hall : ∀ j, j ≤ c → ∀ i, i ≤ L → 2 ^ j ∣ p i + 1 := by
    intro j
    induction j with
    | zero => intro _ i _; simp
    | succ j ih =>
      intro hj
      have step : ∀ i, i < L → 2 ^ (j + 1) ∣ p i + 1 := by
        intro i hi
        obtain ⟨-, -, hsD, -, hT⟩ := hw i hi
        have hs : p i % 2 = 1 := by
          simp only [Set.mem_ofPred_eq, not_or] at hsD; omega
        exact edge_dvd hs hT (by omega) (ih (by omega) (i + 1) hi)
      intro i hi
      rcases Nat.lt_or_ge i L with h | h
      · exact step i h
      · have : i = L := by omega
        rw [this, hLp]
        exact step 0 (by omega)
  obtain ⟨hlt, -, hsD, -, -⟩ := hw 0 (by omega)
  have hd := hall c le_rfl 0 (Nat.zero_le _)
  have hle := Nat.le_of_dvd (by omega) hd
  simp only [Set.mem_ofPred_eq, not_or] at hsD
  apply hsD.2
  rw [Nat.mod_eq_of_lt hlt]
  omega

lemma containsClass_succ {D : Set ℕ} {c : ℕ} (h : ContainsClass D c (2 ^ c - 1)) :
    ContainsClass D (c + 1) (2 ^ (c + 1) - 1) := by
  intro m
  have := h (1 + 2 * m)
  have e : 2 ^ c - 1 + 2 ^ c * (1 + 2 * m) = 2 ^ (c + 1) - 1 + 2 ^ (c + 1) * m := by
    have ha := Nat.one_le_two_pow (n := c)
    rw [pow_succ]
    generalize 2 ^ c = a at ha ⊢
    have h1 : a * (1 + 2 * m) = a + a * 2 * m := by ring
    rw [h1, mul_assoc]
    generalize a * (2 * m) = b
    omega
  rwa [e] at this

/-- `q4evenBdd_stmt` follows from `thm0_stmt` and the chain (`HD_mono` with `D' = 2ℕ ∪ (2^c - 1 + 2^c ℕ)`). -/
theorem q4evenBdd_of_thm0 (h0 : thm0_stmt.{u}) : q4evenBdd_stmt.{u} := by
  intro τ _ k hk R N hN htrans hwf D c heven hcls hdesc
  have hH : HD D R := descHD D R htrans hdesc
  -- Replace `c` by `c + 1` to get `c ≥ 1`
  have hcls' := containsClass_succ hcls
  set c' := c + 1 with hc'
  set D' : Set ℕ := {n | n % 2 = 0 ∨ n % 2 ^ c' = 2 ^ c' - 1} with hD'
  have hsub : D' ⊆ D := by
    intro n hn
    rcases hn with h | h
    · exact heven n h
    · have := hcls' (n / 2 ^ c')
      rwa [← h, Nat.mod_add_div] at this
  have h2c : 2 ∣ 2 ^ c' := dvd_pow_self 2 (by omega)
  have hper : ClassUnion D' c' := by
    intro n
    simp only [hD', Set.mem_ofPred_eq, Nat.mod_mod_of_dvd n h2c, Nat.mod_mod]
  exact h0 hk hN htrans hwf (by omega) hper ⟨0, Or.inl rfl⟩ (typeT0_evens_neg (by omega))
    (HD_mono hsub hH)

/-! The axiom checks are kept in a separate check file, so that they are not printed at every build. -/

end Collatz.Buchi.R3.F56
