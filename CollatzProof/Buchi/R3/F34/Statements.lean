import CollatzProof.Buchi.All
import CollatzProof.Buchi.TopShort
import CollatzProof.Buchi.TimeVarying
import CollatzProof.Buchi.TimeVaryingCheck
import CollatzProof.Buchi.TopShortCheck

/-!
# Statements of the segment forms and the order propositions (accompanying paper)

The main proofs are not written here (they are in the other files). The `example`s and lemmas here only show
(1) that the original theorems (transitive forms) follow as corollaries, (2) that the hypotheses can be satisfied simultaneously,
(3) the grounds for the choice of statements (for example, that the form without the intermediate condition is false).

Notation: `R y x` means `y ≺ x`. `T` is `Collatz.Buchi.T` (`LemmaB.lean`, `T 0 = 0`).
Neither transitivity nor irreflexivity is assumed. Well-foundedness is `WellFounded R`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F34

open Collatz.Buchi

universe u

/-! ## Hypotheses of segment descent (definitions introduced here) -/

/-- **(Seg↑)** (the case $E=\varnothing$ of (Seg↑$_E$)): descent only at the endpoints of climbing segments.
For every `y` and `M ≥ 1`: if `T^i y > 2` for `0 ≤ i < M` and `T^M y > y`, then `T^M y ≺ y`. -/
def SegUp (R : ℕ → ℕ → Prop) : Prop :=
  ∀ y M, 1 ≤ M → (∀ i, i < M → 2 < T^[i] y) → y < T^[M] y → R (T^[M] y) y

/-- **(Seg′)**: descent at the endpoints of segments whose destination exceeds 2.
For every `z` and `J ≥ 1`: if `T^J z > 2`, then `T^J z ≺ z`. -/
def SegP (R : ℕ → ℕ → Prop) : Prop :=
  ∀ z J, 1 ≤ J → 2 < T^[J] z → R (T^[J] z) z

/-- **(`F34.Seg4P`)** (chosen here; a weaker hypothesis than (Seg4)): on `ℕ²`, descent at the endpoints of segments whose destination exceeds 2. -/
def Seg4P (R : ℕ × ℕ → ℕ × ℕ → Prop) : Prop :=
  ∀ τ z J, 1 ≤ J → 2 < T^[J] z → R (τ + J, T^[J] z) (τ, z)

/-- **(Seg4)**: descent if all intermediate points `T^m z` (`m < J`) exceed 2 (whatever the destination). -/
def Seg4 (R : ℕ × ℕ → ℕ × ℕ → Prop) : Prop :=
  ∀ τ z J, 1 ≤ J → (∀ m, m < J → 2 < T^[m] z) → R (τ + J, T^[J] z) (τ, z)

/-- **(Seg$_D$′)**: if `z ∈ D`, `s ≥ 1`, `T^s z ∈ D`, and `T^s z > 2`, then `T^s z ≺ z`. -/
def SegD (D : Set ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ z s, z ∈ D → 1 ≤ s → T^[s] z ∈ D → 2 < T^[s] z → R (T^[s] z) z

/-- **(Ch$_{r,B}$)**: if `T^m z > B` for `0 ≤ m ≤ J`, then there is a good time `s` with `s ≤ J < s + r`
(`s = 0` or `T^s z ≺ z`). -/
def Ch (R : ℕ → ℕ → Prop) (B r : ℕ) : Prop :=
  ∀ z J, (∀ m, m ≤ J → B < T^[m] z) → ∃ s, s ≤ J ∧ J < s + r ∧ (s = 0 ∨ R (T^[s] z) z)

/-! ## (Seg↑) for `prop_top` (most-significant-digit alignment, every base `k ≥ 2`) -/

/-- A well-founded relation recognized by a deterministic finite automaton in base `k ≥ 2` with most-significant-digit alignment does not satisfy (Seg↑). -/
def propTopSeg_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ},
      TopShort.RelRecognizedTop k R A → WellFounded R → ¬ SegUp R

/-! ## (Seg↑) and (Seg′) for the least-significant-digit theorem `paper_thm_A` (every base `k ≥ 2`) -/

/-- The case `E = ∅`: a well-founded relation recognized in base `k ≥ 2` with least-significant-digit alignment does not satisfy (Seg↑). -/
def autoWFSegUp_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ¬ SegUp R

/-- The (Seg′) form: a well-founded relation recognized in base `k ≥ 2` with least-significant-digit alignment does not satisfy (Seg′). -/
def autoWFSegP_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ¬ SegP R

/-! ## (`F34.Seg4P`) for `z16_tv` (four tracks, every base `k ≥ 2`) -/

/-- The segment form of `z16_tv`: a well-founded relation on `ℕ²` recognized with least-significant-digit alignment on four tracks does not satisfy (`F34.Seg4P`). -/
def z16SegP_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ × ℕ → ℕ × ℕ → Prop} {A : DFA (ℕ × ℕ × ℕ × ℕ) σ},
      TimeVarying.RelRecognized4 k R A → WellFounded R → ¬ Seg4P R

/-- Likewise for (Seg4). A corollary of `z16SegP_stmt`. -/
def z16Seg_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ × ℕ → ℕ × ℕ → Prop} {A : DFA (ℕ × ℕ × ℕ × ℕ) σ},
      TimeVarying.RelRecognized4 k R A → WellFounded R → ¬ Seg4 R

/-! ## (Seg$_D$′) for `autoWF_acc` and the Syracuse form (every base `k ≥ 2`) -/

/-- For `D` a union of classes modulo `2^c` containing all odd numbers, no well-founded relation recognized with least-significant-digit alignment satisfies (Seg$_D$′). -/
def accSeg_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, (∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) → (∀ n, n % 2 = 1 → n ∈ D) →
        ¬ SegD D R

/-- "For every odd `z` and `j ≥ 1`, if `syr^j z ≥ 3` then `syr^j z ≺ z`" fails. -/
def syrSeg_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R →
        ¬ ∀ z j, z % 2 = 1 → 1 ≤ j → 3 ≤ AutoWFAcc.syr^[j] z → R (AutoWFAcc.syr^[j] z) z

/-! ## (Ch$_{r,B}$) of `thm:window` and the threshold form (every base `k ≥ 2`) -/

/-- For every `B` and every `r ≥ 1`, (Ch$_{r,B}$) fails. -/
def windowCh_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ∀ B r, 1 ≤ r → ¬ Ch R B r

/-- A restatement of `windowCh_stmt`: there are `z` and `J ≥ r` with `T^m z > B` (`m ≤ J`) and `¬ T^s z ≺ z` for `J - r < s ≤ J`. -/
def windowChExists_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ∀ B r, 1 ≤ r →
        ∃ z J, r ≤ J ∧ (∀ m, m ≤ J → B < T^[m] z) ∧ ∀ s, s ≤ J → J < s + r → ¬ R (T^[s] z) z

/-- "For every `z` and `J ≥ 1`, if `T^m z > X0` (`m ≤ J`) then `T^J z ≺ z`" fails. -/
def thresholdSeg_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ∀ X0 : ℕ,
        ¬ ∀ z J, 1 ≤ J → (∀ m, m ≤ J → X0 < T^[m] z) → R (T^[J] z) z

/-! ## Order propositions -/

/-- The one-step relation `R_T`: `y ≺ x :⟺ x > 2 ∧ y = T x`. -/
def RT : ℕ → ℕ → Prop := fun y x => 2 < x ∧ y = T x

/-- The relation with step bound `K` (with the intermediate condition; the main statement here): `1 ≤ j ≤ K`, `T^i x > 2` (`i < j`), `y = T^j x`. -/
def RK (K : ℕ) : ℕ → ℕ → Prop :=
  fun y x => ∃ j, 1 ≤ j ∧ j ≤ K ∧ (∀ i, i < j → 2 < T^[i] x) ∧ y = T^[j] x

/-- The relation with step bound `K` (condition on the starting point only): `1 ≤ j ≤ K`, `x > 2`, `y = T^j x`. This is also a correct statement. -/
def RK0 (K : ℕ) : ℕ → ℕ → Prop :=
  fun y x => ∃ j, 1 ≤ j ∧ j ≤ K ∧ 2 < x ∧ y = T^[j] x

/-- The relation with step bound `K` (no condition). It is not well-founded (the cycle `1 ↔ 2`; the `example` below), so it is not used. -/
def RKfree (K : ℕ) : ℕ → ℕ → Prop :=
  fun y x => ∃ j, 1 ≤ j ∧ j ≤ K ∧ y = T^[j] x

/-- The Collatz conjecture (the orbit of every `n ≥ 1` reaches 1; `n = 0` is excluded since it is a fixed point, `T 0 = 0`). -/
def CollatzConj : Prop := ∀ n, 1 ≤ n → ∃ j, T^[j] n = 1

/-- Least-significant-digit alignment: in every base `k ≥ 2`, `R_T` is recognized by a finite automaton. -/
def orderRecLow_stmt : Prop :=
  ∀ k, 2 ≤ k → ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ), RelRecognizedBy k RT N

/-- Most-significant-digit alignment: in every base `k ≥ 2`, `R_T` is recognized by a finite automaton with most-significant-digit alignment. -/
def orderRecTop_stmt : Prop :=
  ∀ k, 2 ≤ k → ∃ (σ : Type) (_ : Fintype σ) (A : DFA (Option ℕ × Option ℕ) σ),
    TopShort.RelRecognizedTop k RT A

/-- `R_T` is well-founded ⟺ the Collatz conjecture. -/
def orderWF_stmt : Prop := WellFounded RT ↔ CollatzConj

/-- The relation with step bound `K ≥ 1` (with the intermediate condition) is also recognized with least-significant-digit alignment in every base `k ≥ 2`; well-founded ⟺ the conjecture. -/
def orderK_stmt : Prop :=
  ∀ K, 1 ≤ K → (∀ k, 2 ≤ k → ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ),
      RelRecognizedBy k (RK K) N) ∧ (WellFounded (RK K) ↔ CollatzConj)

/-- Another correct statement of `orderK_stmt` (condition on the starting point only). -/
def orderK0_stmt : Prop :=
  ∀ K, 1 ≤ K → (∀ k, 2 ≤ k → ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ),
      RelRecognizedBy k (RK0 K) N) ∧ (WellFounded (RK0 K) ↔ CollatzConj)

/-- There is a well-founded relation, automatic in some base `k ≥ 2`, that orients every one-step descent ⟺ the conjecture. -/
def orderExists_stmt : Prop :=
  (∃ k, 2 ≤ k ∧ ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop),
      RelRecognizedBy k R N ∧ WellFounded R ∧ ∀ n, 2 < n → R (T n) n) ↔ CollatzConj

/-- The form of `orderExists_stmt` for every base `k ≥ 2`. -/
def orderExistsAll_stmt : Prop :=
  (∀ k, 2 ≤ k → ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop),
      RelRecognizedBy k R N ∧ WellFounded R ∧ ∀ n, 2 < n → R (T n) n) ↔ CollatzConj

/-! ## Check 1: implications between the hypotheses (from the transitive forms to the segment forms) -/

/-- (Seg′) ⟹ (Seg↑) (`T^M y > 2` follows from `y > 2` and `T^M y > y`). -/
lemma segUp_of_segP {R : ℕ → ℕ → Prop} (h : SegP R) : SegUp R := by
  intro y M hM hgt hasc
  have h0 := hgt 0 (by omega)
  simp only [Function.iterate_zero, id_eq] at h0
  exact h y M hM (by omega)

/-- Transitivity + descent at every step ⟹ (Seg′) (`lem:chain`(a)). -/
lemma segP_of_trans {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z)
    (hdesc : ∀ n, 2 < n → R (T n) n) : SegP R := by
  intro z J hJ h2
  exact AutoWF.rel_iter_chain htrans hdesc z J
    (fun i hi => AutoWFAccAux.gt_two_of_later h2 i hi.le) J hJ le_rfl

/-- (Seg4) ⟹ (`F34.Seg4P`). -/
lemma seg4P_of_seg4 {R : ℕ × ℕ → ℕ × ℕ → Prop} (h : Seg4 R) : Seg4P R := by
  intro τ z J hJ h2
  exact h τ z J hJ (fun m hm => AutoWFAccAux.gt_two_of_later h2 m hm.le)

/-- Transitivity + timed descent at every step ⟹ (Seg4). -/
lemma seg4_of_trans {R : ℕ × ℕ → ℕ × ℕ → Prop} (htrans : ∀ a b c, R a b → R b c → R a c)
    (hdesc : ∀ t x, 2 < x → R (t + 1, T x) (t, x)) : Seg4 R := by
  intro τ z J hJ hgt
  exact TimeVarying.rel_chain4 htrans hdesc τ z J hgt J hJ le_rfl

/-- Transitivity + descent of the return map ⟹ (Seg$_D$′) (`lem:acc-chain`). -/
lemma segD_of_trans {D : Set ℕ} {R : ℕ → ℕ → Prop} (hodd : ∀ n, n % 2 = 1 → n ∈ D)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, AutoWFAcc.IsReturn D n j → R (T^[j] n) n) : SegD D R := by
  intro z s hz hs hsD h2
  exact AutoWFAccAux.chain' hodd htrans hdesc hz hs hsD h2

/-- Transitivity + (Win$_{r,B}$) ⟹ (Ch$_{r,B}$) (`lem:window-chain`). -/
lemma ch_of_trans {R : ℕ → ℕ → Prop} {B r : ℕ} (htrans : ∀ x y z, R x y → R y z → R x z)
    (hr : 1 ≤ r)
    (hwin : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x) : Ch R B r :=
  fun z J hJ => AutoWFWindowAux.chainW htrans hr hwin z J hJ

/-- (Ch$_{r,B}$) ⟹ (Win$_{r,B}$) (setting `J = r` excludes `s = 0`). -/
lemma win_of_ch {R : ℕ → ℕ → Prop} {B r : ℕ} (h : Ch R B r) :
    ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x := by
  intro x hx
  obtain ⟨s, hsr, hrs, hg⟩ := h x r hx
  rcases hg with h0 | hR
  · omega
  · exact ⟨s, by omega, hsr, hR⟩

/-! ## Check 2: the original theorems follow as corollaries -/

/-- Corollary of `propTopSeg_stmt`: the original `prop_top`. -/
example (h : propTopSeg_stmt.{u}) {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ} (hA : TopShort.RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n :=
  fun hdesc => h hk hA hwf (segUp_of_segP (segP_of_trans htrans hdesc))

/-- Corollary of `autoWFSegUp_stmt`: the (Seg′) form from the (Seg↑) form. -/
example (h : autoWFSegUp_stmt.{u}) : autoWFSegP_stmt.{u} :=
  fun hk _ _ hN hwf hP => h hk hN hwf (segUp_of_segP hP)

/-- Corollary of `autoWFSegP_stmt`: the original least-significant-digit theorem (`paper_thm_A`). -/
example (h : autoWFSegP_stmt.{u}) {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n :=
  fun hdesc => h hk hN hwf (segP_of_trans htrans hdesc)

/-- Corollary of `z16SegP_stmt`: the (Seg4) form. -/
example (h : z16SegP_stmt.{u}) : z16Seg_stmt.{u} :=
  fun hk _ _ hA hwf h4 => h hk hA hwf (seg4P_of_seg4 h4)

/-- Corollary of `z16SegP_stmt`: the original `z16_tv`. -/
example (h : z16SegP_stmt.{u}) {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ × ℕ → ℕ × ℕ → Prop} {A : DFA (ℕ × ℕ × ℕ × ℕ) σ} (hA : TimeVarying.RelRecognized4 k R A)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hwf : WellFounded R) :
    ¬ ∀ t x, 2 < x → R (t + 1, T x) (t, x) :=
  fun hdesc => h hk hA hwf (seg4P_of_seg4 (seg4_of_trans htrans hdesc))

/-- Corollary of `accSeg_stmt`: the original `autoWF_acc`. -/
example (h : accSeg_stmt.{u}) {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, AutoWFAcc.IsReturn D n j → R (T^[j] n) n :=
  fun hdesc => h hk hN hwf hper hodd (segD_of_trans hodd htrans hdesc)

/-- Corollary of `windowCh_stmt`: the original `autoWF_window`. -/
example (h : windowCh_stmt.{u}) {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (B r : ℕ) (hr : 1 ≤ r) :
    ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x := by
  by_contra hne
  refine h hk hN hwf B r hr (ch_of_trans htrans hr (fun x hx => ?_))
  by_contra hd
  exact hne ⟨x, hx, fun d hd1 hdr hR => hd ⟨d, hd1, hdr, hR⟩⟩

/-- From `windowCh_stmt`: the negated form of (Ch) ⟹ the existential form (`0` is a good time, so `J ≥ r`). -/
example (h : windowCh_stmt.{u}) : windowChExists_stmt.{u} := by
  intro τ _ k hk R N hN hwf B r hr
  have hn := h hk hN hwf B r hr
  unfold Ch at hn
  push Not at hn
  obtain ⟨z, J, hJ, hno⟩ := hn
  refine ⟨z, J, ?_, hJ, fun s hs hJs hR => ?_⟩
  · by_contra hlt
    exact (hno 0 (Nat.zero_le _) (by omega)).1 rfl
  · exact (hno s hs hJs).2 hR

/-- Corollary of `windowCh_stmt`: the threshold form is the negation of (Ch$_{1,X_0}$). -/
example (h : windowCh_stmt.{u}) : thresholdSeg_stmt.{u} := by
  intro τ _ k hk R N hN hwf X0 hthr
  refine h hk hN hwf X0 1 le_rfl (fun z J hJ => ⟨J, le_rfl, by omega, ?_⟩)
  rcases Nat.eq_zero_or_pos J with h0 | hpos
  · exact Or.inl h0
  · exact Or.inr (hthr z J hpos hJ)

/-- Corollary of `thresholdSeg_stmt`: the original `autoWF_X0_all` (`cor:x0`). -/
example (h : thresholdSeg_stmt.{u}) {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (X0 : ℕ) :
    ¬ ∀ n, X0 ≤ n → R (T n) n := by
  intro hdesc
  refine h hk hN hwf X0 (fun z J hJ hgt => ?_)
  exact AutoWF2eX0.rel_iter_chain_X0 htrans X0 hdesc z J (fun i hi => (hgt i hi.le).le) J hJ le_rfl

/-! ## Check 3: the hypotheses can be satisfied simultaneously (non-vacuity) -/

/-- Least-significant-digit alignment: `(<)` is recognized and well-founded (`ltDFA`). The conclusion `¬ SegP (<)` is correct (`T 3 = 5 > 3`). -/
example (k : ℕ) (hk : 2 ≤ k) : RelRecognizedBy k (· < ·) ltDFA ∧ WellFounded (· < · : ℕ → ℕ → Prop) :=
  ⟨lt_relRecognized hk, Nat.lt_wfRel.wf⟩

/-- Most-significant-digit alignment: the comparison of numbers of digits is recognized and well-founded (`TopShortCheck.lean`). -/
example (k : ℕ) :
    TopShort.RelRecognizedTop k (fun y x => (Nat.digits k y).length < (Nat.digits k x).length)
      TopShort.lenDFA ∧
    WellFounded (fun y x : ℕ => (Nat.digits k y).length < (Nat.digits k x).length) :=
  ⟨TopShort.len_recognized k, InvImage.wf (fun n => (Nat.digits k n).length) Nat.lt_wfRel.wf⟩

/-- Four tracks: `(τ, y) ≺ (t, x) :⟺ y < x` (`TimeVaryingCheck.lean`). -/
example (k : ℕ) (hk : 2 ≤ k) :
    TimeVarying.RelRecognized4 k (fun a b => a.2 < b.2) TimeVarying.lt4DFA ∧
      WellFounded (fun a b : ℕ × ℕ => a.2 < b.2) :=
  ⟨TimeVarying.lt4_recognized hk, InvImage.wf (fun p : ℕ × ℕ => p.2) Nat.lt_wfRel.wf⟩

/-- `D` = the set of all odd numbers (`c = 1`) satisfies the condition on `D` in `accSeg_stmt`. -/
example : (∀ n, n ∈ ({m | m % 2 = 1} : Set ℕ) ↔ n % 2 ^ 1 ∈ ({m | m % 2 = 1} : Set ℕ)) ∧
    (∀ n, n % 2 = 1 → n ∈ ({m | m % 2 = 1} : Set ℕ)) :=
  ⟨fun n => by simp, fun _ hn => hn⟩

/-- (Seg↑) is not vacuous: `(<)` does not satisfy (Seg↑) (`y = 3`, `M = 1`), and the full relation (satisfying it trivially) is not well-founded. -/
example : ¬ SegUp (· < · : ℕ → ℕ → Prop) := by
  intro h
  have := h 3 1 le_rfl (fun i hi => by interval_cases i; decide) (by decide)
  revert this; decide

/-! ## Check 4: the choice of the statements of the order propositions -/

/-- The form without conditions is not well-founded (`T 1 = 2`, `T 2 = 1`). Hence "well-founded ⟺ conjecture" is not a correct statement for it. -/
example (K : ℕ) (hK : 1 ≤ K) : ¬ WellFounded (RKfree K) := by
  intro hwf
  have h12 : RKfree K 2 1 := ⟨1, le_rfl, hK, by decide⟩
  have h21 : RKfree K 1 2 := ⟨1, le_rfl, hK, by decide⟩
  obtain ⟨m, hm, hmin⟩ := hwf.has_min ({1, 2} : Set ℕ) ⟨1, by simp⟩
  rcases hm with rfl | rfl
  · exact hmin 2 (by simp) h12
  · exact hmin 1 (by simp) h21

/-- `R_T ⊆ RK K ⊆ RK0 K` (`K ≥ 1`). Hence well-foundedness in the two statements `orderK_stmt` and `orderK0_stmt` implies well-foundedness of `R_T`. -/
example (K : ℕ) (hK : 1 ≤ K) : (∀ y x, RT y x → RK K y x) ∧ (∀ y x, RK K y x → RK0 K y x) := by
  refine ⟨fun y x h => ⟨1, le_rfl, hK, fun i hi => ?_, by simpa using h.2⟩, fun y x h => ?_⟩
  · have : i = 0 := by omega
    subst this; simpa using h.1
  · obtain ⟨j, hj1, hjK, hgt, hy⟩ := h
    exact ⟨j, hj1, hjK, by simpa using hgt 0 (by omega), hy⟩

/-- The direction ⟹ of `orderExists_stmt`: if a well-founded relation orients the one-step descents, then `R_T` is also well-founded (a subrelation). -/
example {R : ℕ → ℕ → Prop} (hwf : WellFounded R) (hdesc : ∀ n, 2 < n → R (T n) n) :
    WellFounded RT :=
  Subrelation.wf (fun {y x} h => by rw [h.2]; exact hdesc x h.1) hwf

end Collatz.Buchi.R3.F34
