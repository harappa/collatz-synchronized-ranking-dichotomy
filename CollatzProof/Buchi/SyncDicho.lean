import Mathlib.Computability.DFA
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CollatzProof.Buchi.LemmaB
import CollatzProof.Buchi.General
import CollatzProof.Buchi.Order

/-
Lean proof of the dichotomy for synchronized ranking functions of the maps in the family `𝓕(M)`.
Written with AI assistance and checked by the Lean kernel.
The definitions and the statements of the main theorems were fixed in a separate file before the proofs were written; the statements
and their written proofs are in the accompanying paper.
The definitions section (from `namespace Collatz.SyncDicho` to `CondC`) is that fixed text, copied verbatim, and
the four main theorems (`noNeutral_of_allHalt`, `noNeutral_of_two_le_d`, `sync_dicho_strong`, `sync_dicho`) are
proved under the fixed names and statements. Auxiliary definitions and lemmas come after the definitions section.

Outline of the proof (remarks on the route taken in Lean are marked [Lean]):
* Lemma CYL (`cyl`): the positive points that follow a walk include a full residue class modulo `M ∏ d` (only the direction used; induction from the start of the walk).
* (a) ⇒ (b) (`condA_to_condB`): `phi_lt`, `lt_phi`, and `Φ ≤ Φ n + max_{f ∈ F} Φ (g f)` along the orbit.
  [Lean] Halting is not assumed (this gives the strengthened form `sync_dicho_strong`).
* (b) ⇒ (c) (`condB_to_condC`): for two points `x` and `x + M D^K` that follow an expanding cycle `K` times, the images differ by
  exactly `A^K M` (`follow_diff`). [Lean] No case split (periodic points, `gcd(A, D) = 1`, `D = 1`) and no halting assumption is needed.
* No neutral cycle, Proposition 4.4 (part (i) `noNeutral_of_allHalt`, part (ii) `noNeutral_of_two_le_d`): since `gcd(∏ A, ∏ d) = 1`, a neutral cycle has `∏ d = 1`. In part (i), `p₀ + M` follows the cycle forever.
* (c) ⇒ (a″) (`potential`, `condC_to_condA''`): `λ` is the maximum of the products of the weights `(A/d)/ρ` (`ρ = 1 - 1/M^(M+1)`) over
  walks of length `< M`. A long walk contains, by the pigeonhole principle, a cycle of length `≤ M` that can be cut out. On every edge `A_s λ_t < d_s λ_s` holds strictly;
  clearing denominators gives natural numbers `a_s`. The ranking function is `R a_s n + R` on active classes and `n` on halting classes.
  [Lean] The ranking function is built directly in the class-wise affine form with natural-number coefficients required by the fixed `CondA''` (no intercept terms, no `⌊n/R⌋`).
* (a″) ⇒ (a′) (`classAffine_recognizable`): a finite automaton that runs, side by side, a tracker of the residue (`ZMod M`) and
  a carry check for each class. [Lean] The Büchi–Bruyère theorem is not used (only class-wise affine functions are needed).
-/

namespace Collatz.SyncDicho

open Collatz.Buchi

/-! ## §1 Definitions -/

/-- A branch `x ↦ (A x + b) / d`. -/
structure Branch where
  A : ℕ
  b : ℤ
  d : ℕ

/-- A map of the family `𝓕(M)`: on each class, either `none` (halting) or a branch. The conditions (F1) to (F4) are part of the structure. -/
structure FMap (M : ℕ) where
  br : Fin M → Option Branch
  two_le : 2 ≤ M
  /-- (F1) `A ≥ 1`, `gcd(A, M) = 1`. -/
  F1 : ∀ s β, br s = some β → 1 ≤ β.A ∧ Nat.Coprime β.A M
  /-- (F2) `d ≥ 1`, `d ∣ M`. -/
  F2 : ∀ s β, br s = some β → 1 ≤ β.d ∧ β.d ∣ M
  /-- (F3) `d ∣ A s + b`. -/
  F3 : ∀ s β, br s = some β → (β.d : ℤ) ∣ (β.A : ℤ) * ((s : ℕ) : ℤ) + β.b
  /-- (F4) Positivity is preserved: for every positive integer `x` in class `s`, `(A x + b)/d ≥ 1` (written as `A x + b ≥ d`). -/
  F4 : ∀ s β, br s = some β → ∀ x : ℕ, 1 ≤ x → x % M = (s : ℕ) →
    (β.d : ℤ) ≤ (β.A : ℤ) * (x : ℤ) + β.b

variable {M : ℕ} (g : FMap M)

namespace FMap

/-- The class of `x`. -/
def cls (x : ℕ) : Fin M := ⟨x % M, Nat.mod_lt _ (by have := g.two_le; omega)⟩

/-- An active class. -/
def ActiveClass (s : Fin M) : Prop := (g.br s).isSome

/-- An active point: positive and in an active class. -/
def Active (x : ℕ) : Prop := 1 ≤ x ∧ g.ActiveClass (g.cls x)

/-- The map `g` extended to `ℕ → ℕ`. Meaningful only at active points (the identity on halting classes; negative values are truncated to 0). -/
def step (x : ℕ) : ℕ :=
  match g.br (g.cls x) with
  | some β => (((β.A : ℤ) * (x : ℤ) + β.b) / (β.d : ℤ)).toNat
  | none => x

/-- Halting: there is `j` such that `g^0 x, …, g^(j-1) x` are active points and `g^j x` lies in a halting class. -/
def Halts (x : ℕ) : Prop :=
  ∃ j, (∀ i < j, g.Active (g.step^[i] x)) ∧ g.br (g.cls (g.step^[j] x)) = none

/-- Every positive integer halts. -/
def AllHalt : Prop := ∀ x, 1 ≤ x → g.Halts x

/-- Coefficients (filled with 1 on halting classes; these values are never used, since closed walks pass only through active classes). -/
def coefA (s : Fin M) : ℕ := match g.br s with | some β => β.A | none => 1
def coefD (s : Fin M) : ℕ := match g.br s with | some β => β.d | none => 1

/-- An edge `s → t` of the abstraction graph: both classes are active, and `t ≡ c_s (mod M/d_s)` with `c_s = (A s + b)/d`. -/
def Edge (s t : Fin M) : Prop :=
  ∃ β, g.br s = some β ∧ g.ActiveClass t ∧
    ((t : ℕ) : ℤ) ≡ ((β.A : ℤ) * ((s : ℕ) : ℤ) + β.b) / (β.d : ℤ) [ZMOD ((M / β.d : ℕ) : ℤ)]

/-- A walk of length `L` (vertices `p 0, …, p L`). -/
def Walk (L : ℕ) (p : ℕ → Fin M) : Prop := ∀ i < L, g.Edge (p i) (p (i + 1))

/-- A closed walk (cycle). -/
def ClosedWalk (L : ℕ) (p : ℕ → Fin M) : Prop := 1 ≤ L ∧ p L = p 0 ∧ g.Walk L p

def prodA (L : ℕ) (p : ℕ → Fin M) : ℕ := ∏ i ∈ Finset.range L, g.coefA (p i)
def prodD (L : ℕ) (p : ℕ → Fin M) : ℕ := ∏ i ∈ Finset.range L, g.coefD (p i)

/-- There is no expanding cycle (= condition (c)). -/
def NoExpanding : Prop := ∀ L p, g.ClosedWalk L p → g.prodA L p ≤ g.prodD L p

/-- There is no neutral cycle. -/
def NoNeutral : Prop := ∀ L p, g.ClosedWalk L p → g.prodA L p ≠ g.prodD L p

/-! ## §2 Conditions (a) to (c) -/

/-- A ranking function synchronized in base `k` (finite fibres, strictly decreasing at the active points outside a finite set `F`). -/
def SyncRank (k : ℕ) : Prop :=
  ∃ Φ : ℕ → ℕ, KRecognizable k Φ ∧ (∀ v, (Φ ⁻¹' {v}).Finite) ∧
    ∃ F : Finset ℕ, ∀ n, g.Active n → n ∉ F → Φ (g.step n) < Φ n

/-- (a) In some base. -/
def CondA : Prop := ∃ k, 2 ≤ k ∧ g.SyncRank k

/-- (a′) In every base. -/
def CondA' : Prop := ∀ k, 2 ≤ k → g.SyncRank k

/-- A class-wise affine function (natural-number coefficients). -/
def classAffine (a c : Fin M → ℕ) (n : ℕ) : ℕ := a (g.cls n) * n + c (g.cls n)

/-- The concrete form of (a″): a class-wise affine ranking function (a special case of the functions definable in Presburger arithmetic). -/
def CondA'' : Prop :=
  ∃ a c : Fin M → ℕ, (∀ v, (g.classAffine a c ⁻¹' {v}).Finite) ∧
    ∃ F : Finset ℕ, ∀ n, g.Active n → n ∉ F →
      g.classAffine a c (g.step n) < g.classAffine a c n

/-- (b) Excursions are linearly bounded. -/
def CondB : Prop :=
  ∃ C : ℕ, ∀ n j, 1 ≤ n → (∀ i < j, g.Active (g.step^[i] n)) → g.step^[j] n ≤ C * n + C

/-- (c) There is no expanding cycle. -/
def CondC : Prop := g.NoExpanding

/-! ## Auxiliary definitions and lemmas -/

lemma M_pos (g : FMap M) : 0 < M := by have := g.two_le; omega

def coefB (s : Fin M) : ℤ := match g.br s with | some β => β.b | none => 0

lemma coefA_of {s : Fin M} {β : Branch} (h : g.br s = some β) : g.coefA s = β.A := by
  simp [coefA, h]

lemma coefD_of {s : Fin M} {β : Branch} (h : g.br s = some β) : g.coefD s = β.d := by
  simp [coefD, h]

lemma coefB_of {s : Fin M} {β : Branch} (h : g.br s = some β) : g.coefB s = β.b := by
  simp [coefB, h]

lemma coefA_coprime (s : Fin M) : Nat.Coprime (g.coefA s) M := by
  rcases h : g.br s with _ | β
  · simp [coefA, h]
  · rw [g.coefA_of h]; exact (g.F1 s β h).2

lemma coefD_dvd (s : Fin M) : g.coefD s ∣ M := by
  rcases h : g.br s with _ | β
  · simp [coefD, h]
  · rw [g.coefD_of h]; exact (g.F2 s β h).2

lemma one_le_coefD (s : Fin M) : 1 ≤ g.coefD s := by
  rcases h : g.br s with _ | β
  · simp [coefD, h]
  · rw [g.coefD_of h]; exact (g.F2 s β h).1

lemma one_le_coefA (s : Fin M) : 1 ≤ g.coefA s := by
  rcases h : g.br s with _ | β
  · simp [coefA, h]
  · rw [g.coefA_of h]; exact (g.F1 s β h).1

lemma coefD_le (s : Fin M) : g.coefD s ≤ M := Nat.le_of_dvd g.M_pos (g.coefD_dvd s)

lemma coprime_prodA_prodD (L : ℕ) (p : ℕ → Fin M) :
    Nat.Coprime (g.prodA L p) (g.prodD L p) := by
  unfold prodA prodD
  apply Nat.Coprime.prod_left
  intro i _
  apply Nat.Coprime.prod_right
  intro j _
  exact Nat.Coprime.coprime_dvd_right (g.coefD_dvd _) (g.coefA_coprime _)

lemma one_le_prodD (L : ℕ) (p : ℕ → Fin M) : 1 ≤ g.prodD L p := by
  unfold prodD
  exact Finset.one_le_prod (fun i _ => g.one_le_coefD _)

lemma one_le_prodA (L : ℕ) (p : ℕ → Fin M) : 1 ≤ g.prodA L p := by
  unfold prodA
  exact Finset.one_le_prod (fun i _ => g.one_le_coefA _)

lemma edge_src {s t : Fin M} (h : g.Edge s t) : ∃ β, g.br s = some β := by
  obtain ⟨β, hβ, -⟩ := h; exact ⟨β, hβ⟩

lemma cls_eq_of_modEq {x : ℕ} {s : Fin M} (h : (x : ℤ) ≡ ((s : ℕ) : ℤ) [ZMOD (M : ℤ)]) :
    g.cls x = s := by
  have h' := Int.natCast_modEq_iff.mp h
  apply Fin.ext
  show x % M = s
  rw [h']
  exact Nat.mod_eq_of_lt s.2

/-- One step: at a positive point of an active class, `d · g x = A x + b` and `g x ≥ 1`. -/
lemma step_spec (x : ℕ) (hx : 1 ≤ x) {β : Branch} (hβ : g.br (g.cls x) = some β) :
    (β.d : ℤ) * (g.step x : ℤ) = β.A * x + β.b ∧ 1 ≤ g.step x := by
  obtain ⟨hd1, hdM⟩ := g.F2 _ _ hβ
  have hF3 := g.F3 _ _ hβ
  have hF4 := g.F4 _ _ hβ x hx rfl
  have hdvd : (β.d : ℤ) ∣ (β.A : ℤ) * x + β.b := by
    have hx' : (x : ℤ) = ((x % M : ℕ) : ℤ) + (M : ℤ) * ((x / M : ℕ) : ℤ) := by
      have := Nat.mod_add_div x M
      exact_mod_cast this.symm
    have e : (β.A : ℤ) * x + β.b =
        ((β.A : ℤ) * (((g.cls x : Fin M) : ℕ) : ℤ) + β.b) + (M : ℤ) * ((β.A : ℤ) * ((x / M : ℕ) : ℤ)) := by
      rw [hx']; simp only [cls]; ring
    rw [e]
    exact dvd_add hF3 (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hdM) _)
  obtain ⟨e, he⟩ := hdvd
  have hd0 : (β.d : ℤ) ≠ 0 := by exact_mod_cast (show β.d ≠ 0 by omega)
  have hstep : g.step x = e.toNat := by
    simp only [step, hβ, he, Int.mul_ediv_cancel_left _ hd0]
  have he1 : 1 ≤ e := by
    rw [he] at hF4
    have : (β.d : ℤ) * 1 ≤ (β.d : ℤ) * e := by simpa using hF4
    exact le_of_mul_le_mul_left this (by exact_mod_cast (show 0 < β.d by omega))
  have hcast : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg (by omega)
  refine ⟨?_, ?_⟩
  · rw [hstep, hcast, he]
  · rw [hstep]; omega

/-! ## Lemma CYL -/

lemma walk_tail {L : ℕ} {p : ℕ → Fin M} (h : g.Walk (L + 1) p) :
    g.Walk L (fun i => p (i + 1)) := fun i hi => h (i + 1) (by omega)

lemma prodD_succ' (L : ℕ) (p : ℕ → Fin M) :
    g.prodD (L + 1) p = g.prodD L (fun i => p (i + 1)) * g.coefD (p 0) :=
  Finset.prod_range_succ' _ _

/-- Lemma CYL (the direction used in this file): the points that follow a walk include a full residue class modulo `M ∏ d`. -/
theorem cyl : ∀ (L : ℕ) (p : ℕ → Fin M), g.Walk L p → ∃ r : ℤ,
    r ≡ ((p 0 : ℕ) : ℤ) [ZMOD (M : ℤ)] ∧
    ∀ x : ℕ, 1 ≤ x → (x : ℤ) ≡ r [ZMOD ((M * g.prodD L p : ℕ) : ℤ)] →
      ∀ i ≤ L, g.cls (g.step^[i] x) = p i := by
  intro L
  induction L with
  | zero =>
    intro p _
    refine ⟨((p 0 : ℕ) : ℤ), Int.ModEq.refl _, ?_⟩
    intro x _ hmod i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have h1 : g.prodD 0 p = 1 := by simp [prodD]
    rw [h1, mul_one] at hmod
    simpa using g.cls_eq_of_modEq hmod
  | succ L ih =>
    intro p hw
    obtain ⟨r', hr'0, hr'⟩ := ih (fun i => p (i + 1)) (g.walk_tail hw)
    obtain ⟨β, hβ, _, hedge⟩ := hw 0 (by omega)
    obtain ⟨_, hcop⟩ := g.F1 _ _ hβ
    obtain ⟨hd1, hdM⟩ := g.F2 _ _ hβ
    obtain ⟨c, hc⟩ := g.F3 _ _ hβ
    set D' := g.prodD L (fun i => p (i + 1)) with hD'
    have hcopAD : Nat.Coprime β.A (β.d * D') := by
      apply Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right hdM hcop)
      rw [hD']; unfold prodD
      apply Nat.Coprime.prod_right
      intro j _
      exact Nat.Coprime.coprime_dvd_right (g.coefD_dvd _) hcop
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcopAD
    obtain ⟨m, hm⟩ := hdM
    have hd0 : (β.d : ℤ) ≠ 0 := by exact_mod_cast (show β.d ≠ 0 by omega)
    have hMd : M / β.d = m := by
      rw [hm]; exact Nat.mul_div_cancel_left m (by omega)
    rw [hc, Int.mul_ediv_cancel_left _ hd0, hMd] at hedge
    -- r' ≡ c (mod m)
    have hmdvd : (m : ℤ) ∣ c - r' := by
      have h1 : (m : ℤ) ∣ c - ((p 1 : ℕ) : ℤ) := Int.modEq_iff_dvd.mp hedge
      have h2 : (M : ℤ) ∣ ((p (0 + 1) : ℕ) : ℤ) - r' := Int.modEq_iff_dvd.mp hr'0
      have h3 : (m : ℤ) ∣ (M : ℤ) := ⟨β.d, by rw [hm]; push_cast; ring⟩
      have h4 := dvd_trans h3 h2
      simp only [zero_add] at h4
      have := dvd_add h1 h4
      simpa using this
    obtain ⟨τ, hτ⟩ := hmdvd
    refine ⟨((p 0 : ℕ) : ℤ) + (M : ℤ) * (u * (-τ)), ?_, ?_⟩
    · apply Int.modEq_iff_dvd.mpr
      exact ⟨-(u * (-τ)), by ring⟩
    · intro x hx hmod i hi
      have hQ : ((M * g.prodD (L + 1) p : ℕ) : ℤ) = (M : ℤ) * ((D' : ℤ) * (β.d : ℤ)) := by
        rw [g.prodD_succ', g.coefD_of hβ]; push_cast; ring
      rw [hQ] at hmod
      -- the class of x
      have hx0 : g.cls x = p 0 := by
        apply g.cls_eq_of_modEq
        have h1 := Int.ModEq.of_mul_right _ hmod
        refine h1.trans ?_
        apply Int.modEq_iff_dvd.mpr
        exact ⟨-(u * (-τ)), by ring⟩
      have hβx : g.br (g.cls x) = some β := by rw [hx0]; exact hβ
      obtain ⟨hsx, hsx1⟩ := g.step_spec x hx hβx
      obtain ⟨w, hw'⟩ := Int.modEq_iff_dvd.mp hmod
      -- g x ≡ r' (mod M D')
      have hmod' : ((g.step x : ℕ) : ℤ) ≡ r' [ZMOD ((M * D' : ℕ) : ℤ)] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨(β.A : ℤ) * w - τ * v, ?_⟩
        apply Int.eq_of_mul_eq_mul_left hd0
        have hm' : (M : ℤ) = β.d * m := by exact_mod_cast hm
        push_cast at huv ⊢
        linear_combination (-1 : ℤ) * hsx + (β.A : ℤ) * hw' - hc - (β.d : ℤ) * hτ
          + (M : ℤ) * τ * huv + τ * hm'
      have := hr' (g.step x) hsx1 hmod'
      rcases i with _ | i
      · simpa using hx0
      · rw [Function.iterate_succ_apply]
        exact this i (by omega)

/-! ## Points that follow a walk -/

/-- A positive point that follows a walk stays positive and is active along the way. -/
lemma follow_pos {L : ℕ} {p : ℕ → Fin M} (hw : g.Walk L p) {x : ℕ} (hx : 1 ≤ x)
    (hf : ∀ i ≤ L, g.cls (g.step^[i] x) = p i) :
    ∀ i ≤ L, 1 ≤ g.step^[i] x := by
  intro i
  induction i with
  | zero => intro _; simpa using hx
  | succ i ih =>
    intro hi
    obtain ⟨β, hβ⟩ := g.edge_src (hw i (by omega))
    rw [Function.iterate_succ_apply']
    have hβ' : g.br (g.cls (g.step^[i] x)) = some β := by rw [hf i (by omega)]; exact hβ
    exact (g.step_spec _ (ih (by omega)) hβ').2

lemma follow_active {L : ℕ} {p : ℕ → Fin M} (hw : g.Walk L p) {x : ℕ} (hx : 1 ≤ x)
    (hf : ∀ i ≤ L, g.cls (g.step^[i] x) = p i) :
    ∀ i < L, g.Active (g.step^[i] x) := by
  intro i hi
  refine ⟨g.follow_pos hw hx hf i (by omega), ?_⟩
  obtain ⟨β, hβ⟩ := g.edge_src (hw i hi)
  rw [hf i (by omega)]
  simp [ActiveClass, hβ]

/-- The difference of two points that follow the same walk is multiplied by `A/D`. -/
lemma follow_diff {L : ℕ} {p : ℕ → Fin M} (hw : g.Walk L p) {x x' : ℕ} (hx : 1 ≤ x)
    (hx' : 1 ≤ x') (hf : ∀ i ≤ L, g.cls (g.step^[i] x) = p i)
    (hf' : ∀ i ≤ L, g.cls (g.step^[i] x') = p i) :
    ∀ n ≤ L, (g.prodD n p : ℤ) * ((g.step^[n] x' : ℤ) - (g.step^[n] x : ℤ)) =
      (g.prodA n p : ℤ) * ((x' : ℤ) - (x : ℤ)) := by
  intro n
  induction n with
  | zero => intro _; simp [prodA, prodD]
  | succ n ih =>
    intro hn
    obtain ⟨β, hβ⟩ := g.edge_src (hw n (by omega))
    have hβ1 : g.br (g.cls (g.step^[n] x)) = some β := by rw [hf n (by omega)]; exact hβ
    have hβ2 : g.br (g.cls (g.step^[n] x')) = some β := by rw [hf' n (by omega)]; exact hβ
    obtain ⟨e1, -⟩ := g.step_spec _ (g.follow_pos hw hx hf n (by omega)) hβ1
    obtain ⟨e2, -⟩ := g.step_spec _ (g.follow_pos hw hx' hf' n (by omega)) hβ2
    have ih' := ih (by omega)
    have hD : (g.prodD (n + 1) p : ℤ) = (g.prodD n p : ℤ) * β.d := by
      simp only [prodD, Finset.prod_range_succ]; push_cast; rw [g.coefD_of hβ]
    have hA : (g.prodA (n + 1) p : ℤ) = (g.prodA n p : ℤ) * β.A := by
      simp only [prodA, Finset.prod_range_succ]; push_cast; rw [g.coefA_of hβ]
    rw [hD, hA, Function.iterate_succ_apply', Function.iterate_succ_apply']
    linear_combination (g.prodD n p : ℤ) * e2 - (g.prodD n p : ℤ) * e1 + (β.A : ℤ) * ih'

/-! ## Repeating a cycle -/

lemma mod_succ_cases (L i : ℕ) (hL : 1 ≤ L) :
    ((i % L) + 1 < L ∧ (i + 1) % L = i % L + 1) ∨ ((i % L) + 1 = L ∧ (i + 1) % L = 0) := by
  have h1 : (i + 1) % L = (i % L + 1) % L := (Nat.mod_add_mod i L 1).symm
  have h2 : i % L < L := Nat.mod_lt _ (by omega)
  rcases Nat.lt_or_ge (i % L + 1) L with h | h
  · left; refine ⟨h, ?_⟩; rw [h1]; exact Nat.mod_eq_of_lt h
  · right
    have h3 : i % L + 1 = L := by omega
    refine ⟨h3, ?_⟩; rw [h1, h3]; exact Nat.mod_self L

lemma walk_rep {L : ℕ} {p : ℕ → Fin M} (hc : g.ClosedWalk L p) (K : ℕ) :
    g.Walk (K * L) (fun i => p (i % L)) := by
  obtain ⟨hL, hcl, hw⟩ := hc
  intro i _
  have hlt : i % L < L := Nat.mod_lt _ (by omega)
  rcases mod_succ_cases L i hL with ⟨_, h⟩ | ⟨h3, h⟩
  · simp only [h]; exact hw _ hlt
  · simp only [h]
    have := hw _ hlt
    rw [h3, hcl] at this
    exact this

lemma prod_rep {L : ℕ} (p : ℕ → Fin M) (f : Fin M → ℕ) (K : ℕ) :
    ∏ i ∈ Finset.range (K * L), f (p (i % L)) = (∏ i ∈ Finset.range L, f (p i)) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    have hx' : x < L := Finset.mem_range.mp hx
    rw [mul_comm K L, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']

lemma prodA_rep (L : ℕ) (p : ℕ → Fin M) (K : ℕ) :
    g.prodA (K * L) (fun i => p (i % L)) = g.prodA L p ^ K := prod_rep p g.coefA K

lemma prodD_rep (L : ℕ) (p : ℕ → Fin M) (K : ℕ) :
    g.prodD (K * L) (fun i => p (i % L)) = g.prodD L p ^ K := prod_rep p g.coefD K

/-! ## No neutral cycle (Proposition 4.4) -/

lemma prodD_eq_one_of_neutral {L : ℕ} {p : ℕ → Fin M} (heq : g.prodA L p = g.prodD L p) :
    g.prodD L p = 1 := by
  have h := g.coprime_prodA_prodD L p
  rw [heq] at h
  exact Nat.coprime_self _ |>.mp h

/-- Proposition 4.4 (i): if every positive integer halts, there is no neutral cycle. -/
theorem noNeutral_of_allHalt (hh : g.AllHalt) : g.NoNeutral := by
  intro L p hcw heq
  have hD := g.prodD_eq_one_of_neutral heq
  obtain ⟨hL, hcl, hw⟩ := hcw
  obtain ⟨j, -, hj⟩ := hh ((p 0 : ℕ) + M) (by omega)
  have hwq := g.walk_rep ⟨hL, hcl, hw⟩ (j + 1)
  obtain ⟨r, hr0, hr⟩ := g.cyl ((j + 1) * L) _ hwq
  have hmD : g.prodD ((j + 1) * L) (fun i => p (i % L)) = 1 := by
    rw [g.prodD_rep, hD, one_pow]
  have hx0 : (((p 0 : ℕ) + M : ℕ) : ℤ) ≡ r
      [ZMOD ((M * g.prodD ((j + 1) * L) (fun i => p (i % L)) : ℕ) : ℤ)] := by
    rw [hmD, mul_one]
    simp only [Nat.zero_mod] at hr0
    refine Int.ModEq.trans ?_ hr0.symm
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1, by push_cast; ring⟩
  have hjle : j ≤ (j + 1) * L := by nlinarith
  have hcls := hr _ (by omega) hx0 j hjle
  rw [hcls] at hj
  obtain ⟨β, hβ⟩ := g.edge_src (hw (j % L) (Nat.mod_lt _ (by omega)))
  rw [hβ] at hj
  cases hj

/-- Proposition 4.4 (ii): if `d ≥ 2` on every active class, the same conclusion holds without assuming halting. -/
theorem noNeutral_of_two_le_d (hd : ∀ s β, g.br s = some β → 2 ≤ β.d) : g.NoNeutral := by
  intro L p hcw heq
  have hD := g.prodD_eq_one_of_neutral heq
  obtain ⟨hL, hcl, hw⟩ := hcw
  obtain ⟨β, hβ⟩ := g.edge_src (hw 0 (by omega))
  have h2 : 2 ≤ g.coefD (p 0) := by rw [g.coefD_of hβ]; exact hd _ _ hβ
  have h3 : g.coefD (p 0) ≤ g.prodD L p := by
    unfold prodD
    exact Finset.single_le_prod (fun i _ => g.one_le_coefD _) (Finset.mem_range.mpr (by omega))
  omega

/-! ## (a) ⇒ (b) -/

theorem condA_to_condB : g.CondA → g.CondB := by
  rintro ⟨k, hk, Φ, ⟨σ, hσ, A, hA⟩, hfib, F, hdesc⟩
  refine ⟨k ^ Fintype.card σ * k * k ^ Fintype.card σ * k +
    (k ^ Fintype.card σ * k * k ^ Fintype.card σ +
      k ^ Fintype.card σ * k * F.sup (fun f => Φ (g.step f)) + k ^ Fintype.card σ), ?_⟩
  intro n j hn hact
  have key : ∀ j', j' ≤ j → Φ (g.step^[j'] n) ≤ Φ n + F.sup (fun f => Φ (g.step f)) := by
    intro j'
    induction j' with
    | zero => intro _; simp
    | succ j' ih =>
      intro hj'
      rw [Function.iterate_succ_apply']
      by_cases hF : g.step^[j'] n ∈ F
      · have : Φ (g.step (g.step^[j'] n)) ≤ F.sup (fun f => Φ (g.step f)) :=
          Finset.le_sup (f := fun f => Φ (g.step f)) hF
        omega
      · have := hdesc _ (hact j' (by omega)) hF
        have := ih (by omega)
        omega
  have h1 := lt_phi hk hA hfib (g.step^[j] n)
  have h2 := phi_lt hk hA n
  have h3 := key j le_rfl
  generalize k ^ Fintype.card σ = S at h1 h2 ⊢
  generalize F.sup (fun f => Φ (g.step f)) = Bv at h3 ⊢
  generalize Φ (g.step^[j] n) = P at h1 h3
  generalize g.step^[j] n = y at h1 ⊢
  have h4 : P ≤ S * (k * n + 1) + Bv := by omega
  have h5 : y < S * (k * (S * (k * n + 1) + Bv) + 1) :=
    lt_of_lt_of_le h1 (Nat.mul_le_mul_left S (Nat.add_le_add_right (Nat.mul_le_mul_left k h4) 1))
  have e : S * (k * (S * (k * n + 1) + Bv) + 1) = S * k * S * k * n + (S * k * S + S * k * Bv + S) := by
    ring
  rw [e] at h5
  have h6 : S * k * S * k * n ≤ (S * k * S * k + (S * k * S + S * k * Bv + S)) * n :=
    Nat.mul_le_mul_right n (Nat.le_add_right _ _)
  have h7 : S * k * S + S * k * Bv + S ≤ S * k * S * k + (S * k * S + S * k * Bv + S) :=
    Nat.le_add_left _ _
  omega

/-! ## (b) ⇒ (c) -/

lemma bernoulli_nat (D K : ℕ) : D ^ K * (D + K) ≤ (D + 1) ^ K * D := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : D ^ (K + 1) * (D + (K + 1)) ≤ (D + 1) * (D ^ K * (D + K)) := by
      rw [pow_succ]; nlinarith [Nat.zero_le (D ^ K), Nat.zero_le (D ^ K * K)]
    calc D ^ (K + 1) * (D + (K + 1)) ≤ (D + 1) * (D ^ K * (D + K)) := h1
      _ ≤ (D + 1) * ((D + 1) ^ K * D) := Nat.mul_le_mul_left _ ih
      _ = (D + 1) ^ (K + 1) * D := by ring

/-- With an expansion ratio `A > D`, `A^K` exceeds any constant multiple of `D^K` once `K` is large. -/
lemma exists_pow_gt {A D : ℕ} (hD : 1 ≤ D) (hAD : D < A) (C : ℕ) :
    ∃ K, C * D ^ K < A ^ K := by
  refine ⟨C * D, ?_⟩
  have hb := bernoulli_nat D (C * D)
  have h1 : (D + 1) ^ (C * D) ≤ A ^ (C * D) := Nat.pow_le_pow_left (by omega) _
  have h2 : C * D ^ (C * D) * D < (D + 1) ^ (C * D) * D := by
    have : C * D ^ (C * D) * D < D ^ (C * D) * (D + C * D) := by
      have hp : 0 < D ^ (C * D) := pow_pos (by omega) _
      nlinarith
    omega
  have h3 : C * D ^ (C * D) < (D + 1) ^ (C * D) := Nat.lt_of_mul_lt_mul_right h2
  omega

theorem condB_to_condC : g.CondB → g.CondC := by
  rintro ⟨C, hC⟩ L p hcw
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  set A := g.prodA L p with hA
  set D := g.prodD L p with hD
  have hD1 : 1 ≤ D := g.one_le_prodD L p
  obtain ⟨K, hK⟩ := exists_pow_gt hD1 hlt (3 * C)
  set q : ℕ → Fin M := fun i => p (i % L) with hq
  have hwq := g.walk_rep hcw K
  obtain ⟨r, -, hr⟩ := g.cyl (K * L) q hwq
  have hAq : g.prodA (K * L) q = A ^ K := g.prodA_rep L p K
  have hDq : g.prodD (K * L) q = D ^ K := g.prodD_rep L p K
  set Q : ℕ := M * D ^ K with hQ
  have hQpos : 1 ≤ Q := by
    have : 1 ≤ D ^ K := Nat.one_le_pow _ _ hD1
    have := g.M_pos
    nlinarith
  rw [hDq] at hr
  set x : ℕ := (r % (Q : ℤ)).toNat + Q with hx
  have hrem0 : 0 ≤ r % (Q : ℤ) := Int.emod_nonneg _ (by omega)
  have hremlt : r % (Q : ℤ) < Q := Int.emod_lt_of_pos _ (by omega)
  have hxcast : (x : ℤ) = r % (Q : ℤ) + Q := by
    rw [hx]; push_cast; rw [Int.toNat_of_nonneg hrem0]
  have hxmod : (x : ℤ) ≡ r [ZMOD (Q : ℤ)] := by
    rw [hxcast]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨r / Q - 1, ?_⟩
    have := Int.emod_add_mul_ediv r (Q : ℤ)
    linarith
  have hx'mod : ((x + Q : ℕ) : ℤ) ≡ r [ZMOD (Q : ℤ)] := by
    refine Int.ModEq.trans ?_ hxmod
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1, by push_cast; ring⟩
  have hx1 : 1 ≤ x := by omega
  have hxlt : x < 2 * Q := by
    have : (r % (Q : ℤ)).toNat < Q := by omega
    omega
  have hf := hr x hx1 hxmod
  have hf' := hr (x + Q) (by omega) hx'mod
  have hdiff := g.follow_diff hwq hx1 (by omega) hf hf' (K * L) le_rfl
  rw [hAq, hDq] at hdiff
  have hdiff' : ((g.step^[K * L] (x + Q) : ℕ) : ℤ) - (g.step^[K * L] x : ℤ) = (A ^ K : ℤ) * M := by
    have hDK : ((D ^ K : ℕ) : ℤ) ≠ 0 := by
      have : 1 ≤ D ^ K := Nat.one_le_pow _ _ hD1
      exact_mod_cast (show D ^ K ≠ 0 by omega)
    apply Int.eq_of_mul_eq_mul_left hDK
    rw [hdiff, hQ]; push_cast; ring
  have hge : A ^ K * M ≤ g.step^[K * L] (x + Q) := by
    have : ((A ^ K * M : ℕ) : ℤ) ≤ ((g.step^[K * L] (x + Q) : ℕ) : ℤ) := by
      push_cast; have := Int.natCast_nonneg (g.step^[K * L] x); linarith
    exact_mod_cast this
  have hB := hC (x + Q) (K * L) (by omega) (g.follow_active hwq (by omega) hf')
  have h1 : A ^ K * M ≤ C * (x + Q) + C := le_trans hge hB
  have h2 : C * (x + Q) + C ≤ 3 * C * Q := by
    have : x + Q + 1 ≤ 3 * Q := by omega
    have := Nat.mul_le_mul_left C this
    nlinarith
  have h3 : A ^ K * M ≤ 3 * C * D ^ K * M := by
    calc A ^ K * M ≤ 3 * C * Q := le_trans h1 h2
      _ = 3 * C * D ^ K * M := by rw [hQ]; ring
  have h4 : A ^ K ≤ 3 * C * D ^ K := Nat.le_of_mul_le_mul_right h3 g.M_pos
  omega


/-! ## Potential (graph lemmas) -/

section Potential

open scoped Classical

/-- The contraction rate `ρ = 1 - 1/M^(M+1)`. -/
noncomputable def rho (M : ℕ) : ℚ := 1 - 1 / ((M : ℚ) ^ (M + 1))

/-- The edge weight `(A/d)/ρ`. -/
noncomputable def wgt (s : Fin M) : ℚ := ((g.coefA s : ℚ) / (g.coefD s : ℚ)) / rho M

/-- The product of the weights along a walk. -/
noncomputable def wprod (L : ℕ) (p : ℕ → Fin M) : ℚ := ∏ i ∈ Finset.range L, g.wgt (p i)

lemma rho_pos (g : FMap M) : 0 < rho M ∧ rho M < 1 := by
  have hM := g.two_le
  have h1 : (2 : ℚ) ≤ (M : ℚ) ^ (M + 1) := by
    have : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
    calc (2 : ℚ) ≤ (M : ℚ) := this
      _ = (M : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (M : ℚ) ^ (M + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : 0 < 1 / ((M : ℚ) ^ (M + 1)) := by positivity
  have h3 : 1 / ((M : ℚ) ^ (M + 1)) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  unfold rho
  constructor <;> linarith

lemma rho_pow_M (g : FMap M) : 1 - 1 / ((M : ℚ) ^ M) ≤ rho M ^ M := by
  have hM := g.two_le
  have hMq : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hpow : (0 : ℚ) < (M : ℚ) ^ (M + 1) := by positivity
  have ha : (-2 : ℚ) ≤ -(1 / ((M : ℚ) ^ (M + 1))) := by
    have : 1 / ((M : ℚ) ^ (M + 1)) ≤ 1 := by
      rw [div_le_one hpow]
      calc (1 : ℚ) = 1 ^ (M + 1) := (one_pow _).symm
        _ ≤ (M : ℚ) ^ (M + 1) := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (show 1 ≤ M by omega)) _
    linarith
  have hb := one_add_mul_le_pow ha M
  have e1 : (1 : ℚ) + -(1 / ((M : ℚ) ^ (M + 1))) = rho M := by unfold rho; ring
  have e2 : (1 : ℚ) + (M : ℚ) * -(1 / ((M : ℚ) ^ (M + 1))) = 1 - 1 / ((M : ℚ) ^ M) := by
    rw [pow_succ]; field_simp; ring
  rw [e1, e2] at hb
  exact hb

lemma wgt_nonneg (s : Fin M) : 0 ≤ g.wgt s := by
  unfold wgt
  have := (g.rho_pos).1
  positivity

lemma wprod_nonneg (L : ℕ) (p : ℕ → Fin M) : 0 ≤ g.wprod L p :=
  Finset.prod_nonneg (fun _ _ => g.wgt_nonneg _)

lemma wprod_eq (L : ℕ) (p : ℕ → Fin M) :
    g.wprod L p = ((g.prodA L p : ℚ) / (g.prodD L p : ℚ)) / rho M ^ L := by
  unfold wprod wgt prodA prodD
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  push_cast
  rfl

lemma prodD_le_pow (L : ℕ) (p : ℕ → Fin M) : g.prodD L p ≤ M ^ L := by
  unfold prodD
  have := Finset.prod_le_pow_card (Finset.range L) (fun i => g.coefD (p i)) M
    (fun i _ => g.coefD_le _)
  simpa using this

/-- The weight product of a cycle is at most 1 (length `≤ M`). -/
lemma wprod_cycle_le_one (hc : g.NoExpanding) (hn : g.NoNeutral) {ℓ : ℕ} {q : ℕ → Fin M}
    (hq : g.ClosedWalk ℓ q) (hℓ : ℓ ≤ M) : g.wprod ℓ q ≤ 1 := by
  have hM := g.two_le
  have hlt : g.prodA ℓ q < g.prodD ℓ q := lt_of_le_of_ne (hc ℓ q hq) (hn ℓ q hq)
  have hD1 := g.one_le_prodD ℓ q
  have hDle : g.prodD ℓ q ≤ M ^ M :=
    le_trans (g.prodD_le_pow ℓ q) (Nat.pow_le_pow_right (by omega) hℓ)
  obtain ⟨hρ0, hρ1⟩ := g.rho_pos
  have hρℓ : rho M ^ M ≤ rho M ^ ℓ := pow_le_pow_of_le_one hρ0.le hρ1.le hℓ
  have hρM := g.rho_pow_M
  have hMM : (0 : ℚ) < (M : ℚ) ^ M := by
    have : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
    positivity
  have hDq : (0 : ℚ) < (g.prodD ℓ q : ℚ) := by exact_mod_cast hD1
  have hAD : (g.prodA ℓ q : ℚ) / (g.prodD ℓ q : ℚ) ≤ 1 - 1 / ((M : ℚ) ^ M) := by
    rw [div_le_iff₀ hDq]
    have h1 : (g.prodA ℓ q : ℚ) + 1 ≤ (g.prodD ℓ q : ℚ) := by exact_mod_cast hlt
    have h2 : (g.prodD ℓ q : ℚ) ≤ (M : ℚ) ^ M := by exact_mod_cast hDle
    have h3 : (g.prodD ℓ q : ℚ) / ((M : ℚ) ^ M) ≤ 1 := by rw [div_le_one hMM]; exact h2
    have : (1 - 1 / ((M : ℚ) ^ M)) * (g.prodD ℓ q : ℚ) =
        (g.prodD ℓ q : ℚ) - (g.prodD ℓ q : ℚ) / ((M : ℚ) ^ M) := by ring
    rw [this]; linarith
  rw [g.wprod_eq, div_le_one (pow_pos hρ0 _)]
  linarith

/-- A finite walk extended to `ℕ → Fin M`. -/
def extW (v : Fin M → Fin M) (i : ℕ) : Fin M := v ⟨i % M, Nat.mod_lt _ g.M_pos⟩

lemma extW_of_lt (v : Fin M → Fin M) {i : ℕ} (hi : i < M) : g.extW v i = v ⟨i, hi⟩ := by
  unfold extW; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hi)

/-- The walks of length `< M` starting at `s`. -/
noncomputable def SW (s : Fin M) : Finset (ℕ × (Fin M → Fin M)) :=
  (Finset.range M ×ˢ (Finset.univ : Finset (Fin M → Fin M))).filter
    (fun Lv => g.extW Lv.2 0 = s ∧ g.Walk Lv.1 (g.extW Lv.2))

lemma mem_SW {s : Fin M} {Lv : ℕ × (Fin M → Fin M)} :
    Lv ∈ g.SW s ↔ Lv.1 < M ∧ g.extW Lv.2 0 = s ∧ g.Walk Lv.1 (g.extW Lv.2) := by
  unfold SW
  simp [Finset.mem_filter, Finset.mem_product]

lemma zero_mem_SW (s : Fin M) : ((0 : ℕ), (fun _ => s : Fin M → Fin M)) ∈ g.SW s := by
  rw [mem_SW]
  refine ⟨g.M_pos, rfl, ?_⟩
  intro i hi; omega

lemma SW_nonempty (s : Fin M) : (g.SW s).Nonempty := ⟨_, g.zero_mem_SW s⟩

/-- The slope `λ_s`: the maximum of the weight products of the walks of length `< M` starting at `s`. -/
noncomputable def lam (s : Fin M) : ℚ :=
  (g.SW s).sup' (g.SW_nonempty s) (fun Lv => g.wprod Lv.1 (g.extW Lv.2))

lemma one_le_lam (s : Fin M) : 1 ≤ g.lam s := by
  have h := Finset.le_sup' (fun Lv => g.wprod Lv.1 (g.extW Lv.2)) (g.zero_mem_SW s)
  have h0 : g.wprod 0 (g.extW (fun _ => s)) = 1 := by simp [wprod]
  simp only [h0] at h
  exact h

/-- Key lemma: the weight product of every walk, of any length, is at most `λ`. -/
theorem wprod_le_lam (hc : g.NoExpanding) (hn : g.NoNeutral) :
    ∀ L (p : ℕ → Fin M), g.Walk L p → g.wprod L p ≤ g.lam (p 0) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro p hw
    rcases Nat.lt_or_ge L M with hLM | hLM
    · -- short walk
      set v : Fin M → Fin M := fun i => p i with hv
      have hext : ∀ i, i ≤ L → g.extW v i = p i := by
        intro i hi; rw [g.extW_of_lt v (by omega)]
      have hmem : (L, v) ∈ g.SW (p 0) := by
        rw [mem_SW]
        refine ⟨hLM, hext 0 (by omega), ?_⟩
        intro i hi
        rw [hext i (by omega), hext (i + 1) (by omega)]
        exact hw i hi
      have hw' : g.wprod L (g.extW v) = g.wprod L p := by
        unfold wprod
        apply Finset.prod_congr rfl
        intro i hi
        rw [hext i (by have := Finset.mem_range.mp hi; omega)]
      have := Finset.le_sup' (fun Lv => g.wprod Lv.1 (g.extW Lv.2)) hmem
      rw [hw'] at this
      exact this
    · -- long walk: cut out a cycle by the pigeonhole principle
      obtain ⟨i, j, hij, hpij⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (M + 1) => p i) (by simp)
      -- a < b
      obtain ⟨a, b, hab, hbM, hpab⟩ : ∃ a b : ℕ, a < b ∧ b ≤ M ∧ p a = p b := by
        rcases Nat.lt_or_ge (i : ℕ) (j : ℕ) with h | h
        · exact ⟨i, j, h, by omega, hpij⟩
        · have : (i : ℕ) ≠ (j : ℕ) := fun h' => hij (Fin.ext h')
          exact ⟨j, i, by omega, by omega, hpij.symm⟩
      set ℓ := b - a with hℓ
      -- the cycle
      have hcyc : g.ClosedWalk ℓ (fun k => p (a + k)) := by
        refine ⟨by omega, ?_, ?_⟩
        · show p (a + ℓ) = p (a + 0)
          rw [show a + ℓ = b by omega, add_zero]; exact hpab.symm
        · intro k hk
          have := hw (a + k) (by omega)
          rw [show a + k + 1 = a + (k + 1) by omega] at this
          exact this
      have hcyc1 := g.wprod_cycle_le_one hc hn hcyc (by omega)
      -- the shortened walk
      set p' : ℕ → Fin M := fun k => if k ≤ a then p k else p (k + ℓ) with hp'
      have hp'0 : p' 0 = p 0 := by simp [hp']
      have hw' : g.Walk (L - ℓ) p' := by
        intro k hk
        by_cases h1 : k + 1 ≤ a
        · have e1 : p' k = p k := if_pos (by omega)
          have e2 : p' (k + 1) = p (k + 1) := if_pos h1
          rw [e1, e2]; exact hw k (by omega)
        · by_cases h2 : k = a
          · have e1 : p' k = p b := by rw [hp']; simp only; rw [if_pos (by omega), h2, hpab]
            have e2 : p' (k + 1) = p (b + 1) := by
              rw [hp']; simp only; rw [if_neg (by omega)]; congr 1; omega
            rw [e1, e2]; exact hw b (by omega)
          · have e1 : p' k = p (k + ℓ) := if_neg (by omega)
            have e2 : p' (k + 1) = p (k + ℓ + 1) := by
              rw [hp']; simp only; rw [if_neg (by omega)]; congr 1; omega
            rw [e1, e2]; exact hw (k + ℓ) (by omega)
      -- splitting the product
      have hsplit : g.wprod L p = g.wprod (L - ℓ) p' * g.wprod ℓ (fun k => p (a + k)) := by
        unfold wprod
        have hL1 : L = a + (ℓ + (L - b)) := by omega
        have hL2 : L - ℓ = a + (L - b) := by omega
        rw [hL2]
        conv_lhs => rw [hL1]
        rw [Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add]
        have c1 : ∏ x ∈ Finset.range a, g.wgt (p x) = ∏ x ∈ Finset.range a, g.wgt (p' x) := by
          apply Finset.prod_congr rfl
          intro x hx
          have : x < a := Finset.mem_range.mp hx
          rw [hp']; simp only; rw [if_pos (by omega)]
        have c2 : ∏ x ∈ Finset.range (L - b), g.wgt (p (a + (ℓ + x))) =
            ∏ x ∈ Finset.range (L - b), g.wgt (p' (a + x)) := by
          apply Finset.prod_congr rfl
          intro x _
          rw [hp']; simp only
          by_cases hx : x = 0
          · subst hx; rw [if_pos (by omega)]
            rw [show a + (ℓ + 0) = b by omega, add_zero, hpab]
          · rw [if_neg (by omega)]; congr 2; omega
        rw [c1, c2]; ring
      have hle : g.wprod L p ≤ g.wprod (L - ℓ) p' := by
        rw [hsplit]
        have := g.wprod_nonneg (L - ℓ) p'
        nlinarith
      have := ih (L - ℓ) (by omega) p' hw'
      rw [hp'0] at this
      linarith

/-- On an edge, `w_s λ_t ≤ λ_s`. -/
lemma wgt_mul_lam_le (hc : g.NoExpanding) (hn : g.NoNeutral) {s t : Fin M} (he : g.Edge s t) :
    g.wgt s * g.lam t ≤ g.lam s := by
  obtain ⟨Lv, hmem, heq⟩ := Finset.exists_mem_eq_sup' (g.SW_nonempty t)
    (fun Lv => g.wprod Lv.1 (g.extW Lv.2))
  rw [mem_SW] at hmem
  obtain ⟨_, h0, hwv⟩ := hmem
  have hlam : g.lam t = g.wprod Lv.1 (g.extW Lv.2) := heq
  set p : ℕ → Fin M := fun k => if k = 0 then s else g.extW Lv.2 (k - 1) with hp
  have hw : g.Walk (Lv.1 + 1) p := by
    intro k hk
    rcases k with _ | k
    · simp only [hp, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      rw [h0]; exact he
    · simp only [hp, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have := hwv k (by omega)
      exact this
  have hk := g.wprod_le_lam hc hn (Lv.1 + 1) p hw
  have hp0 : p 0 = s := by simp [hp]
  rw [hp0] at hk
  have hsplit : g.wprod (Lv.1 + 1) p = g.wprod Lv.1 (g.extW Lv.2) * g.wgt s := by
    unfold wprod
    rw [Finset.prod_range_succ']
    simp [hp]
  rw [hsplit, ← hlam, mul_comm] at hk
  exact hk

/-- On an edge, `A_s λ_t < d_s λ_s` (strict). -/
lemma lam_strict (hc : g.NoExpanding) (hn : g.NoNeutral) {s t : Fin M} {β : Branch}
    (hβ : g.br s = some β) (he : g.Edge s t) :
    (β.A : ℚ) * g.lam t < (β.d : ℚ) * g.lam s := by
  have h := g.wgt_mul_lam_le hc hn he
  obtain ⟨hρ0, hρ1⟩ := g.rho_pos
  have hA : (1 : ℚ) ≤ β.A := by exact_mod_cast (g.F1 s β hβ).1
  have hd : (1 : ℚ) ≤ β.d := by exact_mod_cast (g.F2 s β hβ).1
  have hlt := g.one_le_lam t
  unfold wgt at h
  rw [g.coefA_of hβ, g.coefD_of hβ] at h
  -- (A/d) λ_t < (A/d)/ρ λ_t ≤ λ_s
  have hpos : (0 : ℚ) < (β.A : ℚ) / (β.d : ℚ) * g.lam t := by positivity
  have h2 : (β.A : ℚ) / (β.d : ℚ) * g.lam t < (β.A : ℚ) / (β.d : ℚ) / rho M * g.lam t := by
    have : (β.A : ℚ) / (β.d : ℚ) / rho M * g.lam t =
        ((β.A : ℚ) / (β.d : ℚ) * g.lam t) / rho M := by ring
    rw [this, lt_div_iff₀ hρ0]
    nlinarith
  have h3 : (β.A : ℚ) / (β.d : ℚ) * g.lam t < g.lam s := lt_of_lt_of_le h2 h
  have h4 : (β.A : ℚ) / (β.d : ℚ) * g.lam t = ((β.A : ℚ) * g.lam t) / (β.d : ℚ) := by ring
  rw [h4, div_lt_iff₀ (by linarith)] at h3
  linarith

lemma exists_nat_scale (lam : Fin M → ℚ) (hpos : ∀ s, 0 ≤ lam s) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ s, ∃ n : ℕ, (n : ℚ) = N * lam s := by
  refine ⟨∏ s, (lam s).den, ?_, ?_⟩
  · exact Finset.one_le_prod (fun s _ => (lam s).den_pos)
  · intro s
    have hsplit := Finset.prod_erase_mul Finset.univ (fun t => (lam t).den) (Finset.mem_univ s)
    set E := ∏ t ∈ Finset.univ.erase s, (lam t).den
    have hnum : 0 ≤ (lam s).num := Rat.num_nonneg.mpr (hpos s)
    refine ⟨E * (lam s).num.toNat, ?_⟩
    rw [← hsplit]
    push_cast
    have h1 : (((lam s).num.toNat : ℕ) : ℚ) = ((lam s).num : ℚ) := by
      have : (((lam s).num.toNat : ℕ) : ℤ) = (lam s).num := Int.toNat_of_nonneg hnum
      exact_mod_cast this
    rw [h1, ← Rat.mul_den_eq_num]
    ring

/-- Potential: if there is neither an expanding nor a neutral cycle, then `A_s a_t < d_s a_s` on every edge. -/
theorem potential (hc : g.NoExpanding) (hn : g.NoNeutral) :
    ∃ a : Fin M → ℕ, (∀ s, 1 ≤ a s) ∧
      ∀ s t β, g.br s = some β → g.Edge s t → β.A * a t < β.d * a s := by
  obtain ⟨N, hN, hscale⟩ := exists_nat_scale g.lam (fun s => by linarith [g.one_le_lam s])
  choose a ha using hscale
  refine ⟨a, ?_, ?_⟩
  · intro s
    have h1 : (1 : ℚ) ≤ (a s : ℚ) := by
      rw [ha s]
      have := g.one_le_lam s
      have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
      nlinarith
    exact_mod_cast h1
  · intro s t β hβ he
    have h := g.lam_strict hc hn hβ he
    have hN' : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
    have : ((β.A * a t : ℕ) : ℚ) < ((β.d * a s : ℕ) : ℚ) := by
      push_cast; rw [ha s, ha t]; nlinarith
    exact_mod_cast this

end Potential


/-! ## (c) ⇒ (a″) -/

/-- The classes of a point and of its image form an edge: if the image of an active point `x` lies in an active class, then `cls x → cls (g x)` is an edge. -/
lemma edge_of_step (x : ℕ) (hx : g.Active x) (ht : g.ActiveClass (g.cls (g.step x))) :
    g.Edge (g.cls x) (g.cls (g.step x)) := by
  obtain ⟨hx1, hxa⟩ := hx
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hxa
  refine ⟨β, hβ, ht, ?_⟩
  obtain ⟨hsx, -⟩ := g.step_spec x hx1 hβ
  obtain ⟨hd1, hdM⟩ := g.F2 _ _ hβ
  obtain ⟨c, hc⟩ := g.F3 _ _ hβ
  obtain ⟨m, hm⟩ := hdM
  have hd0 : (β.d : ℤ) ≠ 0 := by exact_mod_cast (show β.d ≠ 0 by omega)
  have hMd : M / β.d = m := by rw [hm]; exact Nat.mul_div_cancel_left m (by omega)
  rw [hc, Int.mul_ediv_cancel_left _ hd0, hMd]
  -- g x = c + A m (x / M)
  have hxdec : (x : ℤ) = (((g.cls x : Fin M) : ℕ) : ℤ) + (M : ℤ) * ((x / M : ℕ) : ℤ) := by
    have := Nat.mod_add_div x M
    simp only [cls]
    exact_mod_cast this.symm
  have hm' : (M : ℤ) = β.d * m := by exact_mod_cast hm
  have hgx : (g.step x : ℤ) = c + (β.A : ℤ) * m * ((x / M : ℕ) : ℤ) := by
    apply Int.eq_of_mul_eq_mul_left hd0
    rw [hsx, hxdec]
    linear_combination hc + (β.A : ℤ) * ((x / M : ℕ) : ℤ) * hm'
  have h1 : ((((g.cls (g.step x)) : Fin M) : ℕ) : ℤ) ≡ (g.step x : ℤ) [ZMOD (m : ℤ)] := by
    have h2 : ((((g.cls (g.step x)) : Fin M) : ℕ) : ℤ) ≡ (g.step x : ℤ) [ZMOD (M : ℤ)] := by
      simp only [cls]; rw [Int.natCast_mod]; exact Int.mod_modEq _ _
    rw [hm'] at h2
    exact Int.ModEq.of_mul_left _ h2
  refine h1.trans ?_
  rw [hgx]
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-((β.A : ℤ) * ((x / M : ℕ) : ℤ)), by ring⟩

theorem condC_to_condA'' (hn : g.NoNeutral) : g.CondC → g.CondA'' := by
  intro hc
  obtain ⟨a, ha, hpot⟩ := g.potential hc hn
  set R : ℕ := ∑ s, (g.coefA s + (g.coefB s).natAbs) + 1 with hR
  set Bnd : ℕ := (∑ t, a t) * (∑ s, (g.coefB s).natAbs) with hBnd
  set aa : Fin M → ℕ := fun s => if (g.br s).isSome then R * a s else 1 with haa
  set cc : Fin M → ℕ := fun s => if (g.br s).isSome then R else 0 with hcc
  have hR1 : 1 ≤ R := by omega
  have haa1 : ∀ s, 1 ≤ aa s := by
    intro s; simp only [haa]; split_ifs
    · have := ha s; nlinarith
    · exact le_rfl
  have hRs : ∀ s β, g.br s = some β → β.A + β.b.natAbs ≤ R := by
    intro s β hβ
    have := Finset.single_le_sum (f := fun s => g.coefA s + (g.coefB s).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    rw [g.coefA_of hβ, g.coefB_of hβ] at this
    omega
  have hBs : ∀ s t β, g.br s = some β → a t * β.b.natAbs ≤ Bnd := by
    intro s t β hβ
    have h1 : a t ≤ ∑ t, a t := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    have h2 : β.b.natAbs ≤ ∑ s, (g.coefB s).natAbs := by
      have := Finset.single_le_sum (f := fun s => (g.coefB s).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      rw [g.coefB_of hβ] at this
      exact this
    exact Nat.mul_le_mul h1 h2
  refine ⟨aa, cc, ?_, Finset.range (Bnd + 1), ?_⟩
  · intro v
    apply (Set.finite_le_nat v).subset
    intro n hn
    simp only [Set.mem_preimage, Set.mem_singleton_iff, classAffine] at hn
    show n ≤ v
    have := haa1 (g.cls n)
    rw [← hn]
    nlinarith
  · intro n hact hnF
    have hnB : Bnd < n := by
      simp only [Finset.mem_range, not_lt] at hnF; omega
    obtain ⟨hn1, hna⟩ := hact
    obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hna
    obtain ⟨hsx, hsx1⟩ := g.step_spec n hn1 hβ
    have hd1 := (g.F2 _ _ hβ).1
    have hdpos : (0 : ℤ) < β.d := by exact_mod_cast (show 0 < β.d by omega)
    have hRn := hRs _ _ hβ
    have haas : aa (g.cls n) = R * a (g.cls n) := by simp [haa, hβ]
    have hccs : cc (g.cls n) = R := by simp [hcc, hβ]
    simp only [classAffine]
    rw [haas, hccs]
    rcases ht : g.br (g.cls (g.step n)) with _ | γ
    · -- the image is in a halting class
      have haat : aa (g.cls (g.step n)) = 1 := by simp [haa, ht]
      have hcct : cc (g.cls (g.step n)) = 0 := by simp [hcc, ht]
      rw [haat, hcct]
      have h1 : (g.step n : ℤ) ≤ ((β.A + β.b.natAbs : ℕ) : ℤ) * n := by
        push_cast
        have hb : (β.b : ℤ) ≤ |β.b| := le_abs_self _
        have : (g.step n : ℤ) ≤ (β.d : ℤ) * (g.step n : ℤ) := by
          have : (1 : ℤ) ≤ β.d := by exact_mod_cast hd1
          nlinarith
        have hn1' : (1 : ℤ) ≤ n := by exact_mod_cast hn1
        nlinarith [mul_nonneg (abs_nonneg β.b) (sub_nonneg.mpr hn1')]
      have h2 : g.step n ≤ (β.A + β.b.natAbs) * n := by exact_mod_cast h1
      have h3 : (β.A + β.b.natAbs) * n ≤ R * a (g.cls n) * n := by
        apply Nat.mul_le_mul_right
        have := ha (g.cls n)
        nlinarith
      omega
    · -- the image is in an active class
      have hta : g.ActiveClass (g.cls (g.step n)) := by simp [ActiveClass, ht]
      have he := g.edge_of_step n ⟨hn1, hna⟩ hta
      have hp := hpot _ _ β hβ he
      set t := g.cls (g.step n)
      have haat : aa t = R * a t := by simp [haa, ht]
      have hcct : cc t = R := by simp [hcc, ht]
      rw [haat, hcct]
      have hB := hBs (g.cls n) t β hβ
      -- a_t · g n < a_s · n
      have key : a t * g.step n < a (g.cls n) * n := by
        have hp' : ((β.A * a t : ℕ) : ℤ) + 1 ≤ ((β.d * a (g.cls n) : ℕ) : ℤ) := by exact_mod_cast hp
        have hB' : ((a t * β.b.natAbs : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast (lt_of_le_of_lt hB hnB)
        push_cast at hp' hB'
        have : (β.d : ℤ) * ((a t : ℤ) * (g.step n : ℤ)) < (β.d : ℤ) * ((a (g.cls n) : ℤ) * n) := by
          have e : (β.d : ℤ) * ((a t : ℤ) * (g.step n : ℤ)) = (a t : ℤ) * ((β.A : ℤ) * n + β.b) := by
            rw [← hsx]; ring
          rw [e]
          have hat : (0 : ℤ) ≤ a t := Int.natCast_nonneg _
          have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg _
          have h5 : (a t : ℤ) * (β.b : ℤ) < n := by
            have : (a t : ℤ) * (β.b : ℤ) ≤ (a t : ℤ) * |β.b| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hat
            linarith
          nlinarith
        have := lt_of_mul_lt_mul_left this hdpos.le
        exact_mod_cast this
      have : R * a t * g.step n < R * a (g.cls n) * n := by
        rw [mul_assoc, mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left key (by omega)
      omega


end FMap

/-! ## Synchronization lemma (without Büchi–Bruyère) -/

/-- One step of the carry check (from the low digits, verifying `y = a x + q`). -/
def carryStep (k a B : ℕ) : Option (Fin (B + 1)) → ℕ × ℕ → Option (Fin (B + 1))
  | none, _ => none
  | some q, p => if p.1 < k ∧ p.2 < k ∧ p.2 = (a * p.1 + q) % k then
      some ⟨min ((a * p.1 + q) / k) B, by omega⟩ else none

lemma carryStep_foldl_none (k a B : ℕ) (w : List (ℕ × ℕ)) :
    w.foldl (carryStep k a B) none = none := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [List.foldl_cons]; exact ih

lemma carry_bound {k a B x q : ℕ} (haB : a ≤ B) (hx : x < k) (hq : q ≤ B) :
    (a * x + q) / k ≤ B := by
  apply Nat.div_le_of_le_mul
  have h1 : a * x ≤ B * x := Nat.mul_le_mul_right x haB
  have h2 : B * (x + 1) ≤ B * k := Nat.mul_le_mul_left B hx
  nlinarith

/-- Invariant of the carry check. -/
lemma carry_run (k a B : ℕ) (hk : 2 ≤ k) (haB : a ≤ B) :
    ∀ (w : List (ℕ × ℕ)), (∀ p ∈ w, p.1 < k ∧ p.2 < k) →
      ∀ (q0 : ℕ) (hq0 : q0 ≤ B) (q' : Fin (B + 1)),
        w.foldl (carryStep k a B) (some ⟨q0, by omega⟩) = some q' ↔
          Nat.ofDigits k (w.map Prod.snd) + k ^ w.length * (q' : ℕ) =
            a * Nat.ofDigits k (w.map Prod.fst) + q0 := by
  intro w
  induction w with
  | nil =>
    intro _ q0 hq0 q'
    simp only [List.foldl_nil, Option.some.injEq, List.map_nil, Nat.ofDigits_nil,
      List.length_nil, pow_zero, one_mul, zero_add, mul_zero]
    constructor
    · intro h; rw [← h]
    · intro h; exact Fin.ext h.symm
  | cons p w ih =>
    intro hw q0 hq0 q'
    have hp := hw p List.mem_cons_self
    have hw' : ∀ p ∈ w, p.1 < k ∧ p.2 < k := fun p' hp' => hw p' (List.mem_cons_of_mem _ hp')
    rw [List.foldl_cons]
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons]
    set X := Nat.ofDigits k (w.map Prod.fst)
    set Y := Nat.ofDigits k (w.map Prod.snd)
    set q1 := (a * p.1 + q0) / k with hq1
    have hq1B : q1 ≤ B := carry_bound haB hp.1 hq0
    have hdec : (a * p.1 + q0) % k + k * q1 = a * p.1 + q0 := Nat.mod_add_div _ _
    have e1 : p.2 + k * Y + k ^ (w.length + 1) * (q' : ℕ) = p.2 + k * (Y + k ^ w.length * q') := by
      ring
    by_cases hchk : p.2 = (a * p.1 + q0) % k
    · have hs : carryStep k a B (some ⟨q0, by omega⟩) p = some ⟨q1, by omega⟩ := by
        simp only [carryStep]
        rw [if_pos ⟨hp.1, hp.2, hchk⟩]
        congr 2
        exact Nat.min_eq_left hq1B
      rw [hs, ih hw' q1 hq1B q', e1]
      have e2 : a * (p.1 + k * X) + q0 = p.2 + k * (a * X + q1) := by
        rw [hchk]; linarith
      rw [e2]
      constructor
      · intro h; rw [h]
      · intro h
        have h' := Nat.add_left_cancel h
        exact Nat.eq_of_mul_eq_mul_left (by omega) h'
    · have hs : carryStep k a B (some ⟨q0, by omega⟩) p = none := by
        simp only [carryStep]
        rw [if_neg (by tauto)]
      rw [hs, carryStep_foldl_none]
      simp only [reduceCtorEq, false_iff]
      intro h
      apply hchk
      have h1 : (p.2 + k * (Y + k ^ w.length * q')) % k = (a * p.1 + q0 + k * (a * X)) % k := by
        rw [← e1, h]; ring_nf
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.2] at h1
      exact h1

/-- Invariant of the tracker of the residue modulo `M`. -/
lemma mod_run (M k : ℕ) :
    ∀ (w : List (ℕ × ℕ)) (r pw : ZMod M),
      w.foldl (fun z (p : ℕ × ℕ) => (z.1 + (p.1 : ZMod M) * z.2, z.2 * (k : ZMod M))) (r, pw) =
        (r + pw * ((Nat.ofDigits k (w.map Prod.fst) : ℕ) : ZMod M), pw * (k : ZMod M) ^ w.length) := by
  intro w
  induction w with
  | nil => intro r pw; simp
  | cons p w ih =>
    intro r pw
    rw [List.foldl_cons, ih]
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons]
    push_cast
    ext <;> ring

/-- An automaton recognizing a class-wise affine function. -/
def affDFA (k M B : ℕ) [NeZero M] (a c : Fin M → ℕ) (hc : ∀ s, c s ≤ B) :
    DFA (ℕ × ℕ) ((ZMod M × ZMod M) × (Fin M → Option (Fin (B + 1)))) where
  step z p := ((z.1.1 + (p.1 : ZMod M) * z.1.2, z.1.2 * (k : ZMod M)),
    fun s => carryStep k (a s) B (z.2 s) p)
  start := ((0, 1), fun s => some ⟨c s, Nat.lt_succ_of_le (hc s)⟩)
  accept := {z | z.2 ⟨z.1.1.val, ZMod.val_lt _⟩ = some ⟨0, Nat.succ_pos _⟩}

lemma affDFA_evalFrom (k M B : ℕ) [NeZero M] (a c : Fin M → ℕ) (hc : ∀ s, c s ≤ B) :
    ∀ (w : List (ℕ × ℕ)) z, (affDFA k M B a c hc).evalFrom z w =
      (w.foldl (fun z (p : ℕ × ℕ) => (z.1 + (p.1 : ZMod M) * z.2, z.2 * (k : ZMod M))) z.1,
        fun s => w.foldl (carryStep k (a s) B) (z.2 s)) := by
  intro w
  induction w with
  | nil => intro z; simp [DFA.evalFrom_nil]
  | cons p w ih =>
    intro z
    rw [DFA.evalFrom_cons, ih]
    rfl

/-- Synchronization lemma: a class-wise affine function `n ↦ a (n mod M) n + c (n mod M)` is synchronized in every base `k ≥ 2`. -/
theorem classAffine_recognizable {M k : ℕ} (hM : 0 < M) (hk : 2 ≤ k) (a c : Fin M → ℕ) :
    KRecognizable k (fun n => a ⟨n % M, Nat.mod_lt _ hM⟩ * n + c ⟨n % M, Nat.mod_lt _ hM⟩) := by
  have : NeZero M := ⟨by omega⟩
  set B : ℕ := ∑ s, (a s + c s) with hB
  have haB : ∀ s, a s ≤ B := by
    intro s
    have := Finset.single_le_sum (f := fun s => a s + c s) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)
    omega
  have hcB : ∀ s, c s ≤ B := by
    intro s
    have := Finset.single_le_sum (f := fun s => a s + c s) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)
    omega
  refine ⟨_, inferInstance, affDFA k M B a c hcB, ?_⟩
  intro n m
  rw [DFA.mem_accepts]
  unfold DFA.eval
  rw [affDFA_evalFrom]
  have hdig := encPair_digits_lt hk n m
  have hX : Nat.ofDigits k ((encPair k n m).map Prod.fst) = n := by
    rw [map_fst_encPair, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  have hY : Nat.ofDigits k ((encPair k n m).map Prod.snd) = m := by
    rw [map_snd_encPair, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  have hstart : (affDFA k M B a c hcB).start = ((0, 1), fun s => some ⟨c s, Nat.lt_succ_of_le (hcB s)⟩) := rfl
  rw [hstart, mod_run]
  have key : ((0 : ZMod M) + 1 * ((Nat.ofDigits k ((encPair k n m).map Prod.fst) : ℕ) : ZMod M)) =
      (n : ZMod M) := by rw [hX]; ring
  have hs : (⟨((0 : ZMod M) + 1 * ((Nat.ofDigits k ((encPair k n m).map Prod.fst) : ℕ) : ZMod M)).val,
      ZMod.val_lt _⟩ : Fin M) = ⟨n % M, Nat.mod_lt _ hM⟩ := by
    apply Fin.ext
    simp only
    rw [key, ZMod.val_natCast]
  show _ ∈ {z : (ZMod M × ZMod M) × (Fin M → Option (Fin (B + 1))) |
      z.2 ⟨z.1.1.val, ZMod.val_lt _⟩ = some ⟨0, Nat.succ_pos _⟩} ↔ _
  rw [Set.mem_setOf_eq]
  simp only
  rw [hs]
  rw [carry_run k _ B hk (haB _) _ hdig _ (hcB _) ⟨0, Nat.succ_pos _⟩, hX, hY]
  simp only [mul_zero, add_zero]

namespace FMap

/-! ## Assembling the chain of equivalences -/

theorem condA''_to_condA' : g.CondA'' → g.CondA' := by
  rintro ⟨a, c, hfib, F, hdesc⟩ k hk
  exact ⟨g.classAffine a c, classAffine_recognizable g.M_pos hk a c, hfib, F, hdesc⟩

theorem condA'_to_condA : g.CondA' → g.CondA := fun h => ⟨2, le_rfl, h 2 le_rfl⟩

/-! ## Main theorems (statements fixed before the proofs) -/

/-- Strengthened form: for a map with no neutral cycle, (a), (a′), (a″), (b) and (c) are equivalent. -/
theorem sync_dicho_strong (hn : g.NoNeutral) :
    (g.CondA ↔ g.CondB) ∧ (g.CondB ↔ g.CondC) ∧ (g.CondA ↔ g.CondA') ∧
      (g.CondA ↔ g.CondA'') := by
  have hab := g.condA_to_condB
  have hbc := g.condB_to_condC
  have hca := g.condC_to_condA'' hn
  have ha'' := g.condA''_to_condA'
  have ha' := g.condA'_to_condA
  exact ⟨⟨hab, fun hb => ha' (ha'' (hca (hbc hb)))⟩,
    ⟨hbc, fun hc => hab (ha' (ha'' (hca hc)))⟩,
    ⟨fun h => ha'' (hca (hbc (hab h))), ha'⟩,
    ⟨fun h => hca (hbc (hab h)), fun h => ha' (ha'' h)⟩⟩

/-- The dichotomy theorem (statement fixed before the proof), together with its corollary that the choice of base does not matter ((a′), (a″)): for `g` that halts at every positive integer. -/
theorem sync_dicho (hh : g.AllHalt) :
    (g.CondA ↔ g.CondB) ∧ (g.CondB ↔ g.CondC) ∧ (g.CondA ↔ g.CondA') ∧
      (g.CondA ↔ g.CondA'') :=
  g.sync_dicho_strong (g.noNeutral_of_allHalt hh)

end FMap

end Collatz.SyncDicho
