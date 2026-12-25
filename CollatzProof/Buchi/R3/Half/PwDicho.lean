-- Namespace: Collatz.Buchi.R3.Half.
import CollatzProof.Buchi.R3.Z01b.U_RES
import CollatzProof.Buchi.R3.F28b.Statements

/-!
# The `⌊n/2⌋` versions of two statements

* The proposition `Z01b.pw_stmt`: give `pw_for f` with the map `f` as an argument, check `pw_stmt ↔ pw_for T` by `Iff.rfl`, and
  prove `pw_for f` for **every** `f` (the proof uses only `Z01b.res` and no property of `f`).
* The first half of part (a) of the theorem `F28b.dichoA_stmt`: give `dichoA_for f`, with `T` replaced by `f` in `FirstLong`, `IsChain`, `RunBounded`,
  check `dichoA_stmt ↔ dichoA_for T` by `Iff.rfl`, and prove it at `f = ⌊n/2⌋` (vacuously true:
  for `D ≥ 8` there are no `D`-long points, so there is no chain of length at least 1).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Half.PwDicho

open Collatz.Buchi Collatz.Buchi.R3 Collatz.Buchi.R3.Z01 Collatz.Buchi.R3.Z01b

universe u v

/-! ## The proposition `pw_stmt` (for every map) -/

section PW
variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

def setAf [Preorder (RunVal Γ)] (f : ℕ → ℕ) (M : LTrans Q Γ) (U : Set (RunVal Γ)) : Set ℕ :=
  {m | 1 ≤ m ∧ ¬ DMle (restr U (F M false (f m))) (restr U (F M false m))}

def setBf (f : ℕ → ℕ) (M : LTrans Q Γ) (U : Set (RunVal Γ)) (v : RunVal Γ) : Set ℕ :=
  {m | 1 ≤ m ∧ restr U (F M false (f m)) = restr U (F M false m) ∧
    (F M false m).count v < (F M false (f m)).count v}

end PW

def DescEveryF (f : ℕ → ℕ) (R : ℕ → ℕ → Prop) (X0 : ℕ) : Prop := ∀ n, X0 < n → R (f n) n

def pw_for.{w₁, w₂} (f : ℕ → ℕ) : Prop :=
  ∀ {Q : Type w₁} {Γ : Type w₂} [DecidableEq Γ] (M : LTrans Q Γ) [Preorder (RunVal Γ)]
    (U : Set (RunVal Γ)) (v : RunVal Γ),
    UpClosed (Vals M) U → (∀ y, y ∈ Vals M → y ∉ U → ¬ v < y) →
    ((setAf f M U).Infinite ∨ (setBf f M U v).Infinite) →
      (∀ X0 : ℕ, ∃ m, X0 < m ∧ ¬ DMle (F M false (f m)) (F M false m)) ∧
      ∀ R : ℕ → ℕ → Prop, CondC M false R → ∀ X0 : ℕ, ¬ DescEveryF f R X0

example : pw_stmt.{u, v} ↔ pw_for.{u, v} T := Iff.rfl

/-- `pw_stmt` does not depend on the map: the proof (`pw` in `U_RES.lean`) is transferred from `T` to an arbitrary `f`. -/
theorem pw_for_all (f : ℕ → ℕ) : pw_for.{u, v} f := by
  intro Q Γ _ M _ U v hU hv hinf
  have hsupp : ∀ n x, x ∈ F M false n → x ∈ Vals M := fun n x hx => ⟨n, hx⟩
  have key : ∀ m, m ∈ setAf f M U ∪ setBf f M U v → ¬ DMle (F M false (f m)) (F M false m) := by
    intro m hm hle
    have hr := res (Vals M) U (F M false (f m)) (F M false m) hU (hsupp m) hle
    rcases hm with ⟨-, hA⟩ | ⟨-, hEq, hB⟩
    · exact hA hr.1
    · exact absurd (hr.2 hEq v hv) (not_le.mpr hB)
  have hS : (setAf f M U ∪ setBf f M U v).Infinite := by
    rcases hinf with h | h
    · exact h.mono Set.subset_union_left
    · exact h.mono Set.subset_union_right
  have first : ∀ X0 : ℕ, ∃ m, X0 < m ∧ ¬ DMle (F M false (f m)) (F M false m) := by
    intro X0
    obtain ⟨m, hm, hX⟩ := hS.exists_gt X0
    exact ⟨m, hX, key m hm⟩
  refine ⟨first, fun R hC X0 hD => ?_⟩
  obtain ⟨m, hX, hnot⟩ := first X0
  exact hnot (hC _ _ (hD m hX))

theorem pw_half : pw_for.{u, v} (· / 2) := pw_for_all _

/-! ## The first half of part (a) of `F28b.dichoA_stmt` (vacuously true at `⌊n/2⌋`) -/

def FirstLongF (f : ℕ → ℕ) (D y x : ℕ) : Prop :=
  ∃ j, y = f^[j] x ∧ D * (x + 1) ≤ f^[j] x ∧ ∀ i, i < j → f^[i] x < D * (x + 1)

def IsChainF (f : ℕ → ℕ) (D x t : ℕ) (y : ℕ → ℕ) : Prop :=
  y 0 = x ∧ ∀ k, k < t → FirstLongF f D (y (k + 1)) (y k)

def RunBoundedF (f : ℕ → ℕ) (D r k0 : ℕ) (G : ℕ → ℕ → Prop) : Prop :=
  1 ≤ r ∧ 1 ≤ k0 ∧ ∀ (x k : ℕ) (y : ℕ → ℕ), k0 ≤ k → IsChainF f D x (k + r) y →
    ¬ ∀ j, k ≤ j → j ≤ k + r → G (y j) x

def dichoA_for (f : ℕ → ℕ) : Prop :=
  ∀ (Λ : Finset ℕ), (∀ lam ∈ Λ, lam % 2 = 1) → ∀ D : ℕ, 8 ≤ D → ∀ b : ℝ, 0 < b →
    ¬ F28b.HasCycle D Λ → ∃ k0 : ℕ, RunBoundedF f D (max 1 Λ.card) k0 (F28b.RLam Λ b)

example : F28b.dichoA_stmt ↔ dichoA_for T := Iff.rfl

lemma half_iter_le (j x : ℕ) : (fun n : ℕ => n / 2)^[j] x ≤ x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (Nat.div_le_self _ _)

lemma not_firstLong_half {D y x : ℕ} (hD : 1 ≤ D) : ¬ FirstLongF (· / 2) D y x := by
  rintro ⟨j, -, hle, -⟩
  have := half_iter_le j x
  nlinarith

theorem dichoA_half : dichoA_for (· / 2) := by
  intro Λ _ D hD b _ _
  refine ⟨1, le_max_left _ _, le_rfl, fun x k y _ hch _ => ?_⟩
  have hpos : 0 < k + max 1 Λ.card := by have := le_max_left 1 Λ.card; omega
  exact not_firstLong_half (by omega) (hch.2 0 hpos)

/-- A check of the contrast: at `⌊n/2⌋`, chains with `D ≥ 1` have length 0 only (the content of `dichoA_half` being vacuous). -/
theorem isChain_half_len_zero {D x t : ℕ} {y : ℕ → ℕ} (hD : 1 ≤ D) (h : IsChainF (· / 2) D x t y) :
    t = 0 := by
  by_contra ht
  exact not_firstLong_half hD (h.2 0 (Nat.pos_of_ne_zero ht))

end Collatz.Buchi.R3.Half.PwDicho
