/-
Implementation of module `U_DRIFT1` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (groups (iii)–(v)).
Proves the declarations without holes. Auxiliary lemmas are in `Collatz.Buchi.R3.R5N.UDRIFT1`.
Ladder times of a periodic level $I(n + t) = I(n) + D$ ($D > 0$), not involving `G`.
Route: the future minimum $M(n) := \min_{l \ge n} I(l)$ (attained in $[n, n + t)$; `exists_min_from`) does not move at times that are not ladder times,
and increases by at most $E$ at ladder times. Splitting $M(k + t) \ge M(k) + D$ into a sum over one period gives $D \le E \cdot \#$.
-/
import CollatzProof.Buchi.R3.R5N.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

/-- A ladder time: $I(l) \ge I(k)$ for $l \ge k$. -/
def IsLadder (I : ℕ → ℤ) (k : ℕ) : Prop := ∀ l, k ≤ l → I k ≤ I l

namespace UDRIFT1

/-- The future minimum is attained in $[n, n + t)$ ($t \ge 1$, $D > 0$). -/
theorem exists_min_from (I : ℕ → ℤ) (t : ℕ) (ht : 1 ≤ t) (D : ℤ) (hD : 0 < D)
    (hper : ∀ n, I (n + t) = I n + D) (n : ℕ) :
    ∃ j, n ≤ j ∧ j < n + t ∧ ∀ l, n ≤ l → I j ≤ I l := by
  obtain ⟨j, hj, hmin⟩ :=
    Finset.exists_min_image (Finset.Ico n (n + t)) I ⟨n, Finset.mem_Ico.mpr ⟨le_refl n, by omega⟩⟩
  rw [Finset.mem_Ico] at hj
  refine ⟨j, hj.1, hj.2, ?_⟩
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl
    by_cases hlt : l < n + t
    · exact hmin l (Finset.mem_Ico.mpr ⟨hl, hlt⟩)
    · obtain ⟨m, rfl⟩ : ∃ m, l = m + t := ⟨l - t, by omega⟩
      have h2 := ih m (by omega) (by omega)
      rw [hper m]
      linarith

/-- One step of counting over the range $[0, j + 1)$ (with shift $k$). -/
theorem card_filter_range_succ' (P : ℕ → Prop) [DecidablePred P] (k j : ℕ) :
    ((Finset.range (j + 1)).filter (fun i => P (k + i))).card
      = ((Finset.range j).filter (fun i => P (k + i))).card + if P (k + j) then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

/-- The number of elements of a set in the window $[k, k + t)$ equals the count over the shifted range. -/
theorem ncard_window (P : ℕ → Prop) [DecidablePred P] (k t : ℕ) :
    ({j | k ≤ j ∧ j < k + t ∧ P j} : Set ℕ).ncard
      = ((Finset.range t).filter (fun i => P (k + i))).card := by
  have hset : ({j | k ≤ j ∧ j < k + t ∧ P j} : Set ℕ)
      = (fun i => k + i) '' ↑((Finset.range t).filter (fun i => P (k + i))) := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨j - k, ⟨by omega, ?_⟩, by omega⟩
      rwa [Nat.add_sub_cancel' h1]
    · rintro ⟨i, ⟨hi, hP⟩, rfl⟩
      exact ⟨by omega, by omega, hP⟩
  rw [hset, Set.ncard_image_of_injective _ (add_right_injective k), Set.ncard_coe_finset]

end UDRIFT1

theorem ladder_add_period (I : ℕ → ℤ) (t : ℕ) (D : ℤ) (hD : 0 < D) (hper : ∀ n, I (n + t) = I n + D) (k : ℕ) :
    IsLadder I (k + t) ↔ IsLadder I k := by
  constructor
  · intro h l hl
    have := h (l + t) (by omega)
    rw [hper k, hper l] at this
    linarith
  · intro h l hl
    obtain ⟨m, rfl⟩ : ∃ m, l = m + t := ⟨l - t, by omega⟩
    have := h m (by omega)
    rw [hper k, hper m]
    linarith

theorem exists_ladder_lt (I : ℕ → ℤ) (t : ℕ) (ht : 1 ≤ t) (D : ℤ) (hD : 0 < D)
    (hper : ∀ n, I (n + t) = I n + D) : ∃ k < t, IsLadder I k := by
  obtain ⟨j, -, hj, hmin⟩ := UDRIFT1.exists_min_from I t ht D hD hper 0
  exact ⟨j, by omega, fun l _ => hmin l (Nat.zero_le l)⟩

/-- The number of ladder times in one period: if the increments are at most $E$, then $D \le E \cdot \#$. -/
theorem ladder_count (I : ℕ → ℤ) (t : ℕ) (ht : 1 ≤ t) (D : ℤ) (hD : 0 < D) (hper : ∀ n, I (n + t) = I n + D)
    (E : ℕ) (hinc : ∀ n, I (n + 1) ≤ I n + E) (k : ℕ) (hk : IsLadder I k) :
    D ≤ (E : ℤ) * (({j | k ≤ j ∧ j < k + t ∧ IsLadder I j} : Set ℕ).ncard : ℤ) := by
  classical
  choose f hf1 hf2 hf3 using UDRIFT1.exists_min_from I t ht D hD hper
  -- The one-step increment of the future minimum $M(n) = I(f(n))$
  have step : ∀ n, I (f (n + 1)) - I (f n) ≤ (E : ℤ) * (if IsLadder I n then 1 else 0) := by
    intro n
    by_cases hL : IsLadder I n
    · simp only [hL, ↓reduceIte, mul_one]
      have e1 : I n ≤ I (f n) := hL (f n) (hf1 n)
      have e2 : I (f (n + 1)) ≤ I (n + 1) := hf3 (n + 1) (n + 1) le_rfl
      have e3 := hinc n
      linarith
    · simp only [hL, ↓reduceIte, mul_zero]
      have hne : f n ≠ n := by
        intro heq
        apply hL
        intro l hl
        have := hf3 n l hl
        rwa [heq] at this
      have e1 : I (f (n + 1)) ≤ I (f n) := hf3 (n + 1) (f n) (by have := hf1 n; omega)
      linarith
  have tele : ∀ j, I (f (k + j)) - I (f k)
      ≤ (E : ℤ) * (((Finset.range j).filter (fun i => IsLadder I (k + i))).card : ℤ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [UDRIFT1.card_filter_range_succ' (IsLadder I) k j]
      have hs := step (k + j)
      rw [show k + (j + 1) = (k + j) + 1 by omega]
      push_cast
      split_ifs at hs ⊢ <;> linarith
  have hDle : D ≤ I (f (k + t)) - I (f k) := by
    obtain ⟨m, hm⟩ : ∃ m, f (k + t) = m + t := ⟨f (k + t) - t, by have := hf1 (k + t); omega⟩
    have := hf3 k m (by have := hf1 (k + t); omega)
    rw [hm, hper m]
    linarith
  rw [UDRIFT1.ncard_window]
  linarith [tele t]

end Collatz.Buchi.R3.R5N
