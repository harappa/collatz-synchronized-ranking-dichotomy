/-
Implementation of module `U_DRIFT2` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (groups (iii)–(v)).
Proves the declarations without holes. Auxiliary lemmas are in `Collatz.Buchi.R3.R5N.UDRIFT2`.
Record times of a periodic level $I(n + t) = I(n) + D$ ($D < 0$), not involving `G`.
Route: the past minimum $m(n) := \min_{l \le n} I(l)$ (`exists_pmin`) does not move if $n + 1$ is not a record, and decreases by at most $K_d$
if it is. Splitting $m(k - 1 + t) \le m(k - 1) + D$ ($k \ge 1$) into a sum over one period gives $-D \le K_d \cdot \#$.
-/
import CollatzProof.Buchi.R3.R5N.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

/-- A record time: $I(k) < I(l)$ for $l < k$. -/
def IsRecord (I : ℕ → ℤ) (k : ℕ) : Prop := ∀ l < k, I k < I l

namespace UDRIFT2

/-- The past minimum is attained in $[0, n]$. -/
theorem exists_pmin (I : ℕ → ℤ) (n : ℕ) : ∃ j, j ≤ n ∧ ∀ l, l ≤ n → I j ≤ I l := by
  obtain ⟨j, hj, hmin⟩ :=
    Finset.exists_min_image (Finset.range (n + 1)) I ⟨n, Finset.mem_range.mpr (by omega)⟩
  exact ⟨j, by rw [Finset.mem_range] at hj; omega,
    fun l hl => hmin l (Finset.mem_range.mpr (by omega))⟩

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

end UDRIFT2

theorem record_add_period (I : ℕ → ℤ) (t : ℕ) (D : ℤ) (hD : D < 0) (hper : ∀ n, I (n + t) = I n + D) (k : ℕ)
    (hk : t ≤ k) : IsRecord I (k + t) ↔ IsRecord I k := by
  constructor
  · intro h l hl
    have := h (l + t) (by omega)
    rw [hper k, hper l] at this
    linarith
  · intro h l hl
    by_cases hlt : t ≤ l
    · obtain ⟨m, rfl⟩ : ∃ m, l = m + t := ⟨l - t, by omega⟩
      have := h m (by omega)
      rw [hper k, hper m]
      linarith
    · have := h l (by omega)
      rw [hper k]
      linarith

theorem exists_record (I : ℕ → ℤ) (t : ℕ) (ht : 1 ≤ t) (D : ℤ) (hD : D < 0)
    (hper : ∀ n, I (n + t) = I n + D) : ∃ k, t ≤ k ∧ k < 2 * t ∧ IsRecord I k := by
  classical
  have hex : ∃ n, n < 2 * t ∧ ∀ i, i < 2 * t → I n ≤ I i := by
    obtain ⟨j, hj, hmin⟩ :=
      Finset.exists_min_image (Finset.range (2 * t)) I ⟨0, Finset.mem_range.mpr (by omega)⟩
    exact ⟨j, Finset.mem_range.mp hj, fun i hi => hmin i (Finset.mem_range.mpr hi)⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, h1, ?_⟩
  · by_contra hlt
    have := h2 (Nat.find hex + t) (by omega)
    rw [hper] at this
    linarith
  · intro l hl
    have hnot := Nat.find_min hex hl
    by_contra hc
    exact hnot ⟨by omega, fun i hi => le_trans (not_lt.mp hc) (h2 i hi)⟩

/-- The number of record times in one period: if the decreases are at most $K_d$, then $-D \le K_d \cdot \#$. -/
theorem record_count (I : ℕ → ℤ) (t : ℕ) (ht : 1 ≤ t) (D : ℤ) (hD : D < 0) (hper : ∀ n, I (n + t) = I n + D)
    (Kd : ℕ) (hdec : ∀ n, I n - Kd ≤ I (n + 1)) (k : ℕ) (hk : t ≤ k) (hrec : IsRecord I k) :
    -D ≤ (Kd : ℤ) * (({j | k ≤ j ∧ j < k + t ∧ IsRecord I j} : Set ℕ).ncard : ℤ) := by
  classical
  choose g hg1 hg2 using UDRIFT2.exists_pmin I
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  -- The one-step decrease of the past minimum $m(n) = I(g(n))$
  have step : ∀ n, I (g n) - I (g (n + 1)) ≤ (Kd : ℤ) * (if IsRecord I (n + 1) then 1 else 0) := by
    intro n
    by_cases hR : IsRecord I (n + 1)
    · simp only [hR, ↓reduceIte, mul_one]
      have e1 : I (g n) ≤ I n := hg2 n n le_rfl
      have e2 : I (n + 1) ≤ I (g (n + 1)) := by
        rcases Nat.lt_or_ge (g (n + 1)) (n + 1) with h | h
        · exact le_of_lt (hR _ h)
        · have : g (n + 1) = n + 1 := le_antisymm (hg1 _) h
          rw [this]
      have e3 := hdec n
      linarith
    · simp only [hR, ↓reduceIte, mul_zero]
      have hex : ∃ l, l < n + 1 ∧ I l ≤ I (n + 1) := by
        by_contra hc
        exact hR (fun l hl => not_le.mp (fun hle => hc ⟨l, hl, hle⟩))
      obtain ⟨l, hl, hle⟩ := hex
      have : I (g n) ≤ I (g (n + 1)) := by
        rcases Nat.lt_or_ge (g (n + 1)) (n + 1) with h | h
        · exact hg2 n _ (by omega)
        · have : g (n + 1) = n + 1 := le_antisymm (hg1 _) h
          rw [this]
          linarith [hg2 n l (by omega)]
      linarith
  have tele : ∀ j, I (g k') - I (g (k' + j))
      ≤ (Kd : ℤ) * (((Finset.range j).filter (fun i => IsRecord I (k' + 1 + i))).card : ℤ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [UDRIFT2.card_filter_range_succ' (IsRecord I) (k' + 1) j]
      have hs : I (g (k' + j)) - I (g (k' + j + 1))
          ≤ (Kd : ℤ) * (if IsRecord I (k' + 1 + j) then 1 else 0) := by
        have := step (k' + j)
        rwa [show k' + 1 + j = k' + j + 1 by omega]
      rw [show k' + (j + 1) = (k' + j) + 1 by omega]
      push_cast
      split_ifs at hs ⊢ <;> linarith
  have hDle : I (g (k' + t)) ≤ I (g k') + D := by
    have := hg2 (k' + t) (g k' + t) (by have := hg1 k'; omega)
    rw [hper] at this
    exact this
  rw [UDRIFT2.ncard_window]
  linarith [tele t]

end Collatz.Buchi.R3.R5N
