import CollatzProof.Buchi.R3.F56.UF
import CollatzProof.Buchi.R3.F56.UA

/-!
# `thm3_stmt`: the estimate of outer segments and the copy for base $2^e$

Proves `thm3_stmt`.

Route of proof:
1. The estimate of outer segments `out_interval_bound`: the sequence `T^j y mod 2^c` of points outside `D` is a walk in the outer graph (`f56h_walk`),
   and its number of odd steps is `Drift2.q` (`f56h_oddCount`). Applying `W1i` (proved in `UF.lean`) to windows of length `L0` (`2 K0 a^L0 ≤ b^L0`)
   gives "`2 T^L0 v ≤ v + 2^L0` over `L0` steps" (`f56h_block`), and induction gives `T^m y ≤ K0 (y + 2^(L0+1))` (`f56h_core`).
   No geometric series is used.
2. `thm3_stmt`: copies of `key_acc`, `long_orbit_acc`, `exc_step_acc`, `core_pow2` of `AutoWFAcc`, with the places using `D ⊇ odd numbers`
   (`excT`, `bound_from_gap`, `exists_D`, the final `2^a - 1`) replaced by the estimate of outer segments, (H$_D$), and `lemmaR` (proved in `UA.lean`).
   The excursion bound Exc is kept at all points of the orbit (a stronger form than Exc$^D$ of the written proof; the induction step goes through unchanged).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F56

open Collatz.Buchi AutoWF AutoWF2e

/-! ### The estimate of outer segments -/

/-- `T n mod 2^(c-1)` is determined by `n mod 2^c` (`c ≥ 1`). -/
lemma f56h_T_mod {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    T n % 2 ^ (c - 1) = T (n % 2 ^ c) % 2 ^ (c - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hn : n = n % 2 ^ (d + 1) + 2 * (2 ^ d * (n / 2 ^ (d + 1))) := by
    have := (Nat.mod_add_div n (2 ^ (d + 1))).symm
    rw [pow_succ] at this ⊢
    rw [show 2 * (2 ^ d * (n / (2 ^ d * 2))) = 2 ^ d * 2 * (n / (2 ^ d * 2)) by ring]
    exact this
  set n0 := n % 2 ^ (d + 1)
  set m := n / 2 ^ (d + 1)
  have key : ∃ t, T n = T n0 + 2 ^ d * t := by
    unfold T
    by_cases h : n0 % 2 = 0
    · refine ⟨m, ?_⟩
      generalize 2 ^ d * m = Q at hn ⊢
      split_ifs <;> omega
    · refine ⟨3 * m, ?_⟩
      rw [show 2 ^ d * (3 * m) = 3 * (2 ^ d * m) by ring]
      generalize 2 ^ d * m = Q at hn ⊢
      split_ifs <;> omega
  obtain ⟨t, ht⟩ := key
  rw [ht, Nat.add_mul_mod_self_left]

/-- The sequence `T^j y mod 2^c` (`j ≤ m`) of points staying outside `D` is a walk of length `m` in the outer graph. -/
lemma f56h_walk {D : Set ℕ} {c : ℕ} (hc : 1 ≤ c) (hper : ClassUnion D c) (y m : ℕ)
    (hout : ∀ j, j ≤ m → T^[j] y ∉ D) : OutWalk D c m (fun j => T^[j] y % 2 ^ c) := by
  intro i hi
  refine ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity), ?_, ?_, ?_⟩
  · intro h; exact hout i hi.le ((hper _).mpr h)
  · intro h; exact hout (i + 1) hi ((hper _).mpr h)
  · show T (T^[i] y % 2 ^ c) % 2 ^ (c - 1) = T^[i + 1] y % 2 ^ c % 2 ^ (c - 1)
    rw [← f56h_T_mod hc, Function.iterate_succ_apply',
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]

/-- The number of odd steps of the walk is `Drift2.q`. -/
lemma f56h_oddCount {c : ℕ} (hc : 1 ≤ c) (y : ℕ) :
    ∀ m, oddCount m (fun j => T^[j] y % 2 ^ c) = Drift2.q (y : ℤ) 1 m := by
  intro m
  induction m with
  | zero => simp [oddCount, Drift2.q]
  | succ m ih =>
    have h1 : oddCount (m + 1) (fun j => T^[j] y % 2 ^ c) =
        oddCount m (fun j => T^[j] y % 2 ^ c) + if T^[m] y % 2 ^ c % 2 = 1 then 1 else 0 := by
      unfold oddCount
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]
    rw [h1, ih]
    show _ = Drift2.q (y : ℤ) 1 m + if Drift2.odd (y : ℤ) 1 m then 1 else 0
    have h2 : T^[m] y % 2 ^ c % 2 = T^[m] y % 2 :=
      Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
    have h3 : Drift2.odd (y : ℤ) 1 m ↔ T^[m] y % 2 = 1 := by
      unfold Drift2.odd
      rw [Drift2.num_nat]
      omega
    rw [h2]
    by_cases h : T^[m] y % 2 = 1
    · simp only [h, h3.mpr h, ↓reduceIte]
    · have h' : ¬ Drift2.odd (y : ℤ) 1 m := fun h' => h (h3.mp h')
      simp only [h, h', ↓reduceIte]

/-- The upper bound `2^m T^m y ≤ 3^q (y + 2^m)` from the identity. -/
lemma f56h_ident (y m : ℕ) : 2 ^ m * T^[m] y ≤ 3 ^ Drift2.q (y : ℤ) 1 m * (y + 2 ^ m) := by
  have hid := Drift2.identity (y : ℤ) 1 (by norm_num) m
  rw [Drift2.num_nat] at hid
  have hS := Drift2.S_le (y : ℤ) 1 m
  have heq : 2 ^ m * T^[m] y = 3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m := by
    have : ((2 ^ m * T^[m] y : ℕ) : ℤ) =
        ((3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  rw [heq, mul_add]
  omega

/-- `a^L (a + L) ≤ a (a+1)^L` (the integer form of Bernoulli). -/
lemma f56h_bern (a : ℕ) : ∀ L, a ^ L * (a + L) ≤ a * (a + 1) ^ L := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    calc a ^ (L + 1) * (a + (L + 1)) = a ^ L * (a * (a + L + 1)) := by ring
      _ ≤ a ^ L * ((a + 1) * (a + L)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (a + 1) * (a ^ L * (a + L)) := by ring
      _ ≤ (a + 1) * (a * (a + 1) ^ L) := Nat.mul_le_mul_left _ ih
      _ = a * (a + 1) ^ (L + 1) := by ring

/-- If `a < b`, there is `L ≥ 1` with `K a^L ≤ b^L`. -/
lemma f56h_exists_L (K a b : ℕ) (hab : a < b) : ∃ L, 1 ≤ L ∧ K * a ^ L ≤ b ^ L := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨1, le_rfl, by simp⟩
  · refine ⟨K * a + 1, by omega, ?_⟩
    have h1 := f56h_bern a (K * a + 1)
    have h2 : a * (K * a ^ (K * a + 1)) ≤ a * (a + 1) ^ (K * a + 1) := by
      calc a * (K * a ^ (K * a + 1)) ≤ a ^ (K * a + 1) * (a + (K * a + 1)) := by
            rw [show a ^ (K * a + 1) * (a + (K * a + 1)) =
              a * (K * a ^ (K * a + 1)) + a ^ (K * a + 1) * (a + 1) by ring]
            exact Nat.le_add_right _ _
        _ ≤ a * (a + 1) ^ (K * a + 1) := h1
    have h3 := Nat.le_of_mul_le_mul_left h2 ha
    exact h3.trans (Nat.pow_le_pow_left (by omega) _)

/-- Halving plus a constant over a window of length `L0`: `2 T^L0 v ≤ v + 2^L0`. -/
lemma f56h_block {D : Set ℕ} {c : ℕ} (hc : 1 ≤ c) (hper : ClassUnion D c) {K0 a b L0 : ℕ}
    (hW : ∀ L p, OutWalk D c L p → 3 ^ oddCount L p * b ^ L ≤ K0 * 2 ^ L * a ^ L)
    (hL0 : 2 * K0 * a ^ L0 ≤ b ^ L0) (hb : 1 ≤ b) (v : ℕ)
    (hout : ∀ j, j ≤ L0 → T^[j] v ∉ D) : 2 * T^[L0] v ≤ v + 2 ^ L0 := by
  have hw := hW L0 _ (f56h_walk hc hper v L0 hout)
  rw [f56h_oddCount hc v L0] at hw
  set q := Drift2.q (v : ℤ) 1 L0
  have hbp : 0 < b ^ L0 := by positivity
  have h1 : (2 * 3 ^ q) * b ^ L0 ≤ 2 ^ L0 * b ^ L0 := by
    calc (2 * 3 ^ q) * b ^ L0 = 2 * (3 ^ q * b ^ L0) := by ring
      _ ≤ 2 * (K0 * 2 ^ L0 * a ^ L0) := Nat.mul_le_mul_left _ hw
      _ = 2 ^ L0 * (2 * K0 * a ^ L0) := by ring
      _ ≤ 2 ^ L0 * b ^ L0 := Nat.mul_le_mul_left _ hL0
  have h2 : 2 * 3 ^ q ≤ 2 ^ L0 := Nat.le_of_mul_le_mul_right h1 hbp
  have h3 := f56h_ident v L0
  have h4 : 2 ^ L0 * (2 * T^[L0] v) ≤ 2 ^ L0 * (v + 2 ^ L0) := by
    calc 2 ^ L0 * (2 * T^[L0] v) = 2 * (2 ^ L0 * T^[L0] v) := by ring
      _ ≤ 2 * (3 ^ q * (v + 2 ^ L0)) := Nat.mul_le_mul_left _ h3
      _ = (2 * 3 ^ q) * (v + 2 ^ L0) := by ring
      _ ≤ 2 ^ L0 * (v + 2 ^ L0) := Nat.mul_le_mul_right _ h2
  exact Nat.le_of_mul_le_mul_left h4 (by positivity)

/-- Short windows: `T^r v ≤ K0 (v + 2^r)`. -/
lemma f56h_short {D : Set ℕ} {c : ℕ} (hc : 1 ≤ c) (hper : ClassUnion D c) {K0 a b : ℕ}
    (hW : ∀ L p, OutWalk D c L p → 3 ^ oddCount L p * b ^ L ≤ K0 * 2 ^ L * a ^ L)
    (hab : a < b) (v r : ℕ) (hout : ∀ j, j ≤ r → T^[j] v ∉ D) :
    T^[r] v ≤ K0 * (v + 2 ^ r) := by
  have hw := hW r _ (f56h_walk hc hper v r hout)
  rw [f56h_oddCount hc v r] at hw
  set q := Drift2.q (v : ℤ) 1 r
  have hbp : 0 < b ^ r := by have : 0 < b := by omega
                             positivity
  have h1 : 3 ^ q * b ^ r ≤ (K0 * 2 ^ r) * b ^ r := by
    calc 3 ^ q * b ^ r ≤ K0 * 2 ^ r * a ^ r := hw
      _ ≤ K0 * 2 ^ r * b ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab.le _)
  have h2 : 3 ^ q ≤ K0 * 2 ^ r := Nat.le_of_mul_le_mul_right h1 hbp
  have h3 := f56h_ident v r
  have h4 : 2 ^ r * T^[r] v ≤ 2 ^ r * (K0 * (v + 2 ^ r)) := by
    calc 2 ^ r * T^[r] v ≤ 3 ^ q * (v + 2 ^ r) := h3
      _ ≤ (K0 * 2 ^ r) * (v + 2 ^ r) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ r * (K0 * (v + 2 ^ r)) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by positivity)

/-- On a segment staying outside `D` (times `0..m`), the values are at most `K0 (y + 2^(L0+1))`. -/
lemma f56h_core {D : Set ℕ} {c : ℕ} (hc : 1 ≤ c) (hper : ClassUnion D c) {K0 a b L0 : ℕ}
    (hW : ∀ L p, OutWalk D c L p → 3 ^ oddCount L p * b ^ L ≤ K0 * 2 ^ L * a ^ L)
    (hab : a < b) (hL0 : 2 * K0 * a ^ L0 ≤ b ^ L0) (hL1 : 1 ≤ L0) (y m : ℕ)
    (hout : ∀ j, j ≤ m → T^[j] y ∉ D) : T^[m] y ≤ K0 * (y + 2 * 2 ^ L0) := by
  have hblk : ∀ n, n * L0 ≤ m → T^[n * L0] y ≤ y + 2 ^ L0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hn' : n * L0 ≤ m := by nlinarith
      have h1 := ih hn'
      have h2 := f56h_block hc hper hW hL0 (by omega) (T^[n * L0] y) (fun j hj => by
        rw [← Function.iterate_add_apply]
        exact hout _ (by nlinarith))
      rw [← Function.iterate_add_apply, show L0 + n * L0 = (n + 1) * L0 by ring] at h2
      omega
  set n := m / L0
  set r := m % L0
  have hm : m = r + n * L0 := by rw [mul_comm]; exact (Nat.mod_add_div m L0).symm
  have hnm : n * L0 ≤ m := Nat.div_mul_le_self m L0
  have hr : r < L0 := Nat.mod_lt _ (by omega)
  have h1 := hblk n hnm
  have h2 := f56h_short hc hper hW hab (T^[n * L0] y) r (fun j hj => by
    rw [← Function.iterate_add_apply]
    exact hout _ (by omega))
  rw [← Function.iterate_add_apply, ← hm] at h2
  have h3 : 2 ^ r ≤ 2 ^ L0 := Nat.pow_le_pow_right (by norm_num) hr.le
  calc T^[m] y ≤ K0 * (T^[n * L0] y + 2 ^ r) := h2
    _ ≤ K0 * (y + 2 * 2 ^ L0) := Nat.mul_le_mul_left _ (by omega)

/-- **The estimate of outer segments `K0'`** (for `thm3_stmt`; replaces `excT` and `bound_from_gap`): for type T1, the orbit on a segment staying outside `D`
is bounded by a constant multiple of the starting point. -/
theorem out_interval_bound {D : Set ℕ} {c : ℕ} (hc : 1 ≤ c) (hper : ClassUnion D c)
    (h1 : TypeT1 D c) :
    ∃ K, ∀ z w, (∀ i, 1 ≤ i → i < w → T^[i] z ∉ D) → ∀ i, i ≤ w → T^[i] z ≤ K * (z + 1) := by
  obtain ⟨K0, a, b, hK0, hab, hW⟩ := W1i h1
  obtain ⟨L0, hL1, hL0⟩ := f56h_exists_L (2 * K0) a b hab
  set E := K0 * (2 + 2 * (2 * 2 ^ L0)) with hE
  refine ⟨2 * E + 2, fun z w hout i hi => ?_⟩
  -- The points at times `1..i'` (`i' < w`): from `y = T z`
  have hmid : ∀ i', 1 ≤ i' → i' < w → T^[i'] z ≤ E * (z + 1) := by
    intro i' hi1 hi2
    have h := f56h_core hc hper hW hab hL0 hL1 (T z) (i' - 1) (fun j hj => by
      rw [← Function.iterate_succ_apply]
      exact hout (j + 1) (by omega) (by omega))
    rw [← Function.iterate_succ_apply, show (i' - 1).succ = i' by omega] at h
    have hTz := AutoWFAccAux.T_le_two_mul_add_one z
    calc T^[i'] z ≤ K0 * (T z + 2 * 2 ^ L0) := h
      _ ≤ K0 * ((2 + 2 * (2 * 2 ^ L0)) * (z + 1)) := Nat.mul_le_mul_left _ (by
          generalize 2 ^ L0 = X; nlinarith [Nat.zero_le (X * z)])
      _ = E * (z + 1) := by rw [hE]; ring
  have hz1 : z ≤ (2 * E + 2) * (z + 1) := by nlinarith
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simpa using hz1
  rcases Nat.lt_or_ge i w with hiw | hiw
  · have := hmid i hipos hiw
    calc T^[i] z ≤ E * (z + 1) := this
      _ ≤ (2 * E + 2) * (z + 1) := Nat.mul_le_mul_right _ (by omega)
  · have hiw' : i = w := le_antisymm hi hiw
    have e : T^[i] z = T (T^[i - 1] z) := by
      rw [← Function.iterate_succ_apply' T (i - 1) z, show (i - 1).succ = i by omega]
    rw [e]
    have hT := AutoWFAccAux.T_le_two_mul_add_one (T^[i - 1] z)
    rcases Nat.eq_zero_or_pos (i - 1) with h0 | hpos
    · rw [h0, Function.iterate_zero_apply] at hT ⊢
      nlinarith
    · have := hmid (i - 1) hpos (by omega)
      nlinarith

/-! ### Base `2^e`: `f56h_key`, the orbit of a long element (`f56h_long_orbit`), and `f56h_exc_step` under the estimate of outer segments (copies from `AutoWFAcc`) -/

/-- The T1 version of the observation of step 3 (replaces `excT`): if the excursion is at most `C` at all `D`-points above 2 of the orbit of `y`,
then the excursion is at most `K + C (K + 1) + 2` at all points of the orbit (up to the first `D`-time, by the estimate of outer segments). -/
lemma f56h_excT {D : Set ℕ} {K : ℕ}
    (hK : ∀ z w, (∀ i, 1 ≤ i → i < w → T^[i] z ∉ D) → ∀ i, i ≤ w → T^[i] z ≤ K * (z + 1))
    (C y : ℕ)
    (h : ∀ s, T^[s] y ∈ D → 2 < T^[s] y → ∀ i, T^[i] (T^[s] y) ≤ C * (T^[s] y + 1)) :
    ∀ i, T^[i] y ≤ (K + C * (K + 1) + 2) * (y + 1) := by
  classical
  intro i
  have hKle : K * (y + 1) ≤ (K + C * (K + 1) + 2) * (y + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  by_cases hex : ∃ u, T^[u] y ∈ D
  · have huD : T^[Nat.find hex] y ∈ D := Nat.find_spec hex
    have hle : ∀ i', i' ≤ Nat.find hex → T^[i'] y ≤ K * (y + 1) :=
      hK y (Nat.find hex) (fun i' _ h2 => Nat.find_min hex h2)
    by_cases hiu : i ≤ Nat.find hex
    · exact (hle i hiu).trans hKle
    · have ei : T^[i] y = T^[i - Nat.find hex] (T^[Nat.find hex] y) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      have hv := hle (Nat.find hex) le_rfl
      rw [ei]
      by_cases hv2 : T^[Nat.find hex] y ≤ 2
      · have := iter_small _ hv2 (i - Nat.find hex)
        have : 2 ≤ (K + C * (K + 1) + 2) * (y + 1) := by nlinarith
        omega
      · push Not at hv2
        have h1 := h _ huD hv2 (i - Nat.find hex)
        calc T^[i - Nat.find hex] (T^[Nat.find hex] y) ≤ C * (T^[Nat.find hex] y + 1) := h1
          _ ≤ C * (K * (y + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ (K + C * (K + 1) + 2) * (y + 1) := by
              nlinarith [Nat.zero_le (C * y), Nat.zero_le (K * y), Nat.zero_le (C * K * y)]
  · push Not at hex
    exact (hK y i (fun i' _ _ => hex i') i le_rfl).trans hKle

/-- Every orbit is bounded (replaces `orbit_hits` and `orbit_bdd_of_hits`): by well-foundedness and (H$_D$), the `D`-points above 2
are finitely many, and the outer segments between and after them are bounded by the estimate of outer segments. -/
lemma f56h_bdd {D : Set ℕ} {R : ℕ → ℕ → Prop} {K : ℕ} (hwf : WellFounded R) (hH : HD D R)
    (hK : ∀ z w, (∀ i, 1 ≤ i → i < w → T^[i] z ∉ D) → ∀ i, i ≤ w → T^[i] z ≤ K * (z + 1)) :
    ∀ z, ∃ B, ∀ m, T^[m] z ≤ B := by
  classical
  have hD : ∀ w, w ∈ D → ∃ B, ∀ m, T^[m] w ≤ B := by
    intro w
    refine WellFounded.induction hwf (C := fun w => w ∈ D → ∃ B, ∀ m, T^[m] w ≤ B) w ?_
    intro w ih hw
    by_cases hex : ∃ s, 1 ≤ s ∧ T^[s] w ∈ D ∧ 2 < T^[s] w
    · obtain ⟨hj1, hjD, hj2⟩ := Nat.find_spec hex
      have hout : ∀ i, 1 ≤ i → i < Nat.find hex → T^[i] w ∉ D := by
        intro i hi1 hij hiD
        have hnot := Nat.find_min hex hij
        have hle : T^[i] w ≤ 2 := by
          by_contra hcon
          exact hnot ⟨hi1, hiD, by omega⟩
        have := iter_small _ hle (Nat.find hex - i)
        rw [← Function.iterate_add_apply, show Nat.find hex - i + i = Nat.find hex by omega] at this
        omega
      obtain ⟨B', hB'⟩ := ih _ (hH w _ hw hj1 hjD hj2) hjD
      refine ⟨K * (w + 1) + B', fun m => ?_⟩
      by_cases hm : m ≤ Nat.find hex
      · have := hK w _ hout m hm; omega
      · have := hB' (m - Nat.find hex)
        rw [← Function.iterate_add_apply, show m - Nat.find hex + Nat.find hex = m by omega] at this
        omega
    · push Not at hex
      refine ⟨K * (w + 1) + 2, fun m => ?_⟩
      obtain ⟨s, hs, hsD, hgap⟩ := AutoWFAccAux.lastD (D := D) w m hw
      have hstep : T^[m] w ≤ K * (T^[s] w + 1) := by
        have e : T^[m] w = T^[m - s] (T^[s] w) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        rw [e]
        exact hK _ (m - s) (fun i hi1 hi2 hiD => by
          rw [← Function.iterate_add_apply] at hiD
          exact hgap (i + s) (by omega) (by omega) hiD) (m - s) le_rfl
      rcases Nat.eq_zero_or_pos s with h0 | hpos
      · rw [h0, Function.iterate_zero_apply] at hstep; omega
      · have h2 := hex s hpos hsD
        have := iter_small _ h2 (m - s)
        rw [← Function.iterate_add_apply, show m - s + s = m by omega] at this
        omega
  intro z
  by_cases hex : ∃ u, T^[u] z ∈ D
  · obtain ⟨B, hB⟩ := hD _ (Nat.find_spec hex)
    refine ⟨K * (z + 1) + B, fun m => ?_⟩
    by_cases hm : m ≤ Nat.find hex
    · have := hK z _ (fun i _ h2 => Nat.find_min hex h2) m hm; omega
    · have := hB (m - Nat.find hex)
      rw [← Function.iterate_add_apply, show m - Nat.find hex + Nat.find hex = m by omega] at this
      omega
  · push Not at hex
    exact ⟨K * (z + 1), fun m => hK z m (fun i _ _ => hex i) m le_rfl⟩

/-- **`f56h_key`** (a copy of `AutoWFAcc.key_acc`; the only change is how the bound `hB` on the
excursion of the orbits of the family points is obtained: `f56h_excT` and (H$_D$)). -/
theorem f56h_key {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) {D : Set ℕ}
    (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D) (hH : HD D R) {K : ℕ}
    (hK : ∀ z w, (∀ i, 1 ≤ i → i < w → T^[i] z ∉ D) → ∀ i, i ≤ w → T^[i] z ≤ K * (z + 1))
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    3 ^ Drift2.q (y : ℤ) 1 (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1))) <
      (2 ^ e) ^ Fintype.card τ := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  obtain ⟨f, l, p, P, Bv, Cv, hp1, hpc, hl, hCv, hacc, hf1, hval, hlow⟩ :=
    pump_top_val hk N ((hN y x).mpr hy) hlen
  have hfR : ∀ t, R (f t) x := fun t => (hN (f t) x).mp (hacc t)
  have hpow : ∀ n, (2 ^ e) ^ n = 2 ^ (e * n) := fun n => by rw [← pow_mul]
  have hep : 1 ≤ e * p := Nat.mul_pos he hp1
  have hkp : 2 ≤ (2 ^ e) ^ p := by
    rw [hpow]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (e * p) := Nat.pow_le_pow_right (by norm_num) hep
  obtain ⟨bN, hbN⟩ : ∃ bN, (2 ^ e) ^ p - 1 = bN := ⟨_, rfl⟩
  rw [hbN] at hval
  have hbN1 : bN + 1 = (2 ^ e) ^ p := by omega
  have hbodd : bN % 2 = 1 := by
    have : (2 ^ e) ^ p % 2 = 0 := by
      rw [hpow]
      obtain ⟨j, hj⟩ : ∃ j, e * p = j + 1 := ⟨e * p - 1, by omega⟩
      rw [hj, pow_succ]; simp
    omega
  have hbz : (bN : ℤ) % 2 = 1 := by omega
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, Bv + bN * Cv = β₀ := ⟨_, rfl⟩
  rw [hβ₀] at hval
  have hβ : 0 < β₀ := by
    rw [← hβ₀]
    have : 1 ≤ bN := by omega
    have : 1 ≤ bN * Cv := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  set a : ℤ := (bN : ℤ) * P - 2 ^ (e * l) * Bv with ha
  have hfam : ∀ t, (bN : ℤ) * (f t : ℤ) = a + 2 ^ (e * l + e * p * t) * (β₀ : ℤ) := by
    intro t
    have h1 := hval t
    rw [hpow, hpow] at h1
    have h2 : ((bN * f t + 2 ^ (e * l) * Bv : ℕ) : ℤ) =
        ((bN * P + 2 ^ (e * (l + p * t)) * β₀ : ℕ) : ℤ) := by rw [h1]
    push_cast at h2
    rw [ha, show e * l + e * p * t = e * (l + p * t) by ring]
    linarith
  have hlow' : ∀ t, 2 ^ (e * l + e * p * t) ≤ f t := by
    intro t
    have := hlow t
    rwa [hpow, show e * (l + p * t) = e * l + e * p * t by ring] at this
  -- The T1 version of step 3: the excursion is at most `K + C (K + 1) + 2` at every point of the `T`-orbit of a family point
  have hB : ∀ t J, (∀ m < J, 2 < T^[m] (f t)) →
      ∀ i, T^[i] (T^[J] (f t)) ≤ (K + C * (K + 1) + 2) * (T^[J] (f t) + 1) := by
    intro t J _
    refine f56h_excT hK C (T^[J] (f t)) ?_
    intro s hsD hs2
    have e1 : T^[s] (T^[J] (f t)) = T^[s + J] (f t) := (Function.iterate_add_apply T s J _).symm
    rw [e1] at hsD hs2 ⊢
    apply hx
    rcases Nat.eq_zero_or_pos (s + J) with h0 | hpos
    · rw [h0, Function.iterate_zero_apply]; exact hfR t
    · exact htrans _ _ _ (hH (f t) (s + J) (hRD _ _ (hfR t)).1 hpos hsD hs2) (hfR t)
  obtain ⟨Q, hQ3, hQle⟩ :=
    family_bound (K + C * (K + 1) + 2) bN hbodd a β₀ hβ (e * l) (e * p) hep f hfam hlow' hB
  have hqy : ∀ m, m ≤ e * l + e * p * 1 → Drift2.q (f 1 : ℤ) 1 m = Drift2.q a bN m := by
    intro m hm
    rw [← Drift2.q_mul (bN : ℤ) hbz (f 1) m, hfam 1]
    exact Drift2.q_agree _ hbz _ _ _ _ hm
  rw [hf1] at hqy
  have hm : e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)) ≤ e * l + e * p * 1 := by
    have h1 : (Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1) ≤ l := by omega
    have h2 := Nat.mul_le_mul_left e h1
    omega
  rw [hqy _ hm]
  calc 3 ^ Drift2.q a bN (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)))
      ≤ 3 ^ Q := Nat.pow_le_pow_right (by norm_num) (hQle _)
    _ ≤ bN := hQ3
    _ < (2 ^ e) ^ p := by omega
    _ ≤ (2 ^ e) ^ Fintype.card τ := Nat.pow_le_pow_right (by omega) hpc

/-- Bound on the orbit of a long element (a copy of `AutoWFAcc.long_orbit_acc`, with only `key_acc` replaced by `f56h_key`). -/
theorem f56h_long_orbit {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) {D : Set ℕ}
    (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D) (hH : HD D R) {K : ℕ}
    (hK : ∀ z w, (∀ i, 1 ≤ i → i < w → T^[i] z ∉ D) → ∀ i, i ≤ w → T^[i] z ≤ K * (z + 1))
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    ∀ m, T^[m] y ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) + KM := by
  have hkey := f56h_key he hN htrans hRD hH hK C x hx y hy hlen
  obtain ⟨L0, hL0⟩ : ∃ L0, e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)) = L0 :=
    ⟨_, rfl⟩
  rw [hL0] at hkey
  obtain ⟨Q, hQ⟩ : ∃ Q, Drift2.q (y : ℤ) 1 L0 = Q := ⟨_, rfl⟩
  rw [hQ] at hkey
  have hm_le : ∀ m, m ≤ L0 → 2 ^ m * T^[m] y ≤ 3 ^ Q * (y + 2 ^ m) := by
    intro m hm
    have h3 : 3 ^ Drift2.q (y : ℤ) 1 m ≤ 3 ^ Q := by
      rw [← hQ]; exact Nat.pow_le_pow_right (by norm_num) (Drift2.q_mono _ _ hm)
    exact (f56h_ident y m).trans (Nat.mul_le_mul_right _ h3)
  intro m
  by_cases hm : m ≤ L0
  · have h1 := hm_le m hm
    have h2 : y + 2 ^ m ≤ 2 ^ m * (y + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      nlinarith
    have h3 : 2 ^ m * T^[m] y ≤ 2 ^ m * (3 ^ Q * (y + 1)) := by
      calc 2 ^ m * T^[m] y ≤ 3 ^ Q * (y + 2 ^ m) := h1
        _ ≤ 3 ^ Q * (2 ^ m * (y + 1)) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ m * (3 ^ Q * (y + 1)) := by ring
    have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
    have h5 : 3 ^ Q * (y + 1) ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) :=
      Nat.mul_le_mul_right _ hkey.le
    omega
  · have h1 := hm_le L0 le_rfl
    have hy_lt : y < 2 ^ L0 * (2 ^ e) ^ (Fintype.card τ + 1) := by
      have h := Nat.lt_base_pow_length_digits (b := 2 ^ e) (m := y)
        (by have : 2 ≤ 2 ^ e := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
            omega)
      have : (2 ^ e) ^ (Nat.digits (2 ^ e) y).length = 2 ^ L0 * (2 ^ e) ^ (Fintype.card τ + 1) := by
        rw [← hL0, pow_mul, ← pow_add]; congr 1; omega
      omega
    have h2 : 3 ^ Q * (y + 2 ^ L0) < 2 ^ L0 * (3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) := by
      have : y + 2 ^ L0 < 2 ^ L0 * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) := by
        rw [mul_add, mul_one]; omega
      calc 3 ^ Q * (y + 2 ^ L0) < 3 ^ Q * (2 ^ L0 * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) :=
            Nat.mul_lt_mul_of_pos_left this (by positivity)
        _ = 2 ^ L0 * (3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) := by ring
    have h3 : T^[L0] y < 3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
    have h4 : 3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) ≤
        (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) :=
      Nat.mul_le_mul_right _ hkey.le
    have := hKM (T^[L0] y) (by omega) (m - L0)
    rw [← Function.iterate_add_apply, show m - L0 + L0 = m by omega] at this
    omega

/-- **EXC** (a copy of `AutoWFAcc.exc_step_acc`): if the excursions of the elements of the lower set of `x ∈ D` are all
at most `C* = (K + 1) k^(3|τ|+2) + K_M`, then the excursion of `x` is at most `C*`. Between `D`-points the bound is the estimate of outer segments
(replacing `bound_from_gap`; `j0` is the first long `D`-time at or before time `i`, and the preceding `D`-time is short). -/
theorem f56h_exc_step {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) {D : Set ℕ}
    (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D) (hH : HD D R) {K : ℕ}
    (hK : ∀ z w, (∀ i, 1 ≤ i → i < w → T^[i] z ∉ D) → ∀ i, i ≤ w → T^[i] z ≤ K * (z + 1))
    (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (x : ℕ) (hxD : x ∈ D)
    (hx : ∀ z, R z x → ∀ i,
      T^[i] z ≤ ((K + 1) * (2 ^ e) ^ (3 * Fintype.card τ + 2) + KM) * (z + 1)) :
    ∀ i, T^[i] x ≤ ((K + 1) * (2 ^ e) ^ (3 * Fintype.card τ + 2) + KM) * (x + 1) := by
  classical
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hshort : ∀ j, (Nat.digits (2 ^ e) (T^[j] x)).length ≤
      (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 →
      T^[j] x < (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) := by
    intro j hj
    exact lt_of_len_le hk (by omega)
  have hkx : 2 ^ e * x + 1 ≤ 2 ^ e * (x + 1) := by nlinarith
  have hkpow : (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) ≤
      (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by
    have h2 : (2 ^ e) ^ (Fintype.card τ + 1) * 2 ^ e ≤ (2 ^ e) ^ (2 * Fintype.card τ + 2) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1)
        ≤ (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * (x + 1)) := Nat.mul_le_mul_left _ hkx
      _ = ((2 ^ e) ^ (Fintype.card τ + 1) * 2 ^ e) * (x + 1) := by ring
      _ ≤ (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := Nat.mul_le_mul_right _ h2
  -- Upper bound on a point reached from a short `D`-point through an outer segment
  have hgapb : ∀ s i, s ≤ i → (Nat.digits (2 ^ e) (T^[s] x)).length ≤
      (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 →
      (∀ m, s < m → m < i → T^[m] x ∉ D) →
      T^[i] x ≤ K * ((2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1)) := by
    intro s i hsi hs hgap
    have e1 : T^[i] x = T^[i - s] (T^[s] x) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    have h1 := hK (T^[s] x) (i - s) (fun m hm1 hm2 hmD => by
      rw [← Function.iterate_add_apply] at hmD
      exact hgap (m + s) (by omega) (by omega) hmD) (i - s) le_rfl
    have h2 := hshort s hs
    rw [e1]
    calc T^[i - s] (T^[s] x) ≤ K * (T^[s] x + 1) := h1
      _ ≤ K * ((2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
  have hX1 : 1 ≤ (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hX : (2 ^ e) ^ (2 * Fintype.card τ + 2) ≤ (2 ^ e) ^ (3 * Fintype.card τ + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hc : 1 ≤ Fintype.card τ := Fintype.card_pos_iff.mpr ⟨N.start⟩
  intro i
  by_cases hex : ∃ j, j ≤ i ∧ T^[j] x ∈ D ∧
      (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 < (Nat.digits (2 ^ e) (T^[j] x)).length
  · obtain ⟨hj0i, hj0D, hj0long⟩ := Nat.find_spec hex
    obtain ⟨j0, hj0⟩ : ∃ j0, Nat.find hex = j0 := ⟨_, rfl⟩
    rw [hj0] at hj0i hj0D hj0long
    have hmin : ∀ j < j0, T^[j] x ∈ D → (Nat.digits (2 ^ e) (T^[j] x)).length ≤
        (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 := by
      intro j hj hjD
      have := Nat.find_min hex (hj0 ▸ hj)
      by_contra hcon
      exact this ⟨by omega, hjD, by omega⟩
    have hj0pos : 1 ≤ j0 := by
      by_contra h
      have h0 : j0 = 0 := by omega
      rw [h0, Function.iterate_zero_apply] at hj0long
      omega
    have hlong3 : 3 ≤ (Nat.digits (2 ^ e) (T^[j0] x)).length := by omega
    have hgt3 : 2 < T^[j0] x := by
      have hne : T^[j0] x ≠ 0 := by
        intro h0; rw [h0] at hlong3; simp at hlong3
      have h1 := Nat.base_pow_length_digits_le (2 ^ e) (T^[j0] x) (by omega) hne
      have h2 : (2 ^ e) ^ 3 ≤ (2 ^ e) ^ (Nat.digits (2 ^ e) (T^[j0] x)).length :=
        Nat.pow_le_pow_right (by omega) hlong3
      have h3 : (2 ^ e) ^ 3 = 2 ^ e * (2 ^ e * 2 ^ e) := by ring
      have h4 : 4 ≤ 2 ^ e * 2 ^ e := by nlinarith
      have h5 : 2 ^ e * (2 ^ e * 2 ^ e) ≤ 2 ^ e * T^[j0] x := by omega
      have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
      omega
    have hrel : R (T^[j0] x) x := hH x j0 hxD hj0pos hj0D hgt3
    -- The preceding `D`-time is short
    obtain ⟨s, hs, hsD, hgap⟩ := AutoWFAccAux.lastD x (j0 - 1) hxD
    have hstep := hgapb s j0 (by omega) (hmin s (by omega) hsD)
      (fun m h1 h2 => hgap m h1 (by omega))
    have hlo := f56h_long_orbit he hN htrans hRD hH hK _ x hx KM hKM (T^[j0] x) hrel
      (by omega) (i - j0)
    rw [← Function.iterate_add_apply, show i - j0 + j0 = i by omega] at hlo
    have hy1 : T^[j0] x + 1 ≤ (K + 1) * ((2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1)) := by
      nlinarith
    have hfin : (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1) ≤
        (K + 1) * (2 ^ e) ^ (3 * Fintype.card τ + 2) * (x + 1) := by
      calc (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1)
          ≤ (2 ^ e) ^ Fintype.card τ * ((K + 1) * ((2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1))) :=
            Nat.mul_le_mul_left _ hy1
        _ = (K + 1) * ((2 ^ e) ^ Fintype.card τ * (2 ^ e) ^ (2 * Fintype.card τ + 2)) * (x + 1) := by
            ring
        _ = (K + 1) * (2 ^ e) ^ (3 * Fintype.card τ + 2) * (x + 1) := by
            rw [← pow_add, show Fintype.card τ + (2 * Fintype.card τ + 2) =
              3 * Fintype.card τ + 2 by ring]
    have hKMx : KM ≤ KM * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
    calc T^[i] x ≤ (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1) + KM := hlo
      _ ≤ (K + 1) * (2 ^ e) ^ (3 * Fintype.card τ + 2) * (x + 1) + KM * (x + 1) := by omega
      _ = ((K + 1) * (2 ^ e) ^ (3 * Fintype.card τ + 2) + KM) * (x + 1) := by ring
  · -- No long `D`-point at time `i` or earlier: from the last `D`-point, by the estimate of outer segments
    obtain ⟨s, hs, hsD, hgap⟩ := AutoWFAccAux.lastD x i hxD
    have h0 := hgapb s i hs (by
      by_contra hcon
      exact hex ⟨s, hs, hsD, by omega⟩) (fun m h1 h2 => hgap m h1 (by omega))
    calc T^[i] x ≤ K * ((2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1)) := h0
      _ ≤ (K + 1) * ((2 ^ e) ^ (3 * Fintype.card τ + 2) * (x + 1)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hX)
      _ ≤ ((K + 1) * (2 ^ e) ^ (3 * Fintype.card τ + 2) + KM) * (x + 1) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

/-- **The core for base `2^e`** (the form restricted to `R ⊆ D × D`; a copy of `AutoWFAcc.core_pow2`). The final contradiction is the point `P` of the class
of `lemmaR`: `3^κ P ≤ 2^(c+κ) T^(c+κ) P ≤ 2^(c+κ) C* (P + 1) ≤ 2^(c+1) C* 2^κ P < 3^κ P`. -/
theorem f56h_core_pow2 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c d0 : ℕ} (hd0 : d0 < 2 ^ c) (hcls : ∀ n, n % 2 ^ c = d0 → n ∈ D)
    (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D) (hH : HD D R) {K : ℕ}
    (hK : ∀ z w, (∀ i, 1 ≤ i → i < w → T^[i] z ∉ D) → ∀ i, i ≤ w → T^[i] z ≤ K * (z + 1)) :
    False := by
  have hbdd := f56h_bdd hwf hH hK
  obtain ⟨KM, hKM⟩ := AutoWF2eX0.orbit_bdd_upto_of hbdd
    ((2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1))
  have hall : ∀ x, x ∈ D → ∀ i,
      T^[i] x ≤ ((K + 1) * (2 ^ e) ^ (3 * Fintype.card τ + 2) + KM) * (x + 1) := by
    intro x
    refine WellFounded.induction hwf
      (C := fun x => x ∈ D → ∀ i,
        T^[i] x ≤ ((K + 1) * (2 ^ e) ^ (3 * Fintype.card τ + 2) + KM) * (x + 1)) x ?_
    intro x ih hxD
    exact f56h_exc_step he hN htrans hRD hH hK KM hKM x hxD
      (fun z hz => ih z hz (hRD z x hz).1)
  generalize hCs : (K + 1) * (2 ^ e) ^ (3 * Fintype.card τ + 2) + KM = Cs at hall
  obtain ⟨κ, -, hκ⟩ := TopShort.exists_J (2 ^ (c + 1) * Cs)
  obtain ⟨r, hr, -, hrP⟩ := lemmaR c d0 κ hd0
  have hPr : (r + 2 ^ (2 * c + κ)) % 2 ^ (2 * c + κ) = r := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  obtain ⟨hP0, -, hgrow⟩ := hrP _ hPr
  set P := r + 2 ^ (2 * c + κ) with hP
  have hP1 : 1 ≤ P := by
    have := Nat.one_le_two_pow (n := 2 * c + κ); omega
  have h := hall P (hcls P hP0) (c + κ)
  have h1 : 2 ^ (c + κ) * T^[c + κ] P ≤ 2 ^ (c + κ) * (Cs * (2 * P)) :=
    Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ (by omega)))
  have h2 : 2 ^ (c + κ) * (Cs * (2 * P)) = (2 ^ (c + 1) * Cs * 2 ^ κ) * P := by ring
  have h3 : (2 ^ (c + 1) * Cs * 2 ^ κ) * P < 3 ^ κ * P :=
    Nat.mul_lt_mul_of_pos_right hκ (by omega)
  omega

universe u in
/-- The theorem `thm3_stmt`. -/
theorem thm3 : thm3_stmt.{u} := by
  intro τ _ e he R N hN htrans hwf D c hc hper hne h1 hH
  obtain ⟨K, hK⟩ := out_interval_bound hc hper h1
  obtain ⟨n0, hn0⟩ := hne
  have hd0 : n0 % 2 ^ c < 2 ^ c := Nat.mod_lt _ (by positivity)
  have hcls : ∀ n, n % 2 ^ c = n0 % 2 ^ c → n ∈ D := fun n h =>
    (hper n).mpr (h ▸ (hper n0).mp hn0)
  exact f56h_core_pow2 he (AutoWFAccAux.restrict_recognized hN hper)
    (fun _ _ _ h1 h2 => ⟨htrans _ _ _ h1.1 h2.1, h1.2.1, h2.2.2⟩)
    (Subrelation.wf (fun h => h.1) hwf) hd0 hcls (fun _ _ h => h.2)
    (fun z s hz hs hsD h2 => ⟨hH z s hz hs hsD h2, hsD, hz⟩) hK

end Collatz.Buchi.R3.F56
