/-
Module `U_U0` of H5. Its lemmas are proved without `sorry`.
Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H5.U0`.
Written proof: identity (1), `sw_plus` and the parity lemma (Terras), the width, preimages (step 6), and the counting in step 1.
-/
import CollatzProof.Buchi.R3.H5.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.H5

open Collatz.Buchi Collatz.Buchi.TopShort

namespace U0

/-- One step: `T (y + 2 * v) = T y + 3 ^ [y odd] * v`. -/
lemma T_add_two_mul (y v : ℕ) :
    T (y + 2 * v) = T y + (if y % 2 = 1 then 3 else 1) * v := by
  unfold T
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · have h' : (y + 2 * v) % 2 = 0 := by omega
    simp only [h, h', ite_true, show ¬ (0 = 1) from by decide, ite_false]
    omega
  · have h' : (y + 2 * v) % 2 = 1 := by omega
    simp only [h, h', show ¬ (1 = 0) from by decide, ite_false, ite_true]
    omega

lemma sig_succ (t y : ℕ) : sig (t + 1) y = (if y % 2 = 1 then 1 else 0) + sig t (T y) := by
  unfold sig
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  exact add_comm _ _

lemma sig_succ_right (t y : ℕ) :
    sig (t + 1) y = sig t y + (if T^[t] y % 2 = 1 then 1 else 0) := by
  unfold sig
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

end U0

open U0

/-- Identity (1) (natural-number form). -/
lemma iter_add (t y u : ℕ) : T^[t] (y + 2 ^ t * u) = T^[t] y + 3 ^ sig t y * u := by
  induction t generalizing y u with
  | zero => simp [sig]
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, sig_succ,
      show y + 2 ^ (t + 1) * u = y + 2 * (2 ^ t * u) by ring, T_add_two_mul]
    rw [show (if y % 2 = 1 then 3 else 1) * (2 ^ t * u) = 2 ^ t * ((if y % 2 = 1 then 3 else 1) * u) by ring,
      ih]
    split_ifs <;> ring

/-- Parities agree: for `i < t`, `T^[i] (y + 2^t u)` and `T^[i] y` have the same parity. -/
lemma U0.parity_agree {t i : ℕ} (hi : i < t) (y u : ℕ) :
    T^[i] (y + 2 ^ t * u) % 2 = T^[i] y % 2 := by
  have h : y + 2 ^ t * u = y + 2 ^ i * (2 ^ (t - i) * u) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi.le]
  rw [h, iter_add]
  obtain ⟨d, hd⟩ : ∃ d, t - i = d + 1 := ⟨t - i - 1, by omega⟩
  rw [hd, pow_succ]
  have : 3 ^ sig i y * (2 ^ d * 2 * u) = 2 * (3 ^ sig i y * 2 ^ d * u) := by ring
  rw [this]; omega

/-- The parity part of (1): the first `t` parities agree. -/
lemma pwL_add (t y u : ℕ) : pwL t (y + 2 ^ t * u) = pwL t y := by
  unfold pwL
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [U0.parity_agree hi]

lemma sig_add_mul (t y u : ℕ) : sig t (y + 2 ^ t * u) = sig t y := by
  unfold sig
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  rw [U0.parity_agree hi]

lemma sig_eq_count (t y : ℕ) : sig t y = (pwL t y).count true := by
  induction t with
  | zero => simp [sig, pwL]
  | succ t ih =>
    rw [sig_succ_right, ih]
    unfold pwL
    rw [List.range_succ, List.map_append, List.count_append]
    split_ifs with h <;> simp [h]

lemma sig_add (s t y : ℕ) : sig (s + t) y = sig s y + sig t (T^[s] y) := by
  unfold sig
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm s i, Function.iterate_add_apply]

lemma sig_le (t y : ℕ) : sig t y ≤ t := by
  unfold sig
  exact (Finset.card_filter_le _ _).trans (Finset.card_range t).le

lemma sig_mono {s t : ℕ} (h : s ≤ t) (y : ℕ) : sig s y ≤ sig t y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sig_add]; omega

/-- **`sw_plus`**. -/
lemma sw_plus (t y : ℕ) : ∃ c, 2 ^ t * T^[t] y = 3 ^ sig t y * y + c ∧
    2 ^ sig t y * c + 2 ^ t * 2 ^ sig t y ≤ 2 ^ t * 3 ^ sig t y := by
  induction t with
  | zero => exact ⟨0, by simp [sig]⟩
  | succ t ih =>
    obtain ⟨c, hc, hle⟩ := ih
    have h23 : 2 ^ sig t y ≤ 3 ^ sig t y := Nat.pow_le_pow_left (by norm_num) _
    rw [Function.iterate_succ_apply', sig_succ_right]
    set z := T^[t] y with hz
    set σ := sig t y
    unfold T
    rcases Nat.mod_two_eq_zero_or_one z with h | h
    · simp only [h, ite_true, show ¬ (0 = 1) from by decide, ite_false, add_zero]
      refine ⟨c, ?_, ?_⟩
      · have : 2 * (z / 2) = z := by omega
        calc 2 ^ (t + 1) * (z / 2) = 2 ^ t * (2 * (z / 2)) := by ring
          _ = _ := by rw [this, hc]
      · rw [pow_succ]
        nlinarith [Nat.zero_le (2 ^ t), Nat.zero_le c]
    · simp only [h, ite_true, show ¬ (1 = 0) from by decide, ite_false]
      refine ⟨3 * c + 2 ^ t, ?_, ?_⟩
      · have : 2 * ((3 * z + 1) / 2) = 3 * z + 1 := by omega
        calc 2 ^ (t + 1) * ((3 * z + 1) / 2) = 2 ^ t * (2 * ((3 * z + 1) / 2)) := by ring
          _ = 3 * (2 ^ t * z) + 2 ^ t := by rw [this]; ring
          _ = _ := by rw [hc]; ring
      · have e1 : 2 ^ (σ + 1) * (3 * c + 2 ^ t) + 2 ^ (t + 1) * 2 ^ (σ + 1)
            = 6 * (2 ^ σ * c + 2 ^ t * 2 ^ σ) := by ring
        have e2 : 2 ^ (t + 1) * 3 ^ (σ + 1) = 6 * (2 ^ t * 3 ^ σ) := by ring
        rw [e1, e2]; omega

namespace U0

lemma pwL_succ (j y : ℕ) : pwL (j + 1) y = pwL j y ++ [decide (T^[j] y % 2 = 1)] := by
  unfold pwL; rw [List.range_succ, List.map_append]; rfl

lemma pwL_length (j y : ℕ) : (pwL j y).length = j := by simp [pwL]

lemma pwL_mod (j y : ℕ) : pwL j y = pwL j (y % 2 ^ j) := by
  conv_lhs => rw [← Nat.mod_add_div y (2 ^ j)]
  exact pwL_add _ _ _

/-- Parity difference at time `j`: `T^[j] (y + 2^j) ` has the opposite parity to `T^[j] y`. -/
lemma parity_flip (j y : ℕ) : T^[j] (y + 2 ^ j * 1) % 2 ≠ T^[j] y % 2 := by
  rw [iter_add, mul_one]
  have : 3 ^ sig j y % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  omega

end U0

open U0

/-- **The parity lemma** (Terras). -/
lemma pwL_eq_iff (j y y' : ℕ) : pwL j y = pwL j y' ↔ y % 2 ^ j = y' % 2 ^ j := by
  constructor
  · induction j generalizing y y' with
    | zero => intro _; simp [Nat.mod_one]
    | succ j ih =>
      intro h
      rw [pwL_succ, pwL_succ] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp [pwL_length])
      have hm := ih y y' h1
      simp only [List.cons.injEq, and_true] at h2
      have hpar : T^[j] y % 2 = T^[j] y' % 2 := by
        have := h2
        rcases Nat.mod_two_eq_zero_or_one (T^[j] y) with a | a <;>
          rcases Nat.mod_two_eq_zero_or_one (T^[j] y') with b | b <;> simp_all
      -- y = r + 2^j q, y' = r + 2^j q'
      set r := y % 2 ^ j
      have hy : y = r + 2 ^ j * (y / 2 ^ j) := (Nat.mod_add_div y _).symm
      have hy' : y' = r + 2 ^ j * (y' / 2 ^ j) := by rw [hm]; exact (Nat.mod_add_div y' _).symm
      set q := y / 2 ^ j
      set q' := y' / 2 ^ j
      have hq : q % 2 = q' % 2 := by
        rw [hy, hy', iter_add, iter_add] at hpar
        have h3 : 3 ^ sig j r % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        rcases Nat.mod_two_eq_zero_or_one q with a | a <;>
          rcases Nat.mod_two_eq_zero_or_one q' with b | b
        · omega
        · exfalso
          have e1 : (3 ^ sig j r * q) % 2 = 0 := by rw [Nat.mul_mod, a]; simp
          have e2 : (3 ^ sig j r * q') % 2 = 1 := by rw [Nat.mul_mod, b, h3]
          omega
        · exfalso
          have e1 : (3 ^ sig j r * q) % 2 = 1 := by rw [Nat.mul_mod, a, h3]
          have e2 : (3 ^ sig j r * q') % 2 = 0 := by rw [Nat.mul_mod, b]; simp
          omega
        · omega
      have hr : r < 2 ^ j := Nat.mod_lt _ (by positivity)
      have key : ∀ (z w : ℕ), z = r + 2 ^ j * w → z % 2 ^ (j + 1) = r + 2 ^ j * (w % 2) := by
        intro z w hz
        have hw : w = w % 2 + 2 * (w / 2) := (Nat.mod_add_div w 2).symm
        have : z = (r + 2 ^ j * (w % 2)) + 2 ^ (j + 1) * (w / 2) := by
          rw [hz]; conv_lhs => rw [hw]
          ring
        rw [this, Nat.add_mul_mod_self_left]
        apply Nat.mod_eq_of_lt
        have : w % 2 ≤ 1 := by omega
        calc r + 2 ^ j * (w % 2) ≤ r + 2 ^ j * 1 := by gcongr
          _ < 2 ^ j + 2 ^ j := by omega
          _ = 2 ^ (j + 1) := by ring
      rw [key y q hy, key y' q' hy', hq]
  · intro h
    rw [pwL_mod j y, pwL_mod j y', h]

lemma pwL_surj (j : ℕ) (w : List Bool) (hw : w.length = j) : ∃ r < 2 ^ j, pwL j r = w := by
  induction j generalizing w with
  | zero =>
    refine ⟨0, by norm_num, ?_⟩
    simp [pwL]; exact List.length_eq_zero_iff.mp hw
  | succ j ih =>
    rcases List.eq_nil_or_concat' w with h | ⟨L, b, rfl⟩
    · subst h; simp at hw
    · have hL : L.length = j := by simp at hw; omega
      obtain ⟨r, hr, hrL⟩ := ih L hL
      by_cases hb : decide (T^[j] r % 2 = 1) = b
      · refine ⟨r, by rw [pow_succ]; omega, ?_⟩
        rw [pwL_succ, hrL, hb]
      · refine ⟨r + 2 ^ j * 1, by rw [pow_succ]; omega, ?_⟩
        rw [pwL_succ, pwL_add, hrL]
        congr 2
        have hf := parity_flip j r
        rcases Nat.mod_two_eq_zero_or_one (T^[j] r) with a | a <;>
          rcases Nat.mod_two_eq_zero_or_one (T^[j] (r + 2 ^ j * 1)) with c | c <;>
          cases b <;> simp_all

namespace U0

lemma T_le_two_mul (y : ℕ) : T y ≤ 2 * y ∨ y = 0 := by
  unfold T; split_ifs <;> omega

lemma le_two_mul_T (y : ℕ) : y ≤ 2 * T y := by
  unfold T; split_ifs <;> omega

lemma ell_lt {k : ℕ} (hk : 2 ≤ k) (y : ℕ) : y < k ^ ell k y :=
  (Nat.digits_length_le_iff (by omega) y).mp le_rfl

lemma ell_le_iff {k : ℕ} (hk : 2 ≤ k) (y n : ℕ) : ell k y ≤ n ↔ y < k ^ n :=
  Nat.digits_length_le_iff (by omega) y

end U0

/-- Change of width. -/
lemma ell_T {k y : ℕ} (hk : 2 ≤ k) (hy : 1 ≤ y) : ell k (T y) ≤ ell k y + 1 ∧ ell k y ≤ ell k (T y) + 1 := by
  constructor
  · rw [ell_le_iff hk]
    have h1 := ell_lt hk y
    rcases T_le_two_mul y with h | h
    · calc T y ≤ 2 * y := h
        _ < 2 * k ^ ell k y := by omega
        _ ≤ k * k ^ ell k y := by gcongr
        _ = k ^ (ell k y + 1) := by ring
    · omega
  · rw [ell_le_iff hk]
    have h1 := ell_lt hk (T y)
    calc y ≤ 2 * T y := le_two_mul_T y
      _ < 2 * k ^ ell k (T y) := by omega
      _ ≤ k * k ^ ell k (T y) := by gcongr
      _ = k ^ (ell k (T y) + 1) := by ring

namespace U0

/-- The set of candidate preimages: `P 0 = {z}`, and `P (i+1)` consists of `2y` and `(2y-1)/3` for the points `y` of `P i`. -/
def preSet (z : ℕ) : ℕ → Finset ℕ
  | 0 => {z}
  | i + 1 => (preSet z i).image (fun y => 2 * y) ∪ (preSet z i).image (fun y => (2 * y - 1) / 3)

lemma preSet_card (z : ℕ) : ∀ i, (preSet z i).card ≤ 2 ^ i
  | 0 => by simp [preSet]
  | i + 1 => by
    simp only [preSet]
    calc _ ≤ ((preSet z i).image (fun y => 2 * y)).card +
          ((preSet z i).image (fun y => (2 * y - 1) / 3)).card := Finset.card_union_le _ _
      _ ≤ (preSet z i).card + (preSet z i).card := add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 ^ i + 2 ^ i := add_le_add (preSet_card z i) (preSet_card z i)
      _ = 2 ^ (i + 1) := by ring

lemma T_pre (x : ℕ) : x = 2 * T x ∨ x = (2 * T x - 1) / 3 := by
  unfold T; split_ifs <;> omega

lemma mem_preSet (z : ℕ) : ∀ i x, T^[i] x = z → x ∈ preSet z i
  | 0, x, h => by simp [preSet] at h ⊢; exact h
  | i + 1, x, h => by
    rw [Function.iterate_succ_apply] at h
    have hm := mem_preSet z i (T x) h
    simp only [preSet, Finset.mem_union, Finset.mem_image]
    rcases T_pre x with e | e
    · exact Or.inl ⟨T x, hm, e.symm⟩
    · exact Or.inr ⟨T x, hm, e.symm⟩

lemma preimage_sub (t0 z : ℕ) :
    {x | ∃ i < t0, T^[i] x = z} ⊆ ↑((Finset.range t0).biUnion (preSet z)) := by
  intro x ⟨i, hi, hx⟩
  simp only [Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio, Finset.mem_coe]
  exact ⟨i, hi, mem_preSet z i x hx⟩

lemma geom_two (t : ℕ) : ∑ i ∈ Finset.range t, 2 ^ i < 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, pow_succ]; omega

end U0

/-- Preimages (step 6 of the written proof). -/
lemma preimage_finite (t0 z : ℕ) : {x | ∃ i < t0, T^[i] x = z}.Finite :=
  (Finset.finite_toSet _).subset (preimage_sub t0 z)

/-- Preimages (step 6 of the written proof). -/
lemma ncard_preimage_lt (t0 z : ℕ) : {x | ∃ i < t0, T^[i] x = z}.ncard < 2 ^ t0 := by
  calc _ ≤ (↑((Finset.range t0).biUnion (preSet z)) : Set ℕ).ncard :=
        Set.ncard_le_ncard (preimage_sub t0 z) (Finset.finite_toSet _)
    _ = ((Finset.range t0).biUnion (preSet z)).card := Set.ncard_coe_finset _
    _ ≤ ∑ i ∈ Finset.range t0, (preSet z i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range t0, 2 ^ i := Finset.sum_le_sum (fun i _ => preSet_card z i)
    _ < 2 ^ t0 := geom_two t0

open Classical in
/-- `FCount` (`Set.ncard`) as the cardinality of a `Finset` on an interval. -/
lemma FCount_eq_card (k B : ℕ) (R : ℕ → ℕ → Prop) (n : ℕ) :
    FCount k B R n = ((Finset.Ico (k ^ (n - 1)) (k ^ n)).filter (fun z => FailsTest k B R n z)).card := by
  unfold FCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext z
  simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Ico]
  constructor
  · intro h; exact ⟨⟨h.1, h.2.1⟩, h⟩
  · intro h; exact h.2

namespace U0

/-- In `[0, DM)` there are exactly `M` numbers `p` with `p % D = q`. -/
lemma count_mod (D M q : ℕ) (hq : q < D) :
    ((Finset.range (D * M)).filter (fun p => p % D = q)).card = M := by
  have hD : 0 < D := by omega
  have : (Finset.range (D * M)).filter (fun p => p % D = q) =
      (Finset.range M).image (fun j => q + D * j) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hp, hpq⟩
      refine ⟨p / D, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hD]; linarith [mul_comm D M]
      · rw [← hpq]; exact Nat.mod_add_div p D
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, ?_⟩
      · calc q + D * j < D + D * j := by omega
          _ = D * (j + 1) := by ring
          _ ≤ D * M := Nat.mul_le_mul_left _ hj
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  rw [this, Finset.card_image_of_injective _ (fun a b h => by
    have : D * a = D * b := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hD this), Finset.card_range]

/-- Counting a condition of period `D`: `#{p < DM : P (p % D)} = M · #{q < D : P q}`. -/
lemma count_periodic (D M : ℕ) (hD : 0 < D) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (D * M)).filter (fun p => P (p % D))).card =
      M * ((Finset.range D).filter P).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p % D) (t := (Finset.range D).filter P)]
  · rw [Finset.sum_congr rfl (g := fun _ => M), Finset.sum_const, smul_eq_mul, mul_comm]
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    rw [Finset.filter_filter]
    refine Eq.trans ?_ (count_mod D M q hq.1)
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact hq.2, h⟩
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hp ⊢
    exact ⟨Nat.mod_lt _ hD, hp.2⟩

end U0

/-- The counting of step 1 of the written proof. -/
lemma parity_count {k e kp : ℕ} (hk : k = 2 ^ e * kp) (hkp : Odd kp) (X a m P0 : ℕ) (hP0 : P0 ≤ e * m)
    (W : Finset (List Bool)) (hW : ∀ w ∈ W, w.length = P0) :
    ((Finset.range (k ^ m)).filter (fun p => pwL P0 (T^[e * a] (X + k ^ a * p)) ∈ W)).card * 2 ^ P0
      = W.card * k ^ m := by
  set D := 2 ^ P0 with hDdef
  have hD : 0 < D := by positivity
  set c := 3 ^ sig (e * a) X * kp ^ a with hc
  set Y0 := T^[e * a] X
  have hcodd : Odd c := (Odd.pow (by decide : Odd 3)).mul hkp.pow
  have hcop : D.gcd c = 1 := Nat.Coprime.pow_left P0 (Nat.coprime_two_left.mpr hcodd)
  set g : ℕ → List Bool := fun q => pwL P0 (Y0 + c * q) with hg
  -- `f p = g (p % D)`
  have hf : ∀ p, pwL P0 (T^[e * a] (X + k ^ a * p)) = g (p % D) := by
    intro p
    have e1 : X + k ^ a * p = X + 2 ^ (e * a) * (kp ^ a * p) := by
      rw [hk, mul_pow, ← pow_mul]; ring
    rw [e1, iter_add]
    simp only [hg]
    have e2 : Y0 + 3 ^ sig (e * a) X * (kp ^ a * p) = Y0 + c * (p % D) + 2 ^ P0 * (c * (p / D)) := by
      conv_lhs => rw [← Nat.mod_add_div p D]
      rw [hc]; ring
    rw [e2, pwL_add]
  -- `k^m = D * M`
  obtain ⟨M, hM⟩ : ∃ M, k ^ m = D * M := by
    refine ⟨2 ^ (e * m - P0) * kp ^ m, ?_⟩
    rw [hk, mul_pow, ← pow_mul, hDdef, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hP0, mul_comm e m]
  -- count by periodicity
  have h1 : ((Finset.range (k ^ m)).filter (fun p => pwL P0 (T^[e * a] (X + k ^ a * p)) ∈ W)).card
      = M * ((Finset.range D).filter (fun q => g q ∈ W)).card := by
    rw [hM, ← count_periodic D M hD (fun q => g q ∈ W)]
    congr 1
    apply Finset.filter_congr
    intro p _; rw [hf]
  -- `g` is a bijection from `range D` onto `W`
  have hinj : ∀ q1 q2, q1 < D → q2 < D → (Y0 + c * q1) % D = (Y0 + c * q2) % D → q1 = q2 := by
    intro q1 q2 h1 h2 h
    have h' : c * q1 ≡ c * q2 [MOD D] := Nat.ModEq.add_left_cancel' Y0 h
    have h'' := Nat.ModEq.cancel_left_of_coprime hcop h'
    unfold Nat.ModEq at h''
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h''
  have h2 : ((Finset.range D).filter (fun q => g q ∈ W)).card = W.card := by
    apply Finset.card_bij (fun q _ => g q)
    · intro q hq; exact (Finset.mem_filter.mp hq).2
    · intro q1 hq1 q2 hq2 h
      simp only [Finset.mem_filter, Finset.mem_range] at hq1 hq2
      exact hinj q1 q2 hq1.1 hq2.1 ((pwL_eq_iff _ _ _).mp h)
    · intro w hw
      obtain ⟨r, hr, hrw⟩ := pwL_surj P0 w (hW w hw)
      have hs := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range D) (t := Finset.range D)
        (fun q _ => (Y0 + c * q) % D)
        (fun q _ => Finset.mem_range.mpr (Nat.mod_lt _ hD))
        (fun q1 q2 h1 h2 h => hinj q1 q2 (Finset.mem_range.mp h1) (Finset.mem_range.mp h2) h)
        le_rfl r (Finset.mem_range.mpr hr)
      obtain ⟨q, hq, hqr⟩ := hs
      refine ⟨q, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨hq, ?_⟩
        simp only [hg]
        rw [pwL_mod, ← hqr, hrw]; exact hw
      · simp only [hg]
        rw [pwL_mod, ← hqr, hrw]
  rw [h1, h2, hM]; ring

/-- The parities in step 1 do not depend on the upper digits. -/
lemma parity_indep {k e kp : ℕ} (hk : k = 2 ^ e * kp) (X a m P0 p U : ℕ) (hP0 : P0 ≤ e * m) :
    pwL P0 (T^[e * a] (X + k ^ a * p + k ^ (a + m) * U)) = pwL P0 (T^[e * a] (X + k ^ a * p)) := by
  have e1 : X + k ^ a * p + k ^ (a + m) * U =
      (X + k ^ a * p) + 2 ^ (e * a) * (2 ^ (e * m) * kp ^ (a + m) * U) := by
    rw [hk, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_add, pow_add]; ring
  rw [e1, iter_add]
  have e2 : 3 ^ sig (e * a) (X + k ^ a * p) * (2 ^ (e * m) * kp ^ (a + m) * U) =
      2 ^ P0 * (3 ^ sig (e * a) (X + k ^ a * p) * 2 ^ (e * m - P0) * kp ^ (a + m) * U) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hP0, pow_add]
    ring
  rw [e2, pwL_add]

end Collatz.Buchi.R3.H5
