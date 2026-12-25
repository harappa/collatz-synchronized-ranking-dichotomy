import CollatzProof.Buchi.R3.Q5UB.U_SPECa
import CollatzProof.Buchi.R3.Q5UB.U_WSUM

/-!
# Implementation of the module `U_COUNTb` of `R3/Q5UB`

Chernoff counting, and $Z_n \le K2^{cn}$ by submultiplicativity.

Route of the proof:
* Chernoff: from $\beta \ge 0$ and $r_n(w) \ge 1/2$, $1 \le (2r_n(w))^\beta = 2^\beta\,\mathrm{wt}_\beta(w)$. The counted walks
  are terms of the sums `zsum_Pw`, `zsum_PwC`, and all terms are nonnegative, so the count is $\le 2^\beta Z_n$.
* `growth_lt_bound` (replacing the written proof's Jordan form $c_Cn^{\lvert C\rvert}\rho^n$): from `growth P < c`, $Z_k \le 2^{ck}$ for some $k \ge 1$
  (if $Z_k > 0$ then $\log_2 Z_k / k < c$; if $Z_k = 0$ it is trivial). By submultiplicativity $Z_{a+b} \le Z_aZ_b$,
  $Z_{kq+r} \le 2^{ckq}Z_r$. With $K := \sum_{r<k}Z_r2^{-cr}$ ($c$ may be negative), $Z_r \le K2^{cr}$ ($r < k$), and
  for $n = kq + r$, $Z_n \le K2^{cn}$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open scoped ENNReal Topology

theorem Pw_nonneg {M : ℕ} (g : FMap M) (β : ℝ) : ∀ u v, 0 ≤ Pw g β u v := by
  intro u v
  unfold Pw
  split_ifs
  · exact Real.rpow_nonneg (by positivity) β
  · exact le_refl 0

theorem PwC_nonneg {M : ℕ} (g : FMap M) (β : ℝ) (s₀ : Fin M) : ∀ u v, 0 ≤ PwC g β s₀ u v :=
  fun u v => Pw_nonneg g β u.1 v.1

namespace UCOUNTb

/-- The weight of a walk is nonnegative. -/
theorem wtW_nonneg {M : ℕ} (g : FMap M) (β : ℝ) (n : ℕ) (w : Fin (n + 1) → Fin M) :
    0 ≤ wtW g β n w :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) β

/-- $2^\beta\,\mathrm{wt}_\beta(w) = (2r_n(w))^\beta$. -/
theorem two_rpow_mul_wtW {M : ℕ} (g : FMap M) (β : ℝ) (n : ℕ) (w : Fin (n + 1) → Fin M) :
    (2 : ℝ) ^ β * wtW g β n w = (2 * rWr g n w) ^ β := by
  unfold wtW rWr
  rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity),
    Real.mul_rpow (by norm_num) (Finset.prod_nonneg fun _ _ => by positivity)]

/-- If $\beta \ge 0$ and $r_n(w) \ge 1/2$, then $1 \le 2^\beta\,\mathrm{wt}_\beta(w)$. -/
theorem one_le_two_rpow_mul_wtW {M : ℕ} (g : FMap M) (β : ℝ) (hβ : 0 ≤ β) (n : ℕ)
    (w : Fin (n + 1) → Fin M) (h : (1 : ℝ) / 2 ≤ rWr g n w) : 1 ≤ (2 : ℝ) ^ β * wtW g β n w := by
  rw [two_rpow_mul_wtW]
  exact Real.one_le_rpow (by linarith) hβ

/-- The general form of the counting: if `Q ⇒ W` and $1 \le cf$ on the elements of `Q`, then the number of elements satisfying `Q` is
at most $c\sum_a [W a] f(a)$ ($c \ge 0$, $f \ge 0$). -/
theorem card_le_weight {α : Type} [Fintype α] (Q W : α → Prop) [DecidablePred Q] [DecidablePred W]
    (f : α → ℝ) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ a, 0 ≤ f a) (hQW : ∀ a, Q a → W a)
    (hQ : ∀ a, Q a → 1 ≤ c * f a) :
    ((Finset.univ.filter Q).card : ℝ) ≤ c * ∑ a, if W a then f a else 0 := by
  have hnn : ∀ a, 0 ≤ c * (if W a then f a else 0) := by
    intro a
    refine mul_nonneg hc ?_
    split_ifs
    · exact hf a
    · exact le_refl 0
  rw [Finset.cast_card, Finset.mul_sum]
  calc ∑ _a ∈ Finset.univ.filter Q, (1 : ℝ)
      ≤ ∑ a ∈ Finset.univ.filter Q, c * (if W a then f a else 0) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hq : Q a := (Finset.mem_filter.mp ha).2
        rw [ite_eq_left (hQW a hq)]
        exact hQ a hq
    _ ≤ ∑ a, c * (if W a then f a else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun a _ _ => hnn a)

end UCOUNTb

open Classical in
open UCOUNTb in
theorem chernoff_comp {M : ℕ} (g : FMap M) (β : ℝ) (hβ : 0 ≤ β) (s₀ : Fin M) (n : ℕ) :
    ((Finset.univ.filter (fun w : Fin (n + 1) → Fin M =>
        IsWalkF g n w ∧ (∀ j, SameComp g (w j) s₀) ∧ (1 : ℝ) / 2 ≤ rWr g n w)).card : ℝ) ≤
      (2 : ℝ) ^ β * Zsum (PwC g β s₀) n := by
  rw [zsum_PwC]
  exact card_le_weight _ (fun w => IsWalkF g n w ∧ ∀ j, SameComp g (w j) s₀) (wtW g β n)
    ((2 : ℝ) ^ β) (by positivity) (wtW_nonneg g β n) (fun _ h => ⟨h.1, h.2.1⟩)
    (fun w h => one_le_two_rpow_mul_wtW g β hβ n w h.2.2)

open Classical in
open UCOUNTb in
theorem chernoff_all {M : ℕ} (g : FMap M) (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) :
    ((Finset.univ.filter (fun w : Fin (n + 1) → Fin M =>
        IsWalkF g n w ∧ (1 : ℝ) / 2 ≤ rWr g n w)).card : ℝ) ≤
      (2 : ℝ) ^ β * Zsum (Pw g β) n := by
  rw [zsum_Pw]
  exact card_le_weight _ (fun w => IsWalkF g n w) (wtW g β n)
    ((2 : ℝ) ^ β) (by positivity) (wtW_nonneg g β n) (fun _ h => h.1)
    (fun w h => one_le_two_rpow_mul_wtW g β hβ n w h.2)

namespace UCOUNTb

/-- If `growth P < c`, then $Z_k \le 2^{ck}$ for some $k \ge 1$. -/
theorem exists_zsum_le {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) (c : ℝ) (h : growth P < (c : EReal)) :
    ∃ k : ℕ, 1 ≤ k ∧ Zsum P k ≤ (2 : ℝ) ^ (c * k) := by
  unfold growth at h
  rw [iInf_lt_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [iInf_lt_iff] at hk
  obtain ⟨hk1, hk⟩ := hk
  refine ⟨k, hk1, ?_⟩
  unfold lgRate at hk
  split_ifs at hk with hpos
  · rw [EReal.coe_lt_coe_iff] at hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [div_lt_iff₀ hkpos, Real.logb_lt_iff_lt_rpow (by norm_num) hpos] at hk
    exact hk.le
  · have h0 : Zsum P k = 0 := le_antisymm (not_lt.mp hpos) (zsum_nonneg P hP k)
    rw [h0]
    exact (Real.rpow_pos_of_pos (by norm_num) _).le

/-- Iterating submultiplicativity: $Z_{kq+r} \le 2^{c\,kq}Z_r$ (when $Z_k \le 2^{ck}$). -/
theorem zsum_mul_add_le {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) (c : ℝ) (k : ℕ) (hk : Zsum P k ≤ (2 : ℝ) ^ (c * k)) (q r : ℕ) :
    Zsum P (k * q + r) ≤ (2 : ℝ) ^ (c * ((k * q : ℕ) : ℝ)) * Zsum P r := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : k * (q + 1) + r = k + (k * q + r) := by ring
    rw [e]
    calc Zsum P (k + (k * q + r)) ≤ Zsum P k * Zsum P (k * q + r) := zsum_submul P hP _ _
      _ ≤ (2 : ℝ) ^ (c * k) * ((2 : ℝ) ^ (c * ((k * q : ℕ) : ℝ)) * Zsum P r) :=
          mul_le_mul hk ih (zsum_nonneg P hP _) (by positivity)
      _ = (2 : ℝ) ^ (c * ((k * (q + 1) : ℕ) : ℝ)) * Zsum P r := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
          congr 2
          push_cast
          ring

end UCOUNTb

open UCOUNTb in
/-- If the growth is less than $c$, then $Z_n \le K2^{cn}$ (submultiplicativity; Fekete is not needed). -/
theorem growth_lt_bound {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) (c : ℝ) (h : growth P < (c : EReal)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, Zsum P n ≤ K * (2 : ℝ) ^ (c * n) := by
  obtain ⟨k, hk1, hk⟩ := exists_zsum_le P hP c h
  refine ⟨∑ r ∈ Finset.range k, Zsum P r * (2 : ℝ) ^ (-(c * r)),
    Finset.sum_nonneg fun r _ => mul_nonneg (zsum_nonneg P hP r) (by positivity), fun n => ?_⟩
  set K := ∑ r ∈ Finset.range k, Zsum P r * (2 : ℝ) ^ (-(c * r)) with hK
  have hdm : k * (n / k) + n % k = n := Nat.div_add_mod n k
  have hr : n % k < k := Nat.mod_lt _ (by omega)
  have hZr : Zsum P (n % k) ≤ K * (2 : ℝ) ^ (c * ((n % k : ℕ) : ℝ)) := by
    have h1 : Zsum P (n % k) * (2 : ℝ) ^ (-(c * ((n % k : ℕ) : ℝ))) ≤ K :=
      Finset.single_le_sum (f := fun r : ℕ => Zsum P r * (2 : ℝ) ^ (-(c * r)))
        (fun i _ => mul_nonneg (zsum_nonneg P hP i) (by positivity)) (Finset.mem_range.mpr hr)
    have h2 : Zsum P (n % k) =
        Zsum P (n % k) * (2 : ℝ) ^ (-(c * ((n % k : ℕ) : ℝ))) * (2 : ℝ) ^ (c * ((n % k : ℕ) : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, mul_one]
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  calc Zsum P n = Zsum P (k * (n / k) + n % k) := by rw [hdm]
    _ ≤ (2 : ℝ) ^ (c * ((k * (n / k) : ℕ) : ℝ)) * Zsum P (n % k) := zsum_mul_add_le P hP c k hk _ _
    _ ≤ (2 : ℝ) ^ (c * ((k * (n / k) : ℕ) : ℝ)) * (K * (2 : ℝ) ^ (c * ((n % k : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hZr (by positivity)
    _ = K * (2 : ℝ) ^ (c * n) := by
        rw [mul_left_comm, ← Real.rpow_add (by norm_num)]
        congr 2
        rw [← mul_add, ← Nat.cast_add, hdm]

end Collatz.Buchi.R3.Q5UB
