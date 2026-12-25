/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_B2`: Chernoff and $\rho$.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UB2`.
Written proof: LEXMAX 3 ($\ell_n2^{-n} \le \Pr(S_n > 0) \le \rho^n$) and the Chernoff bound used by `SRUp` (general threshold $t$).
-/
import CollatzProof.Buchi.R3.LexMax.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

namespace UB2

/-- Writing real powers with a positive base via `exp`. -/
lemma rpow_eq_exp (b l : ℝ) (hb : 0 < b) : b ^ l = Real.exp (l * Real.log b) := by
  rw [Real.rpow_def_of_pos hb, mul_comm]

/-- The Chernoff term: $e^{-lt}(1.5^l)^a(0.5^l)^{n-a} = e^{l(a\log 3 - n\log 2 - t)}$ ($a \le n$). -/
lemma term_eq (n a : ℕ) (ha : a ≤ n) (t l : ℝ) :
    Real.exp (-(l * t)) * (((3 / 2 : ℝ) ^ l) ^ a * ((1 / 2 : ℝ) ^ l) ^ (n - a)) =
      Real.exp (l * ((a : ℝ) * Real.log 3 - (n : ℝ) * Real.log 2 - t)) := by
  rw [rpow_eq_exp _ _ (by norm_num), rpow_eq_exp _ _ (by norm_num), ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one]
  push_cast [Nat.cast_sub ha]
  ring

/-- `mgf` is positive. -/
lemma mgf_pos (l : ℝ) : 0 < mgf l := by
  unfold mgf
  positivity

/-- `pre1 w 0 = 0`. -/
lemma pre1_zero {n : ℕ} (w : Fin n → Bool) : pre1 w 0 = 0 := by
  unfold pre1
  simp

/-- `pre1 w n` is the number of 1s of the word. -/
lemma pre1_full {n : ℕ} (w : Fin n → Bool) :
    pre1 w n = (Finset.univ.filter (fun j : Fin n => w j = true)).card := by
  unfold pre1
  congr 1
  apply Finset.filter_congr
  intro j _
  exact ⟨fun h => h.2, fun h => ⟨j.isLt, h⟩⟩

/-- The words of length `n` with `a` ones number $\binom na$. -/
lemma card_word_ones (n a : ℕ) :
    (Finset.univ.filter (fun w : Fin n → Bool =>
      (Finset.univ.filter (fun j : Fin n => w j = true)).card = a)).card = n.choose a := by
  have hc : n.choose a = (Finset.powersetCard a (Finset.univ : Finset (Fin n))).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hc]
  apply Finset.card_bij (fun w _ => Finset.univ.filter (fun j : Fin n => w j = true))
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hw⟩
  · intro w1 _ w2 _ h
    funext j
    have hj := congrArg (fun s : Finset (Fin n) => j ∈ s) h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at hj
    cases h1 : w1 j <;> cases h2 : w2 j <;> simp_all
  · intro s hs
    refine ⟨fun j => decide (j ∈ s), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact (Finset.mem_powersetCard.1 hs).2
    · simp only [decide_eq_true_eq]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

end UB2

theorem posCnt_le (n : ℕ) : posCnt n ≤ 2 ^ n := by
  unfold posCnt
  calc ∑ a ∈ Finset.range (n + 1), (if 2 ^ n < 3 ^ a then n.choose a else 0)
      ≤ ∑ a ∈ Finset.range (n + 1), n.choose a := by
        apply Finset.sum_le_sum
        intro a _
        split_ifs <;> omega
    _ = 2 ^ n := Nat.sum_range_choose n

theorem tailPr_zero (n : ℕ) : tailPr n 0 = (posCnt n : ℝ) / (2 : ℝ) ^ n := by
  unfold tailPr posCnt
  congr 1
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Real.exp_zero, mul_one]
  have key : ((2 : ℝ) ^ n < (3 : ℝ) ^ a ↔ 2 ^ n < 3 ^ a) := by
    constructor <;> intro h <;> exact_mod_cast h
  by_cases h : 2 ^ n < 3 ^ a
  · rw [ite_eq_left (key.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (key.1 h')), ite_eq_right h, Nat.cast_zero]

/-- Chernoff (general threshold; `SRUp` uses it with `t = -δ n`). `0 ≤ l` is needed for `t < 0` (the example `n = 0`). -/
theorem tailPr_chernoff (n : ℕ) (t l : ℝ) (hl : 0 ≤ l) :
    tailPr n t ≤ Real.exp (-(l * t)) * mgf l ^ n := by
  have hmgf : mgf l ^ n = (∑ a ∈ Finset.range (n + 1),
      ((3 / 2 : ℝ) ^ l) ^ a * ((1 / 2 : ℝ) ^ l) ^ (n - a) * (n.choose a : ℝ)) / (2 : ℝ) ^ n := by
    unfold mgf
    rw [div_pow, add_pow]
  rw [hmgf, mul_div_assoc', Finset.mul_sum]
  unfold tailPr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro a ha
  have ha' : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hc : (0 : ℝ) ≤ n.choose a := by positivity
  split_ifs with hg
  · have h1 : 1 ≤ Real.exp (-(l * t)) * (((3 / 2 : ℝ) ^ l) ^ a * ((1 / 2 : ℝ) ^ l) ^ (n - a)) := by
      rw [UB2.term_eq n a ha' t l]
      apply Real.one_le_exp
      apply mul_nonneg hl
      have hlog := Real.log_lt_log (by positivity) hg
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_exp] at hlog
      linarith
    calc (n.choose a : ℝ) = 1 * n.choose a := (one_mul _).symm
      _ ≤ (Real.exp (-(l * t)) * (((3 / 2 : ℝ) ^ l) ^ a * ((1 / 2 : ℝ) ^ l) ^ (n - a))) *
            n.choose a := mul_le_mul_of_nonneg_right h1 hc
      _ = _ := by ring
  · positivity

theorem tailPr_anti (n : ℕ) (t t' : ℝ) (h : t ≤ t') : tailPr n t' ≤ tailPr n t := by
  unfold tailPr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  have he : (2 : ℝ) ^ n * Real.exp t ≤ (2 : ℝ) ^ n * Real.exp t' :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) (by positivity)
  by_cases h1 : (2 : ℝ) ^ n * Real.exp t' < (3 : ℝ) ^ a
  · rw [ite_eq_left h1, ite_eq_left (he.trans_lt h1)]
  · rw [ite_eq_right h1]
    split_ifs <;> positivity

theorem ladder_le_pos (n : ℕ) (hn : 1 ≤ n) : ladderCnt n ≤ posCnt n := by
  have hsub : ladderCnt n ≤
      (Finset.univ.filter (fun w : Fin n → Bool => 2 ^ n < 3 ^ pre1 w n)).card := by
    unfold ladderCnt
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have h0 := hw 0 (by omega)
    rw [UB2.pre1_zero, pow_zero, pow_zero, one_mul, mul_one] at h0
    exact h0
  refine hsub.trans (le_of_eq ?_)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin n → Bool => pre1 w n)
    (t := Finset.range (n + 1))]
  · unfold posCnt
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.filter_filter]
    by_cases h : 2 ^ n < 3 ^ a
    · rw [ite_eq_left h, ← UB2.card_word_ones n a]
      congr 1
      apply Finset.filter_congr
      intro w _
      rw [UB2.pre1_full]
      constructor
      · exact fun hw => hw.2
      · intro hw
        refine ⟨?_, hw⟩
        rw [hw]
        exact h
    · rw [ite_eq_right h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hw
      apply h
      rw [← hw.2]
      exact hw.1
  · intro w _
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [UB2.pre1_full]
    have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j : Fin n => w j = true)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega

theorem rho_half : rho_half_stmt := by
  unfold rho_half_stmt
  have hm : mgf (1 / 2) = (Real.sqrt (3 / 2) + Real.sqrt (1 / 2)) / 2 := by
    unfold mgf
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  set s := Real.sqrt (3 / 2) with hs
  set u := Real.sqrt (1 / 2) with hu
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hu2 : u ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hp0 : 0 ≤ s * u := mul_nonneg hs0 hu0
  have hp2 : (s * u) ^ 2 = 3 / 4 := by rw [mul_pow, hs2, hu2]; norm_num
  have hp : s * u < 86603 / 100000 := by nlinarith
  have hm2 : mgf (1 / 2) ^ 2 < 933015 / 1000000 := by
    rw [hm]
    nlinarith
  have hm0 : 0 < mgf (1 / 2) := UB2.mgf_pos _
  constructor
  · nlinarith
  · have h20 : mgf (1 / 2) ^ 20 = (mgf (1 / 2) ^ 2) ^ 10 := by ring
    rw [h20]
    calc (mgf (1 / 2) ^ 2) ^ 10 < (933015 / 1000000 : ℝ) ^ 10 :=
          pow_lt_pow_left₀ hm2 (by positivity) (by norm_num)
      _ < 1 / 2 := by norm_num

theorem mgf_half_logb : Real.logb 4 (mgf (1 / 2)) < -(1 / 40 : ℝ) := by
  obtain ⟨_, h20⟩ := rho_half
  have hm : 0 < mgf (1 / 2) := UB2.mgf_pos _
  have h40 : mgf (1 / 2) ^ 40 < 1 / 4 := by
    have he : mgf (1 / 2) ^ 40 = (mgf (1 / 2) ^ 20) ^ 2 := by ring
    rw [he]
    nlinarith [pow_pos hm 20]
  have hlog := Real.log_lt_log (by positivity) h40
  rw [Real.log_pow, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold Real.logb
  rw [div_lt_iff₀ h4]
  push_cast at hlog
  linarith

end Collatz.Buchi.R3.LexMax
