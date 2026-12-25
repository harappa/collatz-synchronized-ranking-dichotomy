/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_L4`: LEXMAX 3 and 5 (the tail estimate and the corollary).
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UL4`.
Written proof: LEXMAX 3 ($\ell_n2^{-n} \le \Pr(S_n > 0) \le \mathrm{mgf}(\lambda)^n$) and LEXMAX 5 (the corollary).
Route for LEXMAX 5: $m(N) := \max\{m \ge 1 \mid \mathrm{lexBound}\,m \le N\}$ (`Nat.findGreatest`),
$N < \mathrm{lexBound}(m+1) \le C4^{m+1}$, $\mathrm{mgf}^{m+1} = (4^{m+1})^{\log_4\mathrm{mgf}}$.
When $\log_4\mathrm{mgf} \ge 0$, the right-hand side is at least 1, and $c^* \le 1$ (upper density 1) suffices.
-/
import CollatzProof.Buchi.R3.LexMax.U_L2
import CollatzProof.Buchi.R3.LexMax.U_L3b
import CollatzProof.Buchi.R3.LexMax.U_B2

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

namespace UL4

/-- Comparing a polynomial with an exponential: $(m+14)^4 3^m \le 14^4 4^m$. -/
lemma poly_le (m : ℕ) : (m + 14) ^ 4 * 3 ^ m ≤ 14 ^ 4 * 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have key : 3 * (k + 15) ^ 4 ≤ 4 * (k + 14) ^ 4 := by
      have e : 4 * (k + 14) ^ 4 =
          3 * (k + 15) ^ 4 + (k ^ 4 + 44 * k ^ 3 + 654 * k ^ 2 + 3404 * k + 1789) := by ring
      rw [e]
      exact Nat.le_add_right _ _
    calc (k + 1 + 14) ^ 4 * 3 ^ (k + 1) = (3 * (k + 15) ^ 4) * 3 ^ k := by ring
      _ ≤ (4 * (k + 14) ^ 4) * 3 ^ k := Nat.mul_le_mul_right _ key
      _ = 4 * ((k + 14) ^ 4 * 3 ^ k) := by ring
      _ ≤ 4 * (14 ^ 4 * 4 ^ k) := Nat.mul_le_mul_left _ ih
      _ = 14 ^ 4 * 4 ^ (k + 1) := by ring

/-- $\binom{m+2}{2} \le (m+2)^2$. -/
lemma choose_le_sq (m : ℕ) : Nat.choose (m + 2) 2 ≤ (m + 2) ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- $\mathrm{lexBound}\,k \ge k + 1$ (used to handle the upper end of `Nat.findGreatest`). -/
lemma lt_lexBound (k : ℕ) : k < lexBound k := by
  unfold lexBound
  have h1 : k < 3 ^ (k + 1) := (Nat.lt_pow_self (by norm_num)).trans
    (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h2 : 1 ≤ (Nat.choose (k + 2) 2) ^ 2 := Nat.one_le_pow _ _ (Nat.choose_pos (by omega))
  have h3 : 3 ^ (k + 1) + 2 ^ k + 7 ≤ (Nat.choose (k + 2) 2) ^ 2 * (3 ^ (k + 1) + 2 ^ k + 7) :=
    Nat.le_mul_of_pos_left _ h2
  have h4 : k < (Nat.choose (k + 2) 2) ^ 2 * (3 ^ (k + 1) + 2 ^ k + 7) :=
    lt_of_lt_of_le (lt_of_lt_of_le h1 ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) h3
  exact lt_of_lt_of_le h4 (Nat.le_add_left _ _)

lemma lexBound_one : lexBound 1 = 163 := by decide

/-- The upper density is at most 1 (`cnt S X ≤ X`). -/
lemma UDLeR_one (S : Set ℕ) : UDLeR S 1 := by
  intro δ hδ
  refine ⟨0, fun X _ => ?_⟩
  have h : cnt S X ≤ X := by
    unfold cnt
    calc (S ∩ Set.Iio X).ncard ≤ (Set.Iio X).ncard :=
          Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio X)
      _ = X := by rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have h' : (cnt S X : ℝ) ≤ (X : ℝ) := by exact_mod_cast h
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  nlinarith

/-- $\mathrm{mgf}(\lambda) > 0$. -/
lemma mgf_pos (l : ℝ) : 0 < mgf l := by
  unfold mgf
  positivity

/-- $\mathrm{mgf}^{n} = (4^{n})^{\log_4\mathrm{mgf}}$. -/
lemma mgf_pow_eq (l : ℝ) (n : ℕ) :
    mgf l ^ n = ((4 : ℝ) ^ n) ^ Real.logb 4 (mgf l) := by
  have h4 : (4 : ℝ) ^ Real.logb 4 (mgf l) = mgf l :=
    Real.rpow_logb (by norm_num) (by norm_num) (mgf_pos l)
  rw [← Real.rpow_natCast (4 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), h4, Real.rpow_natCast]

end UL4

open UL4

theorem lexmax_tail : lexmax_tail_stmt := by
  intro n hn
  refine ⟨?_, ?_⟩
  · rw [tailPr_zero]
    have h : (ladderCnt n : ℝ) ≤ (posCnt n : ℝ) := by exact_mod_cast ladder_le_pos n hn
    have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact div_le_div_of_nonneg_right h hp.le
  · intro l hl
    have h := tailPr_chernoff n 0 l hl.le
    simpa using h

theorem lexBound_mono (m : ℕ) : lexBound m ≤ lexBound (m + 1) := by
  unfold lexBound
  apply Nat.add_le_add
  · apply Nat.div_le_div_right
    apply Nat.sub_le_sub_right
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · apply Nat.mul_le_mul
    · exact Nat.pow_le_pow_left (Nat.choose_le_choose 2 (by omega)) 2
    · have : 3 ^ (m + 1) ≤ 3 ^ (m + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

theorem lexBound_growth : ∃ C : ℕ, ∀ m, lexBound m ≤ C * 4 ^ m := by
  refine ⟨1 + 11 * 14 ^ 4, fun m => ?_⟩
  unfold lexBound
  have hA : (4 ^ m - 1) / 3 ≤ 4 ^ m := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hc : (Nat.choose (m + 2) 2) ^ 2 ≤ (m + 14) ^ 4 := by
    calc (Nat.choose (m + 2) 2) ^ 2 ≤ ((m + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left (choose_le_sq m) 2
      _ = (m + 2) ^ 4 := by ring
      _ ≤ (m + 14) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h3 : 3 ^ (m + 1) + 2 ^ m + 7 ≤ 11 * 3 ^ m := by
    have : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) m
    have : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega
  have hB : (Nat.choose (m + 2) 2) ^ 2 * (3 ^ (m + 1) + 2 ^ m + 7) ≤ 11 * 14 ^ 4 * 4 ^ m := by
    calc (Nat.choose (m + 2) 2) ^ 2 * (3 ^ (m + 1) + 2 ^ m + 7)
        ≤ (m + 14) ^ 4 * (11 * 3 ^ m) := Nat.mul_le_mul hc h3
      _ = 11 * ((m + 14) ^ 4 * 3 ^ m) := by ring
      _ ≤ 11 * (14 ^ 4 * 4 ^ m) := Nat.mul_le_mul_left _ (poly_le m)
      _ = 11 * 14 ^ 4 * 4 ^ m := by ring
  calc (4 ^ m - 1) / 3 + (Nat.choose (m + 2) 2) ^ 2 * (3 ^ (m + 1) + 2 ^ m + 7)
      ≤ 4 ^ m + 11 * 14 ^ 4 * 4 ^ m := Nat.add_le_add hA hB
    _ = (1 + 11 * 14 ^ 4) * 4 ^ m := by ring

theorem lexmax_density (m : ℕ) (hm : 1 ≤ m) (l : ℝ) (hl : 0 < l) :
    UDLeR (EPrec (lexRel m)) (mgf l ^ (m + 1)) := by
  obtain ⟨-, hD⟩ := lexmax_fail m hm
  obtain ⟨h1, h2⟩ := lexmax_tail (m + 1) (by omega)
  exact UDLeR_mono _ _ _ (h1.trans (h2 l hl)) hD.2

theorem lexmax_cor : lexmax_cor_stmt := by
  intro l hl ε hε
  obtain ⟨C, hC⟩ := lexBound_growth
  set L := Real.logb 4 (mgf l) with hL
  set Cr : ℝ := (C : ℝ) + 1 with hCr
  have hCr0 : 0 < Cr := by positivity
  refine ⟨max (lexBound 1) ⌈Cr ^ (-L / ε)⌉₊, fun N hN => ?_⟩
  have hN1 : lexBound 1 ≤ N := le_of_max_le_left hN
  have hN2 : ⌈Cr ^ (-L / ε)⌉₊ ≤ N := le_of_max_le_right hN
  have hNge1 : 1 ≤ N := by rw [lexBound_one] at hN1; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNge1
  -- The window m(N)
  set m := Nat.findGreatest (fun k => lexBound k ≤ N) N with hmdef
  have hm1 : 1 ≤ m := Nat.le_findGreatest hNge1 hN1
  have hmN : lexBound m ≤ N := Nat.findGreatest_spec (P := fun k => lexBound k ≤ N) hNge1 hN1
  have hNlt : N < lexBound (m + 1) := by
    by_contra hcon
    replace hcon := Nat.le_of_not_lt hcon
    have hle : m + 1 ≤ N := le_trans (lt_lexBound (m + 1)).le hcon
    exact Nat.findGreatest_is_greatest (P := fun k => lexBound k ≤ N) (Nat.lt_succ_self m) hle hcon
  -- The upper bound on c*
  have hcs : cStar 2 N ≤ mgf l ^ (m + 1) :=
    cStar_le 2 N (lexRel m) (OClass_mono 2 (lexBound m) N _ hmN (lexmax_inO m hm1)) _
      (lexmax_density m hm1 l hl)
  by_cases hL0 : 0 ≤ L
  · -- The right-hand side is at least 1
    have hone : cStar 2 N ≤ 1 :=
      cStar_le 2 N (lexRel m) (OClass_mono 2 (lexBound m) N _ hmN (lexmax_inO m hm1)) _
        (UDLeR_one _)
    have hge : (1 : ℝ) ≤ (N : ℝ) ^ (L + ε) :=
      Real.one_le_rpow (by exact_mod_cast hNge1) (by linarith)
    linarith
  · replace hL0 : L < 0 := lt_of_not_ge hL0
    -- N < C 4^(m+1) ≤ Cr 4^(m+1)
    have hNr : (N : ℝ) ≤ Cr * (4 : ℝ) ^ (m + 1) := by
      have h1 : N ≤ C * 4 ^ (m + 1) := (hNlt.le).trans (hC (m + 1))
      have h2 : (N : ℝ) ≤ (C : ℝ) * (4 : ℝ) ^ (m + 1) := by exact_mod_cast h1
      have h3 : (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by positivity
      nlinarith
    have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by positivity
    -- N^L ≥ Cr^L mgf^(m+1)
    have hNL : Cr ^ L * mgf l ^ (m + 1) ≤ (N : ℝ) ^ L := by
      rw [mgf_pow_eq l (m + 1), ← Real.mul_rpow hCr0.le h4pos]
      exact Real.rpow_le_rpow_of_nonpos hNpos hNr hL0.le
    -- N^ε ≥ Cr^(-L)
    have hNe : Cr ^ (-L) ≤ (N : ℝ) ^ ε := by
      have hc : Cr ^ (-L / ε) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN2)
      have := Real.rpow_le_rpow (Real.rpow_nonneg hCr0.le _) hc hε.le
      rwa [← Real.rpow_mul hCr0.le, div_mul_cancel₀ _ hε.ne'] at this
    have hprod : Cr ^ L * Cr ^ (-L) = 1 := by
      rw [← Real.rpow_add hCr0, add_neg_cancel, Real.rpow_zero]
    have hmgf0 : 0 ≤ mgf l ^ (m + 1) := (pow_pos (mgf_pos l) _).le
    calc cStar 2 N ≤ mgf l ^ (m + 1) := hcs
      _ = (Cr ^ L * mgf l ^ (m + 1)) * Cr ^ (-L) := by
          rw [mul_comm (Cr ^ L), mul_assoc, hprod, mul_one]
      _ ≤ (N : ℝ) ^ L * (N : ℝ) ^ ε :=
          mul_le_mul hNL hNe (Real.rpow_nonneg hCr0.le _) (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (L + ε) := (Real.rpow_add hNpos _ _).symm

theorem lexmax_cor_num : lexmax_cor_num_stmt := by
  intro ε hε
  obtain ⟨N0, hN0⟩ := lexmax_cor (1 / 2) (by norm_num) ε hε
  refine ⟨max N0 1, fun N hN => ?_⟩
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_max_le_right hN
  calc cStar 2 N ≤ (N : ℝ) ^ (Real.logb 4 (mgf (1 / 2)) + ε) := hN0 N (le_of_max_le_left hN)
    _ ≤ (N : ℝ) ^ (-(1 / 40 : ℝ) + ε) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith [mgf_half_logb])

end Collatz.Buchi.R3.LexMax
