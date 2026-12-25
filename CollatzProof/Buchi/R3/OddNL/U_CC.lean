/-
Implementation of module `U_CC` (assembly of lemma `OddNL.coverL`, the sufficient condition, the corollary, and the remark). The declarations are
proved without leaving placeholder proofs. The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.OddNL.CC`.

- `cover_count`: the chain of stage 1 (`fourier_lower`), the monotonicity of $\Sigma$ (`cosSum_anti`), stage 2 (`cosSum_block_le`; since $U$ is odd,
  $\gcd(U, 2^\kappa) = 1$), and stages 3 and 4 (`blockPow_le`). The minimality of $n_0$ is not used.
- Sufficient condition: if $4U^2(n_0-1)\rho^m \le 1$, the condition holds ($y := U\rho^m$; $ky \le \frac12$ gives $(1+y)^k \le 1 + 2ky$).
  The written proof's $\log(4U^2(n_0-1))/\log(1/\rho) \le m$ reduces to this form. The written proof estimates with $e^x$; here the estimate is by induction (same conclusion).
- `exists_m`: take $j_0$ with $\rho^{j_0} < \frac12$, and $2^t > 4U^2n_0$ ($t := \lfloor\log_2(4U^2n_0)\rfloor + 1$).
- `hypCoverL`: $n_0 := \kappa$ ($U^\kappa > 2^\kappa$, $\kappa \ge 2$), $m := j_0(\lfloor\log_2(4U^2\kappa)\rfloor + 1)$,
  $C := j_0(\lfloor\log_2(4U^2)\rfloor + 2)$. Since $\kappa$ is used instead of the written proof's $n_0$ (the least one), the constant is coarser, but
  it suffices for the claim of the corollary (existence of $C$).
- `coverL_n0one_false`: $U = 5$, $\kappa = 2$, $M = 1$ (`decide`).
-/
import CollatzProof.Buchi.R3.OddNL.Defs
import CollatzProof.Buchi.R3.OddNL.U_CF
import CollatzProof.Buchi.R3.OddNL.U_CH
import CollatzProof.Buchi.R3.OddNL.U_CD

set_option autoImplicit false

namespace Collatz.Buchi.R3.OddNL

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

/-! ## Module `U_CC` (assembly of `OddNL.coverL`) -/

lemma rhoU_nonneg {U : ℕ} (hU : 2 ≤ U) : 0 ≤ rhoU U := by
  unfold rhoU
  apply Real.cos_nonneg_of_mem_Icc
  have hU2 : (4 : ℝ) ≤ (U : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ U := by exact_mod_cast hU
    nlinarith
  have hpos : (0 : ℝ) < (U : ℝ) ^ 2 := by linarith
  constructor
  · have : 0 ≤ Real.pi / (U : ℝ) ^ 2 := div_nonneg Real.pi_pos.le hpos.le
    linarith [Real.pi_pos]
  · rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]

lemma rhoU_lt_one {U : ℕ} (hU : 1 ≤ U) : rhoU U < 1 := by
  unfold rhoU
  have hU1 : (1 : ℝ) ≤ (U : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ U := by exact_mod_cast hU
    nlinarith
  have hpos : (0 : ℝ) < (U : ℝ) ^ 2 := by linarith
  rw [← Real.cos_zero]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
  · rw [div_le_iff₀ hpos]
    nlinarith [Real.pi_pos]
  · exact div_pos Real.pi_pos hpos

namespace CC

lemma rhoU_pos {U : ℕ} (hU : 2 ≤ U) : 0 < rhoU U := by
  unfold rhoU
  apply Real.cos_pos_of_mem_Ioo
  have hU2 : (4 : ℝ) ≤ (U : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ U := by exact_mod_cast hU
    nlinarith
  have hpos : (0 : ℝ) < (U : ℝ) ^ 2 := by linarith
  constructor
  · have : 0 < Real.pi / (U : ℝ) ^ 2 := div_pos Real.pi_pos hpos
    linarith [Real.pi_pos]
  · rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]

/-- If $y \ge 0$ and $ky \le \frac12$, then $(1+y)^k \le 1 + 2ky$. -/
lemma pow_le_one_add_two_mul {y : ℝ} (hy : 0 ≤ y) :
    ∀ k : ℕ, (k : ℝ) * y ≤ 1 / 2 → (1 + y) ^ k ≤ 1 + 2 * k * y := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    push_cast at hk ⊢
    have hk' : (k : ℝ) * y ≤ 1 / 2 := by nlinarith
    have hih := ih hk'
    have hk0 : (0 : ℝ) ≤ k * y := mul_nonneg (Nat.cast_nonneg _) hy
    calc (1 + y) ^ (k + 1) = (1 + y) ^ k * (1 + y) := pow_succ _ _
      _ ≤ (1 + 2 * k * y) * (1 + y) := mul_le_mul_of_nonneg_right hih (by linarith)
      _ ≤ 1 + 2 * (k + 1) * y := by nlinarith [mul_nonneg hk0 hy]

/-- The core of the sufficient condition: if $4U^2(n_0-1)\rho^m \le 1$, then $U[(1+U\rho^m)^{n_0-1} - 1] \le \frac12$. -/
lemma suff_aux {U n0 m : ℕ} (hU : 1 ≤ U) (hρ : 0 ≤ rhoU U)
    (h : 4 * (U : ℝ) ^ 2 * ((n0 - 1 : ℕ) : ℝ) * rhoU U ^ m ≤ 1) : coverLHS U n0 m ≤ 1 / 2 := by
  unfold coverLHS
  set k := n0 - 1
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  set y : ℝ := (U : ℝ) * rhoU U ^ m with hy_def
  have hy : 0 ≤ y := mul_nonneg (by linarith) (pow_nonneg hρ m)
  have hky0 : (0 : ℝ) ≤ k * y := mul_nonneg (Nat.cast_nonneg _) hy
  have hid : 4 * (U : ℝ) ^ 2 * (k : ℝ) * rhoU U ^ m = 4 * U * (k * y) := by
    rw [hy_def]
    ring
  have hky : (k : ℝ) * y ≤ 1 / 2 := by
    have : 4 * (k * y) ≤ 4 * U * (k * y) := by nlinarith
    linarith
  have hp := pow_le_one_add_two_mul hy k hky
  calc (U : ℝ) * ((1 + y) ^ k - 1) ≤ U * (2 * k * y) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = (4 * (U : ℝ) ^ 2 * (k : ℝ) * rhoU U ^ m) / 2 := by rw [hy_def]; ring
    _ ≤ 1 / 2 := by linarith

/-- $\lfloor\log_2(ab)\rfloor \le \lfloor\log_2a\rfloor + \lfloor\log_2b\rfloor + 1$ ($a, b \ne 0$). -/
lemma log2_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
  have h3 : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    calc a * b < 2 ^ (Nat.log 2 a).succ * 2 ^ (Nat.log 2 b).succ :=
          mul_lt_mul'' h1 h2 (Nat.zero_le _) (Nat.zero_le _)
      _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
          rw [← pow_add]
          congr 1
          omega
  have := Nat.log_lt_of_lt_pow (Nat.mul_ne_zero ha hb) h3
  omega

end CC

/-- The content of `OddNL.coverL` (without the minimality of $n_0$). -/
lemma cover_count {U κ n0 m M r : ℕ} (hU : 3 ≤ U) (hodd : Odd U) (hκ : 1 ≤ κ) (hn0 : 2 ≤ n0)
    (hqU : 2 ^ κ < U ^ n0) (hm : 1 ≤ m) (hcond : coverLHS U n0 m ≤ 1 / 2) (hM : m * n0 ≤ M)
    (hr : r < 2 ^ κ) : (2 : ℝ) ^ M / 2 ^ κ / 2 ≤ (repCount U κ M r : ℝ) := by
  -- $q = 2^\kappa \ge 2$ ($\kappa \ge 1$; only positivity is used)
  have hq : 0 < 2 ^ κ :=
    lt_of_lt_of_le (by norm_num : 0 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hκ)
  have hcop : Nat.Coprime U (2 ^ κ) := Nat.Coprime.pow_right κ (Odd.coprime_two_right hodd)
  have h1 := cosSum_anti U (2 ^ κ) hM
  have h2 := cosSum_block_le hq hcop n0 hm
  have h3 := blockPow_le hU hq hn0 hqU m
  have hS0 : cosSum U (2 ^ κ) M ≤ 1 / 2 := by linarith
  have hf := fourier_lower U κ M r hr
  have h2M : (0 : ℝ) < 2 ^ M := by positivity
  have h2κ : (0 : ℝ) < 2 ^ κ := by positivity
  have hhalf : (2 : ℝ) ^ M * (1 / 2) ≤ 2 ^ M * (1 - cosSum U (2 ^ κ) M) :=
    mul_le_mul_of_nonneg_left (by linarith) h2M.le
  rw [div_div, div_le_iff₀ (by positivity)]
  linarith

/-- Choice of $m$ for the corollary form: with $j_0$ such that $\rho^{j_0} \le 1/2$, $m := j_0(\lfloor\log_2(4U^2n_0)\rfloor + 1)$. -/
lemma exists_m (U : ℕ) (hU : 3 ≤ U) : ∃ j0 : ℕ, 1 ≤ j0 ∧ ∀ n0, 2 ≤ n0 →
    coverLHS U n0 (j0 * (Nat.log 2 (4 * U ^ 2 * n0) + 1)) ≤ 1 / 2 := by
  have hρ0 := rhoU_nonneg (show 2 ≤ U by omega)
  have hρ1 := rhoU_lt_one (show 1 ≤ U by omega)
  obtain ⟨j0, hj0⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hρ1
  have hj0pos : 1 ≤ j0 := by
    rcases Nat.eq_zero_or_pos j0 with h | h
    · subst h
      norm_num at hj0
    · exact h
  refine ⟨j0, hj0pos, fun n0 hn0 => ?_⟩
  apply CC.suff_aux (by omega) hρ0
  set t := Nat.log 2 (4 * U ^ 2 * n0) + 1 with ht_def
  have ht : 4 * U ^ 2 * n0 < 2 ^ t := Nat.lt_pow_succ_log_self (by norm_num) _
  have htR : 4 * (U : ℝ) ^ 2 * n0 < 2 ^ t := by exact_mod_cast ht
  have hpow : rhoU U ^ (j0 * t) ≤ (1 / 2) ^ t := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hρ0 _) hj0.le t
  have hk : ((n0 - 1 : ℕ) : ℝ) ≤ n0 := by exact_mod_cast Nat.sub_le n0 1
  have hA : (0 : ℝ) ≤ 4 * (U : ℝ) ^ 2 := by positivity
  calc 4 * (U : ℝ) ^ 2 * ((n0 - 1 : ℕ) : ℝ) * rhoU U ^ (j0 * t)
      ≤ 4 * (U : ℝ) ^ 2 * n0 * (1 / 2) ^ t :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk hA) hpow (pow_nonneg hρ0 _) (by positivity)
    _ = 4 * (U : ℝ) ^ 2 * n0 / 2 ^ t := by rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact htR.le

theorem coverL : coverL_stmt := by
  intro U κ n0 m hodd hU hκ hn0 hm hcond M hM r hr
  exact cover_count hU hodd hκ hn0.1 hn0.2.1 hm hcond hM hr

theorem coverL_suff : coverL_suff_stmt := by
  intro U n0 m _ hU hn0 hlog
  have hρpos := CC.rhoU_pos (show 2 ≤ U by omega)
  have hρ1 := rhoU_lt_one (show 1 ≤ U by omega)
  have hL : 0 < Real.log (1 / rhoU U) := Real.log_pos (one_lt_one_div hρpos hρ1)
  have hk : (1 : ℝ) ≤ ((n0 - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n0 - 1 by omega)
  have hA : 0 < 4 * (U : ℝ) ^ 2 * ((n0 - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
    positivity
  rw [div_le_iff₀ hL, ← Real.log_pow, Real.log_le_log_iff hA (by positivity)] at hlog
  apply CC.suff_aux (by omega) hρpos.le
  calc 4 * (U : ℝ) ^ 2 * ((n0 - 1 : ℕ) : ℝ) * rhoU U ^ m
      ≤ (1 / rhoU U) ^ m * rhoU U ^ m := mul_le_mul_of_nonneg_right hlog (pow_nonneg hρpos.le m)
    _ = 1 := by rw [← mul_pow, one_div, inv_mul_cancel₀ hρpos.ne', one_pow]

theorem hypCoverL : H5.HypCoverL := by
  intro U hodd hU
  obtain ⟨j0, hj0, hm⟩ := exists_m U hU
  refine ⟨j0 * (Nat.log 2 (4 * U ^ 2) + 2), fun κ M hκ hM => ?_⟩
  intro r hr
  set m := j0 * (Nat.log 2 (4 * U ^ 2 * κ) + 1) with hm_def
  have hcond := hm κ hκ
  have hqU : 2 ^ κ < U ^ κ := Nat.pow_lt_pow_left (by omega) (by omega)
  have hm1 : 1 ≤ m := by
    rw [hm_def]
    exact Nat.mul_pos hj0 (Nat.succ_pos _)
  have hmκ : m * κ ≤ M := by
    have hL := CC.log2_mul_le (a := 4 * U ^ 2) (b := κ) (by positivity) (by omega)
    set a := Nat.log 2 (4 * U ^ 2)
    set b := Nat.log 2 κ
    have hab : Nat.log 2 (4 * U ^ 2 * κ) + 1 ≤ (a + 2) * (b + 1) := by
      have : a + b + 2 ≤ (a + 2) * (b + 1) := by nlinarith [Nat.zero_le (a * b)]
      omega
    calc m * κ = j0 * (Nat.log 2 (4 * U ^ 2 * κ) + 1) * κ := by rw [hm_def]
      _ ≤ j0 * ((a + 2) * (b + 1)) * κ :=
          Nat.mul_le_mul_right κ (Nat.mul_le_mul_left j0 hab)
      _ = j0 * (a + 2) * κ * (b + 1) := by ring
      _ ≤ M := hM
  have hc := cover_count hU hodd (by omega) hκ hqU hm1 hcond hmκ hr
  have hpos : (0 : ℝ) < repCount U κ M r := lt_of_lt_of_le (by positivity) hc
  have hpos' : 0 < repCount U κ M r := by exact_mod_cast hpos
  unfold repCount at hpos'
  obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos'
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact ⟨S, hS.1, hS.2⟩

theorem coverL_n0one_false : coverL_n0one_false_stmt := by
  intro h
  have hc : H5.CoversBy 5 2 1 := h 5 2 1 ⟨2, rfl⟩ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hn : ¬ H5.CoversBy 5 2 1 := by
    unfold H5.CoversBy
    decide
  exact hn hc

end Collatz.Buchi.R3.OddNL
