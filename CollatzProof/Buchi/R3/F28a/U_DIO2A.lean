/-
Implementation of module `U_DIO2A` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: the components (i)–(iv) of lemma `F28a.chainDioInh_stmt` in the written proof, and the Baker step (2) of the proof of the lemma of module `U_WIDTH3`.
The original-orientation form of `ChainDio.U_DioA` and `U_DioB` (bases 3 and 2 swapped, $\log_23$ replaced by $\log_32$).
The base-independent helpers of `ChainDio` (`UDioA.isChain_lower_diff`, `UDioB.abs_log_le`, `UDioB.half_le_log_two`, `UDioB.log_lin_ne_zero`)
are imported and used as they are.

Differences from the written proof (only in how the steps are written; the claims are the same):
* Instead of $\lvert s\rvert \le 3\rho_k/\ln3$ in (ii), as in `ChainDio`, $\lvert\ln w\rvert \le \tfrac65\rho_k$ ($\rho_k \le 1/6$) and
  $\lvert\log_3 w\rvert \le 2\lvert\ln w\rvert$ ($\ln3 \ge 1/2$) give $\tfrac{12}5\rho_k < 6ac'D^{-k}$. If $6ac'D^{-k} > 1/2$, the nearest integer suffices.
* The side $\lvert p\rvert > s$ of (iv) ($p \le 0$ or $p \ge s + 1$): from $1/2 < \log_32 < 1$, $\lvert s\log_32 - p\rvert > 1/2$, while
  the left-hand side is $(es)^{-\kappa_0}/\ln3 \le \tfrac65(es)^{-1} \le \tfrac65\cdot\tfrac25 < 1/2$ ($\kappa_0 \ge 1$, $e \ge 5/2$, $\ln3 \ge 5/6$).
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.TransCh.U_ChainB
import CollatzProof.Buchi.R3.TransCh.U_Mat23
import CollatzProof.Buchi.R3.ChainDio.U_DioA
import CollatzProof.Buchi.R3.ChainDio.U_DioB

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

namespace UDIO2A

/-- $\ln 3 \ge 5/6$ ($\ln 3 = \ln 2 + \ln(3/2) \ge 1/2 + (1 - 2/3)$). -/
theorem five_sixths_le_log_three : (5 : ℝ) / 6 ≤ Real.log 3 := by
  have h2 := ChainDio.UDioB.half_le_log_two
  have h32 := Real.one_sub_inv_le_log_of_pos (x := (3 : ℝ) / 2) (by norm_num)
  have e : Real.log 3 = Real.log 2 + Real.log ((3 : ℝ) / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [e]
  norm_num at h32 ⊢
  linarith

/-- $e \ge 5/2$ ($1 + 1 + 1/2 \le e$). -/
theorem five_halves_le_exp_one : (5 : ℝ) / 2 ≤ Real.exp 1 := by
  have := Real.quadratic_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num)
  norm_num at this ⊢
  linarith

/-- $\log_3 2 \in (1/2, 1)$ ($3 < 4$, $2 < 3$). -/
theorem logb_three_two_bounds : 1 / 2 < Real.logb 3 2 ∧ Real.logb 3 2 < 1 := by
  have l3p : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h34 : Real.log (3 : ℝ) < Real.log ((2 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h23 : Real.log (2 : ℝ) < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h34
  push_cast at h34
  rw [← Real.log_div_log]
  constructor
  · rw [lt_div_iff₀ l3p]; linarith
  · rw [div_lt_iff₀ l3p]; linarith

end UDIO2A

open UDIO2A

/-- (i) of lemma `F28a.chainDioInh_stmt`: $y_k/2 \le a2^{m} \le 3y_k/2$. -/
theorem dio_scale {D a : ℕ} {b : ℝ} {x yk m : ℕ} (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2)
    (hy : D * (x + 1) ≤ yk) (h : |(yk : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1)) :
    (yk : ℝ) / 2 ≤ a * (2 : ℝ) ^ m ∧ (a : ℝ) * (2 : ℝ) ^ m ≤ 3 * yk / 2 := by
  -- `hb0` is not needed ($b \le D/2$ and $x + 1 \ge 0$ suffice). It is only referenced on the next line, to keep the name in the signature
  have _hb0' := hb0
  have hyR : (D : ℝ) * ((x : ℝ) + 1) ≤ (yk : ℝ) := by exact_mod_cast hy
  have hx1 : (0 : ℝ) ≤ (x : ℝ) + 1 := by positivity
  have hbx : b * ((x : ℝ) + 1) ≤ (yk : ℝ) / 2 := by
    have := mul_le_mul_of_nonneg_right hb hx1
    linarith
  have h' := abs_le.mp h
  constructor
  · linarith [h'.2]
  · linarith [h'.1]

/-- (iii) of lemma `F28a.chainDioInh_stmt`: if $k < k'$, then $m < m'$ and $2^{m'-m} \le 6(2D)^{k'-k}$. -/
theorem dio_gap {D a : ℕ} {b : ℝ} {x t : ℕ} {y : ℕ → ℕ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hb0 : 0 ≤ b)
    (hb : b ≤ (D : ℝ) / 2) (hc : IsChain D x t y) {k k' : ℕ} (hk : 1 ≤ k) (hkk : k < k')
    (hk' : k' ≤ t) {m m' : ℕ} (h1 : |(y k : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1))
    (h2 : |(y k' : ℝ) - a * (2 : ℝ) ^ m'| ≤ b * (x + 1)) :
    m < m' ∧ (2 : ℝ) ^ (m' - m) ≤ 6 * (2 * (D : ℝ)) ^ (k' - k) := by
  have _ha' := ha
  have hD1 : 1 ≤ D := by omega
  -- (i) for two indices
  have hFk : D * (x + 1) ≤ y k := isChain_FD hc k hk (by omega)
  have hFk' : D * (x + 1) ≤ y k' := isChain_FD hc k' (by omega) hk'
  obtain ⟨s1, s2⟩ := dio_scale hb0 hb hFk h1
  obtain ⟨s1', s2'⟩ := dio_scale hb0 hb hFk' h2
  -- lower and upper bounds of the chain
  have hlow : D ^ (k' - k) * (y k + 1) ≤ y k' := ChainDio.UDioA.isChain_lower_diff hc hkk hk'
  have hDle : D ≤ D ^ (k' - k) := Nat.le_self_pow (by omega) D
  have hlow' : D * (y k + 1) ≤ y k' :=
    le_trans (Nat.mul_le_mul_right _ hDle) hlow
  have hup : y k' + 1 ≤ (2 * D) ^ (k' - k) * (y k + 1) := isChain_upper hD1 hc k k' hkk.le hk'
  have hyk1 : 1 ≤ y k := by
    have : D * (x + 1) ≥ 8 := by nlinarith
    omega
  have hlowR : (8 : ℝ) * ((y k : ℝ) + 1) ≤ (y k' : ℝ) := by
    have : 8 * (y k + 1) ≤ y k' := le_trans (Nat.mul_le_mul_right _ hD) hlow'
    exact_mod_cast this
  have hupR : (y k' : ℝ) + 1 ≤ (2 * (D : ℝ)) ^ (k' - k) * ((y k : ℝ) + 1) := by
    exact_mod_cast hup
  have hyk1R : (1 : ℝ) ≤ (y k : ℝ) := by exact_mod_cast hyk1
  have haR : (0 : ℝ) ≤ (a : ℝ) := by positivity
  -- m < m'
  have hmm : m < m' := by
    by_contra hcon
    have hle : m' ≤ m := by omega
    have hp : (2 : ℝ) ^ m' ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hle
    have : (a : ℝ) * (2 : ℝ) ^ m' ≤ (a : ℝ) * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hp haR
    linarith
  refine ⟨hmm, ?_⟩
  -- 2^(m'-m) * (a 2^m) = a 2^m'
  have hsplit : (2 : ℝ) ^ (m' - m) * ((a : ℝ) * (2 : ℝ) ^ m) = (a : ℝ) * (2 : ℝ) ^ m' := by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hmm.le]
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (m' - m) := by positivity
  have hP : (0 : ℝ) ≤ (2 * (D : ℝ)) ^ (k' - k) := by positivity
  -- 2^(m'-m) * y_k ≤ 3 y_{k'}
  have hA : (2 : ℝ) ^ (m' - m) * ((y k : ℝ) / 2) ≤ 3 * (y k' : ℝ) / 2 := by
    have := mul_le_mul_of_nonneg_left s1 h2pos
    rw [hsplit] at this
    linarith
  -- 3 y_{k'} < 3 (y_{k'} + 1) ≤ 3 (2D)^j (y_k + 1) ≤ 6 (2D)^j y_k
  have hB : (2 : ℝ) ^ (m' - m) * (y k : ℝ) ≤ (6 * (2 * (D : ℝ)) ^ (k' - k)) * (y k : ℝ) := by
    have hm : (2 * (D : ℝ)) ^ (k' - k) * ((y k : ℝ) + 1) ≤
        (2 * (D : ℝ)) ^ (k' - k) * (2 * (y k : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hP
    nlinarith
  exact le_of_mul_le_mul_right hB (by linarith)

/-- (ii) of lemma `F28a.chainDioInh_stmt`: $\mathrm{dist}(m\log_32 - \log_3\gamma, \mathbb Z) < 6ac'D^{-k}$. -/
theorem dio_dist {D a : ℕ} {γ c' : ℝ} {x k yk m L : ℕ} (hD : 1 ≤ D) (ha : 1 ≤ a) (hγ : 0 < γ)
    (hc' : 0 < c') (hyk : (D : ℝ) ^ k * (x + 1) ≤ yk) (hya : (yk : ℝ) / 2 ≤ a * (2 : ℝ) ^ m)
    (h : |(2 : ℝ) ^ m - γ * (3 : ℝ) ^ L| ≤ c' * x) :
    ∃ p : ℤ, |(m : ℝ) * Real.logb 3 2 - Real.logb 3 γ - p| < 6 * a * c' / (D : ℝ) ^ k := by
  have hDk : (1 : ℝ) ≤ (D : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hD)
  have hDk0 : (0 : ℝ) < (D : ℝ) ^ k := by linarith
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hY : (D : ℝ) ^ k * (x + 1) ≤ 2 * a * (2 : ℝ) ^ m := by linarith
  by_cases hbig : 1 / 2 < 6 * a * c' / (D : ℝ) ^ k
  · -- if the right-hand side exceeds 1/2, the nearest integer suffices
    exact ⟨round ((m : ℝ) * Real.logb 3 2 - Real.logb 3 γ), lt_of_le_of_lt (abs_sub_round _) hbig⟩
  · replace hbig := not_lt.mp hbig
    have h12 : 12 * a * c' ≤ (D : ℝ) ^ k := by
      rw [div_le_iff₀ hDk0] at hbig; linarith
    refine ⟨L, ?_⟩
    have hw0 : 0 < γ * (3 : ℝ) ^ L / (2 : ℝ) ^ m := by positivity
    have hwr : |1 - γ * (3 : ℝ) ^ L / (2 : ℝ) ^ m| ≤ c' * x / (2 : ℝ) ^ m := by
      have e : 1 - γ * (3 : ℝ) ^ L / (2 : ℝ) ^ m =
          ((2 : ℝ) ^ m - γ * (3 : ℝ) ^ L) / (2 : ℝ) ^ m := by
        field_simp
      rw [e, abs_div, abs_of_pos h2m]
      exact div_le_div_of_nonneg_right h h2m.le
    -- $6c'x \le 2^m$: $12ac'x \le D^kx \le D^k(x+1) \le 2a2^m$
    have h6 : 6 * c' * x ≤ (2 : ℝ) ^ m := by
      have t1 : 12 * a * c' * x ≤ (D : ℝ) ^ k * x := mul_le_mul_of_nonneg_right h12 hx
      have t2 : (D : ℝ) ^ k * x ≤ (D : ℝ) ^ k * (x + 1) := by nlinarith
      have t3 : (a : ℝ) * (6 * c' * x) ≤ (a : ℝ) * (2 : ℝ) ^ m := by linarith
      exact le_of_mul_le_mul_left t3 (by linarith)
    have hr6 : c' * x / (2 : ℝ) ^ m ≤ 1 / 6 := by
      rw [div_le_iff₀ h2m]; linarith
    have hlog := ChainDio.UDioB.abs_log_le _ _ hw0 hwr hr6
    have hlogb : Real.logb 3 (γ * (3 : ℝ) ^ L / (2 : ℝ) ^ m) =
        Real.logb 3 γ + L - m * Real.logb 3 2 := by
      rw [Real.logb_div (by positivity) (by positivity),
        Real.logb_mul (ne_of_gt hγ) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      ring
    have heq : (m : ℝ) * Real.logb 3 2 - Real.logb 3 γ - ((L : ℤ) : ℝ) =
        -Real.logb 3 (γ * (3 : ℝ) ^ L / (2 : ℝ) ^ m) := by
      rw [hlogb]; push_cast; ring
    rw [heq, abs_neg]
    -- $\ln 3 \ge 1/2$
    have l3 : (1 : ℝ) / 2 ≤ Real.log 3 :=
      le_trans ChainDio.UDioB.half_le_log_two (Real.log_le_log (by norm_num) (by norm_num))
    have hlb : |Real.logb 3 (γ * (3 : ℝ) ^ L / (2 : ℝ) ^ m)| ≤
        2 * |Real.log (γ * (3 : ℝ) ^ L / (2 : ℝ) ^ m)| := by
      rw [← Real.log_div_log, abs_div, abs_of_pos (by linarith : (0 : ℝ) < Real.log 3),
        div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg (Real.log (γ * (3 : ℝ) ^ L / (2 : ℝ) ^ m))]
    -- $\tfrac{12}{5}\cdot c'x/2^m < 6ac'/D^k$: $\tfrac{12}{5}c'xD^k < 3c'D^k(x+1) \le 6ac'2^m$
    have hfin : 12 / 5 * (c' * x / (2 : ℝ) ^ m) < 6 * a * c' / (D : ℝ) ^ k := by
      rw [lt_div_iff₀ hDk0]
      have e : 12 / 5 * (c' * x / (2 : ℝ) ^ m) * (D : ℝ) ^ k =
          (12 / 5 * (c' * x) * (D : ℝ) ^ k) / (2 : ℝ) ^ m := by ring
      rw [e, div_lt_iff₀ h2m]
      have hc'D : 0 < c' * (D : ℝ) ^ k := mul_pos hc' hDk0
      nlinarith [mul_le_mul_of_nonneg_left hY (by linarith : (0 : ℝ) ≤ 3 * c'),
        mul_pos hc'D (by linarith : (0 : ℝ) < 3 / 5 * x + 3)]
    linarith

/-- The Baker step of (iv) of lemma `F28a.chainDioInh_stmt` and of (2) of `U_WIDTH3`: $\lvert s\log_32 - p\rvert > (es)^{-\kappa_0}/\ln3$ (for every integer $p$).
`TransCh.matveev23` ($u = s$, $v = -p$, $B = s$; the case $\lvert p\rvert > s$ is trivial). -/
theorem dio_matveev (hM : MatveevCor23Hyp) {s : ℕ} (hs : 1 ≤ s) (p : ℤ) :
    (Real.exp 1 * s) ^ (-kappa0) / Real.log 3 < |(s : ℝ) * Real.logb 3 2 - p| := by
  have l3 := five_sixths_le_log_three
  have l3p : 0 < Real.log 3 := by linarith
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have he := five_halves_le_exp_one
  have hX2 : 5 / 2 ≤ Real.exp 1 * (s : ℝ) := by nlinarith
  have hX0 : 0 < Real.exp 1 * (s : ℝ) := by linarith
  obtain ⟨hθ1, hθ2⟩ := logb_three_two_bounds
  by_cases hp : 1 ≤ p ∧ p ≤ (s : ℤ)
  · -- $1 \le p \le s$: Matveev ($u = s$, $v = -p$, $B = s$)
    obtain ⟨hp1, hp2⟩ := hp
    have hpm : ((p.toNat : ℤ) : ℝ) = (p : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hpR2 : (p : ℝ) ≤ s := by exact_mod_cast hp2
    have hΛ0 : (s : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3 ≠ 0 := by
      have := ChainDio.UDioB.log_lin_ne_zero p.toNat s hs
      rw [← hpm]; push_cast
      intro h0; apply this; linarith
    have hΛ : (((s : ℤ)) : ℝ) * Real.log 2 + ((-p : ℤ) : ℝ) * Real.log 3 ≠ 0 := by
      push_cast
      intro h0; apply hΛ0; linarith
    have hu : |(((s : ℤ)) : ℝ)| ≤ s := by
      push_cast; rw [abs_of_nonneg (by linarith)]
    have hv : |((-p : ℤ) : ℝ)| ≤ s := by
      push_cast; rw [abs_neg, abs_of_pos (by linarith)]; exact hpR2
    have hm := matveev23 hM s (-p) hΛ s hs' hu hv
    have hcast : (((s : ℤ)) : ℝ) * Real.log 2 + ((-p : ℤ) : ℝ) * Real.log 3 =
        (s : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3 := by push_cast; ring
    rw [hcast] at hm
    have hpos : 0 < |(s : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3| := abs_pos.mpr hΛ0
    -- $\lvert\Lambda\rvert > (es)^{-\kappa_0}$
    have hlow : (Real.exp 1 * s) ^ (-kappa0) <
        |(s : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3| := by
      rw [Real.rpow_def_of_pos hX0, ← Real.exp_log hpos]
      apply Real.exp_lt_exp.mpr
      linarith
    -- $\lvert s\log_32 - p\rvert = \lvert\Lambda\rvert/\ln3$
    have hdiv : (s : ℝ) * Real.logb 3 2 - p =
        ((s : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3) / Real.log 3 := by
      rw [← Real.log_div_log]; field_simp
    rw [hdiv, abs_div, abs_of_pos l3p]
    exact div_lt_div_of_pos_right hlow l3p
  · -- $p \le 0$ or $p > s$: $\lvert s\log_32 - p\rvert > 1/2$, and the left-hand side is at most $1/2$
    have hfar : 1 / 2 < |(s : ℝ) * Real.logb 3 2 - p| := by
      rw [lt_abs]
      rcases not_and_or.mp hp with h1 | h1
      · left
        have : (p : ℝ) ≤ 0 := by
          have : p ≤ 0 := by omega
          exact_mod_cast this
        nlinarith
      · right
        have : (s : ℝ) + 1 ≤ p := by
          have : (s : ℤ) + 1 ≤ p := by omega
          exact_mod_cast this
        nlinarith
    have hk := one_le_kappa0
    have hsmall : (Real.exp 1 * s) ^ (-kappa0) ≤ 2 / 5 := by
      calc (Real.exp 1 * s) ^ (-kappa0) ≤ (Real.exp 1 * s) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (Real.exp 1 * s)⁻¹ := Real.rpow_neg_one _
        _ ≤ 2 / 5 := by
            rw [inv_eq_one_div, div_le_div_iff₀ hX0 (by norm_num)]; linarith
    have hq : (Real.exp 1 * s) ^ (-kappa0) / Real.log 3 ≤ 1 / 2 := by
      rw [div_le_iff₀ l3p]; nlinarith
    linarith

end Collatz.Buchi.R3.F28a
