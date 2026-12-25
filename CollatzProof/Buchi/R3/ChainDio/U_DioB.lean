/-
Implementation of module `U_DioB` of the mirror lemmas (`ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P`).
Written proof: part (ii) (`dioP_dist`) and the Baker step of part (iv) (`dioP_matveev`) of the proof of Lemma `ChainDio.chainDioInhP`.
Upstream is `TransCh.U_Mat23`.
-/
import CollatzProof.Buchi.R3.ChainDio.Statements
import CollatzProof.Buchi.R3.TransCh.U_Mat23

set_option autoImplicit false

namespace Collatz.Buchi.R3.ChainDio

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

namespace UDioB

/-- $\ln 2 \ge 1/2$ ($1 - 1/2 \le \ln2$). -/
theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

/-- If $0 < w$ and $\lvert 1 - w\rvert \le r \le 1/6$, then $\lvert\ln w\rvert \le \tfrac65 r$
($\ln w \le w - 1$ and $-\ln w = \ln w^{-1} \le w^{-1} - 1 = (1-w)/w$, $w \ge 5/6$). -/
theorem abs_log_le (w r : ℝ) (hw : 0 < w) (h : |1 - w| ≤ r) (hr : r ≤ 1 / 6) :
    |Real.log w| ≤ 6 / 5 * r := by
  have hr0 : 0 ≤ r := le_trans (abs_nonneg _) h
  have h1 := Real.log_le_sub_one_of_pos hw
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hw)
  rw [Real.log_inv] at h2
  rw [abs_le] at h
  have hw5 : 5 / 6 ≤ w := by linarith [h.2]
  have hinv : w⁻¹ - 1 ≤ 6 / 5 * r := by
    have : w⁻¹ ≤ 1 + 6 / 5 * r := by
      rw [inv_eq_one_div, div_le_iff₀ hw]
      nlinarith [mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ w - 5 / 6)]
    linarith
  rw [abs_le]
  constructor
  · linarith
  · linarith [h.1]

/-- $\log_2 3 \in (3/2, 2)$ ($8 < 9$, $3 < 4$). -/
theorem logb_two_three_bounds : 3 / 2 < Real.logb 2 3 ∧ Real.logb 2 3 < 2 := by
  have l2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h89 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h34 : Real.log (3 : ℝ) < Real.log ((2 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h89
  rw [Real.log_pow] at h34
  push_cast at h89 h34
  rw [← Real.log_div_log]
  constructor
  · rw [lt_div_iff₀ l2p]; linarith
  · rw [div_lt_iff₀ l2p]; linarith

/-- If $s \ge 0$ and $m \ge 1$, then $s\ln3 - m\ln2 \ne 0$ ($3^s \ne 2^m$: $2^m$ is even, $3^s$ is odd). -/
theorem log_lin_ne_zero (s m : ℕ) (hm : 1 ≤ m) :
    (s : ℝ) * Real.log 3 - (m : ℝ) * Real.log 2 ≠ 0 := by
  intro h0
  have hlog : Real.log ((3 : ℝ) ^ s) = Real.log ((2 : ℝ) ^ m) := by
    rw [Real.log_pow, Real.log_pow]; linarith
  have hR : (3 : ℝ) ^ s = (2 : ℝ) ^ m := by
    have e1 := Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ s)
    have e2 := Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)
    rw [← e1, ← e2, hlog]
  have hN : (3 : ℕ) ^ s = 2 ^ m := by exact_mod_cast hR
  have hd : 2 ∣ (3 : ℕ) ^ s := hN ▸ dvd_pow_self 2 (by omega : m ≠ 0)
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd
  omega

end UDioB

/-- Part (ii): $\mathrm{dist}(n\log_23 - \log_2\gamma, \mathbb Z) < 6ac'D^{-k}$. -/
theorem dioP_dist {D a : ℕ} {γ c' : ℝ} {x k yk n L : ℕ} (hD : 1 ≤ D) (ha : 1 ≤ a) (hγ : 0 < γ)
    (hc' : 0 < c') (hyk : (D : ℝ) ^ k * (x + 1) ≤ yk) (hya : (yk : ℝ) / 2 ≤ a * (3 : ℝ) ^ n)
    (h : |(3 : ℝ) ^ n - γ * (2 : ℝ) ^ L| ≤ c' * x) :
    ∃ p : ℤ, |(n : ℝ) * Real.logb 2 3 - Real.logb 2 γ - p| < 6 * a * c' / (D : ℝ) ^ k := by
  have hDk : (1 : ℝ) ≤ (D : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hD)
  have hDk0 : (0 : ℝ) < (D : ℝ) ^ k := by linarith
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hY : (D : ℝ) ^ k * (x + 1) ≤ 2 * a * (3 : ℝ) ^ n := by linarith
  by_cases hbig : 1 / 2 < 6 * a * c' / (D : ℝ) ^ k
  · -- If the right-hand side exceeds 1/2, the nearest integer suffices
    exact ⟨round ((n : ℝ) * Real.logb 2 3 - Real.logb 2 γ), lt_of_le_of_lt (abs_sub_round _) hbig⟩
  · replace hbig := not_lt.mp hbig
    have h12 : 12 * a * c' ≤ (D : ℝ) ^ k := by
      rw [div_le_iff₀ hDk0] at hbig; linarith
    refine ⟨L, ?_⟩
    have hw0 : 0 < γ * (2 : ℝ) ^ L / (3 : ℝ) ^ n := by positivity
    have hwr : |1 - γ * (2 : ℝ) ^ L / (3 : ℝ) ^ n| ≤ c' * x / (3 : ℝ) ^ n := by
      have e : 1 - γ * (2 : ℝ) ^ L / (3 : ℝ) ^ n =
          ((3 : ℝ) ^ n - γ * (2 : ℝ) ^ L) / (3 : ℝ) ^ n := by
        field_simp
      rw [e, abs_div, abs_of_pos h3n]
      exact div_le_div_of_nonneg_right h h3n.le
    -- $6c'x \le 3^n$: $12ac'x \le D^kx \le D^k(x+1) \le 2a3^n$
    have h6 : 6 * c' * x ≤ (3 : ℝ) ^ n := by
      have t1 : 12 * a * c' * x ≤ (D : ℝ) ^ k * x := mul_le_mul_of_nonneg_right h12 hx
      have t2 : (D : ℝ) ^ k * x ≤ (D : ℝ) ^ k * (x + 1) := by nlinarith
      have t3 : (a : ℝ) * (6 * c' * x) ≤ (a : ℝ) * (3 : ℝ) ^ n := by linarith
      exact le_of_mul_le_mul_left t3 (by linarith)
    have hr6 : c' * x / (3 : ℝ) ^ n ≤ 1 / 6 := by
      rw [div_le_iff₀ h3n]; linarith
    have hlog := UDioB.abs_log_le _ _ hw0 hwr hr6
    have hlogb : Real.logb 2 (γ * (2 : ℝ) ^ L / (3 : ℝ) ^ n) =
        Real.logb 2 γ + L - n * Real.logb 2 3 := by
      rw [Real.logb_div (by positivity) (by positivity),
        Real.logb_mul (ne_of_gt hγ) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      ring
    have heq : (n : ℝ) * Real.logb 2 3 - Real.logb 2 γ - ((L : ℤ) : ℝ) =
        -Real.logb 2 (γ * (2 : ℝ) ^ L / (3 : ℝ) ^ n) := by
      rw [hlogb]; push_cast; ring
    rw [heq, abs_neg]
    have l2 := UDioB.half_le_log_two
    have hlb : |Real.logb 2 (γ * (2 : ℝ) ^ L / (3 : ℝ) ^ n)| ≤
        2 * |Real.log (γ * (2 : ℝ) ^ L / (3 : ℝ) ^ n)| := by
      rw [← Real.log_div_log, abs_div, abs_of_pos (by linarith : (0 : ℝ) < Real.log 2),
        div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg (Real.log (γ * (2 : ℝ) ^ L / (3 : ℝ) ^ n))]
    -- $\tfrac{12}{5}\cdot c'x/3^n < 6ac'/D^k$: $\tfrac{12}{5}c'xD^k < 3c'D^k(x+1) \le 6ac'3^n$
    have hfin : 12 / 5 * (c' * x / (3 : ℝ) ^ n) < 6 * a * c' / (D : ℝ) ^ k := by
      rw [lt_div_iff₀ hDk0]
      have e : 12 / 5 * (c' * x / (3 : ℝ) ^ n) * (D : ℝ) ^ k =
          (12 / 5 * (c' * x) * (D : ℝ) ^ k) / (3 : ℝ) ^ n := by ring
      rw [e, div_lt_iff₀ h3n]
      have hc'D : 0 < c' * (D : ℝ) ^ k := mul_pos hc' hDk0
      nlinarith [mul_le_mul_of_nonneg_left hY (by linarith : (0 : ℝ) ≤ 3 * c'),
        mul_pos hc'D (by linarith : (0 : ℝ) < 3 / 5 * x + 3)]
    linarith

/-- The Baker step of part (iv): $\lVert s\log_23\rVert > (2es)^{-\kappa_0}/\ln2$ (for every integer `p`). -/
theorem dioP_matveev (hM : MatveevCor23Hyp) {s : ℕ} (hs : 1 ≤ s) (p : ℤ) :
    (2 * Real.exp 1 * s) ^ (-kappa0) / Real.log 2 < |(s : ℝ) * Real.logb 2 3 - p| := by
  have l2 := UDioB.half_le_log_two
  have l2p : 0 < Real.log 2 := by linarith
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have he : 2 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
  have hX4 : 4 ≤ 2 * Real.exp 1 * (s : ℝ) := by nlinarith
  have hX0 : 0 < 2 * Real.exp 1 * (s : ℝ) := by linarith
  obtain ⟨hθ1, hθ2⟩ := UDioB.logb_two_three_bounds
  by_cases hp : 2 ≤ p ∧ p ≤ 2 * (s : ℤ)
  · -- $2 \le p \le 2s$: Matveev ($u = -p$, $v = s$, $B = 2s$)
    obtain ⟨hp1, hp2⟩ := hp
    have hpm : ((p.toNat : ℤ) : ℝ) = (p : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp1
    have hpR2 : (p : ℝ) ≤ 2 * s := by exact_mod_cast hp2
    have hΛ0 : (s : ℝ) * Real.log 3 - (p : ℝ) * Real.log 2 ≠ 0 := by
      have := UDioB.log_lin_ne_zero s p.toNat (by omega)
      rw [← hpm]; push_cast; exact this
    have hΛ : ((-p : ℤ) : ℝ) * Real.log 2 + (((s : ℤ)) : ℝ) * Real.log 3 ≠ 0 := by
      push_cast
      intro h0; apply hΛ0; linarith
    have hB : (1 : ℝ) ≤ 2 * s := by linarith
    have hu : |((-p : ℤ) : ℝ)| ≤ 2 * s := by
      push_cast; rw [abs_neg, abs_of_pos (by linarith)]; exact hpR2
    have hv : |(((s : ℤ)) : ℝ)| ≤ 2 * s := by
      push_cast; rw [abs_of_nonneg (by linarith)]; linarith
    have hm := matveev23 hM (-p) s hΛ (2 * s) hB hu hv
    have hcast : ((-p : ℤ) : ℝ) * Real.log 2 + (((s : ℤ)) : ℝ) * Real.log 3 =
        (s : ℝ) * Real.log 3 - (p : ℝ) * Real.log 2 := by push_cast; ring
    rw [hcast] at hm
    have hpos : 0 < |(s : ℝ) * Real.log 3 - (p : ℝ) * Real.log 2| := abs_pos.mpr hΛ0
    -- $\lvert\Lambda\rvert > (2es)^{-\kappa_0}$
    have hlow : (2 * Real.exp 1 * s) ^ (-kappa0) <
        |(s : ℝ) * Real.log 3 - (p : ℝ) * Real.log 2| := by
      rw [Real.rpow_def_of_pos hX0, ← Real.exp_log hpos]
      apply Real.exp_lt_exp.mpr
      have e : Real.exp 1 * (2 * (s : ℝ)) = 2 * Real.exp 1 * s := by ring
      rw [e] at hm
      linarith
    -- $\lvert s\log_23 - p\rvert = \lvert\Lambda\rvert/\ln2$
    have hdiv : (s : ℝ) * Real.logb 2 3 - p =
        ((s : ℝ) * Real.log 3 - (p : ℝ) * Real.log 2) / Real.log 2 := by
      rw [← Real.log_div_log]; field_simp
    rw [hdiv, abs_div, abs_of_pos l2p]
    exact div_lt_div_of_pos_right hlow l2p
  · -- $p \le 1$ or $p > 2s$: $\lvert s\log_23 - p\rvert > 1/2$, while the left-hand side is at most $1/2$
    have hfar : 1 / 2 < |(s : ℝ) * Real.logb 2 3 - p| := by
      rw [lt_abs]
      rcases not_and_or.mp hp with h1 | h1
      · left
        have : (p : ℝ) ≤ 1 := by
          have : p ≤ 1 := by omega
          exact_mod_cast this
        nlinarith
      · right
        have : (2 : ℝ) * s + 1 ≤ p := by
          have : 2 * (s : ℤ) + 1 ≤ p := by omega
          exact_mod_cast this
        nlinarith
    have hk := one_le_kappa0
    have hsmall : (2 * Real.exp 1 * s) ^ (-kappa0) ≤ 1 / 4 := by
      calc (2 * Real.exp 1 * s) ^ (-kappa0) ≤ (2 * Real.exp 1 * s) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (2 * Real.exp 1 * s)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 4 := by
            rw [inv_eq_one_div, div_le_div_iff₀ hX0 (by norm_num)]; linarith
    have hq : (2 * Real.exp 1 * s) ^ (-kappa0) / Real.log 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ l2p]; linarith
    linarith

end Collatz.Buchi.R3.ChainDio
