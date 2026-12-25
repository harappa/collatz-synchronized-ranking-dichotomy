/-
The method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`): implementation of the module `U_AltChainL`.
Declarations: `exists_h`, `close_of_phase`, `altChainL`.
Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.F28b.UAltChainL`.

Written proof: claim (ii) of the construction of the alternating chain, and the proof of corollary `F28b.altChainL`.
Assembly: the parameters `params` (the blocks $(q_k, s_k)$), the $v$ of the word `blockWord` (first half of `shadowX`), the $h$ matching the phases
(`exists_h`), the chain (`timing`), the values at the chain points (`chain_value`), closeness (`close_of_phase`). Difference
from the written proof (same strength): the written proof puts the term $\log_2(1 + \theta/h)$ into the phase error; here the width $2A_k$ of $y_k \in [A_kh, A_k(h+2))$ is
absorbed by the $2A$ on the right side of the closeness bound `close_of_phase` ($2A_k \le \frac b8 2^Jh$ for $h \ge 16R_k/b$). The phase error is
$\lVert\varphi_k + \log_2h\rVert \le \delta_t/8 + \delta_k2^{-k-2} \le \delta_k/4$ ($\delta_k := \min(b/(2R_k), 1/4)$; $R_k$ is increasing in $k$).
-/
import CollatzProof.Buchi.R3.F28b.Defs
import CollatzProof.Buchi.R3.F28b.U_Basic
import CollatzProof.Buchi.R3.F28b.U_ShadowX
import CollatzProof.Buchi.R3.F28b.U_Timing
import CollatzProof.Buchi.R3.F28b.U_Params

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

open Collatz.Buchi

universe u v

namespace UAltChainL

/-- $\ln 2 \le 5/6$ ($\ln2 = \ln(4/3) + \ln(3/2) \le 1/3 + 1/2$). -/
theorem log_two_le : Real.log 2 ≤ 5 / 6 := by
  have h1 : Real.log (4 / 3 : ℝ) ≤ 4 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log (3 / 2 : ℝ) ≤ 3 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : Real.log (2 : ℝ) = Real.log (4 / 3) + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

/-- $\ln 2 \ge 1/2$ ($\ln(1/2) \le -1/2$). -/
theorem log_two_ge : 1 / 2 ≤ Real.log 2 := by
  have h1 : Real.log (1 / 2 : ℝ) ≤ 1 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log (1 / 2 : ℝ) = - Real.log 2 := by
    rw [one_div, Real.log_inv]
  linarith

/-- If $\lvert u\rvert \le 1/8$, then $\lvert1 - 2^{-u}\rvert \le \lvert u\rvert$ (the mean value theorem step in the written proof; here
from $\lvert e^x - 1 - x\rvert \le x^2$ and $\ln 2 \le 5/6$). -/
theorem abs_one_sub_rpow_le {u : ℝ} (hu : |u| ≤ 1 / 8) : |1 - (2 : ℝ) ^ (-u)| ≤ |u| := by
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 := log_two_le
  have hu0 := abs_nonneg u
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hxabs : |Real.log 2 * -u| = Real.log 2 * |u| := by
    rw [abs_mul, abs_neg, abs_of_pos hl0]
  have hx1 : |Real.log 2 * -u| ≤ 1 := by
    rw [hxabs]; nlinarith
  have key := Real.abs_exp_sub_one_sub_id_le hx1
  have hmain : |1 - Real.exp (Real.log 2 * -u)| ≤ |Real.log 2 * -u| + (Real.log 2 * -u) ^ 2 := by
    rw [abs_sub_comm]
    calc |Real.exp (Real.log 2 * -u) - 1|
        = |(Real.exp (Real.log 2 * -u) - 1 - Real.log 2 * -u) + Real.log 2 * -u| := by
          congr 1; ring
      _ ≤ |Real.exp (Real.log 2 * -u) - 1 - Real.log 2 * -u| + |Real.log 2 * -u| := abs_add_le _ _
      _ ≤ (Real.log 2 * -u) ^ 2 + |Real.log 2 * -u| := by linarith
      _ = |Real.log 2 * -u| + (Real.log 2 * -u) ^ 2 := by ring
  rw [← sq_abs (Real.log 2 * -u), hxabs] at hmain
  have hw0 : 0 ≤ Real.log 2 * |u| := mul_nonneg hl0.le hu0
  have hw1 : Real.log 2 * |u| ≤ 5 / 6 * |u| := mul_le_mul_of_nonneg_right hl1 hu0
  have hw2 : Real.log 2 * |u| ≤ 5 / 48 := by nlinarith
  have hw3 : (Real.log 2 * |u|) ^ 2 ≤ (Real.log 2 * |u|) * (5 / 48) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hw2 hw0
  linarith

/-- $R_k > 0$. -/
theorem Rk_pos (q s : ℕ → ℕ) (k : ℕ) : 0 < Rk q s k := by
  unfold Rk; positivity

theorem jsum_succ (s : ℕ → ℕ) (k : ℕ) : Jsum s (k + 1) = Jsum s k + s k := by
  unfold Jsum; exact Finset.sum_range_succ _ _

theorem jsum_mono (s : ℕ → ℕ) {k j : ℕ} (hkj : k ≤ j) : Jsum s k ≤ Jsum s j := by
  unfold Jsum; exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hkj)

/-- $R_{k+1} = R_k\cdot3^{q_k}/2^{s_k}$. -/
theorem Rk_succ (q s : ℕ → ℕ) (k : ℕ) :
    Rk q s (k + 1) = Rk q s k * ((3 : ℝ) ^ q k / (2 : ℝ) ^ s k) := by
  unfold Rk; rw [jsum_succ, jsum_succ, pow_add, pow_add, mul_div_mul_comm]

/-- If $2^{s_k} \le 3^{q_k}$ ($k < t$), then $R$ is increasing on $[0, t]$ ((3) in the written proof). -/
theorem Rk_mono {q s : ℕ → ℕ} {t : ℕ} (h23 : ∀ k, k < t → 2 ^ s k ≤ 3 ^ q k) :
    ∀ k j, k ≤ j → j ≤ t → Rk q s k ≤ Rk q s j := by
  intro k j hkj
  induction j, hkj using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ j hkj ih =>
    intro hjt
    have hj : j < t := by omega
    rw [Rk_succ]
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ q j / (2 : ℝ) ^ s j := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast h23 j hj
    have h2 := ih (by omega)
    have h3 := Rk_pos q s j
    nlinarith

/-- The phase formula: $\log_2(3^Q2^nh/\ell) = (Q\vartheta - \log_2\ell + \log_2h) + n$. -/
theorem logb_phase (Q n h l : ℕ) (hh : 0 < h) (hl : 0 < l) :
    Real.logb 2 (((3 ^ Q * 2 ^ n : ℕ) : ℝ) * (h : ℝ) / (l : ℝ)) =
      ((Q : ℝ) * vartheta - Real.logb 2 (l : ℝ) + Real.logb 2 (h : ℝ)) + ((n : ℤ) : ℝ) := by
  have h3 : ((3 : ℝ) ^ Q) ≠ 0 := by positivity
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hhr : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hlr : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  push_cast
  rw [Real.logb_div (mul_ne_zero (mul_ne_zero h3 h2) hhr) hlr, Real.logb_mul (mul_ne_zero h3 h2) hhr,
    Real.logb_mul h3 h2, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  unfold vartheta
  ring

/-- Downward induction for the phase error (the sum estimate in claim (ii) of the construction in the written proof):
$\lVert\varphi_k + L\rVert \le c + \delta_k2^{-k-2}$ ($1 \le k \le t$). -/
theorem phase_down {t : ℕ} {q : ℕ → ℕ} {lam : ℕ → ℕ} {δ : ℕ → ℝ} {L c : ℝ}
    (hlam : ∀ k, 1 ≤ k → k ≤ t → 0 < lam k)
    (hδmono : ∀ k, 1 ≤ k → k < t → δ (k + 1) ≤ δ k)
    (hδ0 : ∀ k, 0 ≤ δ k)
    (hstep : ∀ k, 1 ≤ k → k < t → ∃ n : ℤ,
        |(q k : ℝ) * vartheta - Real.logb 2 ((lam (k + 1) : ℝ) / (lam k : ℝ)) - n| <
          (1 / 2 : ℝ) ^ (k + 3) * δ k)
    (htop : distZ ((Jsum q t : ℝ) * vartheta - Real.logb 2 (lam t : ℝ) + L) ≤ c) :
    ∀ k, 1 ≤ k → k ≤ t →
      distZ ((Jsum q k : ℝ) * vartheta - Real.logb 2 (lam k : ℝ) + L) ≤ c + δ k * (1 / 2 : ℝ) ^ (k + 2) := by
  suffices H : ∀ d k, k + d = t → 1 ≤ k →
      distZ ((Jsum q k : ℝ) * vartheta - Real.logb 2 (lam k : ℝ) + L) ≤ c + δ k * (1 / 2 : ℝ) ^ (k + 2) by
    intro k hk1 hk2; exact H (t - k) k (by omega) hk1
  intro d
  induction d with
  | zero =>
    intro k hk _
    obtain rfl : k = t := by omega
    have : 0 ≤ δ k * (1 / 2 : ℝ) ^ (k + 2) := mul_nonneg (hδ0 k) (by positivity)
    linarith
  | succ d ih =>
    intro k hkd hk1
    have hkt : k < t := by omega
    have IH := ih (k + 1) (by omega) (by omega)
    rw [show k + 1 + 2 = k + 3 by ring] at IH
    obtain ⟨n, hn⟩ := hstep k hk1 hkt
    have hl1 : (lam (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hlam (k + 1) (by omega) (by omega)).ne'
    have hl0 : (lam k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hlam k hk1 hkt.le).ne'
    have hJ : (Jsum q (k + 1) : ℝ) = Jsum q k + q k := by rw [jsum_succ]; push_cast; ring
    have hlog : Real.logb 2 ((lam (k + 1) : ℝ) / lam k) =
        Real.logb 2 (lam (k + 1) : ℝ) - Real.logb 2 (lam k : ℝ) := Real.logb_div hl1 hl0
    have heq : (Jsum q k : ℝ) * vartheta - Real.logb 2 (lam k : ℝ) + L =
        (((Jsum q (k + 1) : ℝ) * vartheta - Real.logb 2 (lam (k + 1) : ℝ) + L) +
          -((q k : ℝ) * vartheta - Real.logb 2 ((lam (k + 1) : ℝ) / (lam k : ℝ)) - n)) + ((-n : ℤ) : ℝ) := by
      rw [hJ, hlog]; push_cast; ring
    rw [heq, distZ_add_int]
    have hp : (1 / 2 : ℝ) ^ (k + 3) = (1 / 2 : ℝ) ^ (k + 2) * (1 / 2) := by rw [pow_succ]
    have hp0 : 0 ≤ (1 / 2 : ℝ) ^ (k + 2) := by positivity
    have hm := mul_le_mul_of_nonneg_left (hδmono k hk1 hkt) hp0
    calc _ ≤ distZ ((Jsum q (k + 1) : ℝ) * vartheta - Real.logb 2 (lam (k + 1) : ℝ) + L) +
          |-((q k : ℝ) * vartheta - Real.logb 2 ((lam (k + 1) : ℝ) / (lam k : ℝ)) - n)| := distZ_add_le _ _
      _ ≤ c + δ (k + 1) * (1 / 2 : ℝ) ^ (k + 3) + (1 / 2 : ℝ) ^ (k + 3) * δ k := by
          rw [abs_neg]; linarith
      _ ≤ c + δ k * (1 / 2 : ℝ) ^ (k + 2) := by
          rw [hp]; nlinarith

/-- The final real estimate: if $A = RP$ ($P = 2^J$), $\varepsilon \le b/(8R)$, $16R/b \le h$, $Ph \le x$, then
$2A + Ah\varepsilon \le \frac b2(x+1)$. -/
theorem final_bound {R P b h ε x : ℝ} (hR : 0 < R) (hP : 0 < P) (hb : 0 < b) (hh : 0 ≤ h)
    (hε : ε ≤ b / (8 * R)) (hhR : 16 * R / b ≤ h) (hx : P * h ≤ x) :
    2 * (R * P) + (R * P) * h * ε ≤ b / 2 * (x + 1) := by
  have e1 : R * ε ≤ b / 8 := by
    rw [le_div_iff₀ (by positivity)] at hε; linarith
  have e2 : 16 * R ≤ b * h := by
    rw [div_le_iff₀ hb] at hhR; linarith
  have e3 : (R * P) * h * ε ≤ b / 8 * (P * h) := by
    have : (R * P) * h * ε = (R * ε) * (P * h) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  have e4 : 2 * (R * P) ≤ b / 8 * (P * h) := by
    nlinarith [mul_le_mul_of_nonneg_left e2 hP.le]
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have e5 : b * (P * h) ≤ b * x := mul_le_mul_of_nonneg_left hx hb.le
  nlinarith [mul_nonneg hb.le hx0]

end UAltChainL

/-- The $h$ matching the phase ("there is $h$ with $\lVert\log_2h + \varphi_t\rVert \le \delta_t/8$" in the written proof; it can be taken arbitrarily large). -/
theorem exists_h (φ η : ℝ) (hη : 0 < η) (H : ℕ) :
    ∃ h : ℕ, H ≤ h ∧ distZ (φ + Real.logb 2 (h : ℝ)) ≤ η := by
  have hl := UAltChainL.log_two_ge
  have hHr : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max (H : ℝ) (2 / η) + 1 := ⟨_, rfl⟩
  have hKH : (H : ℝ) ≤ K := by have := le_max_left (H : ℝ) (2 / η); linarith
  have hKη : 2 / η ≤ K := by have := le_max_right (H : ℝ) (2 / η); linarith
  have hK0 : 0 < K := by rw [hK]; have := le_max_left (H : ℝ) (2 / η); linarith
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌈φ + Real.logb 2 K⌉ := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) - φ := ⟨_, rfl⟩
  have hxK : Real.logb 2 K ≤ x := by
    have := Int.le_ceil (φ + Real.logb 2 K); rw [hx, hn]; linarith
  have h2x : K ≤ (2 : ℝ) ^ x := by
    calc K = (2 : ℝ) ^ (Real.logb 2 K) := (Real.rpow_logb (by norm_num) (by norm_num) hK0).symm
      _ ≤ (2 : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) hxK
  have h2xpos : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
  have hh1 : (2 : ℝ) ^ x ≤ (⌈(2 : ℝ) ^ x⌉₊ : ℝ) := Nat.le_ceil _
  have hh2 : (⌈(2 : ℝ) ^ x⌉₊ : ℝ) < (2 : ℝ) ^ x + 1 := Nat.ceil_lt_add_one h2xpos.le
  refine ⟨⌈(2 : ℝ) ^ x⌉₊, ?_, ?_⟩
  · have : (H : ℝ) ≤ (⌈(2 : ℝ) ^ x⌉₊ : ℝ) := by linarith
    exact_mod_cast this
  · have hNpos : (0 : ℝ) < (⌈(2 : ℝ) ^ x⌉₊ : ℝ) := lt_of_lt_of_le h2xpos hh1
    have hdiff : Real.logb 2 (⌈(2 : ℝ) ^ x⌉₊ : ℝ) - x =
        Real.logb 2 ((⌈(2 : ℝ) ^ x⌉₊ : ℝ) / (2 : ℝ) ^ x) := by
      rw [Real.logb_div hNpos.ne' h2xpos.ne', Real.logb_rpow (by norm_num) (by norm_num)]
    have hr1 : 1 ≤ (⌈(2 : ℝ) ^ x⌉₊ : ℝ) / (2 : ℝ) ^ x := by
      rw [le_div_iff₀ h2xpos]; linarith
    have hr2 : (⌈(2 : ℝ) ^ x⌉₊ : ℝ) / (2 : ℝ) ^ x ≤ 1 + η / 2 := by
      rw [div_le_iff₀ h2xpos]
      have h2η : 2 / η ≤ (2 : ℝ) ^ x := le_trans hKη h2x
      rw [div_le_iff₀ hη] at h2η
      nlinarith
    have hlog0 : 0 ≤ Real.logb 2 ((⌈(2 : ℝ) ^ x⌉₊ : ℝ) / (2 : ℝ) ^ x) :=
      Real.logb_nonneg (by norm_num) hr1
    have hlog1 : Real.logb 2 ((⌈(2 : ℝ) ^ x⌉₊ : ℝ) / (2 : ℝ) ^ x) ≤ η := by
      unfold Real.logb
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hr1)
      nlinarith [mul_le_mul_of_nonneg_left hl hη.le]
    calc distZ (φ + Real.logb 2 (⌈(2 : ℝ) ^ x⌉₊ : ℝ))
        ≤ |φ + Real.logb 2 (⌈(2 : ℝ) ^ x⌉₊ : ℝ) - n| := distZ_le _ n
      _ = |Real.logb 2 ((⌈(2 : ℝ) ^ x⌉₊ : ℝ) / (2 : ℝ) ^ x)| := by
          rw [← hdiff, hx]; congr 1; ring
      _ ≤ η := by rw [abs_of_nonneg hlog0]; exact hlog1

/-- The closeness estimate (last step of claim (ii) in the written proof; mean value theorem: $\lvert1 - 2^{-u}\rvert \le \lvert u\rvert$, $\lvert u\rvert \le 1/8$). -/
theorem close_of_phase {y A h lam : ℕ} {ε : ℝ} (hA : 0 < A) (hlam : 0 < lam) (hh : lam ≤ h)
    (hy1 : A * h ≤ y) (hy2 : y < A * (h + 2))
    (hph : distZ (Real.logb 2 ((A : ℝ) * (h : ℝ) / (lam : ℝ))) ≤ ε) (hε : ε ≤ 1 / 8) :
    ∃ m : ℕ, |(y : ℝ) - (lam : ℝ) * 2 ^ m| ≤ 2 * (A : ℝ) + (A : ℝ) * (h : ℝ) * ε := by
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hlr : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hhr : (lam : ℝ) ≤ h := by exact_mod_cast hh
  have hhpos : (0 : ℝ) < h := lt_of_lt_of_le hlr hhr
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (A : ℝ) * (h : ℝ) / (lam : ℝ) := ⟨_, rfl⟩
  have hXpos : 0 < X := by rw [hX]; positivity
  have hX1 : 1 ≤ X := by
    rw [hX, le_div_iff₀ hlr]; nlinarith
  rw [← hX] at hph
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.logb 2 X := ⟨_, rfl⟩
  rw [← hL] at hph
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.logb_nonneg (by norm_num) hX1
  have hr0 : 0 ≤ round L := by
    rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith)
  refine ⟨(round L).toNat, ?_⟩
  have hm : (((round L).toNat : ℕ) : ℝ) = ((round L : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hr0
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = L - round L := ⟨_, rfl⟩
  have hu1 : |u| ≤ ε := by rw [hu]; exact hph
  have hpow : (lam : ℝ) * 2 ^ (round L).toNat = (A : ℝ) * h * (2 : ℝ) ^ (-u) := by
    rw [← Real.rpow_natCast, hm, show ((round L : ℤ) : ℝ) = L + -u by rw [hu]; ring,
      Real.rpow_add (by norm_num), hL, Real.rpow_logb (by norm_num) (by norm_num) hXpos, hX]
    field_simp
  have hb : |1 - (2 : ℝ) ^ (-u)| ≤ |u| := UAltChainL.abs_one_sub_rpow_le (by linarith)
  have hy1r : (A : ℝ) * h ≤ y := by exact_mod_cast hy1
  have hy2r : (y : ℝ) < A * (h + 2) := by exact_mod_cast hy2
  rw [hpow]
  calc |(y : ℝ) - A * h * (2 : ℝ) ^ (-u)|
      = |((y : ℝ) - A * h) + A * h * (1 - (2 : ℝ) ^ (-u))| := by congr 1; ring
    _ ≤ |(y : ℝ) - A * h| + |(A : ℝ) * h * (1 - (2 : ℝ) ^ (-u))| := abs_add_le _ _
    _ ≤ 2 * A + A * h * ε := by
      have e1 : |(y : ℝ) - A * h| ≤ 2 * A := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have e2 : |(A : ℝ) * h * (1 - (2 : ℝ) ^ (-u))| ≤ A * h * ε := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ A * h)]
        exact mul_le_mul_of_nonneg_left (hb.trans hu1) (by positivity)
      linarith

/-- **Corollary `F28b.altChainL`**. -/
theorem altChainL : altChainL_stmt := by
  intro D hD b hb t ht lam hodd hedge N
  have hlam : ∀ k, 1 ≤ k → k ≤ t → 0 < lam k := fun k h1 h2 => by
    have := hodd k h1 h2; omega
  obtain ⟨q, s, hqs, hrat, hph⟩ := params hD hb hlam hedge
  obtain ⟨⟨v, hv, hpar⟩, -⟩ := shadowX (Jsum s t) (blockWord q s t)
  -- $R_k$ and $\delta_k$
  have hR0 : ∀ k, 0 < Rk q s k := UAltChainL.Rk_pos q s
  have h23 : ∀ k, k < t → 2 ^ s k ≤ 3 ^ q k := fun k hk => by
    have h1 := (hrat k hk).1
    have h2 : 2 ^ s k ≤ D * 2 ^ s k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hRle : ∀ k j, k ≤ j → j ≤ t → Rk q s k ≤ Rk q s j := UAltChainL.Rk_mono h23
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, δ = fun k => min (b / (2 * Rk q s k)) (1 / 4) := ⟨_, rfl⟩
  have hδ0 : ∀ k, 0 < δ k := fun k => by
    rw [hδ]; exact lt_min (by have := hR0 k; positivity) (by norm_num)
  have hδle : ∀ k j, k ≤ j → j ≤ t → δ j ≤ δ k := fun k j hkj hjt => by
    rw [hδ]
    exact min_le_min_right _ (div_le_div_of_nonneg_left hb.le (by have := hR0 k; positivity)
      (by linarith [hRle k j hkj hjt]))
  have hδb : ∀ k, δ k ≤ b / (2 * Rk q s k) := fun k => by rw [hδ]; exact min_le_left _ _
  have hδq : ∀ k, δ k ≤ 1 / 4 := fun k => by rw [hδ]; exact min_le_right _ _
  -- $h$
  obtain ⟨h, hH, hphase⟩ := exists_h ((Jsum q t : ℝ) * vartheta - Real.logb 2 (lam t : ℝ)) (δ t / 8)
    (by have := hδ0 t; positivity)
    ((∑ k ∈ Finset.range t, (2 * D * 2 ^ s k + 4 * 3 ^ q k)) + (∑ k ∈ Finset.range (t + 1), lam k)
      + ⌈∑ k ∈ Finset.range (t + 1), 16 * Rk q s k / b⌉₊ + N + 1)
  have hHt : ∀ k, k < t → 2 * D * 2 ^ s k + 4 * 3 ^ q k ≤ h := fun k hk => by
    have := Finset.single_le_sum (f := fun k => 2 * D * 2 ^ s k + 4 * 3 ^ q k)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
    omega
  have hHl : ∀ k, k ≤ t → lam k ≤ h := fun k hk => by
    have := Finset.single_le_sum (f := lam) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : k < t + 1))
    omega
  have hHR : ∀ k, k ≤ t → 16 * Rk q s k / b ≤ (h : ℝ) := fun k hk => by
    have h1 := Finset.single_le_sum (f := fun k => 16 * Rk q s k / b)
      (fun i _ => div_nonneg (mul_nonneg (by norm_num) (hR0 i).le) hb.le)
      (Finset.mem_range.mpr (by omega : k < t + 1))
    have h2 := Nat.le_ceil (∑ k ∈ Finset.range (t + 1), 16 * Rk q s k / b)
    have h3 : ⌈∑ k ∈ Finset.range (t + 1), 16 * Rk q s k / b⌉₊ ≤ h := by omega
    have h4 : (⌈∑ k ∈ Finset.range (t + 1), 16 * Rk q s k / b⌉₊ : ℝ) ≤ (h : ℝ) := by exact_mod_cast h3
    linarith
  have hhpos : 0 < h := by omega
  -- The chain
  have hh1 : ∀ k, k < t → D * (h + 2) * 2 ^ s k ≤ 3 ^ q k * h := fun k hk => by
    have h1 := (hrat k hk).1
    have h2 := hHt k hk
    have h3 : (D * 2 ^ s k + 1) * h ≤ 3 ^ q k * h := Nat.mul_le_mul_right _ h1
    have h4 : D * (h + 2) * 2 ^ s k = D * 2 ^ s k * h + 2 * (D * 2 ^ s k) := by ring
    rw [h4]; nlinarith
  have hh2 : ∀ k, k < t → 2 * 3 ^ q k * (h + 2) ≤ 3 * D * h * 2 ^ s k := fun k hk => by
    have h1 := (hrat k hk).2
    have h2 := hHt k hk
    have h3 : (2 * 3 ^ q k + 1) * h ≤ 3 * D * 2 ^ s k * h := Nat.mul_le_mul_right _ h1
    have h4 : 3 * D * h * 2 ^ s k = 3 * D * 2 ^ s k * h := by ring
    rw [h4]; nlinarith
  have hchain := timing (by omega : 2 ≤ D) hqs hv hpar hh1 hh2
  refine ⟨v + 2 ^ Jsum s t * h, ?_, _, hchain, ?_⟩
  · have : h ≤ 2 ^ Jsum s t * h := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  · intro k hk1 hk2
    obtain ⟨hyk, hTv⟩ := chain_value (fun i hi => (hqs i hi).2) hv hpar h k hk2
    show ∃ m : ℕ, |((T^[Jsum s k] (v + 2 ^ Jsum s t * h) : ℕ) : ℝ) - (lam k : ℝ) * 2 ^ m| ≤
      b / 2 * (((v + 2 ^ Jsum s t * h : ℕ) : ℝ) + 1)
    have hApos : 0 < 3 ^ Jsum q k * 2 ^ (Jsum s t - Jsum s k) := by positivity
    have hA2 : 2 * 3 ^ Jsum q k * 2 ^ (Jsum s t - Jsum s k) =
        2 * (3 ^ Jsum q k * 2 ^ (Jsum s t - Jsum s k)) := by ring
    have hy1 : (3 ^ Jsum q k * 2 ^ (Jsum s t - Jsum s k)) * h ≤ T^[Jsum s k] (v + 2 ^ Jsum s t * h) := by
      rw [hyk]; omega
    have hy2 : T^[Jsum s k] (v + 2 ^ Jsum s t * h) < (3 ^ Jsum q k * 2 ^ (Jsum s t - Jsum s k)) * (h + 2) := by
      rw [hyk]; rw [hA2] at hTv; linarith
    -- The phase
    have hdown := UAltChainL.phase_down (t := t) (q := q) (lam := lam) (δ := δ) (L := Real.logb 2 (h : ℝ))
      (c := δ t / 8) hlam (fun k hk1 hkt => hδle k (k + 1) (by omega) (by omega)) (fun k => (hδ0 k).le)
      (fun k hk1 hkt => by simpa only [hδ] using hph k hk1 hkt) hphase k hk1 hk2
    have hpk : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hph' : distZ (Real.logb 2 (((3 ^ Jsum q k * 2 ^ (Jsum s t - Jsum s k) : ℕ) : ℝ) * (h : ℝ) /
        (lam k : ℝ))) ≤ δ t / 8 + δ k / 8 := by
      rw [UAltChainL.logb_phase _ _ _ _ hhpos (hlam k hk1 hk2), distZ_add_int]
      have := mul_le_mul_of_nonneg_left hpk (hδ0 k).le
      norm_num at this ⊢
      linarith
    have hεk : δ t / 8 + δ k / 8 ≤ 1 / 8 := by linarith [hδq t, hδq k]
    obtain ⟨m, hm⟩ := close_of_phase hApos (hlam k hk1 hk2) (hHl k hk2) hy1 hy2 hph' hεk
    refine ⟨m, hm.trans ?_⟩
    -- The final estimate
    have hJ : Jsum s k ≤ Jsum s t := UAltChainL.jsum_mono s hk2
    have hAR : (((3 ^ Jsum q k * 2 ^ (Jsum s t - Jsum s k) : ℕ) : ℝ)) =
        Rk q s k * (2 : ℝ) ^ (Jsum s t) := by
      push_cast
      unfold Rk
      rw [show (2 : ℝ) ^ (Jsum s t) = (2 : ℝ) ^ (Jsum s t - Jsum s k) * (2 : ℝ) ^ (Jsum s k) by
        rw [← pow_add, Nat.sub_add_cancel hJ]]
      field_simp
    rw [hAR]
    have hR := hR0 k
    have hε' : δ t / 8 + δ k / 8 ≤ b / (8 * Rk q s k) := by
      have e1 := hδle k t hk2 le_rfl
      have e2 := hδb k
      have e3 : b / (2 * Rk q s k) / 4 = b / (8 * Rk q s k) := by
        field_simp; ring
      linarith
    have hx : (2 : ℝ) ^ (Jsum s t) * (h : ℝ) ≤ ((v + 2 ^ Jsum s t * h : ℕ) : ℝ) := by
      push_cast; linarith [(Nat.cast_nonneg v : (0 : ℝ) ≤ v)]
    exact UAltChainL.final_bound hR (by positivity) hb (Nat.cast_nonneg h) hε' (hHR k hk2) hx

end Collatz.Buchi.R3.F28b
