/-
Implementation of module `U_DioC` of the base `TransCh.transCh` and the mirror lemmas (`ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P`).
Written proof: the last two steps of the proof of Lemma `ChainDio.chainDioInhP` (the comparison and the counting in part (iv)),
and the monotonicity.

Differences from the written proof (only in how the steps are written; the claims are the same):
* The upper bound $\varsigma < 2 + t\log_3(2D)$ of (iii) is shown with $\ln6 < \ln9 = 2\ln3$ and $k'-k \le t$ instead of the written proof's numerical $\log_36 < 1.64$.
* The last step of (iv), $D^k < 12ac'\ln2\,(2e\varsigma)^{\kappa_0}$, is written in the logarithmic form $k\ln D < \ln(12ac'\ln2) + \kappa_0\ln(2e\varsigma)$.
* $g'(t)/t \to 0$: for $t \ge 1$, $2e(2 + tL) \le 2e(2+L)\,t$ ($L := \log_3(2D)$) gives the upper bound $\ln(2e(2+L)) + \ln t$ for the logarithm,
  and we squeeze with $\ln t/t \to 0$ (`Real.tendsto_pow_log_div_mul_add_atTop`). $a$, $c'$ are arbitrary reals (the term $12ac'\ln2$ is a constant).
-/
import CollatzProof.Buchi.R3.ChainDio.Statements
import CollatzProof.Buchi.R3.ChainDio.U_DioA
import CollatzProof.Buchi.R3.ChainDio.U_DioB
import CollatzProof.Buchi.R3.TransCh.U_Count
import CollatzProof.Buchi.R3.TransCh.U_Tools

set_option autoImplicit false

namespace Collatz.Buchi.R3.ChainDio

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

namespace UDioC

/-- $\kappa_0 = C_1(2)\ln2\ln3 \ge 0$ ($C_1(2) > 0$). -/
theorem kappa0_nonneg : 0 ≤ kappa0 := by
  unfold kappa0 matveevC1
  positivity

/-- $L := \log_3(2D) \ge 0$ ($D \ge 1$). -/
theorem logb3_nonneg {D : ℕ} (hD : 1 ≤ D) : 0 ≤ Real.logb 3 (2 * (D : ℝ)) := by
  have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  exact Real.logb_nonneg (by norm_num) (by linarith)

/-- $2e(2 + tL) \ge 4e > 1$. -/
theorem one_le_Y {D : ℕ} (hD : 1 ≤ D) (t : ℕ) :
    1 ≤ 2 * Real.exp 1 * (2 + (t : ℝ) * Real.logb 3 (2 * (D : ℝ))) := by
  have hL := logb3_nonneg hD
  have htL : 0 ≤ (t : ℝ) * Real.logb 3 (2 * (D : ℝ)) := mul_nonneg (Nat.cast_nonneg t) hL
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  nlinarith

/-- The step combining parts (iii) and (iv): for two elements $k < k'$ of $\mathcal K$, $k < g'(t; a, c')$. -/
theorem lt_gP_of_pair (hM : MatveevCor23Hyp) {D a : ℕ} {b γ c' : ℝ} (hD : 8 ≤ D) (ha : 1 ≤ a)
    (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2) (hγ : 0 < γ) (hc' : 0 < c') {x t : ℕ} {y : ℕ → ℕ}
    (hy : IsChain D x t y) {k k' : ℕ} (hk : 1 ≤ k) (hkk : k < k') (hk' : k' ≤ t) {n n' L L' : ℕ}
    (h1 : |(y k : ℝ) - a * (3 : ℝ) ^ n| ≤ b * (x + 1))
    (h1' : |(3 : ℝ) ^ n - γ * (2 : ℝ) ^ L| ≤ c' * x)
    (h2 : |(y k' : ℝ) - a * (3 : ℝ) ^ n'| ≤ b * (x + 1))
    (h2' : |(3 : ℝ) ^ n' - γ * (2 : ℝ) ^ L'| ≤ c' * x) :
    (k : ℝ) < gP D t a c' := by
  have hD1 : 1 ≤ D := by omega
  have hDR : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 1 < D)
  have hlD : 0 < Real.log (D : ℝ) := Real.log_pos hDR
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hA : (0 : ℝ) < 12 * (a : ℝ) * c' := mul_pos (mul_pos (by norm_num) haR) hc'
  have hk0 := kappa0_nonneg
  -- (iii): n < n' and 3^ς ≤ 6(2D)^(k'-k)
  obtain ⟨hnn, hpow⟩ := dioP_gap hD ha hb0 hb hy hk hkk hk' h1 h2
  -- (i) and the chain lower bound (the input to (ii))
  have hFk : FD D (y k) x := isChain_FD hy k hk (by omega)
  have hFk' : FD D (y k') x := isChain_FD hy k' (by omega) hk'
  have hs1 := (dioP_scale hb0 hb hFk h1).1
  have hs1' := (dioP_scale hb0 hb hFk' h2).1
  have hlowk : (D : ℝ) ^ k * ((x : ℝ) + 1) ≤ (y k : ℝ) := by
    exact_mod_cast isChain_lower hy k hk (by omega)
  have hlowk' : (D : ℝ) ^ k' * ((x : ℝ) + 1) ≤ (y k' : ℝ) := by
    exact_mod_cast isChain_lower hy k' (by omega) hk'
  -- (ii): at the two indices
  obtain ⟨p, hp⟩ := dioP_dist hD1 ha hγ hc' hlowk hs1 h1'
  obtain ⟨p', hp'⟩ := dioP_dist hD1 ha hγ hc' hlowk' hs1' h2'
  -- ς := n' - n
  obtain ⟨s, hs_def⟩ : ∃ s, s = n' - n := ⟨_, rfl⟩
  rw [← hs_def] at hpow
  have hs : 1 ≤ s := by omega
  have hsR : (s : ℝ) = (n' : ℝ) - (n : ℝ) := by rw [hs_def, Nat.cast_sub hnn.le]
  have hsR1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  -- (iv): the difference satisfies ‖ς log₂3‖ < 12ac'/D^k
  have hdiff : |(s : ℝ) * Real.logb 2 3 - ((p' - p : ℤ) : ℝ)| < 12 * (a : ℝ) * c' / (D : ℝ) ^ k := by
    have e : (s : ℝ) * Real.logb 2 3 - ((p' - p : ℤ) : ℝ) =
        ((n' : ℝ) * Real.logb 2 3 - Real.logb 2 γ - (p' : ℝ)) -
          ((n : ℝ) * Real.logb 2 3 - Real.logb 2 γ - (p : ℝ)) := by
      rw [hsR]; push_cast; ring
    rw [e]
    have hDk : (0 : ℝ) < (D : ℝ) ^ k := by positivity
    have hle : 6 * (a : ℝ) * c' / (D : ℝ) ^ k' ≤ 6 * (a : ℝ) * c' / (D : ℝ) ^ k :=
      div_le_div_of_nonneg_left (by positivity) hDk (pow_le_pow_right₀ hDR.le hkk.le)
    have e2 : 12 * (a : ℝ) * c' / (D : ℝ) ^ k =
        6 * (a : ℝ) * c' / (D : ℝ) ^ k + 6 * (a : ℝ) * c' / (D : ℝ) ^ k := by ring
    rw [e2]
    calc _ ≤ |(n' : ℝ) * Real.logb 2 3 - Real.logb 2 γ - (p' : ℝ)| +
          |(n : ℝ) * Real.logb 2 3 - Real.logb 2 γ - (p : ℝ)| := abs_sub _ _
      _ < _ := by linarith
  -- The Matveev step
  have hMat := dioP_matveev hM hs (p' - p)
  have hZ : (2 * Real.exp 1 * s) ^ (-kappa0) / Real.log 2 < 12 * (a : ℝ) * c' / (D : ℝ) ^ k :=
    lt_trans hMat hdiff
  have hspos : (0 : ℝ) < 2 * Real.exp 1 * s := mul_pos (by positivity) (by linarith)
  have hrp : (0 : ℝ) < (2 * Real.exp 1 * s) ^ (-kappa0) := Real.rpow_pos_of_pos hspos _
  have hZpos : (0 : ℝ) < (2 * Real.exp 1 * s) ^ (-kappa0) / Real.log 2 := div_pos hrp hl2
  have hlog := Real.log_lt_log hZpos hZ
  rw [Real.log_div hrp.ne' hl2.ne', Real.log_rpow hspos,
    Real.log_div hA.ne' (by positivity), Real.log_pow] at hlog
  -- ς < 2 + t log₃(2D)
  have hD2 : (0 : ℝ) < 2 * (D : ℝ) := by linarith
  have h3s : (s : ℝ) * Real.log 3 ≤ Real.log 6 + ((k' - k : ℕ) : ℝ) * Real.log (2 * (D : ℝ)) := by
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_mul (by norm_num) (pow_pos hD2 _).ne', Real.log_pow] at this
  have h69 : Real.log 6 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hkt : ((k' - k : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : k' - k ≤ t)
  have hl2D : 0 ≤ Real.log (2 * (D : ℝ)) := Real.log_nonneg (by linarith)
  have hkt2 : ((k' - k : ℕ) : ℝ) * Real.log (2 * (D : ℝ)) ≤ (t : ℝ) * Real.log (2 * (D : ℝ)) :=
    mul_le_mul_of_nonneg_right hkt hl2D
  have hY' : (2 + (t : ℝ) * (Real.log (2 * (D : ℝ)) / Real.log 3)) * Real.log 3 =
      2 * Real.log 3 + (t : ℝ) * Real.log (2 * (D : ℝ)) := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hl3.ne']
  have hsle : (s : ℝ) ≤ 2 + (t : ℝ) * Real.logb 3 (2 * (D : ℝ)) := by
    refine le_of_mul_le_mul_right ?_ hl3
    rw [show Real.logb 3 (2 * (D : ℝ)) = Real.log (2 * (D : ℝ)) / Real.log 3 from rfl, hY']
    linarith
  have hsY : 2 * Real.exp 1 * s ≤ 2 * Real.exp 1 * (2 + (t : ℝ) * Real.logb 3 (2 * (D : ℝ))) :=
    mul_le_mul_of_nonneg_left hsle (by positivity)
  have hlsY := Real.log_le_log hspos hsY
  have hmono := mul_le_mul_of_nonneg_left hlsY hk0
  -- Together: k ln D < ln(12ac' ln2) + κ₀ ln Y
  have hlogA : Real.log (12 * (a : ℝ) * c' * Real.log 2) =
      Real.log (12 * (a : ℝ) * c') + Real.log (Real.log 2) := Real.log_mul hA.ne' hl2.ne'
  show (k : ℝ) < Real.log (12 * (a : ℝ) * c' * Real.log 2) / Real.log (D : ℝ) +
    kappa0 * (Real.log (2 * Real.exp 1 * (2 + (t : ℝ) * Real.logb 3 (2 * (D : ℝ)))) /
      Real.log (D : ℝ))
  have e3 : Real.log (12 * (a : ℝ) * c' * Real.log 2) / Real.log (D : ℝ) +
      kappa0 * (Real.log (2 * Real.exp 1 * (2 + (t : ℝ) * Real.logb 3 (2 * (D : ℝ)))) /
        Real.log (D : ℝ)) =
      (Real.log (12 * (a : ℝ) * c' * Real.log 2) +
        kappa0 * Real.log (2 * Real.exp 1 * (2 + (t : ℝ) * Real.logb 3 (2 * (D : ℝ))))) /
        Real.log (D : ℝ) := by ring
  rw [e3, lt_div_iff₀ hlD, hlogA]
  linarith

end UDioC

open UDioC

theorem gP_mono : gP_mono_stmt := by
  intro D hD t t' a a' c c' htt ha haa hc hcc
  have hD1 : 1 ≤ D := by omega
  have hDR : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 1 < D)
  have hk0 := kappa0_nonneg
  have hL := logb3_nonneg hD1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold gP
  have h1 : Real.logb D (12 * a * c * Real.log 2) ≤ Real.logb D (12 * a' * c' * Real.log 2) := by
    apply Real.logb_le_logb_of_le hDR (by positivity)
    have : a * c ≤ a' * c' := mul_le_mul haa hcc hc.le (by linarith)
    nlinarith
  have htR : (t : ℝ) ≤ (t' : ℝ) := by exact_mod_cast htt
  have h2 : Real.logb D (2 * Real.exp 1 * (2 + (t : ℝ) * Real.logb 3 (2 * D))) ≤
      Real.logb D (2 * Real.exp 1 * (2 + (t' : ℝ) * Real.logb 3 (2 * D))) := by
    apply Real.logb_le_logb_of_le hDR (lt_of_lt_of_le one_pos (one_le_Y hD1 t))
    have := mul_le_mul_of_nonneg_right htR hL
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have := mul_le_mul_of_nonneg_left h2 hk0
  linarith

theorem gP_div_tendsto (D : ℕ) (hD : 8 ≤ D) (a c' : ℝ) :
    Filter.Tendsto (fun t : ℕ => (1 + max 0 (gP D t a c')) / (t : ℝ)) Filter.atTop (nhds 0) := by
  have hD1 : 1 ≤ D := by omega
  have hDR : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 1 < D)
  have hlD : 0 < Real.log (D : ℝ) := Real.log_pos hDR
  have hk0 := kappa0_nonneg
  have hL := logb3_nonneg hD1
  set C : ℝ := Real.logb D (12 * a * c' * Real.log 2) with hC
  set Lb : ℝ := Real.logb 3 (2 * (D : ℝ)) with hLb
  set K : ℝ := 2 * Real.exp 1 * (2 + Lb) with hK
  have hKpos : 0 < K := by
    have := one_le_Y hD1 1
    simp only [Nat.cast_one, one_mul] at this
    rw [hK]; linarith
  set B : ℝ := kappa0 / Real.log (D : ℝ) with hB
  have hB0 : 0 ≤ B := div_nonneg hk0 hlD.le
  -- The limit of the function above
  have hlim : Filter.Tendsto
      (fun t : ℕ => (1 + |C| + B * Real.log K) / (t : ℝ) + B * (Real.log (t : ℝ) / (t : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (1 + |C| + B * Real.log K)
    have h2 : Filter.Tendsto (fun t : ℕ => Real.log (t : ℝ) / (t : ℝ)) Filter.atTop (nhds 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [Function.comp_def] using this
    have := h1.add (h2.const_mul B)
    rwa [mul_zero, add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Filter.Eventually.of_forall (fun t => div_nonneg (by positivity) (Nat.cast_nonneg t))
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have htpos : (0 : ℝ) < (t : ℝ) := by linarith
    set Y : ℝ := 2 * Real.exp 1 * (2 + (t : ℝ) * Lb) with hY
    have hY1 : 1 ≤ Y := one_le_Y hD1 t
    have hYK : Y ≤ K * (t : ℝ) := by
      have htL : 0 ≤ (t : ℝ) * Lb := mul_nonneg (Nat.cast_nonneg t) hL
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      rw [hY, hK]
      nlinarith
    have hlogY : Real.log Y ≤ Real.log K + Real.log (t : ℝ) := by
      rw [← Real.log_mul hKpos.ne' htpos.ne']
      exact Real.log_le_log (by linarith) hYK
    have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
    have hg : gP D t a c' = C + B * Real.log Y := by
      show Real.logb D (12 * a * c' * Real.log 2) +
        kappa0 * (Real.log (2 * Real.exp 1 * (2 + (t : ℝ) * Real.logb 3 (2 * D))) / Real.log D) = _
      rw [hB]; ring
    have hBY : 0 ≤ B * Real.log Y := mul_nonneg hB0 hlogY0
    have hmax : max 0 (gP D t a c') ≤ |C| + B * Real.log Y := by
      rw [hg]
      exact max_le (by positivity) (by linarith [le_abs_self C])
    have hBl : B * Real.log Y ≤ B * (Real.log K + Real.log (t : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogY hB0
    have hnum : 1 + max 0 (gP D t a c') ≤ (1 + |C| + B * Real.log K) + B * Real.log (t : ℝ) := by
      nlinarith
    have e : (1 + |C| + B * Real.log K) / (t : ℝ) + B * (Real.log (t : ℝ) / (t : ℝ)) =
        ((1 + |C| + B * Real.log K) + B * Real.log (t : ℝ)) / (t : ℝ) := by ring
    rw [e]
    exact div_le_div_of_nonneg_right hnum htpos.le

theorem chainDioInhP : chainDioInhP_stmt := by
  intro hM D a b γ c' hD ha hb0 hb hγ hc' x t y _ht hy Ks n L hKs hw
  have hpos : ∀ k ∈ Ks, 1 ≤ k := fun k hk => (Finset.mem_Icc.mp (hKs hk)).1
  have hmain : ∀ k ∈ Ks, ∀ k' ∈ Ks, k < k' → (k : ℝ) < gP D t a c' := by
    intro k hk k' hk' hkk
    exact lt_gP_of_pair hM hD ha hb0 hb hγ hc' hy (hpos k hk) hkk (Finset.mem_Icc.mp (hKs hk')).2
      (hw k hk).1 (hw k hk).2 (hw k' hk').1 (hw k' hk').2
  exact ⟨hmain, card_le_of_lt_except_max Ks _ hpos hmain⟩

theorem chainDioInhP_cell : chainDioInhP_cell_stmt := by
  intro hM D a b γ c' hD ha hb0 hb hγ hc' H hH
  refine ⟨fun t => by positivity, gP_div_tendsto D hD a c', ?_⟩
  intro x t y ht hy s hs hsH
  classical
  have hw : ∀ k ∈ s, ∃ n L : ℕ, |(y k : ℝ) - a * (3 : ℝ) ^ n| ≤ b * (x + 1) ∧
      |(3 : ℝ) ^ n - γ * (2 : ℝ) ^ L| ≤ c' * x := fun k hk =>
    hH (y k) x (hsH k hk) (isChain_FD hy k (Finset.mem_Icc.mp (hs hk)).1 (Finset.mem_Icc.mp (hs hk)).2)
  choose n L hnL using hw
  let n' : ℕ → ℕ := fun k => if hk : k ∈ s then n k hk else 0
  let L' : ℕ → ℕ := fun k => if hk : k ∈ s then L k hk else 0
  have hw' : ∀ k ∈ s, |(y k : ℝ) - a * (3 : ℝ) ^ n' k| ≤ b * (x + 1) ∧
      |(3 : ℝ) ^ n' k - γ * (2 : ℝ) ^ L' k| ≤ c' * x := by
    intro k hk
    simp only [n', L', hk, ↓reduceDIte]
    exact hnL k hk
  exact (chainDioInhP hM D a b γ c' hD ha hb0 hb hγ hc' x t y ht hy s n' L' hs hw').2

end Collatz.Buchi.R3.ChainDio
