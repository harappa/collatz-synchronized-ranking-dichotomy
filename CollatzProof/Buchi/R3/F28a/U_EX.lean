/-
Implementation of module `U_EX` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: lemma `F28a.chainDio_stmt`, and items 1–5 and the conclusion of corollary `F28a.transChEx_stmt`, in the written proof.
It uses module `U_GAMMA` (`delta2_le_iff`, `gammaB_thm`, `gammaC_thm`) and module `U_DIO2B` (`chainDioInh_thm`,
`chainDioInh_cell_thm`); the base results are `U_TransCh` (`transCh`), `U_Tools` (`two_pow_dvd_three_pow_sub_one`), and
`U_Count` (`chainSparse_mono`; `isChain_FD` comes from `U_ChainA`).
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.F28a.UEX`.
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.F28a.U_GAMMA
import CollatzProof.Buchi.R3.F28a.U_DIO2B
import CollatzProof.Buchi.R3.TransCh.U_TransCh
import CollatzProof.Buchi.R3.TransCh.U_Tools
import CollatzProof.Buchi.R3.TransCh.U_Count

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

namespace UEX

/-- $\lvert 2^m - 3^n\rvert \le x$ (over the integers) transferred to the reals. -/
theorem abs_two_three_real {m n x : ℕ} (h : |(2 : ℤ) ^ m - 3 ^ n| ≤ x) :
    |(2 : ℝ) ^ m - (3 : ℝ) ^ n| ≤ x := by
  exact_mod_cast h

/-- From a witness of (GW2\*) to a witness of the type of `F28a.chainDioInh_stmt` ($\gamma = c' = 1$; the $n$ attaining the minimum in $\delta(m) \le x$). -/
theorem dio_of_gw2s {a m x y : ℕ} {b : ℝ} (hδ : delta2 m ≤ x)
    (hy : |(y : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1)) :
    ∃ L : ℕ, |(y : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m - 1 * (3 : ℝ) ^ L| ≤ 1 * x := by
  obtain ⟨n, hn⟩ := (delta2_le_iff m x).1 hδ
  exact ⟨n, hy, by rw [one_mul, one_mul]; exact abs_two_three_real hn⟩

/-- (GW2\*) implies the type of `F28a.chainDioInh_stmt` ($\gamma = c' = 1$). -/
theorem condDIO_of_gw2s {D a : ℕ} {b : ℝ} {H : ℕ → ℕ → Prop} (h : CondGW2s D a b H) :
    CondDIO D a b 1 1 H := by
  intro y x hH hF
  obtain ⟨m, -, hδ, hy⟩ := h y x hH hF
  obtain ⟨L, h1, h2⟩ := dio_of_gw2s hδ hy
  exact ⟨m, L, h1, h2⟩

/-- From $D \ge 8$ and $F_D$, $8(x+1) \le y$. -/
theorem eight_le_of_FD {D y x : ℕ} (hD : 8 ≤ D) (hF : FD D y x) : 8 * (x + 1) ≤ y :=
  le_trans (Nat.mul_le_mul_right _ hD) hF

theorem one_le_half {D : ℕ} (hD : 8 ≤ D) : (1 : ℝ) ≤ (D : ℝ) / 2 := by
  have : (8 : ℝ) ≤ D := by exact_mod_cast hD
  linarith

/-- For $u > 0$, $\lvert\ln u\rvert \le u + 1/u$. -/
theorem abs_log_le {u : ℝ} (hu : 0 < u) : |Real.log u| ≤ u + 1 / u := by
  have h1 := Real.log_le_sub_one_of_pos hu
  have h3 : 0 < 1 / u := one_div_pos.2 hu
  have h2 := Real.log_le_sub_one_of_pos h3
  rw [Real.log_div one_ne_zero hu.ne', Real.log_one, zero_sub] at h2
  rw [abs_le]
  constructor <;> linarith

/-- Existence of the $x_*$ of item 5 of corollary `F28a.transChEx_stmt` (from $\log\Gamma_0(x) \le C\log\log(x+3)$ of lemma `F28a.gammaB_stmt`). -/
theorem xstar_exists (hM : MatveevCor23Hyp) : ∃ xs : ℕ, XStarProp xs := by
  obtain ⟨C, hC⟩ := (gammaB_thm hM).2.2.1
  have hl3 : 0 < Real.log 3 := by positivity
  have hK_nn : 0 ≤ 4 * (|C| + 1) / Real.log 3 := by positivity
  have hK0_nn : 0 ≤ 4 * |C| / Real.log 3 / Real.log 3 := by positivity
  refine ⟨⌈(2 * (4 * (|C| + 1) / Real.log 3) + 4 * |C| / Real.log 3 / Real.log 3 + 2) ^ 2⌉₊, ?_⟩
  intro x hx
  generalize hK : 4 * (|C| + 1) / Real.log 3 = K at hK_nn hx
  generalize hK0 : 4 * |C| / Real.log 3 / Real.log 3 = K0 at hK0_nn hx
  have hx' : (2 * K + K0 + 2) ^ 2 ≤ (x : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hx)
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hx3 : (3 : ℝ) ≤ x + 3 := by linarith
  have hlx3 : Real.log 3 ≤ Real.log (x + 3) := Real.log_le_log (by norm_num) hx3
  have hlx3pos : 0 < Real.log (x + 3) := lt_of_lt_of_le hl3 hlx3
  have hlx1 : Real.log (x + 1) ≤ Real.log (x + 3) :=
    Real.log_le_log (by positivity) (by linarith)
  -- $C\ln\ln(x+3) \le \lvert C\rvert(\ln(x+3) + 1/\ln3)$
  have hll : C * Real.log (Real.log (x + 3)) ≤ |C| * Real.log (x + 3) + |C| / Real.log 3 := by
    have h1 : |Real.log (Real.log (x + 3))| ≤ Real.log (x + 3) + 1 / Real.log (x + 3) :=
      abs_log_le hlx3pos
    have h2 : 1 / Real.log (x + 3) ≤ 1 / Real.log 3 := one_div_le_one_div_of_le hl3 hlx3
    calc C * Real.log (Real.log (x + 3)) ≤ |C * Real.log (Real.log (x + 3))| := le_abs_self _
      _ = |C| * |Real.log (Real.log (x + 3))| := abs_mul _ _
      _ ≤ |C| * (Real.log (x + 3) + 1 / Real.log 3) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
      _ = |C| * Real.log (x + 3) + |C| / Real.log 3 := by ring
  -- $\ln(\Gamma_0(x)(x+1)) \le (\lvert C\rvert + 1)\ln(x+3) + \lvert C\rvert/\ln3$
  have hLz : Real.log (Gamma0 x * (x + 1)) ≤
      (|C| + 1) * Real.log (x + 3) + |C| / Real.log 3 := by
    by_cases h0 : Gamma0 x = 0
    · rw [h0, zero_mul, Real.log_zero]
      exact add_nonneg (mul_nonneg (by positivity) hlx3pos.le) (by positivity)
    · rw [Real.log_mul h0 (by positivity)]
      have := hC x
      linarith
  -- $4\log_3(\cdot) \le K\ln(x+3) + K_0$
  have hstep : 4 * Real.logb 3 (Gamma0 x * (x + 1)) ≤ K * Real.log (x + 3) + K0 := by
    rw [Real.logb, ← hK, ← hK0]
    have : Real.log (Gamma0 x * (x + 1)) / Real.log 3 ≤
        ((|C| + 1) * Real.log (x + 3) + |C| / Real.log 3) / Real.log 3 :=
      div_le_div_of_nonneg_right hLz hl3.le
    have e : 4 * (((|C| + 1) * Real.log (x + 3) + |C| / Real.log 3) / Real.log 3) =
        4 * (|C| + 1) / Real.log 3 * Real.log (x + 3) + 4 * |C| / Real.log 3 / Real.log 3 := by
      ring
    linarith
  -- $\ln(x+3) \le 2\sqrt{x+3} - 2$ and $\sqrt{x+3} \ge 2K + K_0 + 2$
  set s := Real.sqrt ((x : ℝ) + 3) with hs_def
  have hs2 : s ^ 2 = (x : ℝ) + 3 := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hlogs : Real.log ((x : ℝ) + 3) ≤ 2 * s - 2 := by
    have h1 := Real.log_le_sub_one_of_pos hs0
    rw [hs_def, Real.log_sqrt (by linarith)] at h1
    linarith
  have hsge : 2 * K + K0 + 2 ≤ s := by
    rw [hs_def, Real.le_sqrt (by linarith) (by linarith)]
    linarith
  have hfin : K * (2 * s - 2) + K0 ≤ (x : ℝ) := by
    have hA : 0 ≤ s - (2 * K + K0 + 2) := by linarith
    nlinarith [mul_nonneg hA hs0.le, mul_nonneg hK0_nn (by linarith : (0 : ℝ) ≤ s - 1)]
  have hKl : K * Real.log (x + 3) ≤ K * (2 * s - 2) := mul_le_mul_of_nonneg_left hlogs hK_nn
  linarith

end UEX

open UEX

theorem chainDio_thm : chainDio_stmt := by
  intro hM D a b hD ha hb0 hb H hH x t y ht hc Ks hKs hK
  have key : ∀ k, ∃ m L : ℕ, k ∈ Ks → (|(y k : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m - 1 * (3 : ℝ) ^ L| ≤ 1 * x) := by
    intro k
    by_cases hk : k ∈ Ks
    · have hk' := Finset.mem_Icc.1 (hKs hk)
      obtain ⟨m, -, hδ, hy⟩ := hH (y k) x (hK k hk) (isChain_FD hc k hk'.1 hk'.2)
      obtain ⟨L, h1, h2⟩ := dio_of_gw2s hδ hy
      exact ⟨m, L, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose m L hmL using key
  exact chainDioInh_thm hM D a b 1 1 hD ha hb0 hb one_pos one_pos x t y ht hc Ks m L hKs
    (fun k hk => hmL k hk)

theorem chainDio_cell_thm : chainDio_cell_stmt := by
  intro hM D a b hD ha hb0 hb H hH
  exact chainDioInh_cell_thm hM D a b 1 1 hD ha hb0 hb one_pos one_pos H (condDIO_of_gw2s hH)

theorem transChExCells_thm : transChExCells_stmt := by
  intro D hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. $\mathcal C''_{\mathrm{tol}}$ ($a = b = 1$)
    intro H hH y x hyx hF
    obtain ⟨m, n, h1, h2⟩ := hH y x hyx
    have h8 := eight_le_of_FD hD hF
    refine ⟨m, ?_, (delta2_le_iff m x).2 ⟨n, h2⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exfalso
        rw [pow_zero] at h1
        have := (abs_le.1 h1).2
        omega
      · exact hm
    · have : |(y : ℝ) - 2 ^ m| ≤ x := by exact_mod_cast h1
      simp only [Nat.cast_one, one_mul]
      linarith
  · -- 2. $\mathcal C'_{\mathrm{tol}}$ ($a = 3$, $b = 1$)
    intro H hH y x hyx hF
    obtain ⟨m, n, h1, h2⟩ := hH y x hyx
    have h8 := eight_le_of_FD hD hF
    refine ⟨m, ?_, (delta2_le_iff m x).2 ⟨n, h2⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exfalso
        rw [pow_zero] at h1
        omega
      · exact hm
    · have hy' : (y : ℝ) + 1 = 3 * 2 ^ m := by exact_mod_cast h1
      have e : (y : ℝ) - ((3 : ℕ) : ℝ) * 2 ^ m = -1 := by push_cast; linarith
      rw [e, abs_neg, abs_one]
      have : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      linarith
  · -- 3. $\mathcal C^+$ ($a = b = 1$)
    intro H hH y x hyx hF
    obtain ⟨m, n, hm2, rfl, h2⟩ := hH y x hyx
    refine ⟨m, by omega, (delta2_le_iff m x).2 ⟨n, h2⟩, ?_⟩
    have e : ((2 ^ m + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) * 2 ^ m = 1 := by push_cast; ring
    rw [e, abs_one]
    have : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    linarith
  · -- 4. $\mathcal C^\natural$ ($a = b = 1$)
    intro H hH y x hyx hF
    obtain ⟨m, n, n', rfl, h2, h3⟩ := hH y x hyx
    have h8 := eight_le_of_FD hD hF
    refine ⟨m, ?_, (delta2_le_iff m x).2 ⟨n, h2⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exfalso
        rw [pow_zero] at h8
        omega
      · exact hm
    · have e : ((2 ^ m + 3 ^ n' : ℕ) : ℝ) - ((1 : ℕ) : ℝ) * 2 ^ m = (3 : ℝ) ^ n' := by
        push_cast; ring
      have h3' : (3 : ℝ) ^ n' ≤ x := by exact_mod_cast h3
      rw [e, abs_of_nonneg (by positivity)]
      linarith

theorem cFlat_thm : cFlat_stmt := by
  intro hM
  refine ⟨xstar_exists hM, ?_⟩
  intro D hD xs hxs y x hyx hF
  obtain ⟨⟨m, n, hn, hyeq, hmn⟩, hx⟩ := hyx
  generalize hv : padicValNat 2 (3 ^ n - 1) = v at hyeq
  have hv4 : 2 ^ v ≤ 4 * n := by
    rw [← hv]; exact two_pow_dvd_three_pow_sub_one hn pow_padicValNat_dvd
  have h8 := eight_le_of_FD hD hF
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso
      rw [pow_zero] at hmn hyeq
      have h3 : (3 : ℤ) ^ n ≤ x + 1 := by have := (abs_le.1 hmn).1; linarith
      have h3' : 3 ^ n ≤ x + 1 := by exact_mod_cast h3
      have hlt : n < 3 ^ n := Nat.lt_pow_self (by norm_num)
      omega
    · exact hm
  have hδ : delta2 m ≤ x := (delta2_le_iff m x).2 ⟨n, hmn⟩
  refine ⟨m, hm, hδ, ?_⟩
  have hγ := gammaC_thm hM m x hm hδ
  have hmn' := abs_two_three_real hmn
  have h3n : (3 : ℝ) ^ n ≤ Gamma0 x * (x + 1) := by
    have := (abs_le.1 hmn').1
    linarith
  have hpos : 0 < Gamma0 x * (x + 1) := lt_of_lt_of_le (by positivity) h3n
  have hnlog : (n : ℝ) ≤ Real.logb 3 (Gamma0 x * (x + 1)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hpos, Real.rpow_natCast]
    exact h3n
  have hxs' := hxs x hx
  have hv' : (2 : ℝ) ^ v ≤ x := by
    have : ((2 ^ v : ℕ) : ℝ) ≤ ((4 * n : ℕ) : ℝ) := by exact_mod_cast hv4
    push_cast at this
    linarith
  have hy' : (y : ℝ) + 1 = 2 ^ m + 2 ^ v := by exact_mod_cast hyeq
  have h1 : (1 : ℝ) ≤ 2 ^ v := one_le_pow₀ (by norm_num)
  have e : (y : ℝ) - ((1 : ℕ) : ℝ) * 2 ^ m = 2 ^ v - 1 := by push_cast; linarith
  rw [e, abs_of_nonneg (by linarith)]
  linarith

/-- Each of the five cells, restricted to $x \ge x_*$, is chain-sparse ($x_* = 0$ except for $\mathcal C^\flat$). -/
theorem exCell_chainSparse (hM : MatveevCor23Hyp) {D : ℕ} (hD : 8 ≤ D) {H : ℕ → ℕ → Prop}
    (hH : ExCell H) : ∃ (xs : ℕ) (φ : ℕ → ℝ), ChainSparse D φ (fun y x => H y x ∧ xs ≤ x) := by
  have hb := one_le_half hD
  have hcells := transChExCells_thm D hD
  rcases hH with h | h | h | h | h
  · exact ⟨0, _, chainDio_cell_thm hM D 1 1 hD le_rfl zero_le_one hb _
      (hcells.1 _ fun y x hyx => h y x hyx.1)⟩
  · exact ⟨0, _, chainDio_cell_thm hM D 3 1 hD (by norm_num) zero_le_one hb _
      (hcells.2.1 _ fun y x hyx => h y x hyx.1)⟩
  · exact ⟨0, _, chainDio_cell_thm hM D 1 1 hD le_rfl zero_le_one hb _
      (hcells.2.2.1 _ fun y x hyx => h y x hyx.1)⟩
  · exact ⟨0, _, chainDio_cell_thm hM D 1 1 hD le_rfl zero_le_one hb _
      (hcells.2.2.2 _ fun y x hyx => h y x hyx.1)⟩
  · obtain ⟨⟨xs, hxs⟩, hcf⟩ := cFlat_thm hM
    exact ⟨xs, _, chainSparse_mono (chainDio_cell_thm hM D 1 1 hD le_rfl zero_le_one hb _
      (hcf D hD xs hxs)) fun y x hyx => ⟨h y x hyx.1, hyx.2⟩⟩

theorem transChEx_thm : transChEx_stmt := by
  intro hM R hR D hD ιG ιH ιE _ _ _ G E K hG H φ hH He hHe S hS X0 hcover
  choose xs φE hE using fun j => exCell_chainSparse hM hD (hHe j)
  -- add the part $x < x_*$ of $\mathcal C^\flat$ and of the others to $X_0$, and bundle the cells into a chain-sparse family
  let H' : ιH ⊕ ιE → ℕ → ℕ → Prop := Sum.elim H (fun j y x => He j y x ∧ xs j ≤ x)
  let φ' : ιH ⊕ ιE → ℕ → ℝ := Sum.elim φ φE
  have hH' : ∀ i, ChainSparse D (φ' i) (H' i) := by
    rintro (i | j)
    · exact hH i
    · exact hE j
  let X0' : Finset ℕ := X0 ∪ Finset.univ.biUnion (fun j => Finset.range (xs j))
  apply transCh hR D hD G E K hG H' φ' hH' S hS X0'
  intro y x hRyx hF
  rcases hcover y x hRyx hF with h | ⟨i, hi⟩ | ⟨j, hj⟩ | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨Sum.inl i, hi⟩)
  · by_cases hx : xs j ≤ x
    · exact Or.inr (Or.inl ⟨Sum.inr j, hj, hx⟩)
    · refine Or.inr (Or.inr (Or.inr ?_))
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ?_⟩)
      exact Finset.mem_range.2 (by omega)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ h)))

end Collatz.Buchi.R3.F28a
