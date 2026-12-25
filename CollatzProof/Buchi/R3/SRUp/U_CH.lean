/-
Implementation of the module `U_CH` of `SRUp` and `SRUp.rho*_eq`.
The statements are in `Statements.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Statements
import CollatzProof.Buchi.R3.SRUp.U_RH
import CollatzProof.Buchi.R3.LexMax.U_B2

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## U_CH -/

/-- Infimum and powers: if $A$ is nonempty and nonnegative and $x \le y^n$ for every $y \in A$, then $x \le (\inf A)^n$. -/
theorem le_sInf_pow (A : Set ℝ) (x : ℝ) (n : ℕ) (hA : A.Nonempty) (h0 : ∀ y ∈ A, 0 ≤ y)
    (h : ∀ y ∈ A, x ≤ y ^ n) : x ≤ sInf A ^ n := by
  have hI0 : 0 ≤ sInf A := le_csInf hA h0
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (pow_nonneg hI0 n)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    obtain ⟨y, hy⟩ := hA
    simpa using h y hy
  set r := x ^ ((n : ℝ)⁻¹) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hx.le _
  have hrn : r ^ n = x := Real.rpow_inv_natCast_pow hx.le hn.ne'
  have hle : r ≤ sInf A := by
    apply le_csInf hA
    intro y hy
    have := h y hy
    rw [← hrn] at this
    exact (pow_le_pow_iff_left₀ hr0 (h0 y hy) hn.ne').1 this
  rw [← hrn]
  exact pow_le_pow_left₀ hr0 hle n

/-- If $\delta \ge 0$, the elements of the set defining $\rho_\delta$ are at least $2^{-c}$. -/
theorem rhoDelta_set_ge (δ : ℝ) (hδ : 0 ≤ δ) :
    ∀ y ∈ ((fun l : ℝ => Real.exp (l * δ) * mgf l) '' Set.Ici 0), (2 : ℝ) ^ (-cT) ≤ y := by
  rintro _ ⟨l, hl, rfl⟩
  have hl' : (0 : ℝ) ≤ l := hl
  have he : 1 ≤ Real.exp (l * δ) := Real.one_le_exp (mul_nonneg hl' hδ)
  have hm := mgf_ge l
  have hc : (0 : ℝ) ≤ (2 : ℝ) ^ (-cT) := by positivity
  nlinarith

namespace UCH

theorem exp_le_quad (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le hx
  have := (abs_le.1 this).2
  linarith

theorem f_eq (l δ : ℝ) :
    Real.exp (l * δ) * mgf l =
      (Real.exp (l * (δ + Real.log (3 / 2))) + Real.exp (l * (δ - Real.log 2))) / 2 := by
  unfold mgf
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num),
    show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
  rw [mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
  congr 3 <;> ring

end UCH

/-- If $0 \le \delta < \tfrac12\log\tfrac43$, then $e^{\lambda\delta}\mathrm{mgf}(\lambda) < 1$ for some $\lambda \ge 0$ (the slope at $\lambda = 0$ is
$\delta - \tfrac12\log\tfrac43 < 0$). -/
theorem exists_lt_one (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < Real.log (4 / 3) / 2) :
    ∃ l : ℝ, 0 ≤ l ∧ Real.exp (l * δ) * mgf l < 1 := by
  set a := Real.log (3 / 2) with ha
  set b := Real.log 2 with hb
  have ha0 : 0 < a := Real.log_pos (by norm_num)
  have hb0 : 0 < b := Real.log_pos (by norm_num)
  have hab : a - b = -Real.log (4 / 3) := by
    rw [ha, hb, ← Real.log_div (by norm_num) (by norm_num), show (3 / 2 : ℝ) / 2 = (4 / 3)⁻¹ by norm_num,
      Real.log_inv]
  set s := δ + (a - b) / 2 with hs
  have hsneg : s < 0 := by rw [hs, hab]; linarith
  set M := δ + a + b + 1 with hM
  have hM0 : 0 < M := by linarith
  set l := min (1 / M) (-s / M ^ 2) / 2 with hl
  have hlpos : 0 < l := by
    rw [hl]; apply div_pos (lt_min (by positivity) (div_pos (by linarith) (by positivity))) (by norm_num)
  have hlM : l * M ≤ 1 / 2 := by
    have : l ≤ 1 / M / 2 := by rw [hl]; linarith [min_le_left (1 / M) (-s / M ^ 2)]
    calc l * M ≤ 1 / M / 2 * M := mul_le_mul_of_nonneg_right this hM0.le
      _ = 1 / 2 := by field_simp
  have hlM2 : l * M ^ 2 ≤ -s / 2 := by
    have : l ≤ -s / M ^ 2 / 2 := by rw [hl]; linarith [min_le_right (1 / M) (-s / M ^ 2)]
    calc l * M ^ 2 ≤ -s / M ^ 2 / 2 * M ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = -s / 2 := by field_simp
  set x1 := l * (δ + a) with hx1
  set x2 := l * (δ - b) with hx2
  have hx1a : |x1| ≤ l * M := by
    rw [hx1, abs_mul, abs_of_pos hlpos]
    apply mul_le_mul_of_nonneg_left _ hlpos.le
    rw [abs_le]; constructor <;> linarith
  have hx2a : |x2| ≤ l * M := by
    rw [hx2, abs_mul, abs_of_pos hlpos]
    apply mul_le_mul_of_nonneg_left _ hlpos.le
    rw [abs_le]; constructor <;> linarith
  have e1 := UCH.exp_le_quad x1 (by linarith)
  have e2 := UCH.exp_le_quad x2 (by linarith)
  have q1 : x1 ^ 2 ≤ (l * M) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx1a 2
  have q2 : x2 ^ 2 ≤ (l * M) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx2a 2
  have q3 : (l * M) ^ 2 ≤ l * (-s / 2) := by
    have : (l * M) ^ 2 = l * (l * M ^ 2) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hlM2 hlpos.le
  refine ⟨l, hlpos.le, ?_⟩
  rw [UCH.f_eq, ← ha, ← hb]
  have hsum : x1 + x2 = 2 * l * s := by rw [hx1, hx2, hs]; ring
  have : l * s < 0 := mul_neg_of_pos_of_neg hlpos hsneg
  change (Real.exp x1 + Real.exp x2) / 2 < 1
  nlinarith

theorem sr_tail : sr_tail_stmt := by
  intro n δ hδ
  have hall : ∀ l : ℝ, 0 ≤ l → tailPr n (-(δ * (n : ℝ))) ≤ (Real.exp (l * δ) * mgf l) ^ n := by
    intro l hl
    have h := tailPr_chernoff n (-(δ * (n : ℝ))) l hl
    have e : Real.exp (-(l * -(δ * (n : ℝ)))) = Real.exp (l * δ) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e, ← mul_pow] at h
    exact h
  refine ⟨?_, hall⟩
  unfold rhoDelta
  apply le_sInf_pow
  · exact ⟨_, 0, (Set.mem_Ici.2 le_rfl), rfl⟩
  · rintro _ ⟨l, -, rfl⟩
    exact (mul_pos (Real.exp_pos _) (UB2.mgf_pos l)).le
  · rintro _ ⟨l, hl, rfl⟩
    exact hall l hl

theorem rho_delta : rho_delta_stmt := by
  intro δ hδ
  have hne : ((fun l : ℝ => Real.exp (l * δ) * mgf l) '' Set.Ici 0).Nonempty := ⟨_, 0, (Set.mem_Ici.2 le_rfl), rfl⟩
  have hbdd : BddBelow ((fun l : ℝ => Real.exp (l * δ) * mgf l) '' Set.Ici 0) :=
    ⟨0, by rintro _ ⟨l, -, rfl⟩; exact (mul_pos (Real.exp_pos _) (UB2.mgf_pos l)).le⟩
  have hge : (2 : ℝ) ^ (-cT) ≤ rhoDelta δ := le_csInf hne (rhoDelta_set_ge δ hδ)
  refine ⟨lt_of_lt_of_le (by positivity) hge, ?_, ?_⟩
  · unfold rhoDelta
    have hmem : Real.exp (lam0 * δ) * mgf lam0 ∈ ((fun l : ℝ => Real.exp (l * δ) * mgf l) '' Set.Ici 0) :=
      ⟨lam0, lam0_pos.le, rfl⟩
    calc sInf _ ≤ Real.exp (lam0 * δ) * mgf lam0 := csInf_le hbdd hmem
      _ = (2 : ℝ) ^ (-cT) * Real.exp (lam0 * δ) := by rw [mgf_lam0, mul_comm]
  · intro h1
    obtain ⟨l, hl, hlt⟩ := exists_lt_one δ hδ h1
    exact csInf_lt_of_lt hbdd ⟨l, hl, rfl⟩ hlt


end Collatz.Buchi.R3.SRUp
