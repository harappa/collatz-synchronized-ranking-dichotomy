/-
Implementation of the module `U_FG` of `SRUp` and `SRUp.rho*_eq`.
The shared definitions are in `Defs.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Defs
import CollatzProof.Buchi.R3.SRUp.U_TR
import CollatzProof.Buchi.R3.LexMax.U_L2

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## U_FG -/

/-- If $x \equiv w \pmod{2^{m+1}}$, then $x \equiv w$ and $Tx \equiv T(w) \pmod{2^m}$, and the parities agree. -/
theorem mod_class (m w x : ℕ) (hx : x % 2 ^ (m + 1) = w % 2 ^ (m + 1)) :
    x % 2 ^ m = w % 2 ^ m ∧ Collatz.Buchi.T x % 2 ^ m = Collatz.Buchi.T w % 2 ^ m ∧ x % 2 = w % 2 := by
  have d1 : 2 ^ m ∣ 2 ^ (m + 1) := pow_dvd_pow 2 (Nat.le_succ m)
  have d2 : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (Nat.succ_ne_zero m)
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.mod_mod_of_dvd x d1, hx, Nat.mod_mod_of_dvd w d1]
  · have h1 := T_iter_mod 1 m x
    have h2 := T_iter_mod 1 m w
    simp only [Function.iterate_one] at h1 h2
    rw [h1, h2, hx]
  · rw [← Nat.mod_mod_of_dvd x d2, hx, Nat.mod_mod_of_dvd w d2]

/-- Rounding: $De^\psi \le \alpha < De^\psi + 1$. -/
theorem alpha_bounds (m : ℕ) (δ : ℝ) (D r : ℕ) :
    (D : ℝ) * Real.exp (psiSR m δ r) ≤ (alphaSR m δ D r : ℝ) ∧
      (alphaSR m δ D r : ℝ) < (D : ℝ) * Real.exp (psiSR m δ r) + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

namespace UFG

theorem oddCnt_one (w : ℕ) : oddCnt w 1 = w % 2 := by
  rw [UL1.oddCnt_succ, UL1.oddCnt_zero]
  simp only [Function.iterate_zero, id_eq, zero_add]
  rcases Nat.mod_two_eq_zero_or_one w with h | h <;> simp [h]

theorem exp_srTerm_one (δ : ℝ) (w : ℕ) :
    Real.exp (srTerm δ w 1) = (3 : ℝ) ^ (w % 2) / 2 * Real.exp δ := by
  unfold srTerm
  rw [oddCnt_one]
  have e3 : Real.exp (((w % 2 : ℕ) : ℝ) * Real.log 3) = (3 : ℝ) ^ (w % 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  simp only [Nat.cast_one, one_mul, mul_one]
  rw [Real.exp_add, Real.exp_sub, e3, Real.exp_log (by norm_num)]

end UFG

/-- **Bad classes**. -/
theorem sr_bad_pos (m : ℕ) (δ : ℝ) (D : ℕ) (hδ : 0 < δ) (hD : 1 / δ ≤ (D : ℝ)) (w : ℕ)
    (hw : ¬ goodCls m δ D w) : 0 < srTerm δ w (m + 1) := by
  unfold goodCls at hw
  rw [not_lt] at hw
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD
  have hDinv : 1 / (D : ℝ) ≤ δ := by
    rw [div_le_iff₀ hD0]; rw [div_le_iff₀ hδ] at hD; linarith
  set ψr := psiSR m δ (w % 2 ^ m) with hψr
  set ψr' := psiSR m δ (Collatz.Buchi.T w % 2 ^ m) with hψr'
  have hAr := (alpha_bounds m δ D (w % 2 ^ m)).1
  have hAr' := (alpha_bounds m δ D (Collatz.Buchi.T w % 2 ^ m)).2
  have hwR : (2 : ℝ) * (alphaSR m δ D (w % 2 ^ m) : ℝ) ≤
      (3 : ℝ) ^ (w % 2) * (alphaSR m δ D (Collatz.Buchi.T w % 2 ^ m) : ℝ) := by exact_mod_cast hw
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (w % 2) := by positivity
  have hψr'0 : 1 ≤ Real.exp ψr' := Real.one_le_exp (psiSR_nonneg _ _ _)
  -- 2 D e^{ψr} < 3^a (D+1) e^{ψr'}
  have hA : 2 * (D : ℝ) * Real.exp ψr < (3 : ℝ) ^ (w % 2) * ((D : ℝ) + 1) * Real.exp ψr' := by
    calc 2 * (D : ℝ) * Real.exp ψr ≤ 2 * (alphaSR m δ D (w % 2 ^ m) : ℝ) := by linarith
      _ ≤ (3 : ℝ) ^ (w % 2) * (alphaSR m δ D (Collatz.Buchi.T w % 2 ^ m) : ℝ) := hwR
      _ < (3 : ℝ) ^ (w % 2) * ((D : ℝ) * Real.exp ψr' + 1) := mul_lt_mul_of_pos_left hAr' h3pos
      _ ≤ (3 : ℝ) ^ (w % 2) * ((D : ℝ) + 1) * Real.exp ψr' := by nlinarith
  -- e^{ψr'} = e^{max1} · 2 /(3^a e^δ)
  have hT := psiSR_T m δ w
  have hE : Real.exp ψr' * ((3 : ℝ) ^ (w % 2) / 2 * Real.exp δ) = Real.exp (max1 m δ w) := by
    rw [← UFG.exp_srTerm_one, ← Real.exp_add, hψr', hT]; ring_nf
  -- (D+1) ≤ D e^δ
  have hDe : (D : ℝ) + 1 ≤ (D : ℝ) * Real.exp δ := by
    have h1 : 1 + 1 / (D : ℝ) ≤ Real.exp (1 / (D : ℝ)) := by
      have := Real.add_one_le_exp (1 / (D : ℝ)); linarith
    have h2 : Real.exp (1 / (D : ℝ)) ≤ Real.exp δ := Real.exp_le_exp.2 hDinv
    have h3 : (D : ℝ) * (1 + 1 / (D : ℝ)) = (D : ℝ) + 1 := by field_simp
    nlinarith
  have hlt : Real.exp ψr < Real.exp (max1 m δ w) := by
    have hδe : 0 < Real.exp δ := Real.exp_pos δ
    rw [← hE]
    have key : 2 * (D : ℝ) * Real.exp ψr * Real.exp δ <
        (3 : ℝ) ^ (w % 2) * ((D : ℝ) * Real.exp δ) * Real.exp ψr' * Real.exp δ := by
      have := mul_lt_mul_of_pos_right hA hδe
      have h4 : (3 : ℝ) ^ (w % 2) * ((D : ℝ) + 1) * Real.exp ψr' * Real.exp δ ≤
          (3 : ℝ) ^ (w % 2) * ((D : ℝ) * Real.exp δ) * Real.exp ψr' * Real.exp δ := by
        have : 0 ≤ (3 : ℝ) ^ (w % 2) * Real.exp ψr' * Real.exp δ := by positivity
        nlinarith
      linarith
    nlinarith [Real.exp_pos ψr]
  have hψ : psiSR m δ w < max1 m δ w := by
    rw [← psiSR_mod m δ w]
    exact Real.exp_lt_exp.1 hlt
  have := lt_srTerm_last m δ w hψ
  linarith [psiSR_nonneg m δ w]

/-- **Good classes**: a class contains only finitely many failures. -/
theorem sr_good_eventually (m : ℕ) (δ : ℝ) (D w : ℕ) (hw : goodCls m δ D w) :
    ∃ B : ℕ, ∀ x, B < x → x % 2 ^ (m + 1) = w % 2 ^ (m + 1) →
      srRel m δ D (Collatz.Buchi.T x) x := by
  set w0 := w % 2 ^ (m + 1) with hw0
  set r := w % 2 ^ m
  set r' := Collatz.Buchi.T w % 2 ^ m
  refine ⟨2 ^ (m + 1) * (2 * alphaSR m δ D r' + 1), fun x hxB hx => ?_⟩
  obtain ⟨hxr, hxT, hx2⟩ := mod_class m w x hx
  have hrep : x = w0 + 2 ^ (m + 1) * (x / 2 ^ (m + 1)) := UL2.class_rep m w0 x hx
  set y := x / 2 ^ (m + 1) with hy
  have hyB : 2 * alphaSR m δ D r' + 1 ≤ y := by
    rw [hy, Nat.le_div_iff_mul_le (by positivity)]
    have : 2 ^ (m + 1) * (2 * alphaSR m δ D r' + 1) < x := hxB
    nlinarith
  have hw0lt : w0 < 2 ^ (m + 1) := Nat.mod_lt _ (by positivity)
  have hTx : Collatz.Buchi.T x = Collatz.Buchi.T w0 + 2 ^ m * (3 ^ oddCnt w0 1 * y) := by
    rw [hrep]; exact UL2.T_class m w0 y
  have ho : oddCnt w0 1 = w % 2 := by
    rw [UFG.oddCnt_one, hw0]
    exact Nat.mod_mod_of_dvd w (dvd_pow_self 2 (Nat.succ_ne_zero m))
  -- T(w0) < 3·2^m
  have hTw0 : Collatz.Buchi.T w0 < 3 * 2 ^ m := by
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    unfold Collatz.Buchi.T
    split_ifs <;> omega
  have hTw0' : Collatz.Buchi.T w0 / 2 ^ m ≤ 2 := by
    have : Collatz.Buchi.T w0 / 2 ^ m < 3 := (Nat.div_lt_iff_lt_mul (by positivity)).2 hTw0
    omega
  have hTmod : Collatz.Buchi.T x % 2 ^ m = r' := hxT
  have hxmod : x % 2 ^ m = r := hxr
  have hTdiv : Collatz.Buchi.T x / 2 ^ m = Collatz.Buchi.T w0 / 2 ^ m + 3 ^ (w % 2) * y := by
    rw [hTx, ho, Nat.add_mul_div_left _ _ (by positivity)]
  have hxdiv : 2 * y ≤ x / 2 ^ m := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have : 2 ^ (m + 1) * y ≤ x := by rw [hy]; exact Nat.mul_div_le x (2 ^ (m + 1))
    calc 2 * y * 2 ^ m = 2 ^ (m + 1) * y := by ring
      _ ≤ x := this
  unfold goodCls at hw
  unfold srRel PhiSR
  rw [hTmod, hxmod, hTdiv]
  set A := alphaSR m δ D r
  set A' := alphaSR m δ D r'
  have hgood : 3 ^ (w % 2) * A' + 1 ≤ 2 * A := hw
  calc A' * (Collatz.Buchi.T w0 / 2 ^ m + 3 ^ (w % 2) * y)
      ≤ A' * (2 + 3 ^ (w % 2) * y) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * A' + (3 ^ (w % 2) * A') * y := by ring
    _ ≤ 2 * A' + (2 * A - 1) * y := by
        apply Nat.add_le_add_left; apply Nat.mul_le_mul_right; omega
    _ < 2 * A * y := by
        have hA1 : 1 ≤ 2 * A := by omega
        zify [hA1] at *
        nlinarith
    _ = A * (2 * y) := by ring
    _ ≤ A * (x / 2 ^ m) := Nat.mul_le_mul_left _ hxdiv

end Collatz.Buchi.R3.SRUp
