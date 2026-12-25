/-
Implementation of module `U_CF` (stage 1 of the proofs of the counting lemmas). The declarations are proved without leaving placeholder proofs.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.OddNL.CF`.

Route: $\zeta := \exp(2\pi i/q)$ (a primitive $q$-th root of unity, `Complex.isPrimitiveRoot_exp`). For $S \subseteq [0, M)$ put
$b_S := \sigma_S + (q - r)$ ($\sigma_S := \sum_{i\in S}U^i$); then $q \mid b_S \iff \sigma_S \bmod q = r$.
Orthogonality $\sum_{h<q}\zeta^{hb} = q[q \mid b]$ (geometric series) gives
$q f(r) = \sum_{h<q}\zeta^{h(q-r)}\prod_{i<M}(1 + \zeta^{hU^i})$. The term $h = 0$ is $2^M$; the rest by the triangle inequality and
$\lvert 1 + \exp(2\pi i x)\rvert = 2\lvert\cos\pi x\rvert$. Since $h$ runs over natural numbers, periodicity is not needed
(a route different from one using `ZMod` and `AddChar`, with the same conclusion). The parity of $U$ is not used.
-/
import CollatzProof.Buchi.R3.OddNL.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

set_option autoImplicit false

namespace Collatz.Buchi.R3.OddNL

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

namespace CF

open Complex in
/-- $\lvert 1 + \exp(2\pi i x)\rvert = 2\lvert\cos\pi x\rvert$. -/
lemma norm_one_add_exp (x : ℝ) :
    ‖(1 : ℂ) + exp (((2 * Real.pi * x : ℝ) : ℂ) * I)‖ = 2 * |Real.cos (Real.pi * x)| := by
  have e1 : (1 : ℂ) + exp (((2 * Real.pi * x : ℝ) : ℂ) * I)
      = exp (((Real.pi * x : ℝ) : ℂ) * I) * (2 * cos ((Real.pi * x : ℝ) : ℂ)) := by
    rw [two_cos, mul_add, ← exp_add, ← exp_add]
    have h1 : ((Real.pi * x : ℝ) : ℂ) * I + -((Real.pi * x : ℝ) : ℂ) * I = 0 := by ring
    have h2 : ((Real.pi * x : ℝ) : ℂ) * I + ((Real.pi * x : ℝ) : ℂ) * I
        = ((2 * Real.pi * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1, h2, exp_zero]
    ring
  rw [e1, norm_mul, norm_exp_ofReal_mul_I, one_mul, ← ofReal_cos]
  have : (2 : ℂ) * ((Real.cos (Real.pi * x) : ℝ) : ℂ) = ((2 * Real.cos (Real.pi * x) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, norm_real, Real.norm_eq_abs, abs_mul, abs_two]

/-- The primitive $q$-th root of unity $\zeta = \exp(2\pi i/q)$. -/
noncomputable def zeta (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

lemma zeta_prim (q : ℕ) (hq : q ≠ 0) : IsPrimitiveRoot (zeta q) q :=
  Complex.isPrimitiveRoot_exp q hq

lemma norm_zeta_pow (q n : ℕ) : ‖zeta q ^ n‖ = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have : (n : ℂ) * (2 * Real.pi * Complex.I / q) = ((2 * Real.pi * n / q : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- In the form $\zeta^n = \exp(2\pi i\,n/q)$: $\lvert 1 + \zeta^n\rvert = 2\lvert\cos(\pi n/q)\rvert$. -/
lemma norm_one_add_zeta_pow (q n : ℕ) :
    ‖1 + zeta q ^ n‖ = 2 * |Real.cos (Real.pi * ((n : ℝ) / q))| := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have : (n : ℂ) * (2 * Real.pi * Complex.I / q)
      = ((2 * Real.pi * ((n : ℝ) / q) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, norm_one_add_exp]

/-- Orthogonality: $\sum_{h<q}\zeta^{hb} = q[q \mid b]$. -/
lemma sum_zeta_pow (q b : ℕ) (hq : q ≠ 0) :
    ∑ h ∈ Finset.range q, zeta q ^ (h * b) = if q ∣ b then (q : ℂ) else 0 := by
  have hp := zeta_prim q hq
  have e : ∀ h, zeta q ^ (h * b) = (zeta q ^ b) ^ h := fun h => by
    rw [← pow_mul, mul_comm]
  simp_rw [e]
  split_ifs with hd
  · rw [(hp.pow_eq_one_iff_dvd b).2 hd]
    simp
  · have hne : zeta q ^ b ≠ 1 := fun h1 => hd ((hp.pow_eq_one_iff_dvd b).1 h1)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow, sub_self, zero_div]

/-- If $r < q$, then $q \mid \sigma + (q - r) \iff \sigma \bmod q = r$. -/
lemma dvd_iff_mod (q r σ : ℕ) (hr : r < q) : q ∣ σ + (q - r) ↔ σ % q = r := by
  have hq : 0 < q := by omega
  have hs : σ % q < q := Nat.mod_lt _ hq
  have hsplit : σ + (q - r) = (σ % q + (q - r)) + q * (σ / q) := by
    have := Nat.mod_add_div σ q
    omega
  rw [hsplit, Nat.dvd_add_left (Nat.dvd_mul_right q _)]
  constructor
  · intro hd
    have hx : σ % q + (q - r) = q :=
      Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
    omega
  · intro he
    rw [he, Nat.add_sub_cancel' hr.le]

/-- The $h$-th term: $\sum_{S}\zeta^{hb_S} = \zeta^{h(q-r)}\prod_{i<M}(1 + \zeta^{hU^i})$. -/
lemma inner_sum (U q M r h : ℕ) :
    ∑ S ∈ (Finset.range M).powerset, zeta q ^ (h * ((∑ i ∈ S, U ^ i) + (q - r)))
      = zeta q ^ (h * (q - r)) * ∏ i ∈ Finset.range M, (1 + zeta q ^ (h * U ^ i)) := by
  rw [Finset.prod_one_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_add, pow_add, mul_comm (zeta q ^ (h * ∑ i ∈ S, U ^ i)), Finset.mul_sum,
    Finset.prod_pow_eq_pow_sum]

/-- The representation from orthogonality: $q f(r) = \sum_{h<q}\zeta^{h(q-r)}\prod_{i<M}(1 + \zeta^{hU^i})$. -/
lemma count_eq (U q M r : ℕ) (hr : r < q) :
    (q : ℂ) * (((Finset.range M).powerset.filter (fun S => (∑ i ∈ S, U ^ i) % q = r)).card : ℂ)
      = ∑ h ∈ Finset.range q,
          zeta q ^ (h * (q - r)) * ∏ i ∈ Finset.range M, (1 + zeta q ^ (h * U ^ i)) := by
  have hq : q ≠ 0 := by omega
  simp_rw [← inner_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_zeta_pow q _ hq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_congr (fun S _ => dvd_iff_mod q r (∑ i ∈ S, U ^ i) hr), mul_comm]

/-- The size of the $h$-th term: $2^M\prod_{i<M}\lvert\cos(\pi hU^i/q)\rvert$. -/
lemma norm_term (U q M r h : ℕ) :
    ‖zeta q ^ (h * (q - r)) * ∏ i ∈ Finset.range M, (1 + zeta q ^ (h * U ^ i))‖
      = (2 : ℝ) ^ M * cosF U q M h := by
  rw [norm_mul, norm_zeta_pow, one_mul, norm_prod]
  unfold cosF
  rw [show (2 : ℝ) ^ M = ∏ _i ∈ Finset.range M, (2 : ℝ) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_one_add_zeta_pow]
  congr 3
  push_cast
  ring

/-- Stage 1 for general $q > 0$: $2^M(1 - \Sigma(M)) \le q f(r)$. -/
lemma fourier_lower_gen (U q M r : ℕ) (hr : r < q) :
    (2 : ℝ) ^ M * (1 - cosSum U q M)
      ≤ (q : ℝ) * (((Finset.range M).powerset.filter (fun S => (∑ i ∈ S, U ^ i) % q = r)).card : ℝ) := by
  have hq : 0 < q := by omega
  set c : ℕ := ((Finset.range M).powerset.filter (fun S => (∑ i ∈ S, U ^ i) % q = r)).card with hc
  set A : ℕ → ℂ := fun h =>
    zeta q ^ (h * (q - r)) * ∏ i ∈ Finset.range M, (1 + zeta q ^ (h * U ^ i)) with hA
  have hcount : (q : ℂ) * (c : ℂ) = ∑ h ∈ Finset.range q, A h := count_eq U q M r hr
  have hA0 : A 0 = (2 : ℂ) ^ M := by
    simp only [hA, zero_mul, pow_zero, one_mul]
    rw [Finset.prod_const, Finset.card_range]
    norm_num
  have hsplit : ∑ h ∈ Finset.range q, A h = A 0 + ∑ h ∈ Finset.Ioo 0 q, A h := by
    rw [Finset.range_eq_Ico, ← Finset.Ioo_insert_left hq, Finset.sum_insert Finset.left_notMem_Ioo]
  have hreal : (((q : ℝ) * c - (2 : ℝ) ^ M : ℝ) : ℂ) = ∑ h ∈ Finset.Ioo 0 q, A h := by
    push_cast
    rw [hcount, hsplit, hA0]
    ring
  have habs : |(q : ℝ) * c - (2 : ℝ) ^ M| ≤ (2 : ℝ) ^ M * cosSum U q M := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hreal]
    calc ‖∑ h ∈ Finset.Ioo 0 q, A h‖ ≤ ∑ h ∈ Finset.Ioo 0 q, ‖A h‖ := norm_sum_le _ _
      _ = ∑ h ∈ Finset.Ioo 0 q, (2 : ℝ) ^ M * cosF U q M h :=
          Finset.sum_congr rfl fun h _ => norm_term U q M r h
      _ = (2 : ℝ) ^ M * cosSum U q M := by rw [← Finset.mul_sum]; rfl
  have := neg_abs_le ((q : ℝ) * c - (2 : ℝ) ^ M)
  nlinarith

end CF

/-! ## Module `U_CF` (the Fourier lower bound, stage 1) -/

/-- **Stage 1**: $2^M(1 - \Sigma(M)) \le 2^\kappa f(r)$. The parity of $U$ is not used. -/
lemma fourier_lower (U κ M r : ℕ) (hr : r < 2 ^ κ) :
    (2 : ℝ) ^ M * (1 - cosSum U (2 ^ κ) M) ≤ (2 : ℝ) ^ κ * (repCount U κ M r : ℝ) := by
  have h := CF.fourier_lower_gen U (2 ^ κ) M r hr
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end Collatz.Buchi.R3.OddNL
