/-
Implementation of module `U_Rate` of the base `TransCh.transCh` and the mirror lemmas (`ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P`).
Written proof: the last paragraphs of the proofs of Lemmas `ChainDio.chain3TP` and `ChainDio.chain23P` (the size of $\varphi'$, $\varphi''$).

Shape of the proof: with the main variable $W(t) := \sqrt{\sqrt t} = t^{1/4}$, show for $t \ge 1$ that $\Delta \le 2W^2$,
$\lceil t/\Delta\rceil \le 2W^2$, $\ln t \le 4W$. Each term of the rate is bounded in the form "there is $C \ge 0$ with
$f(t) \le CW(t)^k$ for $t \ge 1$" (`URate.Bnd k f`), which gives $\varphi' \le CW^3$, $\varphi'' \le CW^3$ and $\varphi/t \le C/W \to 0$.
This is coarser than the written proof's $O(\kappa_0\sqrt t\log t)$ ($O(t^{3/4})$), but suffices for the conclusion
(nonnegativity and $\varphi/t \to 0$). Neither the sign nor the value of $\kappa_0$ is used ($\kappa_0 L \le \lvert\kappa_0\rvert L$,
$L \ge 0$). $\eta_\beta$ is used, via `etaBeta_spec` (module `U_P23core`), only as $0 < \eta_\beta \le 1$.
-/
import CollatzProof.Buchi.R3.ChainDio.Statements
import CollatzProof.Buchi.R3.ChainDio.U_DioC
import CollatzProof.Buchi.R3.ChainDio.U_P23core

set_option autoImplicit false

namespace Collatz.Buchi.R3.ChainDio

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

namespace URate

open Filter

/-! ## The main variable $W(t) = \sqrt{\sqrt t}$ -/

/-- $W(t) := \sqrt{\sqrt t}$ ($= t^{1/4}$). -/
noncomputable def W (t : ℕ) : ℝ := Real.sqrt (Real.sqrt (t : ℝ))

theorem W_nonneg (t : ℕ) : 0 ≤ W t := Real.sqrt_nonneg _

theorem W_sq (t : ℕ) : W t ^ 2 = Real.sqrt (t : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)

theorem W_pow4 (t : ℕ) : W t ^ 4 = (t : ℝ) := by
  have h : W t ^ 4 = (W t ^ 2) ^ 2 := by ring
  rw [h, W_sq, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem one_le_W {t : ℕ} (ht : 1 ≤ t) : 1 ≤ W t := by
  unfold W
  rw [Real.one_le_sqrt, Real.one_le_sqrt]
  exact_mod_cast ht

theorem log_le_W {t : ℕ} (ht : 1 ≤ t) : Real.log (t : ℝ) ≤ 4 * W t := by
  have hW := one_le_W ht
  have h4 : Real.log (t : ℝ) = 4 * Real.log (W t) := by
    rw [← W_pow4 t, Real.log_pow]; norm_num
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < W t)
  rw [h4]; linarith

theorem tendsto_W : Tendsto W atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-! ## The bound type `Bnd k f`: there is $C \ge 0$ with $f(t) \le CW(t)^k$ for $t \ge 1$ -/

/-- There is $C \ge 0$ with $f(t) \le CW(t)^k$ for every $t \ge 1$. -/
def Bnd (k : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t → f t ≤ C * W t ^ k

theorem Bnd.mono {j k : ℕ} {f : ℕ → ℝ} (hjk : j ≤ k) (h : Bnd j f) : Bnd k f := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨C, hC, fun t ht => (hf t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_W ht) hjk) hC

theorem Bnd.add {k : ℕ} {f g : ℕ → ℝ} (hf : Bnd k f) (hg : Bnd k g) :
    Bnd k (fun t => f t + g t) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨E, hE, hg⟩ := hg
  refine ⟨C + E, add_nonneg hC hE, fun t ht => ?_⟩
  rw [add_mul]; exact add_le_add (hf t ht) (hg t ht)

theorem Bnd.const (k : ℕ) (c : ℝ) : Bnd k (fun _ => c) := by
  refine ⟨|c|, abs_nonneg _, fun t ht => ?_⟩
  have h1 : 1 ≤ W t ^ k := one_le_pow₀ (one_le_W ht)
  calc c ≤ |c| := le_abs_self c
    _ = |c| * 1 := (mul_one _).symm
    _ ≤ |c| * W t ^ k := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem Bnd.of_le {k : ℕ} {f g : ℕ → ℝ} (h : ∀ t : ℕ, 1 ≤ t → f t ≤ g t) (hg : Bnd k g) :
    Bnd k f := by
  obtain ⟨C, hC, hg⟩ := hg
  exact ⟨C, hC, fun t ht => (h t ht).trans (hg t ht)⟩

theorem Bnd.smul {k : ℕ} {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : Bnd k f) :
    Bnd k (fun t => c * f t) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨c * C, mul_nonneg hc hC, fun t ht => ?_⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hf t ht) hc

theorem Bnd.max0 {k : ℕ} {f : ℕ → ℝ} (hf : Bnd k f) : Bnd k (fun t => max 0 (f t)) := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, fun t ht => max_le (mul_nonneg hC (pow_nonneg (W_nonneg t) k)) (hf t ht)⟩

theorem Bnd.mul {j k : ℕ} {f g : ℕ → ℝ} (hf0 : ∀ t : ℕ, 1 ≤ t → 0 ≤ f t)
    (hg0 : ∀ t : ℕ, 1 ≤ t → 0 ≤ g t) (hf : Bnd j f) (hg : Bnd k g) :
    Bnd (j + k) (fun t => f t * g t) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨E, hE, hg⟩ := hg
  refine ⟨C * E, mul_nonneg hC hE, fun t ht => ?_⟩
  have := hf0 t ht
  calc f t * g t ≤ (C * W t ^ j) * (E * W t ^ k) :=
        mul_le_mul (hf t ht) (hg t ht) (hg0 t ht) (mul_nonneg hC (pow_nonneg (W_nonneg t) j))
    _ = C * E * W t ^ (j + k) := by rw [pow_add]; ring

theorem Bnd.one_add_max0 {k : ℕ} {f : ℕ → ℝ} (hf : Bnd k f) :
    Bnd k (fun t => 1 + max 0 (f t)) :=
  (Bnd.const k 1).add hf.max0

theorem Bnd.max0_intCeil {k : ℕ} {f : ℕ → ℝ} (hf : Bnd k f) :
    Bnd k (fun t => max 0 ((⌈f t⌉ : ℤ) : ℝ)) :=
  Bnd.of_le (g := fun t => max 0 (f t + 1))
    (fun _ _ => max_le_max le_rfl (Int.ceil_lt_add_one _).le) (hf.add (Bnd.const k 1)).max0

/-! ## Basic bounds -/

theorem Bnd.W1 : Bnd 1 W := ⟨1, zero_le_one, fun _ _ => by simp⟩

theorem Bnd.log : Bnd 1 (fun t => Real.log (t : ℝ)) :=
  ⟨4, by norm_num, fun t ht => by simpa using log_le_W ht⟩

theorem delta_ge (t : ℕ) : Real.sqrt (t : ℝ) ≤ (Delta t : ℝ) := Nat.le_ceil _

theorem delta_le {t : ℕ} (ht : 1 ≤ t) : (Delta t : ℝ) ≤ 2 * W t ^ 2 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt t := Real.one_le_sqrt.mpr (by exact_mod_cast ht)
  have h2 : (Delta t : ℝ) < Real.sqrt t + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [W_sq]; linarith

theorem Bnd.delta : Bnd 2 (fun t => (Delta t : ℝ)) :=
  ⟨2, by norm_num, fun t ht => delta_le ht⟩

theorem Bnd.ceilDiv : Bnd 2 (fun t => (⌈(t : ℝ) / (Delta t : ℝ)⌉₊ : ℝ)) := by
  refine ⟨2, by norm_num, fun t ht => ?_⟩
  have h1 : (1 : ℝ) ≤ Real.sqrt t := Real.one_le_sqrt.mpr (by exact_mod_cast ht)
  have h3 : (t : ℝ) / (Delta t : ℝ) ≤ Real.sqrt t := by
    calc (t : ℝ) / (Delta t : ℝ) ≤ (t : ℝ) / Real.sqrt t :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (delta_ge t)
      _ = Real.sqrt t := Real.div_sqrt
  have h2 : ((⌈(t : ℝ) / (Delta t : ℝ)⌉₊ : ℕ) : ℝ) < (t : ℝ) / (Delta t : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [W_sq]; linarith

/-- If $f$ is nonnegative with `Bnd 3`, then $f(t)/t \to 0$ ($f(t)/t \le C/W(t)$). -/
theorem tendsto_of_Bnd3 {f : ℕ → ℝ} (h0 : ∀ t : ℕ, 1 ≤ t → 0 ≤ f t) (hf : Bnd 3 f) :
    Tendsto (fun t : ℕ => f t / (t : ℝ)) atTop (nhds 0) := by
  obtain ⟨C, _, hb⟩ := hf
  have hlim : Tendsto (fun t => C * (W t)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_W.inv_tendsto_atTop).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact div_nonneg (h0 t ht) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have hW1 := one_le_W ht
    have hWpos : 0 < W t := by linarith
    rw [← W_pow4 t, div_le_iff₀ (by positivity)]
    calc f t ≤ C * W t ^ 3 := hb t ht
      _ = C * (W t)⁻¹ * W t ^ 4 := by field_simp

/-! ## Logarithmic bounds -/

theorem logb_le_of_le_exp {B P E x : ℝ} {n : ℕ} (hB : 1 < B) (hx : 0 < x) (hP : 0 < P)
    (hE : 0 < E) (h : x ≤ P * E ^ n) :
    Real.logb B x ≤ Real.log P / Real.log B + Real.log E / Real.log B * n := by
  have hlB : 0 < Real.log B := Real.log_pos hB
  have h1 : Real.log x ≤ Real.log P + n * Real.log E := by
    calc Real.log x ≤ Real.log (P * E ^ n) := Real.log_le_log hx h
      _ = Real.log P + n * Real.log E := by
        rw [Real.log_mul hP.ne' (pow_pos hE n).ne', Real.log_pow]
  rw [Real.logb]
  calc Real.log x / Real.log B ≤ (Real.log P + n * Real.log E) / Real.log B :=
        div_le_div_of_nonneg_right h1 hlB.le
    _ = _ := by ring

/-- If $0 < g(t) \le PE^{\Delta(t)}$, then $\log_B g = O(W^2)$. -/
theorem Bnd.logb_exp {B P E : ℝ} (hB : 1 < B) (hP : 0 < P) (hE : 1 ≤ E) {g : ℕ → ℝ}
    (hg0 : ∀ t : ℕ, 1 ≤ t → 0 < g t) (hg : ∀ t : ℕ, 1 ≤ t → g t ≤ P * E ^ (Delta t)) :
    Bnd 2 (fun t => Real.logb B (g t)) := by
  have hlB : 0 < Real.log B := Real.log_pos hB
  have hlE : 0 ≤ Real.log E := Real.log_nonneg hE
  exact Bnd.of_le
    (g := fun t => Real.log P / Real.log B + Real.log E / Real.log B * (Delta t : ℝ))
    (fun t ht => logb_le_of_le_exp hB (hg0 t ht) hP (by linarith) (hg t ht))
    ((Bnd.const 2 _).add (Bnd.delta.smul (div_nonneg hlE hlB.le)))

/-- $\log_B(P(2 + tQ)) = O(W)$. -/
theorem Bnd.logb_lin {B P Q : ℝ} (hB : 1 < B) (hP : 0 < P) (hQ : 0 ≤ Q) :
    Bnd 1 (fun t => Real.logb B (P * (2 + (t : ℝ) * Q))) := by
  have hlB : 0 < Real.log B := Real.log_pos hB
  refine Bnd.of_le
    (g := fun t => Real.log (P * (2 + Q)) / Real.log B + 1 / Real.log B * Real.log (t : ℝ))
    (fun t ht => ?_) ((Bnd.const 1 _).add (Bnd.log.smul (div_nonneg zero_le_one hlB.le)))
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hx : 0 < P * (2 + (t : ℝ) * Q) := mul_pos hP (by nlinarith)
  have h1 : P * (2 + (t : ℝ) * Q) ≤ (P * (2 + Q)) * (t : ℝ) := by
    nlinarith [mul_nonneg hP.le (sub_nonneg.mpr ht')]
  have h2 : Real.log (P * (2 + (t : ℝ) * Q)) ≤ Real.log (P * (2 + Q)) + Real.log t := by
    calc _ ≤ Real.log ((P * (2 + Q)) * (t : ℝ)) := Real.log_le_log hx h1
      _ = _ := Real.log_mul (mul_pos hP (by linarith)).ne' (by linarith : (0 : ℝ) < t).ne'
  rw [Real.logb]
  calc _ ≤ (Real.log (P * (2 + Q)) + Real.log t) / Real.log B :=
        div_le_div_of_nonneg_right h2 hlB.le
    _ = _ := by ring

/-- The bound for $g'(t; A(t), C(t))$: if the first term is `Bnd k` ($k \ge 1$), then so is $g'$ (the second term is
$\kappa_0\log_D(\cdot) \le \lvert\kappa_0\rvert\log_D(\cdot) = O(W)$; neither the sign nor the value of $\kappa_0$ is used). -/
theorem Bnd.gP {D : ℕ} (hD : 8 ≤ D) {k : ℕ} (hk : 1 ≤ k) {A Cc : ℕ → ℝ}
    (h1 : Bnd k (fun t => Real.logb D (12 * A t * Cc t * Real.log 2))) :
    Bnd k (fun t => gP D t (A t) (Cc t)) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by linarith
  have hQ : 0 ≤ Real.logb 3 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  have h2 : Bnd 1 (fun t => Real.logb D (2 * Real.exp 1 * (2 + (t : ℝ) * Real.logb 3 (2 * D)))) :=
    Bnd.logb_lin hD1 (by positivity) hQ
  have hL : ∀ t : ℕ, 0 ≤ Real.logb D (2 * Real.exp 1 * (2 + (t : ℝ) * Real.logb 3 (2 * D))) := by
    intro t
    refine Real.logb_nonneg hD1 ?_
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp 1) (mul_nonneg (Nat.cast_nonneg t) hQ)]
  refine Bnd.of_le (g := fun t => Real.logb D (12 * A t * Cc t * Real.log 2) +
      |kappa0| * Real.logb D (2 * Real.exp 1 * (2 + (t : ℝ) * Real.logb 3 (2 * D))))
    (fun t _ => ?_) (h1.add ((h2.smul (abs_nonneg kappa0)).mono hk))
  show Real.logb D (12 * A t * Cc t * Real.log 2) +
      kappa0 * Real.logb D (2 * Real.exp 1 * (2 + (t : ℝ) * Real.logb 3 (2 * D))) ≤ _
  have := mul_le_mul_of_nonneg_right (le_abs_self kappa0) (hL t)
  linarith

/-- $\lfloor U\rfloor^+ \le \max(0, U)$. -/
theorem toNat_floor_le (U : ℝ) : (((⌊U⌋).toNat : ℕ) : ℝ) ≤ max 0 U := by
  by_cases h : 0 ≤ ⌊U⌋
  · have e : (((⌊U⌋).toNat : ℕ) : ℝ) = ((⌊U⌋ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    rw [e]; exact (Int.floor_le U).trans (le_max_right _ _)
  · have e : (⌊U⌋).toNat = 0 := Int.toNat_eq_zero.mpr (le_of_lt (not_le.mp h))
    rw [e]; simp

/-! ## $\varphi'$ (Lemma `ChainDio.chain3TP`) -/

/-- $\mu := \max(\lvert\alpha\rvert, \lvert\beta\rvert)$. -/
noncomputable def mu (α β : ℤ) : ℝ := max |(α : ℝ)| |(β : ℝ)|

theorem one_le_mu {α β : ℤ} (hα : Odd α) : 1 ≤ mu α β := by
  have hα0 : α ≠ 0 := by obtain ⟨k, hk⟩ := hα; omega
  have h1 : (1 : ℤ) ≤ |α| := Int.one_le_abs hα0
  have h2 : (1 : ℝ) ≤ |(α : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
  exact h2.trans (le_max_left _ _)

/-- $M'_\Delta := c(6(2D)^\Delta + 1)$. -/
noncomputable def M3 (D : ℕ) (c : ℝ) (Δ : ℕ) : ℝ := c * (6 * (2 * (D : ℝ)) ^ Δ + 1)

/-- $A'^*_\Delta$. -/
noncomputable def A3 (D : ℕ) (μ : ℝ) (Δ : ℕ) : ℝ :=
  Real.logb 2 (μ * (1 + 6 * (2 * (D : ℝ)) ^ Δ)) + 2 +
    Real.logb 2 (2 + (Δ : ℝ) * Real.logb 3 (2 * D))

theorem phi3T_split (D a : ℕ) (c : ℝ) (α β : ℤ) (t : ℕ) :
    phi3T D a c α β t =
      max 0 ((⌈Real.logb D (2 * a * (c + mu α β * M3 D c (Delta t)))⌉ : ℤ) : ℝ) +
        3 * (1 + max 0 (gP D t a (c + mu α β * M3 D c (Delta t)))) +
        2 * A3 D (mu α β) (Delta t) * (1 + max 0 (gP D t a c)) +
        (⌈(t : ℝ) / (Delta t : ℝ)⌉₊ : ℝ) := rfl

/-- $c + \mu M'_\Delta \le (c + 7\mu c)(2D)^\Delta$. -/
theorem cM3_le {D : ℕ} {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (hD : (1 : ℝ) ≤ 2 * (D : ℝ)) (Δ : ℕ) :
    c + μ * M3 D c Δ ≤ (c + 7 * μ * c) * (2 * (D : ℝ)) ^ Δ := by
  have hX : (1 : ℝ) ≤ (2 * (D : ℝ)) ^ Δ := one_le_pow₀ hD
  unfold M3
  nlinarith [mul_nonneg (add_nonneg hc.le (mul_nonneg hμ hc.le)) (sub_nonneg.mpr hX)]

theorem cM3_pos {D : ℕ} {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (Δ : ℕ) :
    0 < c + μ * M3 D c Δ := by
  have : 0 ≤ M3 D c Δ := by unfold M3; positivity
  nlinarith [mul_nonneg hμ this]

theorem A3_ge {D : ℕ} {μ : ℝ} (hD : (1 : ℝ) ≤ 2 * (D : ℝ)) (hμ : 1 ≤ μ) (Δ : ℕ) :
    2 ≤ A3 D μ Δ := by
  have hp : (1 : ℝ) ≤ (2 * (D : ℝ)) ^ Δ := one_le_pow₀ hD
  have hQ : 0 ≤ Real.logb 3 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) hD
  have h1 : 0 ≤ Real.logb 2 (μ * (1 + 6 * (2 * (D : ℝ)) ^ Δ)) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have h2 : 0 ≤ Real.logb 2 (2 + (Δ : ℝ) * Real.logb 3 (2 * D)) :=
    Real.logb_nonneg (by norm_num) (by nlinarith [mul_nonneg (Nat.cast_nonneg Δ) hQ])
  unfold A3; linarith

theorem Bnd.A3 {D : ℕ} (hD : 8 ≤ D) {μ : ℝ} (hμ : 1 ≤ μ) :
    Bnd 2 (fun t => A3 D μ (Delta t)) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hE : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have hQ : 0 ≤ Real.logb 3 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) hE
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have b1 : Bnd 2 (fun t => Real.logb 2 (μ * (1 + 6 * (2 * (D : ℝ)) ^ (Delta t)))) := by
    refine Bnd.logb_exp (P := 7 * μ) (E := 2 * (D : ℝ)) (by norm_num) (by linarith) hE
      (fun t _ => ?_) (fun t _ => ?_)
    · have : 0 < 1 + 6 * (2 * (D : ℝ)) ^ (Delta t) := by positivity
      exact mul_pos (by linarith) this
    · have hX : (1 : ℝ) ≤ (2 * (D : ℝ)) ^ (Delta t) := one_le_pow₀ hE
      nlinarith
  have b3 : Bnd 2 (fun t => Real.logb 2 (2 + (Delta t : ℝ) * Real.logb 3 (2 * D))) := by
    refine Bnd.of_le
      (g := fun t => 1 / Real.log 2 + Real.logb 3 (2 * D) / Real.log 2 * (Delta t : ℝ))
      (fun t _ => ?_)
      ((Bnd.const 2 _).add (Bnd.delta.smul (div_nonneg hQ hl2.le)))
    have hy : 0 < 2 + (Delta t : ℝ) * Real.logb 3 (2 * D) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (Delta t)) hQ]
    have := Real.log_le_sub_one_of_pos hy
    rw [Real.logb]
    calc _ ≤ (2 + (Delta t : ℝ) * Real.logb 3 (2 * D) - 1) / Real.log 2 :=
          div_le_div_of_nonneg_right this hl2.le
      _ = _ := by ring
  exact (b1.add (Bnd.const 2 2)).add b3

theorem phi3T_Bnd {D a : ℕ} {c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hc : 0 < c)
    (hα : Odd α) : Bnd 3 (fun t => phi3T D a c α β t) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by linarith
  have hE : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha' : (0 : ℝ) < a := by linarith
  have hμ : 1 ≤ mu α β := one_le_mu hα
  have hμ0 : 0 ≤ mu α β := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP : 0 < c + 7 * mu α β * c := by nlinarith
  -- Term 1: $\max(0, K'_\Delta)$
  have b1 : Bnd 2 (fun t =>
      max 0 ((⌈Real.logb D (2 * a * (c + mu α β * M3 D c (Delta t)))⌉ : ℤ) : ℝ)) := by
    refine Bnd.max0_intCeil (Bnd.logb_exp (P := 2 * a * (c + 7 * mu α β * c))
      (E := 2 * (D : ℝ)) hD1 (by positivity) hE (fun t _ => ?_) (fun t _ => ?_))
    · exact mul_pos (by positivity) (cM3_pos hc hμ0 _)
    · rw [mul_assoc (2 * (a : ℝ))]
      exact mul_le_mul_of_nonneg_left (cM3_le hc hμ0 hE _) (by positivity)
  -- Term 2: $3(1 + \max(0, g'(t; a, c + \mu M'_\Delta)))$
  have b2 : Bnd 2 (fun t => 3 * (1 + max 0 (gP D t a (c + mu α β * M3 D c (Delta t))))) := by
    refine ((Bnd.gP (A := fun _ => (a : ℝ)) (Cc := fun t => c + mu α β * M3 D c (Delta t))
      hD (by norm_num) ?_).one_add_max0).smul (by norm_num)
    refine Bnd.logb_exp (P := 12 * a * (c + 7 * mu α β * c) * Real.log 2)
      (E := 2 * (D : ℝ)) hD1 (by positivity) hE (fun t _ => ?_) (fun t _ => ?_)
    · exact mul_pos (mul_pos (by positivity) (cM3_pos hc hμ0 _)) hl2
    · have := cM3_le (D := D) hc hμ0 hE (Delta t)
      have h12 : (0 : ℝ) ≤ 12 * a := by positivity
      calc 12 * (a : ℝ) * (c + mu α β * M3 D c (Delta t)) * Real.log 2
          ≤ 12 * (a : ℝ) * ((c + 7 * mu α β * c) * (2 * (D : ℝ)) ^ (Delta t)) * Real.log 2 := by
            gcongr
        _ = _ := by ring
  -- Term 3: $2A'^*_\Delta(1 + \max(0, g'(t; a, c)))$
  have b3 : Bnd 3 (fun t => 2 * A3 D (mu α β) (Delta t) * (1 + max 0 (gP D t a c))) := by
    have hA : Bnd 2 (fun t => 2 * A3 D (mu α β) (Delta t)) := (Bnd.A3 hD hμ).smul (by norm_num)
    have hG : Bnd 1 (fun t => 1 + max 0 (gP D t a c)) :=
      (Bnd.gP (A := fun _ => (a : ℝ)) (Cc := fun _ => c) hD le_rfl (Bnd.const 1 _)).one_add_max0
    exact Bnd.mul (fun t _ => by linarith [A3_ge hE hμ (Delta t)])
      (fun t _ => by linarith [le_max_left 0 (gP D t a c)]) hA hG
  -- Term 4: $\lceil t/\Delta\rceil$
  have b4 := Bnd.ceilDiv
  exact Bnd.of_le (fun t _ => (phi3T_split D a c α β t).le)
    ((((b1.mono (by norm_num)).add (b2.mono (by norm_num))).add b3).add (b4.mono (by norm_num)))

theorem phi3T_nonneg {D a : ℕ} {c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (hα : Odd α) (t : ℕ) :
    0 ≤ phi3T D a c α β t := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hE : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have key : ∀ p q r s A : ℝ, 0 ≤ A → 0 ≤ s →
      0 ≤ max 0 p + 3 * (1 + max 0 q) + 2 * A * (1 + max 0 r) + s := by
    intro p q r s A hA hs
    have := le_max_left 0 p
    have := le_max_left 0 q
    have := le_max_left 0 r
    have : 0 ≤ 2 * A * (1 + max 0 r) := mul_nonneg (by linarith) (by linarith)
    linarith
  rw [phi3T_split]
  exact key _ _ _ _ _ (by linarith [A3_ge hE (one_le_mu (β := β) hα) (Delta t)])
    (Nat.cast_nonneg _)

/-! ## $\varphi''$ (Lemma `ChainDio.chain23P`) -/

/-- $M''_\Delta := c(6C_\beta(2D)^\Delta + 1)$. -/
noncomputable def M23 (D : ℕ) (c : ℝ) (β : ℤ) (Δ : ℕ) : ℝ :=
  c * (6 * CBeta β * (2 * (D : ℝ)) ^ Δ + 1)

/-- $U''^*_\Delta$. -/
noncomputable def U23 (D : ℕ) (β : ℤ) (Δ : ℕ) : ℝ :=
  1 + Real.logb 3 (Real.logb 2 (6 * CBeta β) + (Δ : ℝ) * Real.logb 2 (2 * D))

/-- $\lfloor U''^*_\Delta\rfloor^+$. -/
noncomputable def Up23 (D : ℕ) (β : ℤ) (Δ : ℕ) : ℕ := (⌊U23 D β Δ⌋).toNat

theorem phi23_split (D a : ℕ) (c : ℝ) (β : ℤ) (t : ℕ) :
    phi23 D a c β t =
      max 0 ((⌈Real.logb D (2 * a * (c + |(β : ℝ)| * M23 D c β (Delta t)) *
          (1 + 2 / etaBeta β))⌉ : ℤ) : ℝ) +
        2 * (1 + max 0 (gP D t a (c + |(β : ℝ)| * M23 D c β (Delta t)))) +
        (⌈(t : ℝ) / (Delta t : ℝ)⌉₊ : ℝ) +
        (Up23 D β (Delta t) : ℝ) *
          (1 + max 0 (gP D t ((a : ℝ) * (3 : ℝ) ^ Up23 D β (Delta t)) c)) := rfl

theorem four_le_CBeta {β : ℤ} (hβ : ¬ (3 : ℤ) ∣ β) : 4 + |(β : ℝ)| ≤ CBeta β := by
  obtain ⟨hη, hη1, -⟩ := etaBeta_spec β hβ
  unfold CBeta
  rw [le_div_iff₀ hη]
  nlinarith [abs_nonneg (β : ℝ)]

/-- $c + \lvert\beta\rvert M''_\Delta \le (c + \lvert\beta\rvert c + 6\lvert\beta\rvert cC_\beta)(2D)^\Delta$. -/
theorem cM23_le {D : ℕ} {c b Cb : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hD : (1 : ℝ) ≤ 2 * (D : ℝ)) (Δ : ℕ) :
    c + b * (c * (6 * Cb * (2 * (D : ℝ)) ^ Δ + 1)) ≤
      (c + b * c + 6 * b * c * Cb) * (2 * (D : ℝ)) ^ Δ := by
  have hX : (1 : ℝ) ≤ (2 * (D : ℝ)) ^ Δ := one_le_pow₀ hD
  nlinarith [mul_nonneg (add_nonneg hc.le (mul_nonneg hb hc.le)) (sub_nonneg.mpr hX)]

theorem Bnd.Up23 {D : ℕ} (hD : 8 ≤ D) {β : ℤ} (hβ : ¬ (3 : ℤ) ∣ β) :
    Bnd 1 (fun t => (Up23 D β (Delta t) : ℝ)) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hE : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have hQ : 0 ≤ Real.logb 2 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) hE
  have hC := four_le_CBeta hβ
  have hX0 : 0 < Real.logb 2 (6 * CBeta β) :=
    Real.logb_pos (by norm_num) (by nlinarith [abs_nonneg (β : ℝ)])
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set X0 := Real.logb 2 (6 * CBeta β) with hX0def
  set Q := Real.logb 2 (2 * (D : ℝ)) with hQdef
  have hU : Bnd 1 (fun t => U23 D β (Delta t)) := by
    refine Bnd.of_le
      (g := fun t => (1 + Real.log (X0 + 2 * Q) / Real.log 3) + 2 / Real.log 3 * W t)
      (fun t ht => ?_)
      ((Bnd.const 1 _).add (Bnd.W1.smul (div_nonneg zero_le_two hl3.le)))
    have hW := one_le_W ht
    have hd := delta_le ht
    have hY : 0 < X0 + (Delta t : ℝ) * Q := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (Delta t)) hQ]
    have hY2 : X0 + (Delta t : ℝ) * Q ≤ (X0 + 2 * Q) * W t ^ 2 := by
      have hW2 : 1 ≤ W t ^ 2 := one_le_pow₀ hW
      nlinarith [mul_le_mul_of_nonneg_right hd hQ]
    have hlog : Real.log (X0 + (Delta t : ℝ) * Q) ≤ Real.log (X0 + 2 * Q) + 2 * W t := by
      have hWpos : 0 < W t := by linarith
      calc Real.log (X0 + (Delta t : ℝ) * Q) ≤ Real.log ((X0 + 2 * Q) * W t ^ 2) :=
            Real.log_le_log hY hY2
        _ = Real.log (X0 + 2 * Q) + 2 * Real.log (W t) := by
            rw [Real.log_mul (by nlinarith) (pow_pos hWpos 2).ne', Real.log_pow]; norm_num
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos hWpos]
    show 1 + Real.logb 3 (X0 + (Delta t : ℝ) * Q) ≤ _
    rw [Real.logb]
    have : Real.log (X0 + (Delta t : ℝ) * Q) / Real.log 3 ≤
        (Real.log (X0 + 2 * Q) + 2 * W t) / Real.log 3 := div_le_div_of_nonneg_right hlog hl3.le
    calc _ ≤ 1 + (Real.log (X0 + 2 * Q) + 2 * W t) / Real.log 3 := by linarith
      _ = _ := by ring
  exact Bnd.of_le (fun t _ => toNat_floor_le _) hU.max0

theorem phi23_Bnd {D a : ℕ} {c : ℝ} {β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hc : 0 < c)
    (hβ : ¬ (3 : ℤ) ∣ β) : Bnd 3 (fun t => phi23 D a c β t) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by linarith
  have hE : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha' : (0 : ℝ) < a := by linarith
  obtain ⟨hη, hη1, -⟩ := etaBeta_spec β hβ
  have hC := four_le_CBeta hβ
  have hb0 : 0 ≤ |(β : ℝ)| := abs_nonneg _
  have hCb0 : 0 ≤ CBeta β := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2η : 0 < 1 + 2 / etaBeta β := by positivity
  have hM0 : ∀ Δ : ℕ, 0 ≤ M23 D c β Δ := fun Δ => by unfold M23; positivity
  have hcM : ∀ Δ : ℕ, 0 < c + |(β : ℝ)| * M23 D c β Δ := fun Δ => by
    nlinarith [mul_nonneg hb0 (hM0 Δ)]
  have hPc : 0 < c + |(β : ℝ)| * c + 6 * |(β : ℝ)| * c * CBeta β := by positivity
  have hcMle : ∀ Δ : ℕ, c + |(β : ℝ)| * M23 D c β Δ ≤
      (c + |(β : ℝ)| * c + 6 * |(β : ℝ)| * c * CBeta β) * (2 * (D : ℝ)) ^ Δ :=
    fun Δ => cM23_le hc hb0 hE Δ
  -- Term 1: $\max(0, K''_\Delta)$
  have b1 : Bnd 2 (fun t => max 0 ((⌈Real.logb D (2 * a * (c + |(β : ℝ)| * M23 D c β (Delta t)) *
      (1 + 2 / etaBeta β))⌉ : ℤ) : ℝ)) := by
    refine Bnd.max0_intCeil (Bnd.logb_exp
      (P := 2 * a * (c + |(β : ℝ)| * c + 6 * |(β : ℝ)| * c * CBeta β) * (1 + 2 / etaBeta β))
      (E := 2 * (D : ℝ)) hD1 (by positivity) hE (fun t _ => ?_) (fun t _ => ?_))
    · exact mul_pos (mul_pos (by positivity) (hcM _)) h2η
    · have := hcMle (Delta t)
      calc 2 * (a : ℝ) * (c + |(β : ℝ)| * M23 D c β (Delta t)) * (1 + 2 / etaBeta β)
          ≤ 2 * (a : ℝ) * ((c + |(β : ℝ)| * c + 6 * |(β : ℝ)| * c * CBeta β) *
              (2 * (D : ℝ)) ^ (Delta t)) * (1 + 2 / etaBeta β) := by gcongr
        _ = _ := by ring
  -- Term 2: $2(1 + \max(0, g'(t; a, c + \lvert\beta\rvert M''_\Delta)))$
  have b2 : Bnd 2 (fun t =>
      2 * (1 + max 0 (gP D t a (c + |(β : ℝ)| * M23 D c β (Delta t))))) := by
    refine ((Bnd.gP (A := fun _ => (a : ℝ))
      (Cc := fun t => c + |(β : ℝ)| * M23 D c β (Delta t)) hD (by norm_num) ?_).one_add_max0).smul
      (by norm_num)
    refine Bnd.logb_exp
      (P := 12 * a * (c + |(β : ℝ)| * c + 6 * |(β : ℝ)| * c * CBeta β) * Real.log 2)
      (E := 2 * (D : ℝ)) hD1 (by positivity) hE (fun t _ => ?_) (fun t _ => ?_)
    · exact mul_pos (mul_pos (by positivity) (hcM _)) hl2
    · have := hcMle (Delta t)
      calc 12 * (a : ℝ) * (c + |(β : ℝ)| * M23 D c β (Delta t)) * Real.log 2
          ≤ 12 * (a : ℝ) * ((c + |(β : ℝ)| * c + 6 * |(β : ℝ)| * c * CBeta β) *
              (2 * (D : ℝ)) ^ (Delta t)) * Real.log 2 := by gcongr
        _ = _ := by ring
  -- Term 3: $\lceil t/\Delta\rceil$
  have b3 := Bnd.ceilDiv
  -- Term 4: $\lfloor U''^*_\Delta\rfloor^+(1 + \max(0, g'(t; a3^{\lfloor U''^*_\Delta\rfloor^+}, c)))$
  have hUp := Bnd.Up23 hD hβ
  have hl3D : 0 ≤ Real.logb D 3 := Real.logb_nonneg hD1 (by norm_num)
  have h12 : 0 < 12 * (a : ℝ) * c * Real.log 2 := by positivity
  have b4 : Bnd 2 (fun t => (Up23 D β (Delta t) : ℝ) *
      (1 + max 0 (gP D t ((a : ℝ) * (3 : ℝ) ^ Up23 D β (Delta t)) c))) := by
    have hG0 : Bnd 1 (fun t => Real.logb D
        (12 * ((a : ℝ) * (3 : ℝ) ^ Up23 D β (Delta t)) * c * Real.log 2)) := by
      refine Bnd.of_le
        (g := fun t => Real.logb D (12 * a * c * Real.log 2) +
          Real.logb D 3 * (Up23 D β (Delta t) : ℝ))
        (fun t _ => le_of_eq ?_) ((Bnd.const 1 _).add (hUp.smul hl3D))
      rw [show 12 * ((a : ℝ) * (3 : ℝ) ^ Up23 D β (Delta t)) * c * Real.log 2 =
          (12 * a * c * Real.log 2) * (3 : ℝ) ^ Up23 D β (Delta t) by ring,
        Real.logb_mul h12.ne' (by positivity), Real.logb_pow]
      ring
    have hG : Bnd 1 (fun t =>
        1 + max 0 (gP D t ((a : ℝ) * (3 : ℝ) ^ Up23 D β (Delta t)) c)) :=
      (Bnd.gP (A := fun t => (a : ℝ) * (3 : ℝ) ^ Up23 D β (Delta t)) (Cc := fun _ => c)
        hD le_rfl hG0).one_add_max0
    exact Bnd.mul (fun t _ => Nat.cast_nonneg _)
      (fun t _ => by linarith [le_max_left 0 (gP D t ((a : ℝ) * (3 : ℝ) ^ Up23 D β (Delta t)) c)])
      hUp hG
  exact Bnd.of_le (fun t _ => (phi23_split D a c β t).le)
    ((((b1.mono (by norm_num)).add (b2.mono (by norm_num))).add (b3.mono (by norm_num))).add
      (b4.mono (by norm_num)))

theorem phi23_nonneg (D a : ℕ) (c : ℝ) (β : ℤ) (t : ℕ) : 0 ≤ phi23 D a c β t := by
  have key : ∀ p q s n r : ℝ, 0 ≤ s → 0 ≤ n →
      0 ≤ max 0 p + 2 * (1 + max 0 q) + s + n * (1 + max 0 r) := by
    intro p q s n r hs hn
    have := le_max_left 0 p
    have := le_max_left 0 q
    have := le_max_left 0 r
    have : 0 ≤ n * (1 + max 0 r) := mul_nonneg hn (by linarith)
    linarith
  rw [phi23_split]
  exact key _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end URate

/-! ## The three lemmas used by the other modules -/

theorem delta_pos {t : ℕ} (ht : 1 ≤ t) : 1 ≤ Delta t := by
  have h : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ht)
  exact Nat.ceil_pos.mpr h

theorem phi3T_spec {D a : ℕ} {c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hc : 0 < c)
    (hα : Odd α) (hβ : Odd β) :
    (∀ t, 0 ≤ phi3T D a c α β t) ∧
      Filter.Tendsto (fun t : ℕ => phi3T D a c α β t / (t : ℝ)) Filter.atTop (nhds 0) := by
  refine ⟨fun t => URate.phi3T_nonneg hD hα t, ?_⟩
  exact URate.tendsto_of_Bnd3 (fun t _ => URate.phi3T_nonneg hD hα t)
    (URate.phi3T_Bnd hD ha hc hα)

theorem phi23_spec {D a : ℕ} {c : ℝ} {β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hc : 0 < c)
    (hβ : ¬ (3 : ℤ) ∣ β) :
    (∀ t, 0 ≤ phi23 D a c β t) ∧
      Filter.Tendsto (fun t : ℕ => phi23 D a c β t / (t : ℝ)) Filter.atTop (nhds 0) := by
  refine ⟨fun t => URate.phi23_nonneg D a c β t, ?_⟩
  exact URate.tendsto_of_Bnd3 (fun t _ => URate.phi23_nonneg D a c β t)
    (URate.phi23_Bnd hD ha hc hβ)

end Collatz.Buchi.R3.ChainDio
