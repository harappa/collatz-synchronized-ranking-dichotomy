/-
Implementation of module `U_RATE4` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: the "size" of `F28a.chain4T_stmt` in the written proof ($\varphi_4(t) = O(\kappa_0t^{3/4}\log t)$).

Form of the proof: the main variable is changed to $V(t) := t^{1/8}$ ($= \sqrt{W(t)}$, where $W$ is `URate.W` $= t^{1/4}$ of `ChainDio`), and the bounding type
`B8 k f` (there is $C \ge 0$ with $f(t) \le CV(t)^k$ for $t \ge 1$) is copied in the same form as `URate.Bnd` of `ChainDio`. If nonnegative with `B8 7`, then
$f(t)/t \le C/V(t) \to 0$. For $t \ge 1$: $\Delta_4 := \lceil t^{1/4}\rceil \le 2V^2$, $\Delta := \lceil\sqrt t\,\rceil \le 2V^4$,
$\ln t \le 8V$, $\lceil t/\Delta_4\rceil \le 2V^6$.
The arguments of $\varphi_3$ in the rate ($c' = c + M_{\Delta_4}$, $\mu = 1 + 3^A$) move with $t$, so a pointwise upper bound `phi3o_le`
($\varphi_3 \le \Phi$ when $c' \le p_c(2D)^{n_c}$ and $1 \le \mu \le p_\mu(2D)^{n_\mu}$) is shown, and $\Phi$ is bounded by `B8_Phi`.
For the sum over $A$, each term is bounded by $\Phi$ independent of $A$, and multiplied by the number of terms $\lfloor A^\sharp\rfloor \le A^\sharp = O(V^2)$.
Bounds: $\varphi_3(t; c + M_{\Delta_4}, 1, 1) = O(V^6)$, each term of the sum $= O(V^5)$, the sum $= O(V^7)$, and in total $\varphi_4 = O(V^7) = O(t^{7/8})$.
This is coarser than the written proof's $O(\kappa_0t^{3/4}\log t)$, but enough for the conclusion (nonnegativity and $\varphi_4/t \to 0$). Neither the sign nor the value of $\kappa_0$ is used.
The decomposition and nonnegativity of $\varphi_3$ are written out again here, instead of being taken from the lemmas of module `U_RATEO`.
No lemma of the upstream modules `U_RATEO` and `U_DIO2B` is used.
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.F28a.U_RATEO
import CollatzProof.Buchi.R3.F28a.U_DIO2B
import CollatzProof.Buchi.R3.ChainDio.U_Rate

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

namespace URATE4

open Filter
open Collatz.Buchi.R3.ChainDio
open Collatz.Buchi.R3.ChainDio.URate

/-! ## The main variable $V(t) = t^{1/8}$ -/

/-- $V(t) := \sqrt{W(t)}$ ($= t^{1/8}$). -/
noncomputable def V (t : ℕ) : ℝ := Real.sqrt (W t)

theorem V_nonneg (t : ℕ) : 0 ≤ V t := Real.sqrt_nonneg _

theorem V_sq (t : ℕ) : V t ^ 2 = W t := Real.sq_sqrt (W_nonneg t)

theorem V_pow8 (t : ℕ) : V t ^ 8 = (t : ℝ) := by
  rw [show V t ^ 8 = (V t ^ 2) ^ 4 by ring, V_sq, W_pow4]

theorem one_le_V {t : ℕ} (ht : 1 ≤ t) : 1 ≤ V t :=
  Real.one_le_sqrt.mpr (one_le_W ht)

theorem log_le_V {t : ℕ} (ht : 1 ≤ t) : Real.log (t : ℝ) ≤ 8 * V t := by
  have hV := one_le_V ht
  have h8 : Real.log (t : ℝ) = 8 * Real.log (V t) := by
    rw [← V_pow8 t, Real.log_pow]; norm_num
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < V t)
  rw [h8]; linarith

theorem tendsto_V : Tendsto V atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_W

/-! ## The bounding type `B8 k f`: there is $C \ge 0$ with $f(t) \le CV(t)^k$ for $t \ge 1$ -/

/-- There is $C \ge 0$ with $f(t) \le CV(t)^k$ for every $t \ge 1$. -/
def B8 (k : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t → f t ≤ C * V t ^ k

theorem B8.mono {j k : ℕ} {f : ℕ → ℝ} (hjk : j ≤ k) (h : B8 j f) : B8 k f := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨C, hC, fun t ht => (hf t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_V ht) hjk) hC

theorem B8.add {k : ℕ} {f g : ℕ → ℝ} (hf : B8 k f) (hg : B8 k g) :
    B8 k (fun t => f t + g t) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨E, hE, hg⟩ := hg
  refine ⟨C + E, add_nonneg hC hE, fun t ht => ?_⟩
  rw [add_mul]; exact add_le_add (hf t ht) (hg t ht)

theorem B8.const (k : ℕ) (c : ℝ) : B8 k (fun _ => c) := by
  refine ⟨|c|, abs_nonneg _, fun t ht => ?_⟩
  have h1 : 1 ≤ V t ^ k := one_le_pow₀ (one_le_V ht)
  calc c ≤ |c| := le_abs_self c
    _ = |c| * 1 := (mul_one _).symm
    _ ≤ |c| * V t ^ k := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem B8.of_le {k : ℕ} {f g : ℕ → ℝ} (h : ∀ t : ℕ, 1 ≤ t → f t ≤ g t) (hg : B8 k g) :
    B8 k f := by
  obtain ⟨C, hC, hg⟩ := hg
  exact ⟨C, hC, fun t ht => (h t ht).trans (hg t ht)⟩

theorem B8.smul {k : ℕ} {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : B8 k f) :
    B8 k (fun t => c * f t) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨c * C, mul_nonneg hc hC, fun t ht => ?_⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hf t ht) hc

theorem B8.max0 {k : ℕ} {f : ℕ → ℝ} (hf : B8 k f) : B8 k (fun t => max 0 (f t)) := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, fun t ht => max_le (mul_nonneg hC (pow_nonneg (V_nonneg t) k)) (hf t ht)⟩

theorem B8.mul {j k : ℕ} {f g : ℕ → ℝ} (hf0 : ∀ t : ℕ, 1 ≤ t → 0 ≤ f t)
    (hg0 : ∀ t : ℕ, 1 ≤ t → 0 ≤ g t) (hf : B8 j f) (hg : B8 k g) :
    B8 (j + k) (fun t => f t * g t) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨E, hE, hg⟩ := hg
  refine ⟨C * E, mul_nonneg hC hE, fun t ht => ?_⟩
  have := hf0 t ht
  calc f t * g t ≤ (C * V t ^ j) * (E * V t ^ k) :=
        mul_le_mul (hf t ht) (hg t ht) (hg0 t ht) (mul_nonneg hC (pow_nonneg (V_nonneg t) j))
    _ = C * E * V t ^ (j + k) := by rw [pow_add]; ring

theorem B8.one_add_max0 {k : ℕ} {f : ℕ → ℝ} (hf : B8 k f) :
    B8 k (fun t => 1 + max 0 (f t)) :=
  (B8.const k 1).add hf.max0

/-- From `Bnd k` of `ChainDio` (powers of $W = V^2$) to `B8 (2k)`. -/
theorem B8.of_Bnd {k : ℕ} {f : ℕ → ℝ} (h : Bnd k f) : B8 (2 * k) f := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨C, hC, fun t ht => (hf t ht).trans (le_of_eq ?_)⟩
  rw [← V_sq t, ← pow_mul]

theorem B8.V1 : B8 1 V := ⟨1, zero_le_one, fun _ _ => by simp⟩

theorem B8.delta : B8 4 (fun t => (Delta t : ℝ)) := B8.of_Bnd Bnd.delta

theorem B8.ceilDiv : B8 4 (fun t => (⌈(t : ℝ) / (Delta t : ℝ)⌉₊ : ℝ)) := B8.of_Bnd Bnd.ceilDiv

theorem delta4_ge (t : ℕ) : V t ^ 2 ≤ (Delta4 t : ℝ) := by
  rw [V_sq]; exact Nat.le_ceil _

theorem delta4_le {t : ℕ} (ht : 1 ≤ t) : (Delta4 t : ℝ) ≤ 2 * V t ^ 2 := by
  have h1 : 1 ≤ W t := one_le_W ht
  have h2 : (Delta4 t : ℝ) < W t + 1 := Nat.ceil_lt_add_one (W_nonneg t)
  rw [V_sq]; linarith

theorem B8.delta4 : B8 2 (fun t => (Delta4 t : ℝ)) :=
  ⟨2, by norm_num, fun _ ht => delta4_le ht⟩

theorem B8.ceilDiv4 : B8 6 (fun t => (⌈(t : ℝ) / (Delta4 t : ℝ)⌉₊ : ℝ)) := by
  refine ⟨2, by norm_num, fun t ht => ?_⟩
  have hV := one_le_V ht
  have hVpos : 0 < V t := by linarith
  have hV6 : 1 ≤ V t ^ 6 := one_le_pow₀ hV
  have h3 : (t : ℝ) / (Delta4 t : ℝ) ≤ V t ^ 6 := by
    calc (t : ℝ) / (Delta4 t : ℝ) ≤ (t : ℝ) / V t ^ 2 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (delta4_ge t)
      _ = V t ^ 6 := by rw [← V_pow8 t]; field_simp
  have h2 : ((⌈(t : ℝ) / (Delta4 t : ℝ)⌉₊ : ℕ) : ℝ) < (t : ℝ) / (Delta4 t : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

/-- If nonnegative with `B8 7`, then $f(t)/t \to 0$ ($f(t)/t \le C/V(t)$). -/
theorem tendsto_of_B8_7 {f : ℕ → ℝ} (h0 : ∀ t : ℕ, 1 ≤ t → 0 ≤ f t) (hf : B8 7 f) :
    Tendsto (fun t : ℕ => f t / (t : ℝ)) atTop (nhds 0) := by
  obtain ⟨C, _, hb⟩ := hf
  have hlim : Tendsto (fun t => C * (V t)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_V.inv_tendsto_atTop).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact div_nonneg (h0 t ht) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have hV1 := one_le_V ht
    have hVpos : 0 < V t := by linarith
    rw [← V_pow8 t, div_le_iff₀ (by positivity)]
    calc f t ≤ C * V t ^ 7 := hb t ht
      _ = C * (V t)⁻¹ * V t ^ 8 := by field_simp

/-! ## Upper bound for $g$ in the original orientation -/

/-- $L(t) := \log_D\bigl(e(3 + t\log_2(2D))\bigr)$ (the logarithm in the second term of `gO`). -/
noncomputable def Lt (D t : ℕ) : ℝ := Real.logb D (Real.exp 1 * (3 + (t : ℝ) * Real.logb 2 (2 * D)))

theorem Lt_nonneg {D : ℕ} (hD : 8 ≤ D) (t : ℕ) : 0 ≤ Lt D t := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by linarith
  have hQ : 0 ≤ Real.logb 2 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  refine Real.logb_nonneg hD1 ?_
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp 1) (mul_nonneg (Nat.cast_nonneg t) hQ)]

theorem B8.logLt {D : ℕ} (hD : 8 ≤ D) : B8 1 (fun t => Lt D t) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by linarith
  have hlD : 0 < Real.log D := Real.log_pos hD1
  have hQ : 0 ≤ Real.logb 2 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  refine B8.of_le
    (g := fun t => Real.logb D (Real.exp 1 * (3 + Real.logb 2 (2 * D))) + 8 / Real.log D * V t)
    (fun t ht => ?_) ((B8.const 1 _).add (B8.V1.smul (by positivity)))
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hx : 0 < Real.exp 1 * (3 + (t : ℝ) * Real.logb 2 (2 * D)) := by positivity
  have h1 : Real.exp 1 * (3 + (t : ℝ) * Real.logb 2 (2 * D)) ≤
      (Real.exp 1 * (3 + Real.logb 2 (2 * D))) * (t : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left ht' he.le]
  have h2 : Lt D t ≤ Real.logb D (Real.exp 1 * (3 + Real.logb 2 (2 * D))) +
      Real.log t / Real.log D := by
    unfold Lt
    calc _ ≤ Real.logb D ((Real.exp 1 * (3 + Real.logb 2 (2 * D))) * (t : ℝ)) :=
          Real.logb_le_logb_of_le hD1 hx h1
      _ = _ := by
        rw [Real.logb_mul (by positivity) (by positivity)]
        rfl
  have h3 : Real.log t / Real.log D ≤ 8 / Real.log D * V t := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (log_le_V ht) hlD.le
  linarith

/-- $\log_B x \le \log_B P + n\log_B E$ ($0 < x \le PE^n$). -/
theorem logb_le_split {B P E x : ℝ} {n : ℕ} (hB : 1 < B) (hx : 0 < x) (hP : 0 < P) (hE : 0 < E)
    (h : x ≤ P * E ^ n) : Real.logb B x ≤ Real.logb B P + Real.logb B E * (n : ℝ) := by
  calc Real.logb B x ≤ Real.logb B (P * E ^ n) := Real.logb_le_logb_of_le hB hx h
    _ = _ := by rw [Real.logb_mul hP.ne' (pow_pos hE n).ne', Real.logb_pow]; ring

/-- An upper bound for `gO`: if $c' \le p(2D)^n$, then $g(t; a, c') \le$ `gB D a p n t`. -/
noncomputable def gB (D : ℕ) (a p : ℝ) (n t : ℕ) : ℝ :=
  Real.logb D (12 * a * p * Real.log 3) + Real.logb D (2 * D) * (n : ℝ) + |kappa0| * Lt D t

theorem gO_le {D : ℕ} (hD : 8 ≤ D) {a p c' : ℝ} (ha : 0 < a) (hp : 0 < p) (hc' : 0 < c')
    {n : ℕ} (h : c' ≤ p * (2 * (D : ℝ)) ^ n) (t : ℕ) : gO D t a c' ≤ gB D a p n t := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by linarith
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : Real.logb D (12 * a * c' * Real.log 3) ≤
      Real.logb D (12 * a * p * Real.log 3) + Real.logb D (2 * D) * (n : ℝ) := by
    refine logb_le_split hD1 (by positivity) (by positivity) (by positivity) ?_
    calc 12 * a * c' * Real.log 3 ≤ 12 * a * (p * (2 * (D : ℝ)) ^ n) * Real.log 3 := by gcongr
      _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self kappa0) (Lt_nonneg hD t)
  unfold gO gB Lt
  unfold Lt at h2
  linarith

theorem B8.gB {D : ℕ} (hD : 8 ≤ D) {k : ℕ} (hk : 1 ≤ k) (a p : ℝ) {n : ℕ → ℕ}
    (hn : B8 k (fun t => (n t : ℝ))) : B8 k (fun t => gB D a p (n t) t) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hlD : 0 ≤ Real.logb D (2 * (D : ℝ)) := Real.logb_nonneg (by linarith) (by linarith)
  exact ((B8.const k _).add (hn.smul hlD)).add (((B8.logLt hD).smul (abs_nonneg kappa0)).mono hk)

/-! ## Pointwise upper bound for $\varphi_3$ -/

/-- $A^*_\Delta$ (the same as in module `U_RATEO`; written out again here instead of using the lemmas of `U_RATEO`). -/
noncomputable def Astar (D : ℕ) (μ : ℝ) (Δ : ℕ) : ℝ :=
  Real.logb 3 (μ * (1 + 6 * (2 * (D : ℝ)) ^ Δ)) + 1 +
    Real.logb 3 (3 + (Δ : ℝ) * Real.logb 2 (2 * D))

theorem phi3o_split (D a : ℕ) (c : ℝ) (α β : ℤ) (t : ℕ) :
    phi3o D a c α β t =
      max 0 ((⌈Real.logb D (2 * a * (c + mu α β * M3 D c (Delta t)))⌉ : ℤ) : ℝ) +
        3 * (1 + max 0 (gO D t a (c + mu α β * M3 D c (Delta t)))) +
        2 * Astar D (mu α β) (Delta t) * (1 + max 0 (gO D t a c)) +
        (⌈(t : ℝ) / (Delta t : ℝ)⌉₊ : ℝ) := rfl

theorem Astar_ge {D : ℕ} {μ : ℝ} (hD : (1 : ℝ) ≤ 2 * (D : ℝ)) (hμ : 1 ≤ μ) (Δ : ℕ) :
    1 ≤ Astar D μ Δ := by
  have hp : (1 : ℝ) ≤ (2 * (D : ℝ)) ^ Δ := one_le_pow₀ hD
  have hQ : 0 ≤ Real.logb 2 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) hD
  have h1 : 0 ≤ Real.logb 3 (μ * (1 + 6 * (2 * (D : ℝ)) ^ Δ)) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have h2 : 0 ≤ Real.logb 3 (3 + (Δ : ℝ) * Real.logb 2 (2 * D)) :=
    Real.logb_nonneg (by norm_num) (by nlinarith [mul_nonneg (Nat.cast_nonneg Δ) hQ])
  unfold Astar; linarith

theorem phi3o_nonneg {D a : ℕ} {c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (hα : α ≠ 0) (t : ℕ) :
    0 ≤ phi3o D a c α β t := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hE : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have hμ : 1 ≤ mu α β := by
    have h1 : (1 : ℤ) ≤ |α| := Int.one_le_abs hα
    have h2 : (1 : ℝ) ≤ |(α : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
    exact h2.trans (le_max_left _ _)
  have key : ∀ p q r s A : ℝ, 0 ≤ A → 0 ≤ s →
      0 ≤ max 0 p + 3 * (1 + max 0 q) + 2 * A * (1 + max 0 r) + s := by
    intro p q r s A hA hs
    have := le_max_left 0 p
    have := le_max_left 0 q
    have := le_max_left 0 r
    have : 0 ≤ 2 * A * (1 + max 0 r) := mul_nonneg (by linarith) (by linarith)
    linarith
  rw [phi3o_split]
  exact key _ _ _ _ _ (by linarith [Astar_ge hE hμ (Delta t)]) (Nat.cast_nonneg _)

/-- An upper bound for $A^*_\Delta$ (when $\mu \le p_\mu(2D)^{n_\mu}$). -/
noncomputable def Abd (D : ℕ) (pμ : ℝ) (nμ Δ : ℕ) : ℝ :=
  Real.logb 3 (7 * pμ) + Real.logb 3 (2 * D) * ((nμ + Δ : ℕ) : ℝ) + 1 +
    Real.logb 3 (3 + (Δ : ℝ) * Real.logb 2 (2 * D))

/-- The upper bound $\Phi$ for $\varphi_3$ (when $c' \le p_c(2D)^{n_c}$ and $1 \le \mu \le p_\mu(2D)^{n_\mu}$). -/
noncomputable def Phi (D a : ℕ) (pc pμ : ℝ) (nc nμ t : ℕ) : ℝ :=
  max 0 (Real.logb D (2 * a * (pc * (1 + 7 * pμ))) +
      Real.logb D (2 * D) * ((nc + nμ + Delta t : ℕ) : ℝ) + 1) +
    3 * (1 + max 0 (gB D a (pc * (1 + 7 * pμ)) (nc + nμ + Delta t) t)) +
    2 * Abd D pμ nμ (Delta t) * (1 + max 0 (gB D a pc nc t)) +
    (⌈(t : ℝ) / (Delta t : ℝ)⌉₊ : ℝ)

theorem phi3o_le {D a : ℕ} {c' pc pμ : ℝ} {α β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hc' : 0 < c')
    (hpc : 0 < pc) (hpμ : 0 < pμ) {nc nμ : ℕ} (hcle : c' ≤ pc * (2 * (D : ℝ)) ^ nc)
    (hμ1 : 1 ≤ mu α β) (hμle : mu α β ≤ pμ * (2 * (D : ℝ)) ^ nμ) (t : ℕ) :
    phi3o D a c' α β t ≤ Phi D a pc pμ nc nμ t := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by linarith
  have hE : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have hE0 : (0 : ℝ) < 2 * (D : ℝ) := by linarith
  have ha' : (0 : ℝ) < a := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hμ0 : 0 ≤ mu α β := by linarith
  rw [phi3o_split]
  unfold Phi
  set E := 2 * (D : ℝ) with hEdef
  set Δ := Delta t with hΔ
  set P := pc * (1 + 7 * pμ) with hPdef
  have hP : 0 < P := by positivity
  have hEnc : 1 ≤ E ^ nc := one_le_pow₀ hE
  have hEnμ : 1 ≤ E ^ nμ := one_le_pow₀ hE
  have hEΔ : 1 ≤ E ^ Δ := one_le_pow₀ hE
  have hX0 : 0 < c' + mu α β * M3 D c' Δ := cM3_pos hc' hμ0 Δ
  have hXle : c' + mu α β * M3 D c' Δ ≤ P * E ^ (nc + nμ + Δ) := by
    have h1 : c' + mu α β * M3 D c' Δ ≤ (c' + 7 * mu α β * c') * E ^ Δ := cM3_le hc' hμ0 hE Δ
    have h3 : 1 + 7 * mu α β ≤ (1 + 7 * pμ) * E ^ nμ := by nlinarith
    have h2 : c' + 7 * mu α β * c' ≤ (pc * E ^ nc) * ((1 + 7 * pμ) * E ^ nμ) := by
      calc c' + 7 * mu α β * c' = c' * (1 + 7 * mu α β) := by ring
        _ ≤ (pc * E ^ nc) * ((1 + 7 * pμ) * E ^ nμ) :=
          mul_le_mul hcle h3 (by linarith) (by positivity)
    calc c' + mu α β * M3 D c' Δ ≤ (c' + 7 * mu α β * c') * E ^ Δ := h1
      _ ≤ (pc * E ^ nc) * ((1 + 7 * pμ) * E ^ nμ) * E ^ Δ :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by rw [pow_add, pow_add]; ring
  -- term 1
  have hT1 : max 0 ((⌈Real.logb D (2 * a * (c' + mu α β * M3 D c' Δ))⌉ : ℤ) : ℝ) ≤
      max 0 (Real.logb D (2 * a * P) + Real.logb D E * ((nc + nμ + Δ : ℕ) : ℝ) + 1) := by
    refine max_le_max le_rfl ?_
    have h := logb_le_split (n := nc + nμ + Δ) hD1 (by positivity : 0 < 2 * (a : ℝ) *
        (c' + mu α β * M3 D c' Δ)) (by positivity : 0 < 2 * (a : ℝ) * P) hE0
      (by calc 2 * (a : ℝ) * (c' + mu α β * M3 D c' Δ) ≤ 2 * a * (P * E ^ (nc + nμ + Δ)) :=
              mul_le_mul_of_nonneg_left hXle (by positivity)
            _ = _ := by ring)
    linarith [Int.ceil_lt_add_one (Real.logb D (2 * a * (c' + mu α β * M3 D c' Δ)))]
  -- term 2
  have hT2 : 3 * (1 + max 0 (gO D t a (c' + mu α β * M3 D c' Δ))) ≤
      3 * (1 + max 0 (gB D a P (nc + nμ + Δ) t)) := by
    have := max_le_max (le_refl (0 : ℝ)) (gO_le hD ha' hP hX0 hXle t)
    linarith
  -- term 3
  have hA : Astar D (mu α β) Δ ≤ Abd D pμ nμ Δ := by
    have hl : Real.logb 3 (mu α β * (1 + 6 * E ^ Δ)) ≤
        Real.logb 3 (7 * pμ) + Real.logb 3 E * ((nμ + Δ : ℕ) : ℝ) := by
      refine logb_le_split (by norm_num) (by positivity) (by positivity) hE0 ?_
      calc mu α β * (1 + 6 * E ^ Δ) ≤ (pμ * E ^ nμ) * (7 * E ^ Δ) :=
            mul_le_mul hμle (by linarith) (by positivity) (by positivity)
        _ = _ := by rw [pow_add]; ring
    unfold Astar Abd
    linarith
  have hA1 : 1 ≤ Astar D (mu α β) Δ := Astar_ge hE hμ1 Δ
  have hG : 1 + max 0 (gO D t a c') ≤ 1 + max 0 (gB D a pc nc t) := by
    have := max_le_max (le_refl (0 : ℝ)) (gO_le hD ha' hpc hc' hcle t)
    linarith
  have hT3 : 2 * Astar D (mu α β) Δ * (1 + max 0 (gO D t a c')) ≤
      2 * Abd D pμ nμ Δ * (1 + max 0 (gB D a pc nc t)) :=
    mul_le_mul (by linarith) hG (by linarith [le_max_left 0 (gO D t a c')]) (by linarith)
  linarith

theorem Abd_ge {D : ℕ} (hD : 8 ≤ D) {pμ : ℝ} (hpμ : 1 ≤ pμ) (nμ Δ : ℕ) : 1 ≤ Abd D pμ nμ Δ := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hE : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have hQ : 0 ≤ Real.logb 2 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) hE
  have h1 : 0 ≤ Real.logb 3 (7 * pμ) := Real.logb_nonneg (by norm_num) (by linarith)
  have h2 : 0 ≤ Real.logb 3 (2 * (D : ℝ)) * ((nμ + Δ : ℕ) : ℝ) :=
    mul_nonneg (Real.logb_nonneg (by norm_num) hE) (Nat.cast_nonneg _)
  have h3 : 0 ≤ Real.logb 3 (3 + (Δ : ℝ) * Real.logb 2 (2 * D)) :=
    Real.logb_nonneg (by norm_num) (by nlinarith [mul_nonneg (Nat.cast_nonneg Δ) hQ])
  unfold Abd; linarith

theorem Phi_nonneg {D a : ℕ} (hD : 8 ≤ D) {pc pμ : ℝ} (hpμ : 1 ≤ pμ) (nc nμ t : ℕ) :
    0 ≤ Phi D a pc pμ nc nμ t := by
  have hA := Abd_ge hD hpμ nμ (Delta t)
  have key : ∀ p q r s A : ℝ, 0 ≤ A → 0 ≤ s →
      0 ≤ max 0 p + 3 * (1 + max 0 q) + 2 * A * (1 + max 0 r) + s := by
    intro p q r s A hA hs
    have := le_max_left 0 p
    have := le_max_left 0 q
    have := le_max_left 0 r
    have : 0 ≤ 2 * A * (1 + max 0 r) := mul_nonneg (by linarith) (by linarith)
    linarith
  unfold Phi
  exact key _ _ _ _ _ (by linarith) (Nat.cast_nonneg _)

/-- Bound for $\Phi$: if $n_c = O(V^j)$ ($1 \le j \le 4$) and $n_\mu = O(V^4)$, then $\Phi = O(V^{4+j})$. -/
theorem B8_Phi {D a : ℕ} (hD : 8 ≤ D) {pc pμ : ℝ} (hpμ : 1 ≤ pμ) {j : ℕ} (hj1 : 1 ≤ j)
    (hj4 : j ≤ 4) {nc nμ : ℕ → ℕ} (hnc : B8 j (fun t => (nc t : ℝ)))
    (hnμ : B8 4 (fun t => (nμ t : ℝ))) :
    B8 (4 + j) (fun t => Phi D a pc pμ (nc t) (nμ t) t) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by linarith
  have hE : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have hlD : 0 ≤ Real.logb D (2 * (D : ℝ)) := Real.logb_nonneg hD1 hE
  have hl3 : 0 ≤ Real.logb 3 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) hE
  have hQ : 0 ≤ Real.logb 2 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) hE
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hN : B8 4 (fun t => ((nc t + nμ t + Delta t : ℕ) : ℝ)) :=
    B8.of_le (g := fun t => (nc t : ℝ) + (nμ t : ℝ) + (Delta t : ℝ))
      (fun t _ => le_of_eq (by push_cast; ring)) (((hnc.mono hj4).add hnμ).add B8.delta)
  have hNμ : B8 4 (fun t => ((nμ t + Delta t : ℕ) : ℝ)) :=
    B8.of_le (g := fun t => (nμ t : ℝ) + (Delta t : ℝ))
      (fun t _ => le_of_eq (by push_cast; ring)) (hnμ.add B8.delta)
  -- term 1
  have b1 : B8 4 (fun t => max 0 (Real.logb D (2 * a * (pc * (1 + 7 * pμ))) +
      Real.logb D (2 * D) * ((nc t + nμ t + Delta t : ℕ) : ℝ) + 1)) :=
    (((B8.const 4 _).add (hN.smul hlD)).add (B8.const 4 1)).max0
  -- term 2
  have b2 : B8 4 (fun t =>
      3 * (1 + max 0 (gB D a (pc * (1 + 7 * pμ)) (nc t + nμ t + Delta t) t))) :=
    ((B8.gB (n := fun t => nc t + nμ t + Delta t) hD (by norm_num) _ _ hN).one_add_max0).smul
      (by norm_num)
  -- term 3
  have bL : B8 4 (fun t => Real.logb 3 (3 + (Delta t : ℝ) * Real.logb 2 (2 * D))) := by
    refine B8.of_le
      (g := fun t => 2 / Real.log 3 + Real.logb 2 (2 * D) / Real.log 3 * (Delta t : ℝ))
      (fun t _ => ?_)
      ((B8.const 4 _).add (B8.delta.smul (div_nonneg hQ hlog3.le)))
    have hy : 0 < 3 + (Delta t : ℝ) * Real.logb 2 (2 * D) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (Delta t)) hQ]
    have := Real.log_le_sub_one_of_pos hy
    rw [Real.logb]
    calc _ ≤ (3 + (Delta t : ℝ) * Real.logb 2 (2 * D) - 1) / Real.log 3 :=
          div_le_div_of_nonneg_right this hlog3.le
      _ = _ := by ring
  have bA : B8 4 (fun t => 2 * Abd D pμ (nμ t) (Delta t)) :=
    ((((B8.const 4 _).add (hNμ.smul hl3)).add (B8.const 4 1)).add bL).smul (by norm_num)
  have bG : B8 j (fun t => 1 + max 0 (gB D a pc (nc t) t)) :=
    (B8.gB hD hj1 _ _ hnc).one_add_max0
  have b3 : B8 (4 + j) (fun t =>
      2 * Abd D pμ (nμ t) (Delta t) * (1 + max 0 (gB D a pc (nc t) t))) :=
    B8.mul (fun t _ => by linarith [Abd_ge hD hpμ (nμ t) (Delta t)])
      (fun t _ => by linarith [le_max_left 0 (gB D a pc (nc t) t)]) bA bG
  -- term 4
  have b4 := B8.ceilDiv
  exact B8.of_le (fun t _ => le_of_eq rfl)
    ((((b1.mono (by omega)).add (b2.mono (by omega))).add b3).add (b4.mono (by omega)))

/-! ## The rate $\varphi_4$ of `F28a.chain4T_stmt` -/

theorem phi4o_split (D a : ℕ) (c : ℝ) (t : ℕ) :
    phi4o D a c t =
      (1 + max 0 (gO D t a c)) + phi3o D a (c + M3 D c (Delta4 t)) 1 1 t +
        (⌈(t : ℝ) / (Delta4 t : ℝ)⌉₊ : ℝ) +
        ∑ A ∈ Finset.Icc 1 ⌊Real.logb 3 (12 * (2 * (D : ℝ)) ^ (Delta4 t))⌋₊,
          (2 * (1 + max 0 (gO D t a c)) + phi3o D a c (1 + 3 ^ A) 1 t) := rfl

theorem phi4o_nonneg {D a : ℕ} {c : ℝ} (hD : 8 ≤ D) (t : ℕ) : 0 ≤ phi4o D a c t := by
  rw [phi4o_split]
  have h1 := le_max_left 0 (gO D t a c)
  have h2 : 0 ≤ phi3o D a (c + M3 D c (Delta4 t)) 1 1 t := phi3o_nonneg hD one_ne_zero t
  have h3 : (0 : ℝ) ≤ (⌈(t : ℝ) / (Delta4 t : ℝ)⌉₊ : ℝ) := Nat.cast_nonneg _
  have h4 : 0 ≤ ∑ A ∈ Finset.Icc 1 ⌊Real.logb 3 (12 * (2 * (D : ℝ)) ^ (Delta4 t))⌋₊,
      (2 * (1 + max 0 (gO D t a c)) + phi3o D a c (1 + 3 ^ A) 1 t) := by
    refine Finset.sum_nonneg (fun A _ => ?_)
    have : 0 ≤ phi3o D a c (1 + 3 ^ A) 1 t := phi3o_nonneg hD (by positivity) t
    linarith
  linarith

theorem phi4o_B8 {D a : ℕ} {c : ℝ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hc : 0 < c) :
    B8 7 (fun t => phi4o D a c t) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hE : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have hl3 : 0 ≤ Real.logb 3 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) hE
  have ha' : (0 : ℝ) < a := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hc0 : c ≤ c * (2 * (D : ℝ)) ^ (0 : ℕ) := by simp
  have hg : ∀ t : ℕ, gO D t a c ≤ gB D a c 0 t := fun t => gO_le hD ha' hc hc hc0 t
  -- the number of terms $N(t) := \lfloor A^\sharp\rfloor$
  set N : ℕ → ℕ := fun t => ⌊Real.logb 3 (12 * (2 * (D : ℝ)) ^ (Delta4 t))⌋₊ with hNdef
  have hAs0 : ∀ t : ℕ, 0 ≤ Real.logb 3 (12 * (2 * (D : ℝ)) ^ (Delta4 t)) := fun t =>
    Real.logb_nonneg (by norm_num) (by nlinarith [one_le_pow₀ (n := Delta4 t) hE])
  have hN0 : B8 2 (fun t => (N t : ℝ)) := by
    refine B8.of_le (g := fun t => Real.logb 3 12 + Real.logb 3 (2 * (D : ℝ)) * (Delta4 t : ℝ))
      (fun t _ => ?_) ((B8.const 2 _).add (B8.delta4.smul hl3))
    calc (N t : ℝ) ≤ Real.logb 3 (12 * (2 * (D : ℝ)) ^ (Delta4 t)) := Nat.floor_le (hAs0 t)
      _ = _ := by
        rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]; ring
  -- an upper bound $S(t)$, independent of $A$, for each term of the sum
  set S : ℕ → ℝ := fun t => 2 * (1 + max 0 (gB D a c 0 t)) + Phi D a c 13 0 (Delta4 t) t
    with hSdef
  have hS : ∀ t : ℕ, ∀ A ∈ Finset.Icc 1 (N t),
      2 * (1 + max 0 (gO D t a c)) + phi3o D a c (1 + 3 ^ A) 1 t ≤ S t := by
    intro t A hA
    obtain ⟨-, hAN⟩ := Finset.mem_Icc.mp hA
    set X4 := (2 * (D : ℝ)) ^ (Delta4 t) with hX4
    have hX41 : 1 ≤ X4 := one_le_pow₀ hE
    have hAle : (A : ℝ) ≤ Real.logb 3 (12 * X4) :=
      (Nat.cast_le.mpr hAN).trans (Nat.floor_le (hAs0 t))
    have h3A : (3 : ℝ) ^ A ≤ 12 * X4 := by
      have := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 3) (by positivity)).mp hAle
      rwa [Real.rpow_natCast] at this
    have hμ1 : 1 ≤ mu (1 + 3 ^ A) 1 := le_max_of_le_right (by simp)
    have hμle : mu (1 + 3 ^ A) 1 ≤ 13 * X4 := by
      unfold mu
      refine max_le ?_ (by simp; linarith)
      rw [show (((1 + 3 ^ A : ℤ)) : ℝ) = 1 + (3 : ℝ) ^ A by push_cast; ring,
        abs_of_pos (by positivity)]
      linarith
    have hP := phi3o_le (nc := 0) (nμ := Delta4 t) hD ha hc hc (by norm_num) hc0 hμ1 hμle t
    have := max_le_max (le_refl (0 : ℝ)) (hg t)
    show _ ≤ 2 * (1 + max 0 (gB D a c 0 t)) + Phi D a c 13 0 (Delta4 t) t
    linarith
  have hsum : ∀ t : ℕ, (∑ A ∈ Finset.Icc 1 (N t),
      (2 * (1 + max 0 (gO D t a c)) + phi3o D a c (1 + 3 ^ A) 1 t)) ≤ (N t : ℝ) * S t := by
    intro t
    have := Finset.sum_le_card_nsmul (Finset.Icc 1 (N t))
      (fun A => 2 * (1 + max 0 (gO D t a c)) + phi3o D a c (1 + 3 ^ A) 1 t) (S t) (hS t)
    rwa [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at this
  have hS0 : ∀ t : ℕ, 0 ≤ S t := fun t => by
    have := Phi_nonneg (a := a) (pc := c) hD (by norm_num : (1 : ℝ) ≤ 13) 0 (Delta4 t) t
    have := le_max_left 0 (gB D a c 0 t)
    show 0 ≤ 2 * (1 + max 0 (gB D a c 0 t)) + Phi D a c 13 0 (Delta4 t) t
    linarith
  have hzero1 : B8 1 (fun t => ((0 : ℕ) : ℝ)) := B8.of_le (fun _ _ => by simp) (B8.const 1 0)
  have hzero4 : B8 4 (fun t => ((0 : ℕ) : ℝ)) := B8.of_le (fun _ _ => by simp) (B8.const 4 0)
  have bg : B8 1 (fun t => 1 + max 0 (gB D a c 0 t)) :=
    (B8.gB (n := fun _ => 0) hD le_rfl a c hzero1).one_add_max0
  have bS : B8 5 (fun t => S t) :=
    (bg.smul (by norm_num)).mono (by norm_num) |>.add
      (B8_Phi (nc := fun _ => 0) (nμ := Delta4) hD (by norm_num) le_rfl (by norm_num) hzero1
        (B8.delta4.mono (by norm_num)))
  have bNS : B8 7 (fun t => (N t : ℝ) * S t) :=
    B8.mul (fun t _ => Nat.cast_nonneg _) (fun t _ => hS0 t) hN0 bS
  -- $\varphi_3(t; a, c + M_{\Delta_4}, 1, 1) \le \Phi(8c, 1, \Delta_4, 0)$
  have hP2 : ∀ t : ℕ, phi3o D a (c + M3 D c (Delta4 t)) 1 1 t ≤ Phi D a (8 * c) 1 (Delta4 t) 0 t := by
    intro t
    have hX41 : 1 ≤ (2 * (D : ℝ)) ^ (Delta4 t) := one_le_pow₀ hE
    have hcM : 0 < c + M3 D c (Delta4 t) := by
      have : 0 ≤ M3 D c (Delta4 t) := by unfold M3; positivity
      linarith
    have hcle : c + M3 D c (Delta4 t) ≤ 8 * c * (2 * (D : ℝ)) ^ (Delta4 t) := by
      unfold M3; nlinarith
    have hμ1 : 1 ≤ mu 1 1 := by simp [mu]
    have hμle : mu 1 1 ≤ 1 * (2 * (D : ℝ)) ^ (0 : ℕ) := by simp [mu]
    exact phi3o_le hD ha hcM (by positivity) one_pos hcle hμ1 hμle t
  have bP2 : B8 6 (fun t => Phi D a (8 * c) 1 (Delta4 t) 0 t) :=
    B8_Phi (nc := Delta4) (nμ := fun _ => 0) hD le_rfl (by norm_num) (by norm_num) B8.delta4
      hzero4
  refine B8.of_le (g := fun t => (1 + max 0 (gB D a c 0 t)) + Phi D a (8 * c) 1 (Delta4 t) 0 t +
      (⌈(t : ℝ) / (Delta4 t : ℝ)⌉₊ : ℝ) + (N t : ℝ) * S t) (fun t _ => ?_)
    ((((bg.mono (by norm_num)).add (bP2.mono (by norm_num))).add
      (B8.ceilDiv4.mono (by norm_num))).add bNS)
  rw [phi4o_split]
  have e1 := max_le_max (le_refl (0 : ℝ)) (hg t)
  have e2 := hP2 t
  have e3 := hsum t
  simp only [hNdef] at e3
  linarith

end URATE4

/-! ## One of the lemmas used by the other modules -/

theorem phi4o_spec {D a : ℕ} {c : ℝ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hc : 0 < c) :
    (∀ t, 0 ≤ phi4o D a c t) ∧
      Filter.Tendsto (fun t : ℕ => phi4o D a c t / (t : ℝ)) Filter.atTop (nhds 0) := by
  refine ⟨fun t => URATE4.phi4o_nonneg hD t, ?_⟩
  exact URATE4.tendsto_of_B8_7 (fun t _ => URATE4.phi4o_nonneg hD t) (URATE4.phi4o_B8 hD ha hc)

end Collatz.Buchi.R3.F28a
