/-
Implementation of module `U_RATEO` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: the "size" of `F28a.chain3T_stmt` and `F28a.chain23_stmt` in the written proof ($\varphi(t) = O(\kappa_0\sqrt t\log t)$).

Form of the proof: the framework of `ChainDio.URate` (main variable $W(t) = t^{1/4}$; bounding type `Bnd k f`: there is $C \ge 0$ with
$f(t) \le CW(t)^k$ for $t \ge 1$; if nonnegative with `Bnd 3`, then $f(t)/t \to 0$) is used as it is. Only the bound `bnd_gO` for $g$ in the original orientation (`gO`, with
$\ln 3$ for base 3 and $\log_2(2D)$), the bound `bnd_Astar` for $A^*_\Delta$, and the bound `bnd_Up23o` for $\lfloor U^*_\Delta\rfloor^+$
are written anew. This is coarser than the written proof's $O(\kappa_0\sqrt t\log t)$ ($O(t^{3/4})$), but enough for the conclusion (nonnegativity and $\varphi/t \to 0$).
Neither the sign nor the value of $\kappa_0$ is used. For $\eta_\beta$ only $\eta_\beta \ge 0$ (each term of the infimum is nonnegative) is used, and
`etaBetaO_spec` of module `U_OCORE` is not used (even if $\eta_\beta = 0$, Lean's convention for division gives $2/\eta_\beta = 0$ and $C_\beta = 0$, and the bounds go through).
No lemma of the upstream modules `U_OCORE` and `U_DIO2B` is used.
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.F28a.U_OCORE
import CollatzProof.Buchi.R3.F28a.U_DIO2B
import CollatzProof.Buchi.R3.ChainDio.U_Rate

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

namespace URATEO

open Filter
open Collatz.Buchi.R3.ChainDio
open Collatz.Buchi.R3.ChainDio.URate

/-! ## Bounds for $g$ in the original orientation -/

/-- $\log_D\bigl(e(3 + t\log_2(2D))\bigr) = O(W)$. -/
theorem bnd_Lt {D : ℕ} (hD : 8 ≤ D) :
    Bnd 1 (fun t => Real.logb D (Real.exp 1 * (3 + (t : ℝ) * Real.logb 2 (2 * D)))) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by linarith
  have hQ : 0 ≤ Real.logb 2 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  refine Bnd.of_le
    (g := fun t => Real.logb D (3 / 2 * Real.exp 1 * (2 + (t : ℝ) * (2 / 3 * Real.logb 2 (2 * D)))))
    (fun t _ => le_of_eq ?_) (Bnd.logb_lin hD1 (by positivity) (by positivity))
  congr 1; ring

theorem Lt_nonneg {D : ℕ} (hD : 8 ≤ D) (t : ℕ) :
    0 ≤ Real.logb D (Real.exp 1 * (3 + (t : ℝ) * Real.logb 2 (2 * D))) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by linarith
  have hQ : 0 ≤ Real.logb 2 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  refine Real.logb_nonneg hD1 ?_
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp 1) (mul_nonneg (Nat.cast_nonneg t) hQ)]

/-- Bound for $g(t; A(t), C(t))$: if the first term is `Bnd k` ($k \ge 1$), then $g$ is also `Bnd k` (the second term is
$\kappa_0\log_D(\cdot) \le \lvert\kappa_0\rvert\log_D(\cdot) = O(W)$). -/
theorem bnd_gO {D : ℕ} (hD : 8 ≤ D) {k : ℕ} (hk : 1 ≤ k) {A Cc : ℕ → ℝ}
    (h1 : Bnd k (fun t => Real.logb D (12 * A t * Cc t * Real.log 3))) :
    Bnd k (fun t => gO D t (A t) (Cc t)) := by
  refine Bnd.of_le (g := fun t => Real.logb D (12 * A t * Cc t * Real.log 3) +
      |kappa0| * Real.logb D (Real.exp 1 * (3 + (t : ℝ) * Real.logb 2 (2 * D))))
    (fun t _ => ?_) (h1.add (((bnd_Lt hD).smul (abs_nonneg kappa0)).mono hk))
  show Real.logb D (12 * A t * Cc t * Real.log 3) +
      kappa0 * Real.logb D (Real.exp 1 * (3 + (t : ℝ) * Real.logb 2 (2 * D))) ≤ _
  have := mul_le_mul_of_nonneg_right (le_abs_self kappa0) (Lt_nonneg hD t)
  linarith

/-! ## The rate $\varphi$ of `F28a.chain3T_stmt` -/

theorem one_le_mu_of_ne {α β : ℤ} (hα : α ≠ 0) : 1 ≤ mu α β := by
  have h1 : (1 : ℤ) ≤ |α| := Int.one_le_abs hα
  have h2 : (1 : ℝ) ≤ |(α : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
  exact h2.trans (le_max_left _ _)

/-- $A^*_\Delta := \log_3(\mu(1 + 6(2D)^\Delta)) + 1 + \log_3(3 + \Delta\log_2(2D))$. -/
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

theorem bnd_Astar {D : ℕ} (hD : 8 ≤ D) {μ : ℝ} (hμ : 1 ≤ μ) :
    Bnd 2 (fun t => Astar D μ (Delta t)) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hE : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have hQ : 0 ≤ Real.logb 2 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) hE
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have b1 : Bnd 2 (fun t => Real.logb 3 (μ * (1 + 6 * (2 * (D : ℝ)) ^ (Delta t)))) := by
    refine Bnd.logb_exp (P := 7 * μ) (E := 2 * (D : ℝ)) (by norm_num) (by linarith) hE
      (fun t _ => ?_) (fun t _ => ?_)
    · have : 0 < 1 + 6 * (2 * (D : ℝ)) ^ (Delta t) := by positivity
      exact mul_pos (by linarith) this
    · have hX : (1 : ℝ) ≤ (2 * (D : ℝ)) ^ (Delta t) := one_le_pow₀ hE
      nlinarith
  have b3 : Bnd 2 (fun t => Real.logb 3 (3 + (Delta t : ℝ) * Real.logb 2 (2 * D))) := by
    refine Bnd.of_le
      (g := fun t => 2 / Real.log 3 + Real.logb 2 (2 * D) / Real.log 3 * (Delta t : ℝ))
      (fun t _ => ?_)
      ((Bnd.const 2 _).add (Bnd.delta.smul (div_nonneg hQ hl3.le)))
    have hy : 0 < 3 + (Delta t : ℝ) * Real.logb 2 (2 * D) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (Delta t)) hQ]
    have := Real.log_le_sub_one_of_pos hy
    rw [Real.logb]
    calc _ ≤ (3 + (Delta t : ℝ) * Real.logb 2 (2 * D) - 1) / Real.log 3 :=
          div_le_div_of_nonneg_right this hl3.le
      _ = _ := by ring
  exact (b1.add (Bnd.const 2 1)).add b3

theorem phi3o_Bnd {D a : ℕ} {c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hc : 0 < c)
    (hα : α ≠ 0) : Bnd 3 (fun t => phi3o D a c α β t) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by linarith
  have hE : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha' : (0 : ℝ) < a := by linarith
  have hμ : 1 ≤ mu α β := one_le_mu_of_ne hα
  have hμ0 : 0 ≤ mu α β := by linarith
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hP : 0 < c + 7 * mu α β * c := by nlinarith
  -- term 1: $\max(0, K_\Delta)$
  have b1 : Bnd 2 (fun t =>
      max 0 ((⌈Real.logb D (2 * a * (c + mu α β * M3 D c (Delta t)))⌉ : ℤ) : ℝ)) := by
    refine Bnd.max0_intCeil (Bnd.logb_exp (P := 2 * a * (c + 7 * mu α β * c))
      (E := 2 * (D : ℝ)) hD1 (by positivity) hE (fun t _ => ?_) (fun t _ => ?_))
    · exact mul_pos (by positivity) (cM3_pos hc hμ0 _)
    · rw [mul_assoc (2 * (a : ℝ))]
      exact mul_le_mul_of_nonneg_left (cM3_le hc hμ0 hE _) (by positivity)
  -- term 2: $3(1 + \max(0, g(t; a, c + \mu M_\Delta)))$
  have b2 : Bnd 2 (fun t => 3 * (1 + max 0 (gO D t a (c + mu α β * M3 D c (Delta t))))) := by
    refine ((bnd_gO (A := fun _ => (a : ℝ)) (Cc := fun t => c + mu α β * M3 D c (Delta t))
      hD (by norm_num) ?_).one_add_max0).smul (by norm_num)
    refine Bnd.logb_exp (P := 12 * a * (c + 7 * mu α β * c) * Real.log 3)
      (E := 2 * (D : ℝ)) hD1 (by positivity) hE (fun t _ => ?_) (fun t _ => ?_)
    · exact mul_pos (mul_pos (by positivity) (cM3_pos hc hμ0 _)) hl3
    · have := cM3_le (D := D) hc hμ0 hE (Delta t)
      calc 12 * (a : ℝ) * (c + mu α β * M3 D c (Delta t)) * Real.log 3
          ≤ 12 * (a : ℝ) * ((c + 7 * mu α β * c) * (2 * (D : ℝ)) ^ (Delta t)) * Real.log 3 := by
            gcongr
        _ = _ := by ring
  -- term 3: $2A^*_\Delta(1 + \max(0, g(t; a, c)))$
  have b3 : Bnd 3 (fun t => 2 * Astar D (mu α β) (Delta t) * (1 + max 0 (gO D t a c))) := by
    have hA : Bnd 2 (fun t => 2 * Astar D (mu α β) (Delta t)) := (bnd_Astar hD hμ).smul (by norm_num)
    have hG : Bnd 1 (fun t => 1 + max 0 (gO D t a c)) :=
      (bnd_gO (A := fun _ => (a : ℝ)) (Cc := fun _ => c) hD le_rfl (Bnd.const 1 _)).one_add_max0
    exact Bnd.mul (fun t _ => by linarith [Astar_ge hE hμ (Delta t)])
      (fun t _ => by linarith [le_max_left 0 (gO D t a c)]) hA hG
  -- term 4: $\lceil t/\Delta\rceil$
  have b4 := Bnd.ceilDiv
  exact Bnd.of_le (fun t _ => (phi3o_split D a c α β t).le)
    ((((b1.mono (by norm_num)).add (b2.mono (by norm_num))).add b3).add (b4.mono (by norm_num)))

theorem phi3o_nonneg {D a : ℕ} {c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (hα : α ≠ 0) (t : ℕ) :
    0 ≤ phi3o D a c α β t := by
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
  rw [phi3o_split]
  exact key _ _ _ _ _ (by linarith [Astar_ge hE (one_le_mu_of_ne (β := β) hα) (Delta t)])
    (Nat.cast_nonneg _)

/-! ## The rate $\varphi$ of `F28a.chain23_stmt` -/

/-- $M_\Delta := c(6C_\beta(2D)^\Delta + 1)$. -/
noncomputable def M23o (D : ℕ) (c : ℝ) (β : ℤ) (Δ : ℕ) : ℝ :=
  c * (6 * CBetaO β * (2 * (D : ℝ)) ^ Δ + 1)

/-- $U^*_\Delta := 2 + \log_2(\log_3(6C_\beta) + \Delta\log_3(2D))$. -/
noncomputable def U23o (D : ℕ) (β : ℤ) (Δ : ℕ) : ℝ :=
  2 + Real.logb 2 (Real.logb 3 (6 * CBetaO β) + (Δ : ℝ) * Real.logb 3 (2 * D))

/-- $\lfloor U^*_\Delta\rfloor^+$. -/
noncomputable def Up23o (D : ℕ) (β : ℤ) (Δ : ℕ) : ℕ := (⌊U23o D β Δ⌋).toNat

theorem phi23o_split (D a : ℕ) (c : ℝ) (β : ℤ) (t : ℕ) :
    phi23o D a c β t =
      max 0 ((⌈Real.logb D (2 * a * (c + |(β : ℝ)| * M23o D c β (Delta t)) *
          (1 + 2 / etaBetaO β))⌉ : ℤ) : ℝ) +
        2 * (1 + max 0 (gO D t a (c + |(β : ℝ)| * M23o D c β (Delta t)))) +
        (⌈(t : ℝ) / (Delta t : ℝ)⌉₊ : ℝ) +
        (Up23o D β (Delta t) : ℝ) *
          (1 + max 0 (gO D t ((a : ℝ) * (2 : ℝ) ^ Up23o D β (Delta t)) c)) := rfl

/-- $\eta_\beta \ge 0$ (each term of the infimum is nonnegative). -/
theorem etaBetaO_nonneg (β : ℤ) : 0 ≤ etaBetaO β :=
  Real.iInf_nonneg (fun _ => abs_nonneg _)

theorem CBetaO_nonneg (β : ℤ) : 0 ≤ CBetaO β :=
  div_nonneg (by positivity) (etaBetaO_nonneg β)

/-- $\log y \le \log z$ ($\lvert y\rvert \le z$, $z \ge 1$; the sign of $y$ does not matter, since `Real.log` is $\log\lvert y\rvert$). -/
theorem log_le_of_abs_le {y z : ℝ} (hz : 1 ≤ z) (h : |y| ≤ z) : Real.log y ≤ Real.log z := by
  rw [← Real.log_abs y]
  rcases (abs_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]; exact Real.log_nonneg hz
  · exact Real.log_le_log h0 h

theorem bnd_Up23o {D : ℕ} (hD : 8 ≤ D) (β : ℤ) :
    Bnd 1 (fun t => (Up23o D β (Delta t) : ℝ)) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hE : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have hQ : 0 ≤ Real.logb 3 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) hE
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set X0 := Real.logb 3 (6 * CBetaO β) with hX0def
  set Q := Real.logb 3 (2 * (D : ℝ)) with hQdef
  have hX1 : 1 ≤ |X0| + 1 := by linarith [abs_nonneg X0]
  have hU : Bnd 1 (fun t => U23o D β (Delta t)) := by
    refine Bnd.of_le
      (g := fun t => (2 + Real.log (|X0| + 1 + 2 * Q) / Real.log 2) + 2 / Real.log 2 * W t)
      (fun t ht => ?_)
      ((Bnd.const 1 _).add (Bnd.W1.smul (div_nonneg zero_le_two hl2.le)))
    have hW := one_le_W ht
    have hd := delta_le ht
    have hz1 : 1 ≤ |X0| + 1 + (Delta t : ℝ) * Q := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (Delta t)) hQ]
    have hyz : |X0 + (Delta t : ℝ) * Q| ≤ |X0| + 1 + (Delta t : ℝ) * Q := by
      have := abs_add_le X0 ((Delta t : ℝ) * Q)
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (Delta t)) hQ)] at this
      linarith
    have hY2 : |X0| + 1 + (Delta t : ℝ) * Q ≤ (|X0| + 1 + 2 * Q) * W t ^ 2 := by
      have hW2 : 1 ≤ W t ^ 2 := one_le_pow₀ hW
      nlinarith [mul_le_mul_of_nonneg_right hd hQ]
    have hlog : Real.log (X0 + (Delta t : ℝ) * Q) ≤ Real.log (|X0| + 1 + 2 * Q) + 2 * W t := by
      have hWpos : 0 < W t := by linarith
      calc Real.log (X0 + (Delta t : ℝ) * Q) ≤ Real.log (|X0| + 1 + (Delta t : ℝ) * Q) :=
            log_le_of_abs_le hz1 hyz
        _ ≤ Real.log ((|X0| + 1 + 2 * Q) * W t ^ 2) := Real.log_le_log (by linarith) hY2
        _ = Real.log (|X0| + 1 + 2 * Q) + 2 * Real.log (W t) := by
            rw [Real.log_mul (by nlinarith) (pow_pos hWpos 2).ne', Real.log_pow]; norm_num
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos hWpos]
    show 2 + Real.logb 2 (X0 + (Delta t : ℝ) * Q) ≤ _
    rw [Real.logb]
    have : Real.log (X0 + (Delta t : ℝ) * Q) / Real.log 2 ≤
        (Real.log (|X0| + 1 + 2 * Q) + 2 * W t) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog hl2.le
    calc _ ≤ 2 + (Real.log (|X0| + 1 + 2 * Q) + 2 * W t) / Real.log 2 := by linarith
      _ = _ := by ring
  exact Bnd.of_le (fun t _ => toNat_floor_le _) hU.max0

theorem phi23o_Bnd {D a : ℕ} {c : ℝ} {β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hc : 0 < c) :
    Bnd 3 (fun t => phi23o D a c β t) := by
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by linarith
  have hE : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha' : (0 : ℝ) < a := by linarith
  have hη := etaBetaO_nonneg β
  have hb0 : 0 ≤ |(β : ℝ)| := abs_nonneg _
  have hCb0 : 0 ≤ CBetaO β := CBetaO_nonneg β
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2η : 0 < 1 + 2 / etaBetaO β := by positivity
  have hM0 : ∀ Δ : ℕ, 0 ≤ M23o D c β Δ := fun Δ => by unfold M23o; positivity
  have hcM : ∀ Δ : ℕ, 0 < c + |(β : ℝ)| * M23o D c β Δ := fun Δ => by
    nlinarith [mul_nonneg hb0 (hM0 Δ)]
  have hPc : 0 < c + |(β : ℝ)| * c + 6 * |(β : ℝ)| * c * CBetaO β := by positivity
  have hcMle : ∀ Δ : ℕ, c + |(β : ℝ)| * M23o D c β Δ ≤
      (c + |(β : ℝ)| * c + 6 * |(β : ℝ)| * c * CBetaO β) * (2 * (D : ℝ)) ^ Δ :=
    fun Δ => cM23_le hc hb0 hE Δ
  -- term 1: $\max(0, K_\Delta)$
  have b1 : Bnd 2 (fun t => max 0 ((⌈Real.logb D (2 * a * (c + |(β : ℝ)| * M23o D c β (Delta t)) *
      (1 + 2 / etaBetaO β))⌉ : ℤ) : ℝ)) := by
    refine Bnd.max0_intCeil (Bnd.logb_exp
      (P := 2 * a * (c + |(β : ℝ)| * c + 6 * |(β : ℝ)| * c * CBetaO β) * (1 + 2 / etaBetaO β))
      (E := 2 * (D : ℝ)) hD1 (by positivity) hE (fun t _ => ?_) (fun t _ => ?_))
    · exact mul_pos (mul_pos (by positivity) (hcM _)) h2η
    · have := hcMle (Delta t)
      calc 2 * (a : ℝ) * (c + |(β : ℝ)| * M23o D c β (Delta t)) * (1 + 2 / etaBetaO β)
          ≤ 2 * (a : ℝ) * ((c + |(β : ℝ)| * c + 6 * |(β : ℝ)| * c * CBetaO β) *
              (2 * (D : ℝ)) ^ (Delta t)) * (1 + 2 / etaBetaO β) := by gcongr
        _ = _ := by ring
  -- term 2: $2(1 + \max(0, g(t; a, c + \lvert\beta\rvert M_\Delta)))$
  have b2 : Bnd 2 (fun t =>
      2 * (1 + max 0 (gO D t a (c + |(β : ℝ)| * M23o D c β (Delta t))))) := by
    refine ((bnd_gO (A := fun _ => (a : ℝ))
      (Cc := fun t => c + |(β : ℝ)| * M23o D c β (Delta t)) hD (by norm_num) ?_).one_add_max0).smul
      (by norm_num)
    refine Bnd.logb_exp
      (P := 12 * a * (c + |(β : ℝ)| * c + 6 * |(β : ℝ)| * c * CBetaO β) * Real.log 3)
      (E := 2 * (D : ℝ)) hD1 (by positivity) hE (fun t _ => ?_) (fun t _ => ?_)
    · exact mul_pos (mul_pos (by positivity) (hcM _)) hl3
    · have := hcMle (Delta t)
      calc 12 * (a : ℝ) * (c + |(β : ℝ)| * M23o D c β (Delta t)) * Real.log 3
          ≤ 12 * (a : ℝ) * ((c + |(β : ℝ)| * c + 6 * |(β : ℝ)| * c * CBetaO β) *
              (2 * (D : ℝ)) ^ (Delta t)) * Real.log 3 := by gcongr
        _ = _ := by ring
  -- term 3: $\lceil t/\Delta\rceil$
  have b3 := Bnd.ceilDiv
  -- term 4: $\lfloor U^*_\Delta\rfloor^+(1 + \max(0, g(t; a2^{\lfloor U^*_\Delta\rfloor^+}, c)))$
  have hUp := bnd_Up23o hD β
  have hl2D : 0 ≤ Real.logb D 2 := Real.logb_nonneg hD1 (by norm_num)
  have h12 : 0 < 12 * (a : ℝ) * c * Real.log 3 := by positivity
  have b4 : Bnd 2 (fun t => (Up23o D β (Delta t) : ℝ) *
      (1 + max 0 (gO D t ((a : ℝ) * (2 : ℝ) ^ Up23o D β (Delta t)) c))) := by
    have hG0 : Bnd 1 (fun t => Real.logb D
        (12 * ((a : ℝ) * (2 : ℝ) ^ Up23o D β (Delta t)) * c * Real.log 3)) := by
      refine Bnd.of_le
        (g := fun t => Real.logb D (12 * a * c * Real.log 3) +
          Real.logb D 2 * (Up23o D β (Delta t) : ℝ))
        (fun t _ => le_of_eq ?_) ((Bnd.const 1 _).add (hUp.smul hl2D))
      rw [show 12 * ((a : ℝ) * (2 : ℝ) ^ Up23o D β (Delta t)) * c * Real.log 3 =
          (12 * a * c * Real.log 3) * (2 : ℝ) ^ Up23o D β (Delta t) by ring,
        Real.logb_mul h12.ne' (by positivity), Real.logb_pow]
      ring
    have hG : Bnd 1 (fun t =>
        1 + max 0 (gO D t ((a : ℝ) * (2 : ℝ) ^ Up23o D β (Delta t)) c)) :=
      (bnd_gO (A := fun t => (a : ℝ) * (2 : ℝ) ^ Up23o D β (Delta t)) (Cc := fun _ => c)
        hD le_rfl hG0).one_add_max0
    exact Bnd.mul (fun t _ => Nat.cast_nonneg _)
      (fun t _ => by linarith [le_max_left 0 (gO D t ((a : ℝ) * (2 : ℝ) ^ Up23o D β (Delta t)) c)])
      hUp hG
  exact Bnd.of_le (fun t _ => (phi23o_split D a c β t).le)
    ((((b1.mono (by norm_num)).add (b2.mono (by norm_num))).add (b3.mono (by norm_num))).add
      (b4.mono (by norm_num)))

theorem phi23o_nonneg (D a : ℕ) (c : ℝ) (β : ℤ) (t : ℕ) : 0 ≤ phi23o D a c β t := by
  have key : ∀ p q s n r : ℝ, 0 ≤ s → 0 ≤ n →
      0 ≤ max 0 p + 2 * (1 + max 0 q) + s + n * (1 + max 0 r) := by
    intro p q s n r hs hn
    have := le_max_left 0 p
    have := le_max_left 0 q
    have := le_max_left 0 r
    have : 0 ≤ n * (1 + max 0 r) := mul_nonneg hn (by linarith)
    linarith
  rw [phi23o_split]
  exact key _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end URATEO

/-! ## The two lemmas used by the other modules -/

set_option linter.unusedVariables false in
/-- The hypothesis `hβ` is not used ($\mu \ge 1$ follows from $\alpha \ne 0$ alone). -/
theorem phi3o_spec {D a : ℕ} {c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hc : 0 < c)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    (∀ t, 0 ≤ phi3o D a c α β t) ∧
      Filter.Tendsto (fun t : ℕ => phi3o D a c α β t / (t : ℝ)) Filter.atTop (nhds 0) := by
  refine ⟨fun t => URATEO.phi3o_nonneg hD hα t, ?_⟩
  exact ChainDio.URate.tendsto_of_Bnd3 (fun t _ => URATEO.phi3o_nonneg hD hα t)
    (URATEO.phi3o_Bnd hD ha hc hα)

set_option linter.unusedVariables false in
/-- The hypothesis `hβ` ($\beta$ odd) is not used ($\eta_\beta \ge 0$ alone suffices). -/
theorem phi23o_spec {D a : ℕ} {c : ℝ} {β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hc : 0 < c) (hβ : Odd β) :
    (∀ t, 0 ≤ phi23o D a c β t) ∧
      Filter.Tendsto (fun t : ℕ => phi23o D a c β t / (t : ℝ)) Filter.atTop (nhds 0) := by
  refine ⟨fun t => URATEO.phi23o_nonneg D a c β t, ?_⟩
  exact ChainDio.URate.tendsto_of_Bnd3 (fun t _ => URATEO.phi23o_nonneg D a c β t)
    (URATEO.phi23o_Bnd hD ha hc)

end Collatz.Buchi.R3.F28a
