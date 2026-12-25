/-
Implementation of module `U_NEAR` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).


**Route** (a separation route, shorter than the route via Markov): the maximum value is 0 (`r5F1C`, `log_gam_eq_zero`), and $x$ lies in
$\overline{\mathrm{conv}}\,\varphi(P')$ (`freqSetC_subset_closure`). With $B = \sum_s\lvert g_s\rvert$ take the functional
$h = g + (B/\varepsilon)f$. If no $W \in P'$ satisfies the condition, then $h\cdot\varphi(W) < \delta/2$ for every $W \in P'$
(if $f\cdot\varphi(W) < -\varepsilon$ then $h\cdot\varphi(W) \le B - B = 0$; otherwise $g\cdot\varphi(W) < \delta/2$ and
$f\cdot\varphi(W) \le 0$ (maximality)). Extending to the convex hull and closure gives $h\cdot x \le \delta/2$, while $h\cdot x = g\cdot x \ge \delta$.
`near_max_pos` with $g = \iota$, `near_max_neg` with $g = -\iota$.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_CVX
import CollatzProof.Buchi.R3.R5N.U_FREQ
import CollatzProof.Buchi.R3.R5N.U_N1
import CollatzProof.Buchi.R3.R5N.U_N2
import CollatzProof.Buchi.R3.R5N.U_NF
import CollatzProof.Buchi.R3.R5N.U_JM

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UNEAR

/-- `dotR` is also linear on the side of the functional: $(g + c f)\cdot y = g\cdot y + c\,(f\cdot y)$. -/
theorem dotR_add_smul_left {m : ℕ} (g f y : Fin m → ℝ) (c : ℝ) :
    dotR (fun s => g s + c * f s) y = dotR g y + c * dotR f y := by
  unfold dotR
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- The value of a functional at the frequency of a periodic word is at most $\sum_s\lvert g_s\rvert$ (frequencies lie in $[0, 1]$). -/
theorem dotR_wfreq_le {m : ℕ} (g : Fin m → ℝ) (W : List (Fin m)) (hW : W ≠ []) :
    dotR g (wfreq W) ≤ ∑ s, |g s| := by
  unfold dotR
  refine Finset.sum_le_sum fun s _ => ?_
  have h0 : 0 ≤ wfreq W s := wfreq_nonneg W s
  have h1 : wfreq W s ≤ 1 := by
    have := Finset.single_le_sum (f := fun t => wfreq W t) (fun t _ => wfreq_nonneg W t)
      (Finset.mem_univ s)
    rw [sum_wfreq W hW] at this
    exact this
  calc g s * wfreq W s ≤ |g s| * wfreq W s :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ |g s| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |g s| := mul_one _

/-- The value at a maximal point is 0 ($\log\gamma = 0$ in $\mathcal O$). -/
theorem dotR_fvec_max_eq_zero {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (x : Fin (p ^ K * M') → ℝ)
    (hx : IsMaxFreqC G x) : dotR (fvec G) x = 0 := by
  have h := (r5F1C p K M' G).2 x hx
  rw [h, log_gam_eq_zero G hO]

/-- The value of $f$ at a periodic word is at most 0 ($\varphi(W) \in$ `FreqSetC` and maximality). -/
theorem dotR_fvec_wfreq_nonpos {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (x : Fin (p ^ K * M') → ℝ)
    (hx : IsMaxFreqC G x) (W : List (Fin (p ^ K * M'))) (hW : PerWord G W) :
    dotR (fvec G) (wfreq W) ≤ 0 := by
  have hmem : wfreq W ∈ FreqSetC G :=
    closure_convexHull_perFreq_subset G
      (subset_closure (subset_convexHull ℝ (PerFreq G) ⟨W, hW, rfl⟩))
  have h := hx.2 _ hmem
  rwa [dotR_fvec_max_eq_zero G hO x hx] at h

/-- The common form: for a linear functional $g$ with $g\cdot x \ge \delta > 0$, there is a periodic word $W$ with $f\cdot\varphi(W) \ge -\varepsilon$ and
$g\cdot\varphi(W) \ge \delta/2$. -/
theorem near_max_gen {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (x : Fin (p ^ K * M') → ℝ)
    (hx : IsMaxFreqC G x) (g : Fin (p ^ K * M') → ℝ) (δ : ℝ) (hδ : 0 < δ) (hxδ : δ ≤ dotR g x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ W, PerWord G W ∧ -ε ≤ dotR (fvec G) (wfreq W) ∧ δ / 2 ≤ dotR g (wfreq W) := by
  by_contra hcon
  push Not at hcon
  have hfx : dotR (fvec G) x = 0 := dotR_fvec_max_eq_zero G hO x hx
  have hcl : x ∈ closure (convexHull ℝ (PerFreq G)) := freqSetC_subset_closure G hx.1
  set B : ℝ := ∑ s, |g s|
  have hB : 0 ≤ B := Finset.sum_nonneg fun s _ => abs_nonneg (g s)
  have hBε : 0 ≤ B / ε := div_nonneg hB hε.le
  set h : Fin (p ^ K * M') → ℝ := fun s => g s + (B / ε) * fvec G s
  have hdot : ∀ y, dotR h y = dotR g y + (B / ε) * dotR (fvec G) y := fun y =>
    dotR_add_smul_left g (fvec G) y (B / ε)
  have hS : ∀ y ∈ PerFreq G, dotR h y ≤ δ / 2 := by
    rintro y ⟨W, hW, rfl⟩
    rw [hdot]
    have hne : W ≠ [] := hW.1
    have hgB : dotR g (wfreq W) ≤ B := dotR_wfreq_le g W hne
    have hf0 : dotR (fvec G) (wfreq W) ≤ 0 := dotR_fvec_wfreq_nonpos G hO x hx W hW
    by_cases hc : -ε ≤ dotR (fvec G) (wfreq W)
    · have hlt := hcon W hW hc
      have : (B / ε) * dotR (fvec G) (wfreq W) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hBε hf0
      linarith
    · push Not at hc
      have h1 : (B / ε) * dotR (fvec G) (wfreq W) ≤ (B / ε) * (-ε) :=
        mul_le_mul_of_nonneg_left hc.le hBε
      have h2 : (B / ε) * (-ε) = -B := by
        field_simp
      linarith
  have hconv : convexHull ℝ (PerFreq G) ⊆ {y | dotR h y ≤ δ / 2} := fun y hy =>
    dotR_le_of_mem_convexHull h (PerFreq G) (δ / 2) hS y hy
  have hclosed : IsClosed {y : Fin (p ^ K * M') → ℝ | dotR h y ≤ δ / 2} :=
    isClosed_le (continuous_dotR h) continuous_const
  have hxle : dotR h x ≤ δ / 2 := closure_minimal hconv hclosed hcl
  rw [hdot, hfx, mul_zero, add_zero] at hxle
  linarith

end UNEAR

open UNEAR

theorem near_max_pos {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (x : Fin (p ^ K * M') → ℝ)
    (hx : IsMaxFreqC G x) (δ : ℝ) (hδ : 0 < δ) (hxδ : δ ≤ dotR (iotaVec G) x) (ε : ℝ) (hε : 0 < ε) :
    ∃ W, PerWord G W ∧ -ε ≤ dotR (fvec G) (wfreq W) ∧ δ / 2 ≤ dotR (iotaVec G) (wfreq W) :=
  near_max_gen G hO x hx (iotaVec G) δ hδ hxδ ε hε

theorem near_max_neg {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (x : Fin (p ^ K * M') → ℝ)
    (hx : IsMaxFreqC G x) (δ : ℝ) (hδ : 0 < δ) (hxδ : dotR (iotaVec G) x ≤ -δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ W, PerWord G W ∧ -ε ≤ dotR (fvec G) (wfreq W) ∧ dotR (iotaVec G) (wfreq W) ≤ -(δ / 2) := by
  have hneg : ∀ y, dotR (fun s => -iotaVec G s) y = -dotR (iotaVec G) y := fun y => by
    unfold dotR
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have hxδ' : δ ≤ dotR (fun s => -iotaVec G s) x := by
    rw [hneg]
    linarith
  obtain ⟨W, hW, hf, hg⟩ := near_max_gen G hO x hx (fun s => -iotaVec G s) δ hδ hxδ' ε hε
  refine ⟨W, hW, hf, ?_⟩
  rw [hneg] at hg
  linarith

end Collatz.Buchi.R3.R5N
