/-
Implementation of module `U_N2` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
The source in the written proof is part 2 of Lemma `R5N.r5N_*`.

Route:
* `dotR_fvec_wfreq`: `length_mul_dotR_wfreq` ($\lvert W\rvert\,f\cdot\varphi(W) = \sum_lf(W_l)$) and `log_wt`
  ($\log\lambda(W) = \sum_lf(W_l)$). For the empty word both sides are 0 ($x/0 = 0$).
* `perVal_le_log_gam`: $\varphi(W) \in \overline{\mathrm{conv}}\,\varphi(P') \subseteq$ `FreqSetC`
  (`closure_convexHull_perFreq_subset`), so $f\cdot\varphi(W) \le v^*(f) = \log\gamma$ (`dotR_le_vstar`, `log_gam`).
  Shorter than the route through $\Lambda_{k\lvert W\rvert} \ge \lambda(W)^k$ and `gam_tendsto`.
* `r5N_2`: the upper bound is `perVal_le_log_gam`, minimality is `perSup` ($h := f$) and `log_gam`.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_FREQ
import CollatzProof.Buchi.R3.R5N.U_HMAX
import CollatzProof.Buchi.R3.R5N.U_N1

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

theorem dotR_fvec_wfreq {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) :
    dotR (fvec G) (wfreq W) = Real.log ((wt G W : ℚ) : ℝ) / (W.length : ℝ) := by
  rw [log_wt G W, ← length_mul_dotR_wfreq (fvec G) W]
  rcases Nat.eq_zero_or_pos W.length with h0 | hpos
  · have hW : W = [] := List.eq_nil_of_length_eq_zero h0
    subst hW
    simp [dotR, wfreq]
  · have hne : (W.length : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    exact (mul_div_cancel_left₀ _ hne).symm

theorem perVal_le_log_gam {p K M' : ℕ} (G : P2Map p K M') : ∀ y ∈ perVal G, y ≤ Real.log G.gam := by
  rintro y ⟨W, hW, rfl⟩
  rw [← dotR_fvec_wfreq, log_gam]
  apply dotR_le_vstar
  apply closure_convexHull_perFreq_subset
  exact subset_closure (subset_convexHull ℝ _ ⟨W, hW, rfl⟩)

theorem r5N_2 : r5N_2_stmt := by
  intro p K M' G
  refine ⟨fun y hy => perVal_le_log_gam G y hy, ?_⟩
  intro b hb
  rw [log_gam]
  refine not_lt.mp (fun hlt => ?_)
  obtain ⟨W, hW, hle⟩ := perSup G (fvec G) ((vstar G (fvec G) - b) / 2) (by linarith)
  have hy : dotR (fvec G) (wfreq W) ∈ perVal G := ⟨W, hW, dotR_fvec_wfreq G W⟩
  have hyb : dotR (fvec G) (wfreq W) ≤ b := hb hy
  linarith

end Collatz.Buchi.R3.R5N
