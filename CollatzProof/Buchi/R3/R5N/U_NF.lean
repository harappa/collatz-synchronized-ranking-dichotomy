/-
Implementation of module `U_NF` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
Declarations: `r5F1C` (the combinatorial form of `R5N.r5F1*`), `log_gam_eq_zero`,
`r5N_note1` (remark 1 of Lemma `R5N.r5N_*`).

Main points of the route:
* `r5F1C`: `FreqSetC` is compact (`isCompact_freqSetC`) and nonempty (the frequencies of the periodic words of `perWord_nonempty` lie in `FreqSetC`
  by `closure_convexHull_perFreq_subset`), and `dotR (fvec G)` is continuous, so there is a maximal point. The maximum value is at most $\log\gamma$ by
  `dotR_le_vstar`, `log_gam`, and at least $\log\gamma$ by `perSup` ($\varepsilon \to 0$) and the fact that frequencies of periodic words lie in `FreqSetC`.
* `log_gam_eq_zero`: `r5I_O` of `R5A` ($\gamma = 1$ in $\mathcal O$).
* `r5N_note1`: (⇒) `r5N_2` and $\log\gamma = 0$; the weights of $P'$ are less than 1 (`wt_lt_one_of_perWord`), so the values are negative and 0 is not attained.
  (⇐) $\log\gamma = 0$ by uniqueness of the supremum, $\gamma = 1$ by `gam_pos`. No (FG) by `r5C_1`, no expanding loop or truncated witness by `r5I`;
  a neutral loop would give, by `perWord_of_window`, a word of $P'$ of weight 1, contradicting $0 \notin$ `perVal G`.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_CVX
import CollatzProof.Buchi.R3.R5N.U_FREQ
import CollatzProof.Buchi.R3.R5N.U_HMAX
import CollatzProof.Buchi.R3.R5N.U_PERW
import CollatzProof.Buchi.R3.R5N.U_N1
import CollatzProof.Buchi.R3.R5N.U_N2
import CollatzProof.Buchi.R3.R5N.U_JM

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UNF

/-- The frequency of a periodic word lies in `FreqSetC`. -/
theorem wfreq_mem_freqSetC {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : PerWord G W) :
    wfreq W ∈ FreqSetC G :=
  closure_convexHull_perFreq_subset G (subset_closure (subset_convexHull ℝ _ ⟨W, hW, rfl⟩))

/-- $f\cdot$ at a point of `FreqSetC` is at most $\log\gamma$. -/
theorem dotR_le_log_gam {p K M' : ℕ} (G : P2Map p K M') (x : Fin (p ^ K * M') → ℝ) (hx : x ∈ FreqSetC G) :
    dotR (fvec G) x ≤ Real.log G.gam := by
  rw [log_gam]
  exact dotR_le_vstar G (fvec G) x hx

end UNF

theorem r5F1C : r5F1C_stmt := by
  intro p K M' G
  refine ⟨?_, ?_⟩
  · obtain ⟨W, hW⟩ := perWord_nonempty G
    obtain ⟨x, hx, hmax⟩ := (isCompact_freqSetC G).exists_isMaxOn ⟨wfreq W, UNF.wfreq_mem_freqSetC G W hW⟩
      (continuous_dotR (fvec G)).continuousOn
    exact ⟨x, hx, fun y hy => hmax hy⟩
  · intro x hx
    refine le_antisymm (UNF.dotR_le_log_gam G x hx.1) ?_
    rw [log_gam]
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨W, hW, hWε⟩ := perSup G (fvec G) ε hε
    have := hx.2 (wfreq W) (UNF.wfreq_mem_freqSetC G W hW)
    linarith

theorem log_gam_eq_zero {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) : Real.log G.gam = 0 := by
  rw [r5I_O p K M' G hO, Real.log_one]

theorem r5N_note1 : r5N_note1_stmt := by
  intro p K M' G
  constructor
  · intro hO
    refine ⟨hO.1, ?_, ?_⟩
    · have h := r5N_2 p K M' G
      rwa [log_gam_eq_zero G hO] at h
    · rintro ⟨W, hW, hy⟩
      have hlt := wt_lt_one_of_perWord G hO W hW
      have hpos := wt_pos G W
      have hlen : (0 : ℝ) < (W.length : ℝ) := by
        exact_mod_cast List.length_pos_of_ne_nil hW.1
      have hlog : Real.log ((wt G W : ℚ) : ℝ) < 0 :=
        Real.log_neg (by exact_mod_cast hpos) (by exact_mod_cast hlt)
      have : Real.log ((wt G W : ℚ) : ℝ) / (W.length : ℝ) < 0 := div_neg_of_neg_of_pos hlog hlen
      linarith
  · rintro ⟨hT, hLUB, h0⟩
    have hlog : Real.log G.gam = 0 := (r5N_2 p K M' G).unique hLUB
    have hgam : G.gam = 1 := Real.eq_one_of_pos_of_log_eq_zero (gam_pos G) hlog
    refine ⟨hT, ?_, ?_, ?_, ?_⟩
    · intro hFG
      have := (r5C_1 p K M' G).2 hFG
      linarith
    · rintro ⟨u, t, hu, ⟨ht, hnn, hcls⟩, hlam⟩
      have hmin : ∀ l, l ≤ t → min 0 (G.lev u t) ≤ G.lev u l := by
        intro l hl
        rcases Nat.eq_zero_or_pos l with rfl | hl0
        · have h1 : G.lev u 0 = 0 := by simp [P2Map.lev]
          rw [h1]
          exact min_le_left _ _
        · exact (min_le_left _ _).trans (hnn l hl0 hl)
      have hP := perWord_of_window G u t hu ht hcls hmin
      apply h0
      refine ⟨pathWord G u t, hP, ?_⟩
      rw [wt_pathWord, hlam]
      simp
    · intro hE
      have := (r5I p K M' G).2 (Or.inl hE)
      linarith
    · intro hE
      have := (r5I p K M' G).2 (Or.inr hE)
      linarith

end Collatz.Buchi.R3.R5N
