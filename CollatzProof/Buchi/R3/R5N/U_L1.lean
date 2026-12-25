/-
Implementation of module `U_L1` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
The source in the written proof is part 1 of Proposition `R5N.r5L_*`.

A route different from the written proof: the written proof takes a point with $L^{-1}S_Lf \to 0$ by Birkhoff's theorem, and builds a witness of Proposition
`R5A.r5B_*` with Steps 1–3 (boundedness of heights) and a lemma of the written proof that builds the witness. Here, in the combinatorial form (maximal points on `FreqSetC`, no ergodicity):
1. `pure_dot_neg`: in $\mathcal O$, for some length $L_0 \ge 1$ every pure word of the language has negative level (`pure_lang_neg` of module `U_WID`,
   the combinatorial form of Steps 1–3 and induction on the width). A point of `FreqSetC` carried by pure classes lies in the convex hull of the
   frequencies of pure words only (`mem_convexHull_avoid` of module `U_CVX`), and $\{y \mid \iota \cdot y < 0\}$ is convex, so $\iota \cdot x < 0$.
2. `r5L_1C`: the value at a maximal point $x$ is $f \cdot x = \log\gamma = 0$ (`r5F1C`, `log_gam_eq_zero` of module `U_NF`). If $\vec u(x) = 0$, then $x$ is
   carried by pure classes (`phiLin_eq_zero_iff` of module `U_FACT1`), and $f \cdot x = (\iota \cdot x)\log p < 0$ (`dotR_fvec_eq_ell`), a contradiction.
   The second half ($x_s > 0$ for a class $s$ that is not pure) is the first half and the converse direction of `phiLin_eq_zero_iff`.

Hypotheses (written every time): (P2), every class active (`P2Map` of `R5A`), $g \in \mathcal O$ (`InO` of `R5A`), $x$ a maximal point of $f \cdot$ on
`FreqSetC` (`IsMaxFreqC`). Neither the base nor (a) appears. The lemmas of the upstream modules
`U_WORD`, `U_CVX`, `U_NF`, `U_WID`, `U_FACT1` are imported and used.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_CVX
import CollatzProof.Buchi.R3.R5N.U_FREQ
import CollatzProof.Buchi.R3.R5N.U_HMAX
import CollatzProof.Buchi.R3.R5N.U_NF
import CollatzProof.Buchi.R3.R5N.U_HGT
import CollatzProof.Buchi.R3.R5N.U_WID
import CollatzProof.Buchi.R3.R5N.U_FACT1

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UL1

/-- $\{y \mid h \cdot y < 0\}$ is convex. -/
lemma convex_dotR_neg {m : ℕ} (h : Fin m → ℝ) : Convex ℝ {y : Fin m → ℝ | dotR h y < 0} := by
  intro y hy z hz a b ha hb hab
  have hy' : dotR h y < 0 := hy
  have hz' : dotR h z < 0 := hz
  show dotR h (a • y + b • z) < 0
  have hlin : dotR h (a • y + b • z) = a * dotR h y + b * dotR h z := by
    simp only [dotR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hlin]
  rcases ha.lt_or_eq with ha' | ha'
  · have h1 : a * dotR h y < 0 := mul_neg_of_pos_of_neg ha' hy'
    have h2 : b * dotR h z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hz'.le
    linarith
  · have hb1 : b = 1 := by rw [← ha'] at hab; linarith
    rw [← ha', hb1]
    linarith

/-- For a word $W$ of pure classes only (length $L \ge 1$, negative sum of levels), the value of $\iota$ at its frequency is negative. -/
lemma dotR_iota_wfreq_neg {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (L : ℕ) (hL : 1 ≤ L)
    (hlen : W.length = L) (hsum : (W.map G.iota).sum < 0) : dotR (iotaVec G) (wfreq W) < 0 := by
  have h := length_mul_dotR_wfreq (iotaVec G) W
  have hcast : (W.map (iotaVec G)).sum = (((W.map G.iota).sum : ℤ) : ℝ) := by
    rw [Int.cast_list_sum, List.map_map]
    rfl
  have hWlen : (W.length : ℝ) = (L : ℝ) := by exact_mod_cast hlen
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hsr : (((W.map G.iota).sum : ℤ) : ℝ) < 0 := by exact_mod_cast hsum
  rw [hcast, hWlen] at h
  by_contra hge
  have hge' : 0 ≤ dotR (iotaVec G) (wfreq W) := not_lt.1 hge
  have : 0 ≤ (L : ℝ) * dotR (iotaVec G) (wfreq W) := mul_nonneg hLr.le hge'
  linarith

end UL1

open UL1

/-- In $\mathcal O$, the average level of a point of `FreqSetC` carried by pure classes only is negative. -/
theorem pure_dot_neg {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (x : Fin (p ^ K * M') → ℝ)
    (hx : x ∈ FreqSetC G) (hpure : ∀ s, ¬ IsPure G s → x s = 0) : dotR (iotaVec G) x < 0 := by
  classical
  obtain ⟨L0, hL0, hneg⟩ := pure_lang_neg G hO
  have hxL : x ∈ convexHull ℝ (wfreq '' LangLen G L0) := by
    unfold FreqSetC at hx
    exact Set.mem_iInter₂.1 hx L0 hL0
  have hS : ∀ W ∈ LangLen G L0, W ≠ [] := by
    intro W hW hW0
    have h1 : W.length = L0 := hW.1
    rw [hW0, List.length_nil] at h1
    omega
  set T : Finset (Fin (p ^ K * M')) := Finset.univ.filter (fun s => ¬ IsPure G s) with hTdef
  have hT : ∀ s ∈ T, x s = 0 := fun s hs => hpure s (Finset.mem_filter.1 hs).2
  have hx' := mem_convexHull_avoid (LangLen G L0) hS x hxL T hT
  have hgen : wfreq '' {W | W ∈ LangLen G L0 ∧ ∀ s ∈ T, s ∉ W} ⊆
      {y : Fin (p ^ K * M') → ℝ | dotR (iotaVec G) y < 0} := by
    rintro _ ⟨W, ⟨hWL, hWT⟩, rfl⟩
    have hWp : ∀ s ∈ W, IsPure G s := by
      intro s hs
      by_contra hnp
      exact hWT s (Finset.mem_filter.2 ⟨Finset.mem_univ s, hnp⟩) hs
    exact dotR_iota_wfreq_neg G W L0 hL0 hWL.1 (hneg W hWL hWp)
  exact convexHull_min hgen (convex_dotR_neg (iotaVec G)) hx'

theorem r5L_1C : r5L_1C_stmt := by
  intro p K M' G x hO hmax
  have hxF : x ∈ FreqSetC G := hmax.1
  have hx0 : ∀ s, 0 ≤ x s := fun s => freqSetC_nonneg G x hxF s
  have hval : dotR (fvec G) x = 0 := by
    rw [(r5F1C p K M' G).2 x hmax, log_gam_eq_zero G hO]
  have hu : ∃ P ∈ PSet G, phiLin G x P ≠ 0 := by
    by_contra hc
    push Not at hc
    have hpure := (phiLin_eq_zero_iff G x hx0).1 hc
    have hneg := pure_dot_neg G hO x hxF hpure
    have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast G.prime.one_lt)
    have hell : ellFun G (phiLin G x) < 0 := by
      unfold ellFun
      rw [Finset.sum_eq_zero (fun P hP => by rw [hc P hP, zero_mul]), add_zero, phiLin_zero]
      exact mul_neg_of_neg_of_pos hneg hlogp
    rw [← dotR_fvec_eq_ell] at hell
    linarith
  refine ⟨hu, ?_⟩
  by_contra hc
  push Not at hc
  have hzero : ∀ s, ¬ IsPure G s → x s = 0 := fun s hs => le_antisymm (hc s hs) (hx0 s)
  obtain ⟨P, hP, hne⟩ := hu
  exact hne ((phiLin_eq_zero_iff G x hx0).2 hzero P hP)

end Collatz.Buchi.R3.R5N
