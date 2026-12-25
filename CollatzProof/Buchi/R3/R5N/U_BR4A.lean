/-
Implementation of module `U_BR4A` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
Derives the statements in measure form (those not using Krylov–Bogolyubov) from the combinatorial forms
(modules `U_NF`, `U_L1`, `U_L2`, `U_LP`) and the easy direction of the bridge (modules `U_BR1`, `U_BR2`):

* `r5Lp`, `r5Lp_alg`: polytopes are closed (`isClosed_of_ratPolytope`, `isClosed_of_algPolytope`), so
  $\mathcal U$ = `USetC` by `uSet_eq_uSetC_of_closed`, and then the combinatorial forms `r5LpC`, `r5Lp_algC`.
* `r5L_1`, `r5L_2`, `r5L_baker`, `r5H1M`: the frequency of an ergodic maximal measure is a maximal point of `FreqSetC`
  (`isErgMax_isMaxFreqC`), and then the combinatorial forms `r5L_1C`, `r5L_2C`, `r5L_bakerC`, `r5H1C`. From the frequency $\nu([s]) > 0$,
  a set containing $s$ has positive measure (monotonicity of measure). $\int\iota\,d\nu$ is `integral_iota`.
* `r5F1M`: by `integral_fval`, $\int f\,d\nu = f \cdot \varphi(\nu)$, with $\varphi(\nu) \in$ `FreqSetC` (`freq_mem_freqSetC`),
  and the value at a maximal point of `r5F1C` is $\log\gamma$.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5N.U_CVX
import CollatzProof.Buchi.R3.R5N.U_FREQ
import CollatzProof.Buchi.R3.R5N.U_NF
import CollatzProof.Buchi.R3.R5N.U_L1
import CollatzProof.Buchi.R3.R5N.U_L2
import CollatzProof.Buchi.R3.R5N.U_LP
import CollatzProof.Buchi.R3.R5N.U_BR1
import CollatzProof.Buchi.R3.R5N.U_BR2

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UBR4A

/-- If the frequency $\varphi(\nu)_s = \nu([s])$ is positive, then every set containing the cylinder $[s]$ has positive measure. -/
theorem pos_of_freq_pos {n : ℕ} (ν : Measure (ℕ → Fin n)) (s : Fin n) (S : Set (ℕ → Fin n))
    (hsub : {ω : ℕ → Fin n | ω 0 = s} ⊆ S) (h : 0 < R5E.freq ν s) : 0 < ν S := by
  have h' : 0 < (ν {ω : ℕ → Fin n | ω 0 = s}).toReal := h
  exact lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp h').1 (measure_mono hsub)

end UBR4A

theorem r5Lp : r5Lp_stmt := by
  intro p K M' G hR
  have heq : R5E.USet G = USetC G := uSet_eq_uSetC_of_closed G (isClosed_of_ratPolytope _ hR)
  rw [heq] at hR
  exact r5LpC p K M' G hR

theorem r5Lp_alg : r5Lp_alg_stmt := by
  intro p K M' G hB hA
  have heq : R5E.USet G = USetC G := uSet_eq_uSetC_of_closed G (isClosed_of_algPolytope _ hA)
  rw [heq] at hA
  exact r5Lp_algC p K M' G hB hA

theorem r5L_1 : r5L_1_stmt := by
  intro p K M' G ν hO hν
  obtain ⟨h1, s, hs, hpos⟩ := r5L_1C p K M' G (R5E.freq ν) hO (isErgMax_isMaxFreqC G ν hν)
  refine ⟨h1, UBR4A.pos_of_freq_pos ν s _ ?_ hpos⟩
  intro ω hω
  have hω' : ω 0 = s := hω
  show ¬ IsPure G (ω 0)
  rw [hω']
  exact hs

theorem r5L_2 : r5L_2_stmt := by
  intro p K M' G ν hO hν
  obtain ⟨h1, h2, ⟨s, hs, hspos⟩, ⟨t, ht, htpos⟩⟩ :=
    r5L_2C p K M' G (R5E.freq ν) hO (isErgMax_isMaxFreqC G ν hν)
  refine ⟨h1, h2, UBR4A.pos_of_freq_pos ν s _ ?_ hspos, UBR4A.pos_of_freq_pos ν t _ ?_ htpos⟩
  · intro ω hω
    have hω' : ω 0 = s := hω
    show 1 < G.Ap (ω 0)
    rw [hω']
    exact hs
  · intro ω hω
    have hω' : ω 0 = t := hω
    show 1 < G.dq (ω 0)
    rw [hω']
    exact ht

theorem r5L_baker : r5L_baker_stmt := by
  intro p K M' G ν hB hO hν
  exact r5L_bakerC p K M' G (R5E.freq ν) hB hO (isErgMax_isMaxFreqC G ν hν)

theorem r5H1M : r5H1_stmt := by
  intro p K M' G ν hO hν
  rw [integral_iota G ν hν.1]
  exact r5H1C p K M' G (R5E.freq ν) hO (isErgMax_isMaxFreqC G ν hν)

theorem r5F1M : r5F1M_stmt := by
  intro p K M' G
  obtain ⟨⟨x, hx⟩, hval⟩ := r5F1C p K M' G
  refine ⟨fun ν hν => ?_, fun ν hν => ?_⟩
  · rw [integral_fval G ν hν, ← hval x hx]
    exact hx.2 _ (freq_mem_freqSetC G ν hν)
  · rw [integral_fval G ν hν.1]
    exact hval _ (isErgMax_isMaxFreqC G ν hν)

end Collatz.Buchi.R3.R5N
