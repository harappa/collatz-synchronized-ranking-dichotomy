/-
The module `U_F1A` of `R3/R5E`.
Proves the two declarations listed below, without `sorry`.

* `f1_upper`: exactly the first item of `r5F1M` of `R5N` (the first and third items of the measure form of `r5F_1_stmt`).
* `f1_exists`: `r5F1C` of `R5N` (there is a point $x$ maximizing $f\cdot$ on `FreqSetC`, and $f\cdot x = \log\gamma$), read via the bridge
  `freqSet_bridge` (`FreqSet = FreqSetC`) as the frequency vector of some invariant probability measure $\nu$ on $\Sigma_g$, and turned back into an integral by
  `integral_fval` ($\int f\,d\nu = f\cdot\varphi(\nu)$).
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_ST
import CollatzProof.Buchi.R3.R5A.U_U13
import CollatzProof.Buchi.R3.R5N.U_BR1
import CollatzProof.Buchi.R3.R5N.U_BR3
import CollatzProof.Buchi.R3.R5N.U_NF
import CollatzProof.Buchi.R3.R5N.U_BR4A

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

/-- The upper bound of `r5F_1_stmt` (without Birkhoff or ergodic decomposition: $\int f\,d\nu = L^{-1}\int S_Lf\,d\nu \le L^{-1}\log\Lambda_L$). -/
theorem f1_upper {p K M' : ℕ} (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M'))) (hν : IsInvOn G ν) :
    ∫ ω, fval G ω ∂ν ≤ Real.log G.gam :=
  (R5N.r5F1M p K M' G).1 ν hν

/-- Existence of a maximizer in `r5F_1_stmt` (Krylov–Bogolyubov: a weak-* limit point of the empirical measures of maximal words; Mathlib's Prokhorov compactness). -/
theorem f1_exists {p K M' : ℕ} (G : P2Map p K M') :
    ∃ ν, IsInvOn G ν ∧ ∫ ω, fval G ω ∂ν = Real.log G.gam := by
  obtain ⟨⟨x, hxmax⟩, hval⟩ := R5N.r5F1C p K M' G
  have hxC : x ∈ R5N.FreqSetC G := hxmax.1
  rw [← (R5N.freqSet_bridge p K M' G).1] at hxC
  obtain ⟨ν, hν, hfreq⟩ := hxC
  refine ⟨ν, hν, ?_⟩
  rw [R5N.integral_fval G ν hν, hfreq]
  exact hval x hxmax

end Collatz.Buchi.R3.R5E
