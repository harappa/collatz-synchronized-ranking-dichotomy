/-
Implementation of module `U_BR4B` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
The statements in measure form that use the Krylov–Bogolyubov bridge:

* `r5N_1`: the bridge `freqSet_bridge` (`FreqSet` of `R5E` = `FreqSetC`, `USet` = `USetC`) and the combinatorial form `r5N_1C`.
* `r5O`: by the same bridge, reduce to the combinatorial form `r5OC`.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5N.U_CVX
import CollatzProof.Buchi.R3.R5N.U_N1
import CollatzProof.Buchi.R3.R5N.U_O2
import CollatzProof.Buchi.R3.R5N.U_BR1
import CollatzProof.Buchi.R3.R5N.U_BR3

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

theorem r5N_1 : r5N_1_stmt := by
  intro p K M' G
  obtain ⟨hF, hU⟩ := freqSet_bridge p K M' G
  obtain ⟨hF', hU'⟩ := r5N_1C p K M' G
  exact ⟨hF.trans hF', hU.trans hU'⟩

theorem r5O : r5O_stmt := by
  intro p K M' G hS
  obtain ⟨hF, hU⟩ := freqSet_bridge p K M' G
  rw [hF, hU]
  exact r5OC p K M' G hS

end Collatz.Buchi.R3.R5N
