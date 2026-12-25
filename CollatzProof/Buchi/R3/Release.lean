import CollatzProof.Buchi.R3.Root
import CollatzProof.Buchi.R3.Half.Claims
import CollatzProof.Buchi.R3.Half.Fails
import CollatzProof.Buchi.R3.Half.FailsH6
import CollatzProof.Buchi.R3.Half.Holds
import CollatzProof.Buchi.R3.Half.O5
import CollatzProof.Buchi.R3.Half.PwDicho
import CollatzProof.Buchi.R3.Extra.MfullRT
import CollatzProof.Buchi.R3.F12.Sanity
import CollatzProof.Buchi.R3.Sanity2.All
import CollatzProof.Buchi.Paper

/-!
# Entry for the whole release

Collects the root module `CollatzProof.Buchi.R3.Root` and, outside it, `R3/Half/` (the controls with the map replaced),
`R3/Extra/` (an auxiliary declaration named in the paper), the controls of the statement checks (`R3/F12/Sanity`, `R3/Sanity2/`)
and the root module `CollatzProof.Buchi.Paper` of revision r2 (the results carried over from r2). It declares nothing. `lake env leanchecker --fresh CollatzProof.Buchi.R3.Release` checks the whole release again in the kernel.
-/
