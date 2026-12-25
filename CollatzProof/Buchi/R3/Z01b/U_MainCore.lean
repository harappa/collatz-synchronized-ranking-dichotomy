/-
An implementation of module `U_MainCore`.
-/
import CollatzProof.Buchi.R3.Z01b.Statements
import CollatzProof.Buchi.R3.Z01b.U_FIN
import CollatzProof.Buchi.R3.Z01b.U_RES
import CollatzProof.Buchi.R3.Z01b.U_DECb
import CollatzProof.Buchi.R3.Z01b.U_MPD
import CollatzProof.Buchi.R3.Z01b.U_PW3

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

/-- The core (excluding the counts, stage shape, and breakdown). -/
theorem f48core : F48core_stmt :=
  ⟨fin.{0, 0}, res.{0}, pw.{0, 0}, layers.{0, 0}, dec.{0, 0}, mp.{0, 0}, pw3_close.{0}⟩

end Collatz.Buchi.R3.Z01b
