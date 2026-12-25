/-
Module `U_LWA` of `R3/F22a` (the strongest form and the written proof's corollaries).
-/
import CollatzProof.Buchi.R3.F22a.Defs
import CollatzProof.Buchi.R3.H5.U_U5c
import CollatzProof.Buchi.R3.F22a.U_CONV

set_option autoImplicit false

namespace Collatz.Buchi.R3.F22a

open Collatz.Buchi

universe u

theorem lwAll : lwAll_stmt.{u} := lwAll_of_cnt Collatz.Buchi.R3.H5.cnt zeroOfBox

theorem lwp : LWp_stmt.{u} := lwp_of_lwAll lwAll

theorem lw : LW_stmt.{u} := lw_of_lwAll lwAll

theorem cor61 : cor61_stmt.{u} := cor61_of_lwAll lwAll

theorem pw : PW_stmt.{u} := pw_of_lwAll lwAll

theorem pw0 : PW0_stmt.{u} := pw0_of_pw pw

theorem lw0 : LW0_stmt.{u} := lw0_of_lw lw

theorem lwp0 : LWp0_stmt.{u} := lwp0_of_lwp lwp

end Collatz.Buchi.R3.F22a
