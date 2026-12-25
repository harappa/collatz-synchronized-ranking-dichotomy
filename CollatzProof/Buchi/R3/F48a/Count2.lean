/-
Theorem `Z01b.pw3_*`, exhaustive count for its counts: the range $j = 24, \dots, 35$ (code indices 11664–17495).
Each theorem `cntC_j` checks by kernel evaluation (`decide +kernel`) the value of `cntN`, the sum of the class weights over the range
`List.range' (486 * j) 486` (classes 1, 3, 4 as digits in base $65536$; `CountBase.lean`). They are joined in `CountAll.lean`.
Written proof: the counts in the opening sentence of theorem `Z01b.pw3_*`.
Generated file: this whole file was written by a script (the values are the script's recount of the classes in Python). Do not edit by hand.
-/
import CollatzProof.Buchi.R3.F48a.CountBase

set_option autoImplicit false
set_option Elab.async false

namespace Collatz.Buchi.R3.F48a

open Collatz.Buchi Collatz.Buchi.R3.Z01 Collatz.Buchi.R3.Z01b

set_option maxHeartbeats 0 in
theorem cntC_24 : cntN (List.range' (486 * 24) 486) = 655486 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_25 : cntN (List.range' (486 * 25) 486) = 17180655679 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_26 : cntN (List.range' (486 * 26) 486) = 85900656640 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_27 : cntN (List.range' (486 * 27) 486) = 60130656256 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_28 : cntN (List.range' (486 * 28) 486) = 55835426816 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_29 : cntN (List.range' (486 * 29) 486) = 77310197760 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_30 : cntN (List.range' (486 * 30) 486) = 54 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_31 : cntN (List.range' (486 * 31) 486) = 27 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_32 : cntN (List.range' (486 * 32) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_33 : cntN (List.range' (486 * 33) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_34 : cntN (List.range' (486 * 34) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_35 : cntN (List.range' (486 * 35) 486) = 0 := by decide +kernel

end Collatz.Buchi.R3.F48a
