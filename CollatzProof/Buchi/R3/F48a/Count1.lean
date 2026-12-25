/-
Theorem `Z01b.pw3_*`, exhaustive count for its counts: the range $j = 12, \dots, 23$ (code indices 5832–11663).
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
theorem cntC_12 : cntN (List.range' (486 * 12) 486) = 108 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_13 : cntN (List.range' (486 * 13) 486) = 983121 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_14 : cntN (List.range' (486 * 14) 486) = 103080984576 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_15 : cntN (List.range' (486 * 15) 486) = 51539607552 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_16 : cntN (List.range' (486 * 16) 486) = 51541377024 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_17 : cntN (List.range' (486 * 17) 486) = 90195296256 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_18 : cntN (List.range' (486 * 18) 486) = 108 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_19 : cntN (List.range' (486 * 19) 486) = 327761 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_20 : cntN (List.range' (486 * 20) 486) = 51541049344 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_21 : cntN (List.range' (486 * 21) 486) = 25769803776 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_22 : cntN (List.range' (486 * 22) 486) = 25771245568 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_23 : cntN (List.range' (486 * 23) 486) = 38655492096 := by decide +kernel

end Collatz.Buchi.R3.F48a
