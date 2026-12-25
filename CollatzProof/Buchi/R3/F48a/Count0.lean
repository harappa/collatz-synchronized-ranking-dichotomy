/-
Theorem `Z01b.pw3_*`, exhaustive count for its counts: the range $j = 0, \dots, 11$ (code indices 0–5831).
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
theorem cntC_0 : cntN (List.range' (486 * 0) 486) = 486 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_1 : cntN (List.range' (486 * 1) 486) = 590067 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_2 : cntN (List.range' (486 * 2) 486) = 7667712 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_3 : cntN (List.range' (486 * 3) 486) = 3932160 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_4 : cntN (List.range' (486 * 4) 486) = 4521984 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_5 : cntN (List.range' (486 * 5) 486) = 4653056 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_6 : cntN (List.range' (486 * 6) 486) = 108 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_7 : cntN (List.range' (486 * 7) 486) = 983121 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_8 : cntN (List.range' (486 * 8) 486) = 103080984576 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_9 : cntN (List.range' (486 * 9) 486) = 51539607552 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_10 : cntN (List.range' (486 * 10) 486) = 51541377024 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_11 : cntN (List.range' (486 * 11) 486) = 90195296256 := by decide +kernel

end Collatz.Buchi.R3.F48a
