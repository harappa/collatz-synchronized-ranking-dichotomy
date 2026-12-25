/-
Theorem `Z01b.pw3_*`, exhaustive count for its counts: the range $j = 48, \dots, 59$ (code indices 23328–29159).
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
theorem cntC_48 : cntN (List.range' (486 * 48) 486) = 983166 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_49 : cntN (List.range' (486 * 49) 486) = 12885295167 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_50 : cntN (List.range' (486 * 50) 486) = 90195689472 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_51 : cntN (List.range' (486 * 51) 486) = 103080591360 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_52 : cntN (List.range' (486 * 52) 486) = 589824 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_53 : cntN (List.range' (486 * 53) 486) = 90195099648 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_54 : cntN (List.range' (486 * 54) 486) = 54 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_55 : cntN (List.range' (486 * 55) 486) = 27 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_56 : cntN (List.range' (486 * 56) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_57 : cntN (List.range' (486 * 57) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_58 : cntN (List.range' (486 * 58) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_59 : cntN (List.range' (486 * 59) 486) = 0 := by decide +kernel

end Collatz.Buchi.R3.F48a
