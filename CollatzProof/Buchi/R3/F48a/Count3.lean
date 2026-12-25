/-
Theorem `Z01b.pw3_*`, exhaustive count for its counts: the range $j = 36, \dots, 47$ (code indices 17496–23327).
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
theorem cntC_36 : cntN (List.range' (486 * 36) 486) = 54 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_37 : cntN (List.range' (486 * 37) 486) = 27 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_38 : cntN (List.range' (486 * 38) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_39 : cntN (List.range' (486 * 39) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_40 : cntN (List.range' (486 * 40) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_41 : cntN (List.range' (486 * 41) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_42 : cntN (List.range' (486 * 42) 486) = 54 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_43 : cntN (List.range' (486 * 43) 486) = 27 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_44 : cntN (List.range' (486 * 44) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_45 : cntN (List.range' (486 * 45) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_46 : cntN (List.range' (486 * 46) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_47 : cntN (List.range' (486 * 47) 486) = 0 := by decide +kernel

end Collatz.Buchi.R3.F48a
