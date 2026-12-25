/-
Theorem `Z01b.pw3_*`, exhaustive count for its counts: the range $j = 60, \dots, 71$ (code indices 29160–34991).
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
theorem cntC_60 : cntN (List.range' (486 * 60) 486) = 54 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_61 : cntN (List.range' (486 * 61) 486) = 27 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_62 : cntN (List.range' (486 * 62) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_63 : cntN (List.range' (486 * 63) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_64 : cntN (List.range' (486 * 64) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_65 : cntN (List.range' (486 * 65) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_66 : cntN (List.range' (486 * 66) 486) = 54 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_67 : cntN (List.range' (486 * 67) 486) = 27 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_68 : cntN (List.range' (486 * 68) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_69 : cntN (List.range' (486 * 69) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_70 : cntN (List.range' (486 * 70) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_71 : cntN (List.range' (486 * 71) 486) = 0 := by decide +kernel

end Collatz.Buchi.R3.F48a
