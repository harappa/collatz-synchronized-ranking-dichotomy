/-
Theorem `Z01b.pw3_*`, exhaustive count for its counts: the range $j = 84, \dots, 95$ (code indices 40824–46655).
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
theorem cntC_84 : cntN (List.range' (486 * 84) 486) = 54 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_85 : cntN (List.range' (486 * 85) 486) = 27 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_86 : cntN (List.range' (486 * 86) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_87 : cntN (List.range' (486 * 87) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_88 : cntN (List.range' (486 * 88) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_89 : cntN (List.range' (486 * 89) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_90 : cntN (List.range' (486 * 90) 486) = 54 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_91 : cntN (List.range' (486 * 91) 486) = 27 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_92 : cntN (List.range' (486 * 92) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_93 : cntN (List.range' (486 * 93) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_94 : cntN (List.range' (486 * 94) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_95 : cntN (List.range' (486 * 95) 486) = 0 := by decide +kernel

end Collatz.Buchi.R3.F48a
