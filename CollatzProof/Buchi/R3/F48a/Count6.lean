/-
Theorem `Z01b.pw3_*`, exhaustive count for its counts: the range $j = 72, \dots, 83$ (code indices 34992–40823).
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
theorem cntC_72 : cntN (List.range' (486 * 72) 486) = 327806 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_73 : cntN (List.range' (486 * 73) 486) = 8590327871 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_74 : cntN (List.range' (486 * 74) 486) = 42950721536 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_75 : cntN (List.range' (486 * 75) 486) = 51540656128 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_76 : cntN (List.range' (486 * 76) 486) = 589824 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_77 : cntN (List.range' (486 * 77) 486) = 38655295488 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_78 : cntN (List.range' (486 * 78) 486) = 54 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_79 : cntN (List.range' (486 * 79) 486) = 27 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_80 : cntN (List.range' (486 * 80) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_81 : cntN (List.range' (486 * 81) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_82 : cntN (List.range' (486 * 82) 486) = 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cntC_83 : cntN (List.range' (486 * 83) 486) = 0 := by decide +kernel

end Collatz.Buchi.R3.F48a
