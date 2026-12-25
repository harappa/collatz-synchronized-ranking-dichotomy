/-
Theorem `Z01b.pw3_*`: joining the exhaustive count for its counts. From the table `cntTab` of the values on the 96 ranges and
the theorems `cntC_j` for each range (`Count0.lean`–`Count7.lean`), we get the sum of the weights of the 46656 codes,
$\mathtt{cntN}(\mathtt{range}\ 46656) = 2592 + 65536 \cdot 784 + 65536^2 \cdot 342$ (`cntN_all`).
Written proof: the counts in the opening sentence of theorem `Z01b.pw3_*`.
Generated file: this whole file was written by a script (the values are the script's recount of the classes in Python). Do not edit by hand.
-/
import CollatzProof.Buchi.R3.F48a.Count0
import CollatzProof.Buchi.R3.F48a.Count1
import CollatzProof.Buchi.R3.F48a.Count2
import CollatzProof.Buchi.R3.F48a.Count3
import CollatzProof.Buchi.R3.F48a.Count4
import CollatzProof.Buchi.R3.F48a.Count5
import CollatzProof.Buchi.R3.F48a.Count6
import CollatzProof.Buchi.R3.F48a.Count7

set_option autoImplicit false
set_option Elab.async false

namespace Collatz.Buchi.R3.F48a

open Collatz.Buchi Collatz.Buchi.R3.Z01 Collatz.Buchi.R3.Z01b

/-- The values of `cntN` on the 96 ranges (486 codes each) (counted by the script; each value is checked by the kernel in `cntC_j`). -/
def cntTab : List ℕ := [486, 590067, 7667712, 3932160, 4521984, 4653056, 108, 983121, 103080984576, 51539607552, 51541377024, 90195296256, 108, 983121, 103080984576, 51539607552, 51541377024, 90195296256, 108, 327761, 51541049344, 25769803776, 25771245568, 38655492096, 655486, 17180655679, 85900656640, 60130656256, 55835426816, 77310197760, 54, 27, 0, 0, 0, 0, 54, 27, 0, 0, 0, 0, 54, 27, 0, 0, 0, 0, 983166, 12885295167, 90195689472, 103080591360, 589824, 90195099648, 54, 27, 0, 0, 0, 0, 54, 27, 0, 0, 0, 0, 54, 27, 0, 0, 0, 0, 327806, 8590327871, 42950721536, 51540656128, 589824, 38655295488, 54, 27, 0, 0, 0, 0, 54, 27, 0, 0, 0, 0, 54, 27, 0, 0, 0, 0]

theorem cntN_all : cntN (List.range 46656) = 1468930198048 := by
  rw [List.range_eq_range', show (46656 : ℕ) = 486 * 96 from rfl, range'_chunks, cntN_flatten,
    List.map_map]
  have hmap : (List.range 96).map (cntN ∘ fun j => List.range' (0 + 486 * j) 486) =
      (List.range 96).map (fun j => cntTab.getD j 0) := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    simp only [Function.comp, Nat.zero_add]
    interval_cases j
    · rw [cntC_0]; rfl
    · rw [cntC_1]; rfl
    · rw [cntC_2]; rfl
    · rw [cntC_3]; rfl
    · rw [cntC_4]; rfl
    · rw [cntC_5]; rfl
    · rw [cntC_6]; rfl
    · rw [cntC_7]; rfl
    · rw [cntC_8]; rfl
    · rw [cntC_9]; rfl
    · rw [cntC_10]; rfl
    · rw [cntC_11]; rfl
    · rw [cntC_12]; rfl
    · rw [cntC_13]; rfl
    · rw [cntC_14]; rfl
    · rw [cntC_15]; rfl
    · rw [cntC_16]; rfl
    · rw [cntC_17]; rfl
    · rw [cntC_18]; rfl
    · rw [cntC_19]; rfl
    · rw [cntC_20]; rfl
    · rw [cntC_21]; rfl
    · rw [cntC_22]; rfl
    · rw [cntC_23]; rfl
    · rw [cntC_24]; rfl
    · rw [cntC_25]; rfl
    · rw [cntC_26]; rfl
    · rw [cntC_27]; rfl
    · rw [cntC_28]; rfl
    · rw [cntC_29]; rfl
    · rw [cntC_30]; rfl
    · rw [cntC_31]; rfl
    · rw [cntC_32]; rfl
    · rw [cntC_33]; rfl
    · rw [cntC_34]; rfl
    · rw [cntC_35]; rfl
    · rw [cntC_36]; rfl
    · rw [cntC_37]; rfl
    · rw [cntC_38]; rfl
    · rw [cntC_39]; rfl
    · rw [cntC_40]; rfl
    · rw [cntC_41]; rfl
    · rw [cntC_42]; rfl
    · rw [cntC_43]; rfl
    · rw [cntC_44]; rfl
    · rw [cntC_45]; rfl
    · rw [cntC_46]; rfl
    · rw [cntC_47]; rfl
    · rw [cntC_48]; rfl
    · rw [cntC_49]; rfl
    · rw [cntC_50]; rfl
    · rw [cntC_51]; rfl
    · rw [cntC_52]; rfl
    · rw [cntC_53]; rfl
    · rw [cntC_54]; rfl
    · rw [cntC_55]; rfl
    · rw [cntC_56]; rfl
    · rw [cntC_57]; rfl
    · rw [cntC_58]; rfl
    · rw [cntC_59]; rfl
    · rw [cntC_60]; rfl
    · rw [cntC_61]; rfl
    · rw [cntC_62]; rfl
    · rw [cntC_63]; rfl
    · rw [cntC_64]; rfl
    · rw [cntC_65]; rfl
    · rw [cntC_66]; rfl
    · rw [cntC_67]; rfl
    · rw [cntC_68]; rfl
    · rw [cntC_69]; rfl
    · rw [cntC_70]; rfl
    · rw [cntC_71]; rfl
    · rw [cntC_72]; rfl
    · rw [cntC_73]; rfl
    · rw [cntC_74]; rfl
    · rw [cntC_75]; rfl
    · rw [cntC_76]; rfl
    · rw [cntC_77]; rfl
    · rw [cntC_78]; rfl
    · rw [cntC_79]; rfl
    · rw [cntC_80]; rfl
    · rw [cntC_81]; rfl
    · rw [cntC_82]; rfl
    · rw [cntC_83]; rfl
    · rw [cntC_84]; rfl
    · rw [cntC_85]; rfl
    · rw [cntC_86]; rfl
    · rw [cntC_87]; rfl
    · rw [cntC_88]; rfl
    · rw [cntC_89]; rfl
    · rw [cntC_90]; rfl
    · rw [cntC_91]; rfl
    · rw [cntC_92]; rfl
    · rw [cntC_93]; rfl
    · rw [cntC_94]; rfl
    · rw [cntC_95]; rfl
  rw [hmap]
  decide

end Collatz.Buchi.R3.F48a
