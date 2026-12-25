/-
Proofs of the three statements of theorem `Z01b.pw3_*`: `pw3_counts` (the counts, `Counts.lean`), `pw3_stage_shape`
(the stage shape, `Shape.lean`), `pw3_split` (the breakdown of items 1 and 2, `Split.lean`). The statements are those of `Z01b/Statements.lean`, unchanged.
Written proof: the theorem stated by `Z01b.pw3_split_stmt` (see the notes in `Z01b/Statements.lean`).
Not generated (written by hand). The generated modules are `Count0.lean`–`Count7.lean`, `CountAll.lean` (evaluation of the count ranges) and
`InfTab.lean`, `PotTab.lean`, `PotBTab.lean` (certificate tables).
-/
import CollatzProof.Buchi.R3.F48a.Shape
import CollatzProof.Buchi.R3.F48a.Counts
import CollatzProof.Buchi.R3.F48a.Split

set_option autoImplicit false

namespace Collatz.Buchi.R3.F48a

/-- The counts of theorem `Z01b.pw3_*` (the opening sentence of the theorem). -/
theorem pw3_counts : Z01b.pw3_counts_stmt := counts_all

/-- The stage shape of theorem `Z01b.pw3_*` (the parenthetical remark in the opening sentence of the theorem). -/
theorem pw3_stage_shape : Z01b.pw3_stage_shape_stmt := stage_shape_all

/-- The breakdown of items 1 and 2 of theorem `Z01b.pw3_*`. -/
theorem pw3_split : Z01b.pw3_split_stmt := Asm.split_all

end Collatz.Buchi.R3.F48a
