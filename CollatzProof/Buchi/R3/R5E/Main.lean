/-
# Collecting all the implementations of `R3/R5E` (the 15 modules without measures and the remaining 14 modules with measures)

Imported by `Paper3`. The statements are in `Statements.lean`, the definitions in `Defs.lean`.
The modules with measures: Garsia's maximal ergodic inequality (`U_GAR`), its consequence (`U_BUP`), the pointwise Birkhoff theorem (`U_BIRK`), Kac (`U_KAC`), coboundaries (`U_COB`),
existence and ergodicity of the time-reversed measure (`U_REV1`, `U_REV2`), `e4_1_stmt` and `e4_2_stmt` (`U_E4A`, `U_E4B`, `U_E4C`), `e5_1_stmt`, `e5_2_stmt` and `e6_stmt` (`U_E5`),
`r5F_1_stmt` (`U_F1A`, `U_F1B`; including the existence of an ergodic maximizing measure), and `r5H_1_stmt` (`U_H1B`, a wrapper of `R5N.r5H1M`).
-/
import CollatzProof.Buchi.R3.R5E.MainA0
import CollatzProof.Buchi.R3.R5E.U_GAR
import CollatzProof.Buchi.R3.R5E.U_BUP
import CollatzProof.Buchi.R3.R5E.U_BIRK
import CollatzProof.Buchi.R3.R5E.U_COB
import CollatzProof.Buchi.R3.R5E.U_E4A
import CollatzProof.Buchi.R3.R5E.U_KAC
import CollatzProof.Buchi.R3.R5E.U_REV1
import CollatzProof.Buchi.R3.R5E.U_REV2
import CollatzProof.Buchi.R3.R5E.U_E4B
import CollatzProof.Buchi.R3.R5E.U_E4C
import CollatzProof.Buchi.R3.R5E.U_F1A
import CollatzProof.Buchi.R3.R5E.U_F1B
import CollatzProof.Buchi.R3.R5E.U_H1B
import CollatzProof.Buchi.R3.R5E.U_E5
