/-
# Collecting the implementations without measures (all of `e2_*_stmt`, `e5_3_stmt`, and (i), (iii) of `e6_stmt`)

Collects the 15 implementation modules `U_*.lean` into one (imported by `Paper3`). The statements are in `Statements.lean`, the definitions in `Defs.lean`.
The part with measures (`e4_*_stmt`, `e5_1_stmt`, `e5_2_stmt`, the rest of `e6_stmt`, `r5F_1_stmt`, `r5H_1_stmt`, `r5L_2b_stmt`) is not yet here.
-/
import CollatzProof.Buchi.R3.R5E.U_ST
import CollatzProof.Buchi.R3.R5E.U_ABS1
import CollatzProof.Buchi.R3.R5E.U_TC
import CollatzProof.Buchi.R3.R5E.U_SOF1
import CollatzProof.Buchi.R3.R5E.U_E0
import CollatzProof.Buchi.R3.R5E.U_HK1
import CollatzProof.Buchi.R3.R5E.U_SOF2
import CollatzProof.Buchi.R3.R5E.U_POLY1
import CollatzProof.Buchi.R3.R5E.U_GR1
import CollatzProof.Buchi.R3.R5E.U_POLY2
import CollatzProof.Buchi.R3.R5E.U_GR2
import CollatzProof.Buchi.R3.R5E.U_F2
import CollatzProof.Buchi.R3.R5E.U_E2
import CollatzProof.Buchi.R3.R5E.U_ABS2
import CollatzProof.Buchi.R3.R5E.U_HK2
