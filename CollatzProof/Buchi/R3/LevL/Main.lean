/-
# Assembly of the implementation of proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt` and proposition `LevL.t280_stmt`

Collects the 33 implementation modules `U_*.lean` into one (imported by `Paper3`). The statements are in `Statements.lean`, the definitions in `Defs.lean`.

-/
import CollatzProof.Buchi.R3.LevL.U_RANK
import CollatzProof.Buchi.R3.LevL.U_CONG
import CollatzProof.Buchi.R3.LevL.U_AFF
import CollatzProof.Buchi.R3.LevL.U_T5
import CollatzProof.Buchi.R3.LevL.U_L12
import CollatzProof.Buchi.R3.LevL.U_L3
import CollatzProof.Buchi.R3.LevL.U_PUMP
import CollatzProof.Buchi.R3.LevL.U_L4
import CollatzProof.Buchi.R3.LevL.U_NTA
import CollatzProof.Buchi.R3.LevL.U_NTB
import CollatzProof.Buchi.R3.LevL.U_DEN
import CollatzProof.Buchi.R3.LevL.U_EXC
import CollatzProof.Buchi.R3.LevL.U_GRAPH
import CollatzProof.Buchi.R3.LevL.U_PSTAR
import CollatzProof.Buchi.R3.LevL.U_MAINL
import CollatzProof.Buchi.R3.LevL.U_BEDGE
import CollatzProof.Buchi.R3.LevL.U_BORD
import CollatzProof.Buchi.R3.LevL.U_AUTD
import CollatzProof.Buchi.R3.LevL.U_BAUT
import CollatzProof.Buchi.R3.LevL.U_BDESC
import CollatzProof.Buchi.R3.LevL.U_BANDM
import CollatzProof.Buchi.R3.LevL.U_T280A
import CollatzProof.Buchi.R3.LevL.U_T280B
import CollatzProof.Buchi.R3.LevL.U_LEV0
import CollatzProof.Buchi.R3.LevL.U_UNION
import CollatzProof.Buchi.R3.LevL.U_LEVA
import CollatzProof.Buchi.R3.LevL.U_LEVB
import CollatzProof.Buchi.R3.LevL.U_SHIFT
import CollatzProof.Buchi.R3.LevL.U_PROJ
import CollatzProof.Buchi.R3.LevL.U_LEVC
import CollatzProof.Buchi.R3.LevL.U_LEVNAT
import CollatzProof.Buchi.R3.LevL.U_TRANS
import CollatzProof.Buchi.R3.LevL.U_LEVCEX
import CollatzProof.Buchi.R3.LevL.TransFull
