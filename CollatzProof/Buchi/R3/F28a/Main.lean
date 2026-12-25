/-
Bundling of `R3/F28a` (chain lemmas, additive cells, corollaries of `TransCh.transCh`): the 32 statements of `Statements.lean` are
proved directly by the theorems `<name>_thm : <name>_stmt` of the implementation modules `U_*` (with matching names). Here
the 5 terminal modules that no other file imports (`U_ADD`, `U_K2`, `U_TCM`, `U_TRSHORT`, `U_WIDTH3`) are imported, so that all 23 modules are in the closure.
There are 23 implementation modules and 32 statements.
The 18 statements of the form `MatveevCor23Hyp →` take as a hypothesis a transcription of Corollary 2.3 of Matveev (2000).
-/
import CollatzProof.Buchi.R3.F28a.U_ADD
import CollatzProof.Buchi.R3.F28a.U_K2
import CollatzProof.Buchi.R3.F28a.U_TCM
import CollatzProof.Buchi.R3.F28a.U_TRSHORT
import CollatzProof.Buchi.R3.F28a.U_WIDTH3
