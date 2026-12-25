import CollatzProof.Buchi.R3.H1h.U_U8
import CollatzProof.Buchi.R3.H1h.U_U9

/-!
# Extension of H1 to maps that allow halting classes

The module H1 (`R3/H1/`) proves its lemmas and main theorems under the assumption `PMap` that every class is active.
This module extends them to the type `PMapH` of maps that allow halting classes, the original scope of the written proof (modules `U_U0`–`U_U9`).
The halt construction of the written proof ($P_t$, $\phi$) is not formalized; instead, the theorems of H1 are applied to the shrinking completion `comp` and transferred back.

Main theorems (statements in `H1h/Statements.lean`): `lemma1`, `rep_indep`, `lemma2`, `return_unique`, `y5_1_1`–`y5_1_4`,
`bridge`, `bridge_return` (bridges to the case where every class is active).
-/
