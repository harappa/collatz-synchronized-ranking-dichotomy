/-
Bundle of R5A (maps `P2Map` with modulus $p^KM'$, where $p^K$ is a prime power).
Statements are in `Statements.lean` (20 `_stmt`s). The implementation is `U_U0`–`U_U13`. The theorems are placed in `U_U13` under
names directly in `Collatz.Buchi.R3.R5A` (`r5A`, `r5A_dec`, `r5B_1`–`r5B_4`, `r5C_1`–`r5C_5`, `r5D`, `r5I`, `r5I_O`, `r5I_cor`,
`lemma1p_thm`, `lemma24`, `truncRet_exists_thm`, `truncRet_unique_thm`, `gam_tendsto_thm`).
The Lean route differs from the written proof in places: `r5D` (finite orbits), `r5I` (Pliss and König instead of Birkhoff), 5⇒3 of `r5A`, and `r5C_*`.

A note on the level of checking is at the head of `R3/Paper3.lean`.
-/
import CollatzProof.Buchi.R3.R5A.U_U13
