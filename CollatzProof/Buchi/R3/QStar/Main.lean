import CollatzProof.Buchi.R3.QStar.H
import CollatzProof.Buchi.R3.QStar.F
import CollatzProof.Buchi.R3.QStar.G
import CollatzProof.Buchi.R3.QStar.Unif

/-!
# Summary of the upper bounds on $q^*(N, r)$ ($q^*(N, r) \le 10, 22, 5$ for the maps $f, g, h$ of the accompanying paper)

Statements are in `Statements.lean`. `f7h` (`H.lean`), `f7f` (`F.lean`), `f7g` (`G.lean`), `unif_iff` (`Unif.lean`).
-/

namespace Collatz.Buchi.R3.QStar

/-- The three upper bounds and the equivalence of the two forms. -/
theorem f7_all : f7h_stmt ∧ f7f_stmt ∧ f7g_stmt ∧ unif_iff_stmt :=
  ⟨f7h, f7f, f7g, unif_iff⟩

/-- The `qStar` form (the least number of states $q^*(N, r)$ of the written argument): for every `r ≥ 1` and `N`.
**Remark**: `sInf` of the empty set is 0, so this form, cited alone, holds vacuously when the set is empty.
The content is in the `qStarLe` form of `f7_all` (there is a DFA with at most $q$ states satisfying (ii)), and this theorem is its corollary. -/
theorem f7_qStar (r : ℕ) (hr : 1 ≤ r) (N : ℕ) :
    qStar Collatz.Buchi.R3.C.hMap 2 2 N r ≤ 5 ∧ qStar Collatz.Buchi.R3.H2.fMap 2 2 N r ≤ 10 ∧
      qStar Collatz.Buchi.R3.H2.gMap 2 2 N r ≤ 22 :=
  ⟨qStar_le_of_qStarLe f7h.1 r hr N, qStar_le_of_qStarLe f7f.1 r hr N,
    qStar_le_of_qStarLe f7g.1 r hr N⟩

end Collatz.Buchi.R3.QStar

