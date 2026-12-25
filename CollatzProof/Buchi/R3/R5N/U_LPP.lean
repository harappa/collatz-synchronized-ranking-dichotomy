/-
Implementation of module `U_LPP` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
The source in the written proof is parts 1 and 3 of Corollary `R5N.r5Lpp_*`.

Route (the same as in the written proof):
1. `r5Lpp_1`: assume $g \in \mathcal O$. There is a maximal point $x$ of $f \cdot$ on `FreqSetC` (`r5F1C` of module `U_NF`), and by the second half of part 2 of
   Proposition `R5N.r5L_*` (`r5L_2C` of module `U_L2`), $x_s > 0$ for some class $s$ with $A'_s > 1$. Since $A'_s = 1$ for every class, there is no such class, a contradiction.
2. `r5Lpp_3`: by part 1 or part 2 (`r5Lpp_2` of module `U_LPP2`), $g \notin \mathcal O$. $\mathcal O$ is `InO` of `R5A` (a conjunction of five negations), so
   its negation is a disjunction of five (classical logic). The second half is `condA_iff_FG_of_not_InO` of module `U_LPP2` ((a) ⇔ (FG) outside $\mathcal O$).

Hypotheses (written every time): (P2), every class active (`P2Map` of `R5A`). Part 1: $A'_s = 1$ for every class; part 3: $A'_s = 1$ for
every class or $d'_s = 1$ for every class. (a) is `CondA` of `R5A` (for one base $k \ge 2$: a rank that is automatic (synchronous graph, least-significant-digit
alignment), with finite fibres, descending at every step, with finitely many exceptions; the relation is the pullback of $<$, hence transitive, irreflexive
and well-founded). No claim lets the base vary. "Determined by a finite procedure" is, as in the statement, of the form "the parallel search hits ∧ (a) ⇔ (FG)";
computability itself is not in the statement (the same reading as in `R5A`, an expectation). The lemmas of the upstream modules `U_NF`, `U_L2`, `U_LPP2` are imported and used.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_NF
import CollatzProof.Buchi.R3.R5N.U_L2
import CollatzProof.Buchi.R3.R5N.U_LPP2

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N.ULPP

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A Collatz.Buchi.R3.R5N

/-- The negation of $\mathcal O$ is a disjunction of five: the tree is finite, (FG) for some modulus, a neutral loop, an expanding loop, a truncated expanding cycle. -/
lemma disj_of_not_InO {p K M' : ℕ} (G : P2Map p K M') (h : ¬ G.InO) :
    G.TreeFinite ∨ (∃ N, G.FG N) ∨ G.NeutralLoop ∨ G.ExpLoop ∨ G.ExpTrunc := by
  unfold P2Map.InO at h
  tauto

end Collatz.Buchi.R3.R5N.ULPP

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

theorem r5Lpp_1 : r5Lpp_1_stmt := by
  intro p K M' G hA hO
  obtain ⟨x, hx⟩ := (r5F1C p K M' G).1
  obtain ⟨s, hs, -⟩ := (r5L_2C p K M' G x hO hx).2.2.1
  rw [hA s] at hs
  exact lt_irrefl _ hs

theorem r5Lpp_3 : r5Lpp_3_stmt := by
  intro p K M' G h
  have hnO : ¬ G.InO := h.elim (r5Lpp_1 p K M' G) (r5Lpp_2 p K M' G)
  exact ⟨ULPP.disj_of_not_InO G hnO, condA_iff_FG_of_not_InO G hnO⟩

end Collatz.Buchi.R3.R5N
