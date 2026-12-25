/-
# The strong form of "transitivity cannot be dropped"

`transNeeded_stmt` (kept unchanged, `Statements.lean`) says that the one-step relation of the map $g_{280}$ is automatic, well-founded, descends at every step,
and is not transitive. It does not include, however, that $g_{280}$ satisfies the graph hypothesis of theorem `LevL.thmL_stmt` ($e^* \ge 2$). So "dropping transitivity makes
the conclusion of theorem `LevL.thmL_stmt` false" can be read only together with `t280_stmt`.

Here we state a strong form that also puts the graph facts (`AllD2`, no INF component, $e^* = 2$) for the same map into the conclusion. The fixed statement is
not changed. The earlier form is a corollary of this one (`transNeeded_of_full`). The proof uses only `t280_graph`, `transNeeded_holds`, and the fact that the
map with branches `br280` is unique (`UT280B.eq_g280`).
-/
import CollatzProof.Buchi.R3.LevL.U_T280A
import CollatzProof.Buchi.R3.LevL.U_T280B
import CollatzProof.Buchi.R3.LevL.U_TRANS

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

/-- **Transitivity cannot be dropped (strong form)**: the map $g$ of proposition `LevL.t280_stmt` satisfies the graph hypothesis of theorem `LevL.thmL_stmt` (`AllD2`, no INF component,
$e^*(g) = 2$), and its one-step relation $R := \{(g(x), x) : x > 49\}$ is automatic in base 2 with least-significant-digit alignment, with $g(x) \mathrel R x$
at every step for $x > 49$, not transitive, well-founded and of height at most $\omega$. Theorem `LevL.thmL_stmt` gives height $\ge \omega\cdot 3$ for transitive
orders, so dropping transitivity from its hypotheses makes the conclusion false. This can be read off this single statement. -/
def transNeededFull_stmt : Prop :=
  ∃ g : FMap (2 ^ 3), (∀ s, g.br s = some (br280 s)) ∧ AllD2 g ∧ ¬ HasINF g ∧ eStar g = 2 ∧
    R3.F34.l4_Rec 2 (stepRel g 49) ∧ (∀ x, 49 < x → stepRel g 49 (g.step x) x) ∧
    ¬ (∀ x y z, stepRel g 49 x y → stepRel g 49 y z → stepRel g 49 x z) ∧
    ∃ hwf : WellFounded (stepRel g 49), ht (stepRel g 49) hwf ≤ Ordinal.omega0

theorem transNeededFull_holds : transNeededFull_stmt := by
  obtain ⟨g, hg, hd, hinf, he⟩ := t280_graph
  obtain ⟨g', hg', hrec, hstep, hnt, hwf⟩ := transNeeded_holds
  have hgg : g = g' := (UT280B.eq_g280 g hg).trans (UT280B.eq_g280 g' hg').symm
  subst hgg
  exact ⟨g, hg, hd, hinf, he, hrec, hstep, hnt, hwf⟩

/-- The earlier form `transNeeded_stmt` is a corollary of the strong form. -/
theorem transNeeded_of_full (h : transNeededFull_stmt) : transNeeded_stmt := by
  obtain ⟨g, hg, -, -, -, hrec, hstep, hnt, hwf⟩ := h
  exact ⟨g, hg, hrec, hstep, hnt, hwf⟩

end Collatz.Buchi.R3.LevL
