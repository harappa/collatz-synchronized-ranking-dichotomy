import CollatzProof.Buchi.R3.R5N.Statements

/-!
# Statements of the pumping lemma for context-free languages

* `pumpGrammar_stmt`: the pumping lemma for languages of Mathlib's `ContextFreeGrammar` (arbitrary alphabet type, arbitrary nonterminal type).
  The statement is `∃ c`, and the alphabet type lives in universe 0 (`{T : Type}`). The constant taken by the proof (`pumpGrammar`) is $c = b^{m+1}$ ($b = \max(2, \text{maximal length of a right-hand side})$,
  $m$ the number of nonterminals appearing on left-hand sides of rules); the statement does not fix the constant.
* `cfPump_stmt`: exactly `CFPumpHyp` of `R5N` (alphabet `Fin n`, over Mathlib's `Language.IsContextFree`). The statement is unchanged.
* `r5O_cf_uncond_stmt`: the "in particular" clause of the corollary `R5N.r5O_cf_stmt` with the outside hypothesis `ParikhHullHyp` removed. (P2), every class active
  (`P2Map` of `R5A`). If $P'$ (the word set `PerWord` of `R5N`) is a context-free language, then $g \notin \mathcal O$ (`InO` of `R5A`).
* `r5O_cf_of_uncond_stmt`: the original form `R5N.r5O_cf_stmt` (the form taking `ParikhHullHyp` as a hypothesis) is a corollary of the unconditional form.
  The converse also holds: under `ParikhHullHyp` proved unconditionally (`R5N.parikhHull_of_pump CFPump.cfPump`), the two forms are equivalent
  (checked in a separate Lean file that is not part of this bundle).

**Hypotheses** (stated every time): the pumping lemma has no hypotheses (no outside theorem is used; Chomsky normal form is not used). The hypotheses of `r5O_cf_uncond_stmt` are
(P2) ($p$ prime, $K \ge 1$, $M' \ge 2$, $\gcd(p, M') = 1$, the branch condition of each class, every class active: `P2Map` of `R5A`) and that $P'$ is context-free,
and nothing else. There is no quantification over the base.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.CFPump

open Collatz.Buchi.R3

/-- **Pumping lemma (grammar form)**: every word $w$ of length at least $c$ in the language of a context-free grammar `g` splits as $w = xuyvz$ with $\lvert uv\rvert \ge 1$,
$\lvert uyv\rvert \le c$, such that $xu^kyv^kz$ lies in the language for every $k \ge 0$. -/
def pumpGrammar_stmt : Prop :=
  ∀ {T : Type} (g : ContextFreeGrammar T), ∃ c : ℕ, ∀ w ∈ g.language, c ≤ w.length →
    ∃ x u y v z : List T, w = x ++ u ++ y ++ v ++ z ∧ 1 ≤ (u ++ v).length ∧ (u ++ y ++ v).length ≤ c ∧
      ∀ k : ℕ, x ++ R5N.wpow u k ++ y ++ R5N.wpow v k ++ z ∈ g.language

/-- **Pumping lemma** (`CFPumpHyp` of `R5N`; the statement is not changed). -/
def cfPump_stmt : Prop := R5N.CFPumpHyp

/-- **Unconditional form of the "in particular" clause of the corollary `R5N.r5O_cf_stmt`**: (P2), every class active. If $P'$ is a context-free language, then $g \notin \mathcal O$. -/
def r5O_cf_uncond_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : R5A.P2Map p K M'),
    Language.IsContextFree (show Language (Fin (p ^ K * M')) from {W | R5N.PerWord G W}) → ¬ G.InO

/-- The original form (`R5N.r5O_cf_stmt`, which takes `ParikhHullHyp` as a hypothesis) is a corollary of the unconditional form. -/
def r5O_cf_of_uncond_stmt : Prop := r5O_cf_uncond_stmt → R5N.r5O_cf_stmt

end Collatz.Buchi.R3.CFPump
