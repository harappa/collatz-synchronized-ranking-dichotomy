/-
Statements on the program $P_B$ that moves only through good states.

The counterexample showing that "the direction of relative completeness fails when restricted to automatic relations" consists of two halves:
(i) $P_B$ ($B \ge 1$) halts (its transition relation is well-founded); (ii) $P_B$ has no $k$-automatic disjunctively well-founded
transition invariant (the case $K = 1$ of the corollary `H7.cor3k_all`). (ii) is already in `F12` (bases that are not powers of 2) and
`H7` (every base $k \ge 2$); here we give (i) and a form combining the two.

The program $P_B$: the states are the natural numbers, and the transitions are $x \to T(x)$, only when $x$ and $T(x)$ are both good (`F12.Good B`:
fast and larger than $B$). Every state is an initial state (a transition invariant in the sense of Podelski–Rybalchenko is a relation containing the
transitive closure of the transitions on the reachable states; when all states are initial, it is a relation containing the transitive closure itself).

Orientation as before: `stepPB B y x` means "`x` moves to `y` in one step" (`y` is the lower side). `WellFounded (stepPB B)` means
that there is no infinite run, i.e., $P_B$ halts from every state.

This file has neither `sorry` nor new axioms. The proofs are in `PB/Main.lean`.
-/
import CollatzProof.Buchi.R3.H7.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.PB

open Collatz.Buchi Collatz.Buchi.R3.F12

universe u

/-- The transition relation of the program $P_B$: `x` and `T x` are both good, and `y = T x`. -/
def stepPB (B : ℕ) (y x : ℕ) : Prop := Good B x ∧ Good B y ∧ y = T x

/-- **(i) $P_B$ halts**: if $B \ge 1$, the transition relation is well-founded. False for $B = 0$ (`1 → 2 → 1`: `PB.not_halts_zero`). -/
def halts_stmt : Prop := ∀ B : ℕ, 1 ≤ B → WellFounded (stepPB B)

/-- **(ii) There is no automatic disjunctively well-founded transition invariant (the form in which the union is automatic)**: for every base $k \ge 2$ and
every $B$, if the union of well-founded $W_1, \dots, W_m$ is $k$-automatic, the union does not contain the transitive closure of the transitions of $P_B$. -/
def noAutoTI_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ B : ℕ,
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
        ¬ ∀ y x, Relation.TransGen (stepPB B) y x → ∃ l, W l y x

/-- **The form of (ii) in which each $W_l$ is automatic**. -/
def noAutoTI_each_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ B : ℕ,
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {τ : Fin m → Type u} [∀ l, Fintype (τ l)] (N : ∀ l, DFA (ℕ × ℕ) (τ l)),
        (∀ l, RelRecognizedBy k (W l) (N l)) →
        ¬ ∀ y x, Relation.TransGen (stepPB B) y x → ∃ l, W l y x

/-- **The combined form**: there is a program that halts (whose transition relation is well-founded) and that, in every base $k \ge 2$, has no
$k$-automatic disjunctively well-founded transition invariant (the form in which the union is automatic) (the quantifiers are
$\exists\rho\,\forall k$). ($P_1$ is an example. It is not claimed whether the transition relation itself is automatic.) This
existential form alone is expected to follow without the Collatz map, as the existence of a well-founded relation avoiding countably many
automatic relations (a sketch), so the accompanying paper states mainly the form for $P_B$ itself (`halts_stmt` and `noAutoTI_stmt`). -/
def exists_halting_noAutoTI_stmt : Prop :=
  ∃ ρ : ℕ → ℕ → Prop, WellFounded ρ ∧ ∀ {k : ℕ}, 2 ≤ k →
    ∀ {τ : Type u} [Fintype τ] (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
        ¬ ∀ y x, Relation.TransGen ρ y x → ∃ l, W l y x

end Collatz.Buchi.R3.PB
