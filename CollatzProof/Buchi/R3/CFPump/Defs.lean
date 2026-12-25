import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Definitions for the pumping lemma for context-free languages

Definitions for building the textbook argument (Bar-Hillel–Perles–Shamir 1961: repetition on a path of the derivation tree, and pigeonhole) without passing through Chomsky normal form.
No type of derivation trees (a nested inductive type) is built; instead the **forest-derivation predicate** `Gen` represents the trees.

* `Gen g s α β`: a forest of trees rooted at the symbols of the string $\alpha$, with leaf string $\beta$ and $s$ internal nodes (rule applications).
  A leaf may be a terminal or an unexpanded nonterminal (`keep`). Forgetting the size, `Gen` and Mathlib's `Derives` are equivalent
  (`Gen.derives`, `Gen.of_derives` in `U_GEN`).
* `HasSub P s α β`: the forest contains a subtree rooted at a nonterminal $B$ whose leaf string $y$ and size $t$ satisfy `P B y t`
  (with context $\alpha \Rightarrow \beta_1 B \beta_2$ and $\beta = \beta_1 y \beta_2$).
* `PAnc V`: the root $B$ of the subtree lies in $V$ (overlap with the set $V$ of ancestors on the path).
* `PRep`: below the root $B$ of the subtree, $B$ appears again ($B \Rightarrow y_1 B y_2$ of size at least 1, $B \Rightarrow y'$, $y = y_1y'y_2$).
* `ntSet g`: the finite set of nonterminals appearing on left-hand sides of rules (the nonterminal type `g.NT` need not be finite, so counting is done with this set).
* `PLow`: `PRep` with a leaf string of length at most $b^{m+1}$.
* `bnd g`: $\max(2, \text{maximal length of a right-hand side})$. The pumping constant is $c = b^{m+1}$ ($b$ = `bnd g`, $m$ = the number of elements of `ntSet g`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.CFPump

variable {T : Type*}

/-- **Forest derivation**: `Gen g s α β` is a forest of trees rooted at the symbols of the string `α`, with leaf string `β` and `s` internal nodes.
`keep` leaves a symbol as a leaf (a terminal, or a nonterminal that is not expanded). `expand` expands the first nonterminal by a rule `r` and
places its forest of children (from `r.output` to `γ`) next to the forest of the rest (from `α` to `β`). -/
inductive Gen (g : ContextFreeGrammar T) : ℕ → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | nil : Gen g 0 [] []
  | keep (X : Symbol T g.NT) {s : ℕ} {α β : List (Symbol T g.NT)} :
      Gen g s α β → Gen g s (X :: α) (X :: β)
  | expand (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) {s₁ s₂ : ℕ} {α γ β : List (Symbol T g.NT)} :
      Gen g s₁ r.output γ → Gen g s₂ α β →
        Gen g (s₁ + s₂ + 1) (Symbol.nonterminal r.input :: α) (γ ++ β)

/-- **Location of a subtree**: the forest `α ⇒ β` (of size `s`) contains a subtree rooted at a nonterminal `B`, with context
`α ⇒ β₁ ++ [B] ++ β₂` (of size `s₁`); the subtree satisfies `P B y t` (leaf string `y`, size `t`), `β = β₁ ++ y ++ β₂`, and `s = s₁ + t`. -/
def HasSub (g : ContextFreeGrammar T) (P : g.NT → List (Symbol T g.NT) → ℕ → Prop) (s : ℕ)
    (α β : List (Symbol T g.NT)) : Prop :=
  ∃ (B : g.NT) (s₁ t : ℕ) (β₁ β₂ y : List (Symbol T g.NT)),
    Gen g s₁ α (β₁ ++ [Symbol.nonterminal B] ++ β₂) ∧ P B y t ∧ β = β₁ ++ y ++ β₂ ∧ s = s₁ + t

/-- Overlap with the ancestors: the root `B` of the subtree lies in `V`, and `B ⇒ y` (of size `t`). -/
def PAnc (g : ContextFreeGrammar T) (V : Finset g.NT) (B : g.NT) (y : List (Symbol T g.NT)) (t : ℕ) : Prop :=
  B ∈ V ∧ Gen g t [Symbol.nonterminal B] y

/-- Repetition on a path: `B ⇒ y₁ ++ [B] ++ y₂` (of size `s₂ ≥ 1`), `B ⇒ y'` (of size `s₃`), `y = y₁ ++ y' ++ y₂`, `t = s₂ + s₃`. -/
def PRep (g : ContextFreeGrammar T) (B : g.NT) (y : List (Symbol T g.NT)) (t : ℕ) : Prop :=
  ∃ (s₂ s₃ : ℕ) (y₁ y₂ y' : List (Symbol T g.NT)),
    Gen g s₂ [Symbol.nonterminal B] (y₁ ++ [Symbol.nonterminal B] ++ y₂) ∧ 1 ≤ s₂ ∧
      Gen g s₃ [Symbol.nonterminal B] y' ∧ y = y₁ ++ y' ++ y₂ ∧ t = s₂ + s₃

/-- The finite set of nonterminals appearing on the left-hand sides of rules. -/
noncomputable def ntSet (g : ContextFreeGrammar T) : Finset g.NT := by
  classical exact g.rules.image ContextFreeRule.input

/-- $b = \max(2, \text{maximal length of a right-hand side})$. -/
def bnd (g : ContextFreeGrammar T) : ℕ := max 2 (g.rules.sup fun r => r.output.length)

/-- The property of the subtree used for pumping: a repetition on a path whose leaf string has length at most $b^{m+1}$ ($m$ = the number of elements of `ntSet g`). -/
def PLow (g : ContextFreeGrammar T) (B : g.NT) (y : List (Symbol T g.NT)) (t : ℕ) : Prop :=
  PRep g B y t ∧ y.length ≤ bnd g ^ ((ntSet g).card + 1)

end Collatz.Buchi.R3.CFPump
