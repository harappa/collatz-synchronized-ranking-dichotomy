import CollatzProof.Buchi.R3.C.Statements
import CollatzProof.Buchi.R3.H2.Statements

/-!
# Statements of the upper bounds on $q^*(N, r)$ ($q^*(N, r) \le 10, 22, 5$ for the maps $f, g, h$ of the accompanying paper)

Written argument: definition (ii) and the upper bounds.

* Pair words: base `k`, read from the lowest digit, the shorter one padded with 0 to the longer length (`encPair` of the accompanying paper, `LemmaB.lean`).
  `relOf k D y x` means "`y ≺ x` in the relation defined by the DFA `D`". The same orientation as `RelRecognizedBy` (`Order.lean`).
* A DFA is Mathlib's `DFA (ℕ × ℕ) σ` (a total deterministic finite automaton whose letters are pairs of numbers). `encPair k` reads only
  letters in `{0, …, k-1}²`, so one can pass to and from total DFAs over `{0, …, k-1}²` without changing the number of states
  (restriction, and extension sending the other letters to arbitrary states). The same way of counting as for the number of states in the written argument (whose tables are also total).
* From the range $P_N := \{n : B < n < k^N\}$, remove the periodic points of the map (`F^[p] n = n` for some `p ≥ 1`).
* The set of iterates $S := P_N \cup \{F^d(n) : n \in P_N, 1 \le d \le r\}$ (the "keep" convention).
* Condition (ii): `relOf k D` is irreflexive and transitive on `S`, and every point of `P_N` descends within `r` steps.
* $q^*(N, r)$: the least number of states of a DFA satisfying condition (ii). The state type may be restricted to `Fin q` (any finite type
  can be moved to `Fin (card)`). The set in `sInf` is nonempty (there is a DFA accepting the relation "$y$ is a proper forward iterate of
  a non-periodic point $x$"). This is a remark of the written argument and is not shown in Lean. It is not used in this statement.

The upper bounds are stated in two forms.
* `qStarLe_stmt F q`: the form of the written argument, "$q^*(N, r) \le q$ independently of $N$" (for each `r ≥ 1`).
* `qUnif_stmt F q`: "some `q`-state DFA satisfies (ii) for every `N`" (for each `r ≥ 1`).
`qUnif_stmt → qStarLe_stmt` holds by definition. The converse follows from the facts that the behaviours on `{0,1}²` of DFAs with at most `q` states are
finitely many and that (ii) is monotone in `N` (if it holds for a large `N`, it holds for smaller `N`)
(shown in `Unif.lean`). Hence the two forms are equivalent.

The form proved is the stronger `qAll_stmt F q`: one `q`-state DFA satisfies (ii) for every `B ≥ 2`, `N`, `r ≥ 1`.

The maps and orders are the existing definitions, used as they are: $h$ is `R3.C.hMap`, $f$ is `R3.H2.fMap`, $g$ is `R3.H2.gMap`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.QStar

open Collatz.Buchi

/-- The relation defined by the DFA `D` (base `k`, from the lowest digit, minimal padding): `y ≺ x`. -/
def relOf {σ : Type*} (k : ℕ) (D : DFA (ℕ × ℕ) σ) (y x : ℕ) : Prop :=
  encPair k y x ∈ D.accepts

/-- Periodic points of the map `F`. -/
def IsPeriodic (F : ℕ → ℕ) (n : ℕ) : Prop := ∃ p : ℕ, 1 ≤ p ∧ F^[p] n = n

/-- The range $P_N = \{n : B < n < k^N\}$ with the periodic points removed. -/
def PN (F : ℕ → ℕ) (k B N : ℕ) : Set ℕ := {n | B < n ∧ n < k ^ N ∧ ¬ IsPeriodic F n}

/-- The set of iterates $S = P_N \cup \{F^d(n) : n \in P_N, 1 \le d \le r\}$. -/
def SN (F : ℕ → ℕ) (k B N r : ℕ) : Set ℕ :=
  PN F k B N ∪ {m | ∃ n ∈ PN F k B N, ∃ d : ℕ, 1 ≤ d ∧ d ≤ r ∧ m = F^[d] n}

/-- Condition (ii): irreflexive and transitive on `S`, and every point of `P_N` descends within `r` steps. -/
def QCond {σ : Type*} (F : ℕ → ℕ) (k B N r : ℕ) (D : DFA (ℕ × ℕ) σ) : Prop :=
  (∀ x ∈ SN F k B N r, ¬ relOf k D x x) ∧
  (∀ x ∈ SN F k B N r, ∀ y ∈ SN F k B N r, ∀ z ∈ SN F k B N r,
      relOf k D x y → relOf k D y z → relOf k D x z) ∧
  (∀ n ∈ PN F k B N, ∃ d : ℕ, 1 ≤ d ∧ d ≤ r ∧ relOf k D (F^[d] n) n)

/-- $q^*(N, r)$: the least number of states of a DFA satisfying condition (ii). -/
noncomputable def qStar (F : ℕ → ℕ) (k B N r : ℕ) : ℕ :=
  sInf {q : ℕ | ∃ D : DFA (ℕ × ℕ) (Fin q), QCond F k B N r D}

/-- The form of the written argument: base 2, `B = 2`, and for each `r ≥ 1`, $q^*(N, r) \le q$ independently of $N$.
`sInf` of the empty set is 0, so writing only `qStar … ≤ q` would hold vacuously when the set is empty. Here it is written as
"the least number of states exists and is at most `q`" = "there is a DFA with at most `q` states satisfying (ii)"
(`qStar F 2 2 N r ≤ q` follows by `qStar_le_of_exists`). -/
def qStarLe_stmt (F : ℕ → ℕ) (q : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ N : ℕ, ∃ q' : ℕ, q' ≤ q ∧ ∃ D : DFA (ℕ × ℕ) (Fin q'), QCond F 2 2 N r D

/-- The equivalent form: for each `r ≥ 1`, some `q`-state DFA satisfies (ii) for every `N`. -/
def qUnif_stmt (F : ℕ → ℕ) (q : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ D : DFA (ℕ × ℕ) (Fin q), ∀ N : ℕ, QCond F 2 2 N r D

/-- The strong form to be proved: one `q`-state DFA satisfies (ii) for every `B ≥ 2`, `N`, `r ≥ 1`. -/
def qAll_stmt (F : ℕ → ℕ) (q : ℕ) : Prop :=
  ∃ D : DFA (ℕ × ℕ) (Fin q), ∀ B N r : ℕ, 2 ≤ B → 1 ≤ r → QCond F 2 B N r D

/-- Upper bound for $h$: $q^*(N, r) \le 5$. -/
def f7h_stmt : Prop := qStarLe_stmt R3.C.hMap 5 ∧ qAll_stmt R3.C.hMap 5

/-- Upper bound for $f$: $q^*(N, r) \le 10$. -/
def f7f_stmt : Prop := qStarLe_stmt R3.H2.fMap 10 ∧ qAll_stmt R3.H2.fMap 10

/-- Upper bound for $g$: $q^*(N, r) \le 22$. -/
def f7g_stmt : Prop := qStarLe_stmt R3.H2.gMap 22 ∧ qAll_stmt R3.H2.gMap 22

/-- Equivalence of the two forms (`Unif.lean`). -/
def unif_iff_stmt : Prop :=
  ∀ (F : ℕ → ℕ) (q : ℕ), qUnif_stmt F q ↔ qStarLe_stmt F q

end Collatz.Buchi.R3.QStar
