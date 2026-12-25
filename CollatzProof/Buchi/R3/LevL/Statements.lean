import CollatzProof.Buchi.R3.Q5ORD.Main
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Computability.NFA

/-!
# Statements of proposition `LevL.lev_stmt` and theorem `LevL.thmL_stmt`

The written proof is complete (in five parts), with a fixed list of claims.

Theorem `LevL.thmL_stmt` comes with the map of proposition `LevL.t280_stmt` (height $\omega$ without transitivity).
The statement of proposition `LevL.lev_stmt` corrects the hypothesis on the convolution (item 4 of "Correspondence with the paper" below).

Only the statements (`def …_stmt : Prop`) and the definitions they need are placed here. No proofs are written here.

Notation: `R y x` means `y ≺ x`. The maps of the family are the existing `Collatz.SyncDicho.FMap` with modulus $M = 2^m$, subject to the predicate `Q5ORD.AllD2`
(every class is active with denominator 2) (for the correspondence with the family $\mathcal F_2(M)$ see the remark at the head of `Q5ORD/Statements.lean`).
The edges of the abstraction graph are `FMap.Edge`, reachability is `Q5ORD.Reach`, components are `Q5ORD.SameComp`, expanding components are
`Q5ORD.ExpComp`, INF components are `Q5ORD.HasINF`, the 2-adic valuation $\nu_2(dx - n)$ is `Q5ORD.nu2A`, and the number of digits is `R3.H2.bitLen`.
"Automatic in base 2 (least-significant-digit alignment)" is `R3.F34.l4_Rec 2` (a **deterministic** finite automaton reading the pair word
`Collatz.Buchi.encPair 2 y x`; the number $N$ of states is the cardinality of the state type of the machine and is inside the quantification).
The rank is Mathlib's `WellFounded.rank` (in v4.34.1 `IsWellFounded` is deprecated and `WellFounded` is the class).

**All assumptions (also written in the docstring of each statement)**: automatic means **base 2, least-significant-digit alignment, deterministic** (theorem `LevL.thmL_stmt`,
BAND, `LevL.t280_stmt`; nothing is claimed for bases that are not powers of 2 or for bases $2^e$ with $e \ge 2$). Only proposition `LevL.lev_stmt` uses general automatic structures,
with the encoding of numbers in **any base $k \ge 2$**. The order is **transitive and well-founded** (hence irreflexive). Descent is **at every step** (no
waiting): for some $B \in \mathbb N$, $g(x) \prec x$ for all $x > B$.

**Correspondence with the paper (before, after, reason)**:
1. The component type EXP1. Paper: "the component is a single simple cycle and expanding". After: `IsEXP1` = it has an expanding closed walk (`ExpComp`) and
   each vertex has at most one successor inside the component. A strongly connected component in which each vertex has at most one successor inside the
   component is a single simple cycle, so this is **equivalent**. INF (`HasINF`) is "an expanding component with a vertex having two distinct successors inside
   the component", so an expanding component is exactly one of EXP1 or INF.
2. $e^*$. Paper: $e(C) := [C \text{ is EXP1}] + \max_{C \to C'} e(C')$ (on the condensation DAG), $e^* := \max_C e(C)$. After: `eStar` = the maximal
   length of a chain of EXP1 components (distinct, each reachable from the earlier ones) (`Nat.findGreatest`; a chain has length at most $M$, the number of
   vertices). **Equivalent** by the proof of part (b) of a lemma of the written proof (`LevL.lemE_stmt`) (the number of EXP1 components along a successor path maximizing $e$ equals $e(C)$).
3. Height. Paper: $\mathrm{ht}(\prec) := \sup_x(\mathrm{rk}(x) + 1)$. After: `ht R hwf := ⨆ x, Order.succ (rk R hwf x)` (the same).
   "$\mathrm{ht} \ge \omega\cdot 3$" is equivalent to the paper's restatement "for every $n$ there is $x$ with $\mathrm{rk}(x) \ge \omega\cdot 2 + n$"
   (a lemma of the proof). The existence of a point of rank $\omega\cdot 3$ is not claimed.
4. **The convolution in proposition `LevL.lev_stmt` (a correction of the statement)**. Paper: "the convolution $\otimes$ satisfies (C1)
   $\lvert a\otimes b\rvert = \max(\lvert a\rvert, \lvert b\rvert)$ and (C2) $(va)\otimes(ub) = (v\otimes u)(a\otimes b)$ if $\lvert v\rvert = \lvert u\rvert$".
   **With (C1)(C2) alone, (c) is false**: (C2) does not constrain $a \otimes \varepsilon$ and
   $\varepsilon \otimes b$ (the tail of the longer side) letter by letter.
   Counterexample ($\Sigma = \{a, b\}$, $D = \Sigma^*$): on the common length
   the letter is $e$; on the tail after the shorter side is exhausted, $\varepsilon \otimes w := c^{\lvert w\rvert}$ (if $\#_a w = \#_b w$) and
   $d^{\lvert w\rvert}$ (otherwise), and $w \otimes \varepsilon := d^{\lvert w\rvert}$. This satisfies (C1)(C2), and if $\mathcal A$ is
   the 3-state machine accepting $c^+$, then $\prec = \{(\varepsilon, y) : y \ne \varepsilon,\ \#_a y = \#_b y\}$ (transitive, irreflexive,
   well-founded), and $G_1 = \{y \ne \varepsilon : \#_a y = \#_b y\}$ is not regular. The written proof uses, in the lemma of module `U_PROJ`,
   "the letter maps $\pi_1, \pi_2$ to each component" and "$\pi_2(z \otimes y) = y\,\mathrm{pad}^k$", which hold only for letter-by-letter padding
   (the $i$-th letter is determined only by the letters at position $i$ or their absence). After: the convolution is restricted to **letter-by-letter padding**
   `convL f` (an arbitrary map `f : Option X × Option X → Γ` applied to each letter of `zipPad`). The paper's two examples
   (padding with a dedicated symbol, padding numbers with 0) and `encPair k` have this form,
   and so does "automatic" (standard padding) in the intended statement, so this is **no weakening relative to the intended statement**.
   The paper's (a)(b) go through with (C1)(C2) alone, so (a)(b) of `lev_stmt` are weaker than in the written proof (the class of convolutions is narrower).
   The class of `convL f` is as wide as the class of standard automatic structures, since composing `f` in front of $\mathcal A$ gives the standard
   convolution with a dedicated symbol.
5. "There is no INF component" in corollary `LevL.min_stmt` is, as a correction of the statement, **a narrowing relative to the originally intended
   statement** (before, after and reason in the docstring of `min_stmt` below). Theorem `LevL.thmL_stmt` does not depend on the presence of INF. The upper bound for maps with
   an INF component and $e^* = 2$ (the value of the minimal height, and whether an admissible order exists) remains open.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

/-! ## §1 Rank and height (as in the written proof) -/

/-- The rank of a well-founded relation, $\mathrm{rk}(x) := \sup\{\mathrm{rk}(y) + 1 : y \prec x\}$ (Mathlib's `WellFounded.rank`,
$\sup\emptyset = 0$). -/
noncomputable def rk {X : Type} (R : X → X → Prop) (hwf : WellFounded R) (x : X) : Ordinal.{0} :=
  WellFounded.rank (hwf := hwf) R x

/-- The height $\mathrm{ht}(\prec) := \sup_x(\mathrm{rk}(x) + 1)$. -/
noncomputable def ht {X : Type} (R : X → X → Prop) (hwf : WellFounded R) : Ordinal.{0} :=
  ⨆ x : X, Order.succ (rk R hwf x)

/-! ## §2 The component type EXP1 and $e^*$ (as in the written proof) -/

section Graph

variable {M : ℕ} (g : FMap M)

/-- **The component type EXP1** (written proof: "the component is a single simple cycle and expanding"): the component of $s$ has an expanding closed walk (`ExpComp`),
and every vertex of the component has at most one successor inside the component. Equivalent to the written proof's definition, as in remark 1 at the head. -/
def IsEXP1 (s : Fin M) : Prop :=
  ExpComp g s ∧ ∀ u t₁ t₂ : Fin M, SameComp g u s → SameComp g t₁ s → SameComp g t₂ s →
    g.Edge u t₁ → g.Edge u t₂ → t₁ = t₂

/-- A chain of length `k` of EXP1 components: EXP1 vertices $c_0, \ldots, c_{k-1}$ of distinct components such that for $i < j$, $c_j$ is reachable from $c_i$
and lies in a different component. -/
def ChainEXP1 (k : ℕ) : Prop :=
  ∃ c : Fin k → Fin M, (∀ i, IsEXP1 g (c i)) ∧
    ∀ i j : Fin k, i < j → Reach g (c i) (c j) ∧ ¬ SameComp g (c i) (c j)

open Classical in
/-- $e^* := \max_C e(C)$ of the written proof (remark 2 at the head): the maximal length of a chain of EXP1 components (at most $M$, as chain vertices are distinct). -/
noncomputable def eStar : ℕ := Nat.findGreatest (ChainEXP1 g) M

end Graph

/-! ## §3 Admissible orders and the minimal height -/

/-- The order in the hypothesis of theorem `LevL.thmL_stmt`: recognized by a finite automaton that is **base 2, least-significant-digit alignment, deterministic**
(`l4_Rec 2`, any number of states), **transitive**, and with $g(x) \prec x$ for **all** $x > B$ for some $B \in \mathbb N$
(at every step). Well-foundedness is placed separately in each statement as `hwf : WellFounded R` (to write the rank).
Irreflexivity follows from well-foundedness and is not imposed. -/
def DescOrd {m : ℕ} (g : FMap (2 ^ m)) (R : ℕ → ℕ → Prop) : Prop :=
  R3.F34.l4_Rec 2 R ∧ (∀ x y z, R x y → R y z → R x z) ∧ ∃ B : ℕ, ∀ x, B < x → R (g.step x) x

/-- The written proof's "$\mathrm{minht}(g) = \alpha$": there is an admissible well-founded order (`DescOrd`) of height exactly $\alpha$, and
every admissible well-founded order has height at least $\alpha$. False when there is no admissible order (in the written proof: "defined only when one exists"). -/
def IsMinHt {m : ℕ} (g : FMap (2 ^ m)) (α : Ordinal.{0}) : Prop :=
  (∃ R : ℕ → ℕ → Prop, DescOrd g R ∧ ∃ hwf : WellFounded R, ht R hwf = α) ∧
    ∀ R : ℕ → ℕ → Prop, DescOrd g R → ∀ hwf : WellFounded R, α ≤ ht R hwf

/-! ## §4 Theorem `LevL.thmL_stmt` (as in the written proof) -/

/-- **Theorem `LevL.thmL_stmt`** (proved in the written proof). Statement in the written proof: "Let $g \in \mathcal F_2(M)$
(with or without INF; $A_s$ any odd numbers). Suppose $\Gamma(g)$ has an EXP1 component $C_1$ and another EXP1
component $C_2$ reachable from $C_1$ ($\iff e^* \ge 2$). Then **every** $\prec$ that is recognized by a deterministic automaton with $N$ states in base 2
with least-significant-digit alignment, transitive and well-founded, with $g(x) \prec x$ for all $x > B$ for some $B \in \mathbb N$, has
$\mathrm{ht}(\prec) \ge \omega\cdot 3$."

All assumptions: $M = 2^m$ (a type; $m \ge 1$ from `two_le`), `AllD2`, (F1) to (F4) (a structure). $C_1, C_2$ are given by representative vertices $c_1, c_2$
(`IsEXP1` is a property of the component, `¬ SameComp` gives another component, `Reach` is reachability). INF components may be present or not. The order is
`DescOrd` (base 2, least-significant-digit alignment, deterministic, transitive, descent at every step, $N$ and $B$ arbitrary) and well-founded. **Transitivity
cannot be dropped** (for the map of `LevL.t280_stmt`, $R = \{(g(x), x) : x > 49\}$ is automatic, well-founded and descends at every step, but its height is at most
$\omega$: `transNeeded_stmt`). Base 2 only. Quantifier order: $\forall g\ \forall \prec\ \forall B$; the conclusion is a lower bound on the height. -/
def thmL_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g →
    ∀ c₁ c₂ : Fin (2 ^ m), IsEXP1 g c₁ → IsEXP1 g c₂ → Reach g c₁ c₂ → ¬ SameComp g c₁ c₂ →
      ∀ R : ℕ → ℕ → Prop, DescOrd g R → ∀ hwf : WellFounded R,
        Ordinal.omega0 * 3 ≤ ht R hwf

/-- **Part (b) of a lemma of the written proof** (`LevL.lemE_stmt`; as in the written proof). Statement in the written proof: "$e^* \ge 2 \iff$ there are an EXP1 component $C_1$ and another EXP1 component $C_2$ reachable from
$C_1$." It links two ways of writing the hypothesis of theorem `LevL.thmL_stmt`. As `eStar` is defined as a maximum over chains, this follows from `Nat.findGreatest` alone.
The other content of that lemma of the written proof (the recursive $e$ equals the maximum over chains) is the equivalence of remark 2 at the head, and is not checked in Lean. -/
def lemE_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g →
    (2 ≤ eStar g ↔ ∃ c₁ c₂ : Fin (2 ^ m), IsEXP1 g c₁ ∧ IsEXP1 g c₂ ∧ Reach g c₁ c₂ ∧ ¬ SameComp g c₁ c₂)

/-- **The $e^*$ form of theorem `LevL.thmL_stmt`** (the parenthetical "$\iff e^* \ge 2$" of the claim). Follows from `thmL_stmt` and `lemE_stmt`. -/
def thmL_eStar_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → 2 ≤ eStar g →
    ∀ R : ℕ → ℕ → Prop, DescOrd g R → ∀ hwf : WellFounded R,
      Ordinal.omega0 * 3 ≤ ht R hwf

/-! ## §5 Proposition `LevL.lev_stmt` (as in the written proof) -/

/-- Letter-by-letter pairs: length $\max(\lvert a\rvert, \lvert b\rvert)$; the letter at position $i$ is $(a_i, b_i)$ (`none` on the exhausted side). -/
def zipPad {X : Type} : List X → List X → List (Option X × Option X)
  | [], [] => []
  | a :: as, [] => (some a, none) :: zipPad as []
  | [], b :: bs => (none, some b) :: zipPad [] bs
  | a :: as, b :: bs => (some a, some b) :: zipPad as bs

/-- **Convolution by letter-by-letter padding** (remark 4 at the head): $(a \otimes b)_i := f(a_i, b_i)$. It includes padding with a dedicated symbol $\square$
(`f` injective) and padding numbers with 0 (`f (none, some τ) = (0, τ)` etc.; `encPair k` is of this kind). It satisfies (C1)(C2)
of the written proof. -/
def convL {X Γ : Type} (f : Option X × Option X → Γ) (a b : List X) : List Γ := (zipPad a b).map f

/-- The relation restricted to the domain $D$ (on the subtype). -/
def RD {X : Type} (D : Language X) (R : List X → List X → Prop) : {u // u ∈ D} → {u // u ∈ D} → Prop :=
  fun a b => R a.1 b.1

/-- The automatic structure $(D, \prec)$ of the written proof (with the convolution changed to letter-by-letter padding, remark 4 at the head): $D = L(\mathcal D)$,
for $a, b \in D$, $a \otimes b \in L(\mathcal A) \iff a \prec b$, and $\prec$ is transitive and irreflexive on $D$.
Well-foundedness is placed separately in the statements as `hwf`. -/
def AutoStruct {X Γ SD Q : Type} (f : Option X × Option X → Γ) (𝒟 : DFA X SD) (𝒜 : DFA Γ Q)
    (R : List X → List X → Prop) : Prop :=
  (∀ a b, a ∈ 𝒟.accepts → b ∈ 𝒟.accepts → (convL f a b ∈ 𝒜.accepts ↔ R a b)) ∧
    (∀ a b c, a ∈ 𝒟.accepts → b ∈ 𝒟.accepts → c ∈ 𝒟.accepts → R a b → R b c → R a c) ∧
    (∀ a, a ∈ 𝒟.accepts → ¬ R a a)

/-- **Proposition `LevL.lev_stmt`** (proved in the written proof). Statement in the written proof: "Let $(D, \prec)$ be an automatic
structure: $\Sigma$ a finite alphabet, $D \subseteq \Sigma^*$ regular (a deterministic machine $\mathcal D$ with state set $S_{\mathcal D}$),
and $\prec \subseteq D \times D$ given by a deterministic machine $\mathcal A$ with $N$ states reading the convolution $a \otimes b$: for $a, b \in D$,
$a \otimes b \in L(\mathcal A) \iff a \prec b$. $\prec$ is transitive, irreflexive and well-founded (neither $T$ nor a map is assumed).
Then (a) for every $j \ge 1$, $R_j := \{u \in D : \mathrm{rk}(u) \ge \omega^j\}$ is regular, and is
recognized by the product of a nondeterministic machine with $\lvert S_{\mathcal D}\rvert N^2$ states and $\mathcal D$. (b) For every $u$,
$\mathrm{rk}(u) < \omega^{M_0+1}$, $M_0 := \lvert S_{\mathcal D}\rvert N^2$. (c) For every ordinal $\alpha$,
$G_\alpha := \{x \in D : \mathrm{rk}(x) \ge \alpha\}$ is regular."

All assumptions: the alphabet `X` is finite (`Fintype`; needed for the decomposition of (a) in the written proof to have finitely many pieces), `Γ` is arbitrary,
$\mathcal D$ and $\mathcal A$ are deterministic machines with finitely many states, the convolution is **letter-by-letter padding** `convL f` (the correction of
remark 4 at the head: with (C1)(C2) of the written proof alone, (c) is false), and $\prec$ is transitive, irreflexive and well-founded on $D$. No map and no descent are
assumed. The machine of (a) has the form "for $u \in D$, $\mathrm{rk}(u) \ge \omega^j \iff u \in L(\mathcal N_j)$" ($R_j = D \cap L(\mathcal N_j)$). Ordinals
are `Ordinal.{0}` (the universe of the rank values). Irreflexivity follows from well-foundedness (it is kept as in the written proof). -/
def lev_stmt : Prop :=
  ∀ (X Γ SD Q : Type) [Fintype X] [Fintype SD] [Fintype Q] (f : Option X × Option X → Γ)
    (𝒟 : DFA X SD) (𝒜 : DFA Γ Q) (R : List X → List X → Prop), AutoStruct f 𝒟 𝒜 R →
    ∀ hwf : WellFounded (RD 𝒟.accepts R),
      (∀ j : ℕ, 1 ≤ j → ∃ (S : Type) (_ : Fintype S) (𝒩 : NFA X S),
          Fintype.card S ≤ Fintype.card SD * Fintype.card Q ^ 2 ∧
          ∀ (u : List X) (hu : u ∈ 𝒟.accepts),
            (Ordinal.omega0 ^ (j : Ordinal.{0}) ≤ rk (RD 𝒟.accepts R) hwf ⟨u, hu⟩ ↔ u ∈ 𝒩.accepts)) ∧
      (∀ u, rk (RD 𝒟.accepts R) hwf u <
          Ordinal.omega0 ^ ((Fintype.card SD * Fintype.card Q ^ 2 + 1 : ℕ) : Ordinal.{0})) ∧
      (∀ β : Ordinal.{0},
          Language.IsRegular {u : List X | ∃ hu : u ∈ 𝒟.accepts, β ≤ rk (RD 𝒟.accepts R) hwf ⟨u, hu⟩})

/-- **The number-encoding form of proposition `LevL.lev_stmt`** (the claim "the encoding of numbers (any base $k \ge 2$, least-significant-digit alignment,
padding with 0, $D$ = the words not ending in 0) is a special case", and "$M_0 = 2N^2$" at the end of the corresponding part of the written proof). The intended
statement "for an automatic well-founded partial order (not assuming $T$), $\{x : \mathrm{rk}(x) \ge \alpha\}$ is regular for every ordinal $\alpha$" is
the second half.

All assumptions: base $k \ge 2$ (**any base**: both bases that are not powers of 2 and bases $2^e$); $\prec \subseteq \mathbb N \times \mathbb N$
is recognized by a deterministic machine $\mathcal A$ ($N$ = `Fintype.card σ` states) reading the pair words of `encPair k` (`RelRecognizedBy`, for
all $y, x \in \mathbb N$), and is transitive, irreflexive and well-founded. Conclusion: (b) $\mathrm{rk}(x) < \omega^{2N^2+1}$; (c) for every ordinal $\beta$,
$\{x : \mathrm{rk}(x) \ge \beta\}$ is recognized by a deterministic finite automaton on the words of base-$k$ digits (from the low end, `Nat.digits k`).
 -/
def levNat_stmt : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (σ : Type) [Fintype σ] (𝒜 : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop),
    RelRecognizedBy k R 𝒜 → (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
    ∀ hwf : WellFounded R,
      (∀ x, rk R hwf x < Ordinal.omega0 ^ ((2 * Fintype.card σ ^ 2 + 1 : ℕ) : Ordinal.{0})) ∧
      ∀ β : Ordinal.{0}, ∃ (τ : Type) (_ : Fintype τ) (𝒢 : DFA ℕ τ),
        ∀ x, Nat.digits k x ∈ 𝒢.accepts ↔ β ≤ rk R hwf x

/-- (C1) of the written proof: $\lvert a \otimes b\rvert = \max(\lvert a\rvert, \lvert b\rvert)$. -/
def ConvC1 {X Γ : Type} (conv : List X → List X → List Γ) : Prop :=
  ∀ a b, (conv a b).length = max a.length b.length

/-- (C2) of the written proof: if $\lvert v\rvert = \lvert u\rvert$, then for all words $a, b$,
$(va) \otimes (ub) = (v \otimes u)(a \otimes b)$. -/
def ConvC2 {X Γ : Type} (conv : List X → List X → List Γ) : Prop :=
  ∀ v u a b, v.length = u.length → conv (v ++ a) (u ++ b) = conv v u ++ conv a b

/-- **Proposition `LevL.lev_stmt` (c) with only (C1)(C2) of the written proof is false** (optional; the counterexample of remark 4 at the head): with alphabet `Bool` and
convolution alphabet `Fin 3`, there are a convolution satisfying (C1)(C2), finite machines $\mathcal D$, $\mathcal A$, and a $\prec$ that is transitive,
irreflexive and well-founded on $D$, such that $\{u \in D : \mathrm{rk}(u) \ge 1\}$ is not regular. This records why `lev_stmt` restricts the convolution
to letter-by-letter padding `convL`. -/
def levC12_false_stmt : Prop :=
  ∃ conv : List Bool → List Bool → List (Fin 3), ConvC1 conv ∧ ConvC2 conv ∧
    ∃ (SD Q : Type) (_ : Fintype SD) (_ : Fintype Q) (𝒟 : DFA Bool SD) (𝒜 : DFA (Fin 3) Q)
      (R : List Bool → List Bool → Prop),
      (∀ a b, a ∈ 𝒟.accepts → b ∈ 𝒟.accepts → (conv a b ∈ 𝒜.accepts ↔ R a b)) ∧
      (∀ a b c, a ∈ 𝒟.accepts → b ∈ 𝒟.accepts → c ∈ 𝒟.accepts → R a b → R b c → R a c) ∧
      (∀ a, a ∈ 𝒟.accepts → ¬ R a a) ∧
      ∃ hwf : WellFounded (RD 𝒟.accepts R),
        ¬ Language.IsRegular {u : List Bool | ∃ hu : u ∈ 𝒟.accepts, 1 ≤ rk (RD 𝒟.accepts R) hwf ⟨u, hu⟩}

/-! ## §6 Proposition `LevL.band_stmt` and corollary `LevL.min_stmt` (as in the written proof) -/

/-- **Proposition `LevL.band_stmt`** (proved in the written proof, after a correction adding to the states of the automaticity lemma (c) a flag
"whether a 1 has been seen among the digits of $L_2$"). Statement in the written proof: "Let $g \in \mathcal F_2(M)$ with no INF component
in $\Gamma(g)$. Then there is a $\prec$ that is automatic in base 2 with least-significant-digit alignment, irreflexive, transitive and well-founded, with
$g(x) \prec x$ for all $x > B$ for some $B$ (at every step), and $\mathrm{ht}(\prec) \le \omega\cdot(1 + e^*)$."

All assumptions: $M = 2^m$, `AllD2`, (F1) to (F4), no INF component. The order in the conclusion is `DescOrd` (base 2, least-significant-digit alignment,
deterministic, transitive, descent at every step), irreflexive and well-founded. Base 2 only. Remark on that correction: on the Lean route, (c) (the comparison
of $\nu_2$) uses `Q5ORD.rec_nu2_lt` (a machine checked by the kernel), so the missing flag in the literal machine in the written proof has no effect. What is newly needed
is only the machine for (d) ($\nu_2(L_1) < \mathrm{len}(L_2) + K$). -/
def band_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → ¬ HasINF g →
    ∃ R : ℕ → ℕ → Prop, DescOrd g R ∧ (∀ x, ¬ R x x) ∧
      ∃ hwf : WellFounded R, ht R hwf ≤ Ordinal.omega0 * ((1 + eStar g : ℕ) : Ordinal.{0})

/-- **Corollary `LevL.min_stmt`** (in the written proof, proved only for maps without INF components).
Statement in the written proof: "for $g \in \mathcal F_2(M)$ with no INF component and $e^* = 2$, $\mathrm{minht}(g) = \omega\cdot 3$ exactly."

**A narrowing relative to the originally intended statement (a correction of the statement)**.
* Before (the originally intended statement): the claim "for maps with $e^* = 2$, the minimal height of automatic well-founded orders is $\omega\cdot 3$", with
  the hypothesis "the presence of INF components is not assumed".
* After (this statement): "for maps **with no INF component** and $e^* = 2$, the minimal height is exactly $\omega\cdot 3$".
* Reason: the construction of the upper bound (the band order, proposition `LevL.band_stmt`) can be written only when there is no INF component. For maps with INF and
  $e^* = 2$, whether an admissible order exists and, if so, what its minimal height is remain open (the source also gave the general upper bound only as a proof
  sketch). The lower bound (theorem `LevL.thmL_stmt`, `thmL_stmt`) does not depend on the presence of INF. The hypotheses are split as "theorem `LevL.thmL_stmt`: the presence of INF
  components is not assumed / corollary `LevL.min_stmt` (equality): no INF component".

All assumptions: $M = 2^m$, `AllD2`, (F1) to (F4), no INF component, $e^* = 2$. The minimum is over all well-founded orders that are `DescOrd` (base 2,
least-significant-digit alignment, deterministic, transitive, descent at every step) (`IsMinHt`). -/
def min_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → ¬ HasINF g → eStar g = 2 →
    IsMinHt g (Ordinal.omega0 * 3)

/-- **The $e^* \ge 3$ part of corollary `LevL.min_stmt`**. Statement in the written proof: "for $e^* \ge 3$, $\omega\cdot 3 \le \mathrm{minht}(g) \le
\omega\cdot(1+e^*)$." The assumptions are those of `min_stmt` ($e^* \ge 3$ instead of $e^* = 2$; the absence of INF components is the same narrowing).
The existence of the minimum (well-ordering of the ordinals) is also put into the statement. -/
def min_ge3_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → ¬ HasINF g → 3 ≤ eStar g →
    ∃ α : Ordinal.{0}, IsMinHt g α ∧ Ordinal.omega0 * 3 ≤ α ∧
      α ≤ Ordinal.omega0 * ((1 + eStar g : ℕ) : Ordinal.{0})

/-! ## §7 The band order and proposition `LevL.t280_stmt` (as in the written proof) -/

/-- The data of the band order (as in the written proof; classes are read by the residue `x % M`): the band `bd`, whether of type E `isE`, the common denominator `Dn` and
the numerators `Num` of the periodic points ($\xi_s = \mathrm{Num}_s/D_n$), the weights `p` of type N, and the constant `K`. -/
structure BandData where
  M : ℕ
  bd : ℕ → ℕ
  isE : ℕ → Bool
  Dn : ℕ
  Num : ℕ → ℤ
  p : ℕ → ℕ
  K : ℕ

namespace BandData

variable (D : BandData)

/-- The fuel $\tau(y) := \nu_2(D_n y - \mathrm{Num}_{y \bmod M})$ ($\top$ if $y$ is a periodic point). -/
noncomputable def tau (y : ℕ) : ℕ∞ := nu2A D.Dn (D.Num (y % D.M)) y

/-- The type-N weight $W(x) := p_{x \bmod M}\,x$. -/
def W (x : ℕ) : ℕ := D.p (x % D.M) * x

/-- **The band order** (as in the written proof): $y \prec x$ if (O1) $\mathrm{bd}(y) < \mathrm{bd}(x)$, or the bands are equal and (O2) both are of type E,
$x$ is not a periodic point and $\tau(y) < \tau(x)$ (that $y$ is not a periodic point is included in $\tau(y) < \tau(x)$), or (O3) $y$ is of type E,
$x$ of type N and $\tau(y) < \mathrm{len}(W(x)) + K$ (that $y$ is not a periodic point is included), or (O4) both are of type N and $W(y) < W(x)$. -/
def rel (y x : ℕ) : Prop :=
  D.bd (y % D.M) < D.bd (x % D.M) ∨
    (D.bd (y % D.M) = D.bd (x % D.M) ∧
      ((D.isE (y % D.M) = true ∧ D.isE (x % D.M) = true ∧ D.tau y < D.tau x ∧ D.tau x ≠ ⊤) ∨
        (D.isE (y % D.M) = true ∧ D.isE (x % D.M) = false ∧
          D.tau y < ((R3.H2.bitLen (D.W x) + D.K : ℕ) : ℕ∞)) ∨
        (D.isE (y % D.M) = false ∧ D.isE (x % D.M) = false ∧ D.W y < D.W x)))

end BandData

/-- The $A$ of the map $g_{280}$ (as in the written proof): $A = (3,1,1,3,3,3,1,3)$. -/
def A280 (s : ℕ) : ℕ := [3, 1, 1, 3, 3, 3, 1, 3].getD s 1

/-- The $b$ of the map $g_{280}$: $b = (-4,7,2,-3,0,3,2,-3)$. -/
def b280 (s : ℕ) : ℤ := [-4, 7, 2, -3, 0, 3, 2, -3].getD s 0

/-- The branches $x \mapsto (A_s x + b_s)/2$ of the map $g_{280}$. -/
def br280 (s : Fin (2 ^ 3)) : Branch := ⟨A280 s, b280 s, 2⟩

/-- The data of the band order $\prec_{280}$ (as in the written proof): band 0 $= \{0,1,2,4,6\}$, band 1 $= \{5,7\}$, band 2 $= \{3\}$. The type-E classes are
3 and 5, $\xi_3 = 3$, $\xi_5 = -3$, $D_n = 1$. Weights $p_0 = 7$, $p_1 = 4$, $p_2 = 3$, $p_4 = 7$, $p_6 = 4$, $p_7 = 1$
(the weights of type-E classes are not used, so 0), $K = 4$. The relation is defined self-contained by (O1) to (O4)
(it was compared verbatim with the relation `ord` of a Walnut computation; the Walnut version is written with leading-digit alignment,
but as a relation it is the same set). -/
def band280 : BandData where
  M := 8
  bd := fun s => [0, 0, 0, 2, 0, 1, 0, 1].getD s 0
  isE := fun s => s = 3 || s = 5
  Dn := 1
  Num := fun s => if s = 3 then 3 else if s = 5 then -3 else 0
  p := fun s => [7, 4, 3, 0, 7, 0, 4, 1].getD s 0
  K := 4

/-- **Proposition `LevL.t280_stmt`** (proved in the written proof; the 13 Walnut computations are replaced by proofs by hand).
Statement in the written proof: "for the map $g_{280}$ with $M = 8$, $A = (3,1,1,3,3,3,1,3)$, $b = (-4,7,2,-3,0,3,2,-3)$,
the band order $\prec_{280}$ (weights $p_0 = 7, p_1 = 4, p_2 = 3, p_4 = 7, p_6 = 4, p_7 = 1$, $K = 4$) is automatic in base 2 with least-significant-digit
alignment, irreflexive, transitive and well-founded, $g_{280}(n) \prec_{280} n$ for all $n > 49$ but not for $n = 49$, and
$\mathrm{ht}(\prec_{280}) = \omega\cdot 3$. Hence $\mathrm{minht}(g_{280}) = \omega\cdot 3$ exactly."

The map is written, as in the example `exF_stmt`, as "there is an `FMap (2 ^ 3)` with branches `br280`" (the rest of the structure consists of proofs, so
the branches determine the map). The facts about the components (no INF component, $e^* = 2$) are also put into the conclusion (the table in the written proof). -/
def t280_stmt : Prop :=
  ∃ g : FMap (2 ^ 3), (∀ s, g.br s = some (br280 s)) ∧ AllD2 g ∧ ¬ HasINF g ∧ eStar g = 2 ∧
    DescOrd g band280.rel ∧ (∀ x, ¬ band280.rel x x) ∧
    (∀ n, 49 < n → band280.rel (g.step n) n) ∧ ¬ band280.rel (g.step 49) 49 ∧
    ∃ hwf : WellFounded band280.rel, ht band280.rel hwf = Ordinal.omega0 * 3 ∧
      IsMinHt g (Ordinal.omega0 * 3)

/-- The one-step relation $\{(g(x), x) : x > B\}$ (not necessarily transitive). -/
def stepRel {M : ℕ} (g : FMap M) (B : ℕ) (y x : ℕ) : Prop := B < x ∧ y = g.step x

/-- **Transitivity cannot be dropped** (optional; at the level of a proof sketch, not in the written proof): for the map $g_{280}$, $R := \{(g(x), x) : x > 49\}$
is automatic in base 2 with least-significant-digit alignment, well-founded, with $g(x) \mathrel R x$ at every step for $x > 49$, not transitive, and of height
at most $\omega$. **This statement alone does not show the other hypotheses of theorem `LevL.thmL_stmt` (`AllD2`, $e^* \ge 2$)**, so "dropping transitivity from the hypotheses
of theorem `LevL.thmL_stmt` makes the conclusion false ($e^*(g_{280}) = 2$)" is stated by the stronger form `transNeededFull_stmt`, which includes them.
 -/
def transNeeded_stmt : Prop :=
  ∃ g : FMap (2 ^ 3), (∀ s, g.br s = some (br280 s)) ∧
    R3.F34.l4_Rec 2 (stepRel g 49) ∧ (∀ x, 49 < x → stepRel g 49 (g.step x) x) ∧
    ¬ (∀ x y z, stepRel g 49 x y → stepRel g 49 y z → stepRel g 49 x z) ∧
    ∃ hwf : WellFounded (stepRel g 49), ht (stepRel g 49) hwf ≤ Ordinal.omega0

end Collatz.Buchi.R3.LevL
