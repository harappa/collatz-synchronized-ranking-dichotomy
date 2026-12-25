import CollatzProof.Buchi.AutoWFEven
import CollatzProof.Buchi.R3.F34.Order

/-!
# Statements of theorem `Y2U.y2u` and corollaries `Y2U.corU1`–`Y2U.corU3`

Source: theorem `Y2U.y2u` and its three corollaries in the written proof.

No proofs are given here (only the statements and the definitions they need).

Notation: `R y x` means `y ≺ x`. `T` is `Collatz.Buchi.T` (`LemmaB.lean`, `T 0 = 0`).
"Automatic in base `k`" means that there is a deterministic finite automaton `N` with finitely many states satisfying `RelRecognizedBy k R N` (least-significant-digit alignment, minimal padding, `Order.lean`).
The written proof's "`N_l` states" is `Fintype.card (τ l)`.
In the statements of the corollaries, "automatic" is written as `F34.l4_Rec k R` (existence with the state type in `Type`). The universe of the state type does not change the
mathematical content (a finite type is equivalent to `Fin (card)`).

Differences from the written proof (all on the stronger side or equivalent; nothing is weakened):
* The written proof's "$m \ge 1$, $R_1, \dots, R_m$" is written with a finite index type `ι` (`[Fintype ι]`). Since `ι` may be empty ($m = 0$),
  this is (trivially) stronger than the written proof. If $m \ge 1$, the hypothesis `k l ^ (card + 2) ≤ D` gives $D \ge 8$.
* The written proof's $\mathcal E_D \not\subseteq R_1 \cup \dots \cup R_m$ is written as `¬ ∀ y x, FirstLong D y x → ∃ l, RS l y x`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Y2U

open Collatz.Buchi

universe u

/-! ## Definitions -/

/-- The "pairs of first $D$-long points" $\mathcal E_D = \{(T^{j_0(x)}(x), x)\}$ of the paper: `y = T^j x`,
`T^j x ≥ D (x + 1)`, and every earlier point is less than `D (x + 1)` (`j = j_0(x)` is the least).
For `D = 0`, `j = 0` (`y = x`) is also included. If `D ≥ 1`, then `j ≥ 1`. -/
def FirstLong (D y x : ℕ) : Prop :=
  ∃ j, y = T^[j] x ∧ D * (x + 1) ≤ T^[j] x ∧ ∀ i, i < j → T^[i] x < D * (x + 1)

/-- $\mathrm{Exc}_C(z)$ of the paper: $T^i(z) \le C(z+1)$ for every $i$. -/
def Exc (C z : ℕ) : Prop := ∀ i, T^[i] z ≤ C * (z + 1)

/-- The hypotheses of the barrier (transitive, well-founded, descent at every step, no waiting). Used in the statements of the corollaries. -/
def Barrier (R : ℕ → ℕ → Prop) : Prop :=
  (∀ x y z, R x y → R y z → R x z) ∧ WellFounded R ∧ ∀ n, 2 < n → R (T n) n

/-! ## Theorem `Y2U.y2u` -/

/-- **Theorem `Y2U.y2u`** (proved). Statement in the written proof:
"Let $\prec$ be a relation on $\mathbb N$ that is transitive and well-founded, with $T(n) \prec n$ for every $n > 2$. Let $m \ge 1$,
bases $k_1, \dots, k_m \ge 2$ (arbitrary), and let $R_l$ be a relation recognized in base $k_l$ by an automaton with $N_l$ states, with $R_l \subseteq \prec$
(transitivity and well-foundedness of $R_l$ are not assumed). Let $D \in \mathbb N$ with $D \ge \max_l k_l^{N_l+2}$. Then
$\mathcal E_D \not\subseteq R_1 \cup \dots \cup R_m$."
All hypotheses: `≺` is transitive, well-founded, and descends at every step (`n > 2`, no waiting); `≺` is not assumed automatic. Each `RS l` is recognized in base `k l ≥ 2`
(a power of 2, odd, or even but not a power of 2, mixed freely) with least-significant-digit alignment **exactly** by `N l` (on minimally padded pair words, read from the lowest digit; other words
do not matter; as in the definition of automatic relations in the accompanying paper),
and `RS l ⊆ ≺`. `ι` is finite (possibly empty; see the remark above). -/
def y2u_stmt.{v} : Prop :=
  ∀ {ι : Type} [Fintype ι] {τ : ι → Type v} [∀ l, Fintype (τ l)] {k : ι → ℕ},
    (∀ l, 2 ≤ k l) →
    ∀ {RS : ι → ℕ → ℕ → Prop} {N : ∀ l, DFA (ℕ × ℕ) (τ l)},
      (∀ l, RelRecognizedBy (k l) (RS l) (N l)) →
    ∀ {R : ℕ → ℕ → Prop},
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → (∀ n, 2 < n → R (T n) n) →
      (∀ l y x, RS l y x → R y x) →
    ∀ D : ℕ, (∀ l, k l ^ (Fintype.card (τ l) + 2) ≤ D) →
      ¬ ∀ y x, FirstLong D y x → ∃ l, RS l y x

/-! ## Corollaries `Y2U.corU1`–`Y2U.corU3` (the one line $\mathcal E_D \subseteq \prec$ is added in the proofs) -/

/-- **Corollary `Y2U.corU1`** (proved). Statement in the written proof: "$\prec = R_1 \cup \dots \cup R_m$ ($R_l$ automatic in base $k_l$,
arbitrary bases) cannot be transitive, well-founded, and descending at every step at the same time." (This includes unions of 2-automatic and 3-automatic relations.)
The one line $\mathcal E_D \subseteq \prec$ added in the proof of the corollary works with the threshold `D ≥ 2` (for `D = 1` it fails at $(2, 1)$). -/
def corU1_stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] {k : ι → ℕ}, (∀ l, 2 ≤ k l) →
    ∀ {RS : ι → ℕ → ℕ → Prop}, (∀ l, R3.F34.l4_Rec (k l) (RS l)) →
    ∀ {R : ℕ → ℕ → Prop}, (∀ y x, R y x ↔ ∃ l, RS l y x) → ¬ Barrier R

/-- **Corollary `Y2U.corU2`** (proved). Statement in the written proof: "If for some $D'$,
$\{(y,x) \in \prec \mid y \ge D'(x+1)\} = F_{D'} \cap \bigcup_l R_l$ ($R_l$ automatic in arbitrary bases), then $\prec$ cannot be
transitive, well-founded, and descending at every step at the same time. The near part ($y < D'(x+1)$) may be any relation."
($F_{D'} = \{(y, x) \mid y \ge D'(x+1)\}$. The proof uses that $F_{D'} \cap R_l$ is automatic in every base:
`H1.rec_lin_lt` with `F34.l4_rec_not` and `F34.l4_rec_and`.) -/
def corU2_stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] {k : ι → ℕ}, (∀ l, 2 ≤ k l) →
    ∀ {RS : ι → ℕ → ℕ → Prop}, (∀ l, R3.F34.l4_Rec (k l) (RS l)) →
    ∀ {R : ℕ → ℕ → Prop} (D' : ℕ),
      (∀ y x, D' * (x + 1) ≤ y → (R y x ↔ ∃ l, RS l y x)) → ¬ Barrier R

/-- **Corollary `Y2U.corU3`** (proved). Statement in the written proof: "For a Boolean combination $\prec = \bigcup_i (A_i \cap B_i)$
($A_i$ 2-automatic, $B_i$ 3-automatic), if for each $i$, $A_i \cap F_{D'} \subseteq \prec$ or
$B_i \cap F_{D'} \subseteq \prec$, the same conclusion holds." ($D'$ is a single one common to all $i$.) -/
def corU3_stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] {A B : ι → ℕ → ℕ → Prop},
    (∀ i, R3.F34.l4_Rec 2 (A i)) → (∀ i, R3.F34.l4_Rec 3 (B i)) →
    ∀ {R : ℕ → ℕ → Prop} (D' : ℕ), (∀ y x, R y x ↔ ∃ i, A i y x ∧ B i y x) →
      (∀ i, (∀ y x, D' * (x + 1) ≤ y → A i y x → R y x) ∨
        (∀ y x, D' * (x + 1) ≤ y → B i y x → R y x)) →
      ¬ Barrier R

/-! ## Lemma `Y2U.y2strat_stmt` (statement only) -/

/-- The chain of the written proof: `y 0 = x`, and for `i < d`, `(y (i+1), y i) ∈ \mathcal U = \mathcal E_D \setminus \bigcup R_l`.
`FirstLong` determines `y (i+1)` uniquely from `y i`, so this is equivalent to the written proof's $\mathrm{dep}(x) \ge d$. -/
def UChain {ι : Type} (RS : ι → ℕ → ℕ → Prop) (D x d : ℕ) : Prop :=
  ∃ y : ℕ → ℕ, y 0 = x ∧
    ∀ i, i < d → FirstLong D (y (i + 1)) (y i) ∧ ¬ ∃ l, RS l (y (i + 1)) (y i)

/-- **Lemma `Y2U.y2strat_stmt`** (only the statement; it is not proved in Lean here). Statement in the written proof:
"Let $\prec$, $R_l$, $D$ be as in theorem `Y2U.y2u` ($R_l \subseteq \prec$, arbitrary bases), without assuming $\mathcal E_D \subseteq \bigcup R_l$.
… If for some $d_0$, $\mathrm{dep}(x) \le d_0$ for all $x$, then $\prec$ cannot be transitive, well-founded, and descending at every step
at the same time." Reformulation (equivalent): under the hypotheses of the barrier, $\sup_x \mathrm{dep}(x) = \infty$.
Here the latter form is used: for every `d0` there is an `x` with a chain of length `d0 + 1`.
The hypothesis `3 ≤ D` is not in the written proof, but the written proof has $m \ge 1$, which gives $D \ge 8$. If `ι` is empty, the conclusion holds unconditionally, so
this hypothesis is redundant (equivalent to the statement without it). It does not weaken the written proof. -/
def y2strat_stmt.{v} : Prop :=
  ∀ {ι : Type} [Fintype ι] {τ : ι → Type v} [∀ l, Fintype (τ l)] {k : ι → ℕ},
    (∀ l, 2 ≤ k l) →
    ∀ {RS : ι → ℕ → ℕ → Prop} {N : ∀ l, DFA (ℕ × ℕ) (τ l)},
      (∀ l, RelRecognizedBy (k l) (RS l) (N l)) →
    ∀ {R : ℕ → ℕ → Prop},
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → (∀ n, 2 < n → R (T n) n) →
      (∀ l y x, RS l y x → R y x) →
    ∀ D : ℕ, 3 ≤ D → (∀ l, k l ^ (Fintype.card (τ l) + 2) ≤ D) →
      ∀ d0 : ℕ, ∃ x, UChain RS D x (d0 + 1)

end Collatz.Buchi.R3.Y2U
