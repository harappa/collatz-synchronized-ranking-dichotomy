import CollatzProof.Buchi.Order

/-!
# Statements of `R3/H3`: proposition `H3.r6blk` and corollary `H3.r6bar` (and the component theorem `H3.r6g`)

Source: theorem `H3.r6g`, corollary `H3.r6bar`, and proposition `H3.r6blk` of the written proof.
No proofs are given here (they are in the implementation files).


Notation: `R y x` means `y ≺ x`. `T` is `Collatz.Buchi.T` (`LemmaB.lean`, `T 0 = 0`). Automatic means
`RelRecognizedBy` (least-significant-digit alignment, the shorter one padded with leading 0s; the definition of automatic relations in the accompanying paper).
Transitivity is `∀ x y z, R x y → R y z → R x z` and well-foundedness is `WellFounded R` (irreflexivity is not assumed). Descent at every step, no waiting.

Definition of λ (from the written proof): read the binary word from the least significant digit, with background 0. In Takahashi's 10-elimination (at each stage, the pairs "a 0 directly above a 1"
are removed simultaneously; the most significant 1 pairs with a background 0), let `p_r` be the number of pairs removed at stage `r`; `λ` is the conjugate of `p`
(`λ_i = #{r : p_r ≥ i}`). Partitions are represented as multisets of positive integers, `Multiset ℕ`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3

open Collatz.Buchi

universe u v

/-! ## λ (the soliton content) and the number of blocks -/

/-- The binary digits (from the least significant). `true` is 1. `0` is the empty word. -/
def bitsL (n : ℕ) : List Bool := (Nat.digits 2 n).map (fun d => decide (d = 1))

/-- One stage of 10-elimination: remove all pairs "a 0 directly above a 1" simultaneously (the pairs do not overlap, so they can be removed reading from the bottom).
Above the word there is background 0, so a 1 remaining at the top pairs with a background 0 and is removed (the case `[true]`).
The result is (the remaining word, the number of pairs removed). -/
def elimStep : List Bool → List Bool × ℕ
  | true :: false :: t => ((elimStep t).1, (elimStep t).2 + 1)
  | [true] => ([], 1)
  | b :: t => (b :: (elimStep t).1, (elimStep t).2)
  | [] => ([], 0)

/-- In one stage, the number of remaining 1s plus the number of removed pairs is the original number of 1s. -/
theorem elimStep_count (l : List Bool) :
    ((elimStep l).1.count true) + (elimStep l).2 = l.count true := by
  induction l using elimStep.induct with
  | case1 t ih => simp only [elimStep, List.count_cons]; simp; omega
  | case2 => simp [elimStep]
  | case3 b t _ _ ih => simp only [elimStep, List.count_cons]; omega
  | case4 => simp [elimStep]

/-- If there is a 1, at least one pair is removed in one stage. -/
theorem elimStep_pos (l : List Bool) (h : true ∈ l) : 0 < (elimStep l).2 := by
  induction l using elimStep.induct with
  | case1 t _ => simp [elimStep]
  | case2 => simp [elimStep]
  | case3 b t h1 h2 ih =>
    simp only [elimStep]
    apply ih
    rcases List.mem_cons.mp h with hb | ht
    · cases t with
      | nil => exact absurd rfl (h2 hb.symm)
      | cons c t' =>
        cases c with
        | false => exact absurd rfl (h1 t' hb.symm)
        | true => exact List.mem_cons_self
    · exact ht
  | case4 => simp at h

/-- The sequence `p_1, p_2, …` of the numbers of pairs removed at each stage (until no 1 remains). -/
def stages (l : List Bool) : List ℕ :=
  if true ∈ l then (elimStep l).2 :: stages (elimStep l).1 else []
termination_by l.count true
decreasing_by
  have h1 := elimStep_count l
  have h2 := elimStep_pos l (by assumption)
  omega

/-- `p(n)`: the number of pairs at each stage of 10-elimination of the binary word of `n`. -/
def pseq (n : ℕ) : List ℕ := stages (bitsL n)

/-- Conjugate: `λ_i = #{r : p_r ≥ i}` (`i = 1, …, max p`). -/
def conjP (p : List ℕ) : Multiset ℕ :=
  (((List.range (p.foldr max 0)).map
    (fun i => (p.filter (fun c => decide (i + 1 ≤ c))).length) : List ℕ) : Multiset ℕ)

/-- `λ(n)` (the soliton content). -/
def lam (n : ℕ) : Multiset ℕ := conjP (pseq n)

/-- The number of runs of 1s in a word (count the top 1 of each run, i.e. a 1 directly below a 0 or at the end of the word). -/
def runCount : List Bool → ℕ
  | [] => 0
  | [true] => 1
  | true :: false :: t => runCount t + 1
  | _ :: t => runCount t

/-- `b(n)`: the number of runs of 1s in the binary expansion of `n` (from the written proof). -/
def runs (n : ℕ) : ℕ := runCount (bitsL n)

/-- "$b(x) = p_1$" of the written proof: the number of runs is the number of pairs removed at the first stage. -/
theorem runCount_eq_elimStep (l : List Bool) : runCount l = (elimStep l).2 := by
  induction l using elimStep.induct <;> simp_all [elimStep, runCount]

/-! ## The class graph and G′ -/

/-- An edge of the class graph $G_\lambda(X_0)$: `x > X0` with `λ(x) = π` and `λ(T x) = π'`. -/
def lamEdge (X0 : ℕ) (π π' : Multiset ℕ) : Prop :=
  ∃ x, X0 < x ∧ lam x = π ∧ lam (T x) = π'

/-- A partition (all parts positive). -/
def IsPart (π : Multiset ℕ) : Prop := ∀ a ∈ π, 0 < a

/-- $S(X_0) = \{(\mu) : \mu \text{ odd}, B_\mu \le X_0\}$. -/
def inS (X0 : ℕ) (π : Multiset ℕ) : Prop :=
  ∃ μ, π = {μ} ∧ Odd μ ∧ 2 ^ μ - 1 ≤ X0

/-- $C(X_0)$: the partitions with an odd part, minus $S(X_0)$. -/
def inC (X0 : ℕ) (π : Multiset ℕ) : Prop :=
  IsPart π ∧ (∃ a ∈ π, Odd a) ∧ ¬ inS X0 π

/-! ## Claims -/

/-- **Theorem `H3.r6g`** (from the written proof; a component of corollary `H3.r6bar`):
"Let $X_0 \ge 1$ be arbitrary. All of $C(X_0)$ lies in one strongly connected component of $G_\lambda(X_0)$ (G′($X_0$))."
Lying in one strongly connected component is written as: any two classes of $C(X_0)$ are reachable from each other by the reflexive transitive closure of the edges (equivalent).
It is false for $X_0 = 0$ (the class $(1)$ is a one-point component), so $1 \le X_0$ is added (as in the written proof). -/
def r6g_stmt : Prop :=
  ∀ X0 : ℕ, 1 ≤ X0 → ∀ π π' : Multiset ℕ, inC X0 π → inC X0 π' →
    Relation.ReflTransGen (lamEdge X0) π π'

/-- **Corollary `H3.r6bar`** (from the written proof; a barrier for the bases $2^e$, unconditional):
"Let $e \ge 1$ and $X_0 \in \mathbb N$. Let $\prec_2$ be $2^e$-automatic (least-significant-digit alignment), transitive, and well-founded, and let $F$ be
any function on partitions (with values in a partially ordered set). Then it is not the case that for every $x > X_0$, '$F(\lambda(Tx)) < F(\lambda(x))$' or
'$F(\lambda(Tx)) = F(\lambda(x))$ and $Tx \prec_2 x$'."
`F` is a function on all of `Multiset ℕ` (a function on partitions extends, and the values of `λ` are partitions, so this is equivalent).
`F` is required to be neither automatic nor well-founded. -/
def r6bar_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {P : Type v} [PartialOrder P] (F : Multiset ℕ → P) (X0 : ℕ),
        ¬ ∀ x, X0 < x →
          (F (lam (T x)) < F (lam x) ∨ (F (lam (T x)) = F (lam x) ∧ R (T x) x))

/-- Corollary `H3.r6bar` derived from theorem `H3.r6g` (an intermediate statement; the written proof's proof of `H3.r6bar` is the one with
G′ supplied by theorem `H3.r6g`). -/
def r6bar_of_r6g_stmt : Prop := r6g_stmt → r6bar_stmt.{u, v}

/-- **Proposition `H3.r6blk`** (from the written proof; the first component through the number of blocks, every base):
"$k \ge 2$ (every base), $X_0 \in \mathbb N$. $\prec$ is $k$-automatic, transitive, and well-founded. $F : \mathbb N_{\ge 1} \to$
(a partially ordered set) is any function. Then it is not the case that for every $x > X_0$, '$F(b(Tx)) < F(b(x))$' or
'$F(b(Tx)) = F(b(x))$ and $Tx \prec x$'."
Automatic means least-significant-digit alignment (adjustment (needed): the written proof's statement does not specify the alignment; least-significant-digit alignment is
the type of `autoWF_X0_all`). `F` is a function on all of `ℕ` (equivalent, since `b(x) ≥ 1` and `b(T x) ≥ 1` for `x ≥ 1`).
"Every base" means both bases that are not powers of 2 and bases $2^e$ (since `autoWF_X0_all` holds for every $k \ge 2$). -/
def r6blk_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {P : Type v} [PartialOrder P] (F : ℕ → P) (X0 : ℕ),
        ¬ ∀ x, X0 < x →
          (F (runs (T x)) < F (runs x) ∨ (F (runs (T x)) = F (runs x) ∧ R (T x) x))

/-! ## Component: proposition `H3.lexpre` (corollary `H3.r6bar` uses only its special case with 3 values) -/

/-- The lexicographic product of the preorders `pre j` (`pre j y x` means $y \preceq_j x$):
$y \prec x :\iff \exists i\,[(\forall j < i:\ y \equiv_j x) \wedge y \prec_i x]$.
$\equiv_j$ is $\preceq_j$ in both directions, and $\prec_i$ is the strict part ($y \preceq_i x$ and $x \not\preceq_i y$). -/
def lexProd {m : ℕ} (pre : Fin m → ℕ → ℕ → Prop) (y x : ℕ) : Prop :=
  ∃ i : Fin m, (∀ j : Fin m, j < i → pre j y x ∧ pre j x y) ∧ (pre i y x ∧ ¬ pre i x y)

/-- (1), (2), and the first half of (3) of **proposition `H3.lexpre`** of the written proof:
"Base $k \ge 2$, least-significant-digit alignment. $\preceq_1, \dots, \preceq_m$ are $k$-automatic preorders. (1) The product $\prec$ is $k$-automatic, transitive, and
irreflexive. (2) If every $\prec_j$ is well-founded, so is $\prec$. (3) If every $\prec_j$ is well-founded, then for no $X_0$ does
'$T(n) \prec n$ for every $n \ge X_0$' hold."
The second half of (3) (the form without well-foundedness: `cor2sharp_stmt` for bases that are not powers of 2; conditional on an outside result for bases $2^e$) is not written. -/
def lexpre_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ {m : ℕ} (pre : Fin m → ℕ → ℕ → Prop),
    (∀ j, ∃ (σ : Type u) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ), RelRecognizedBy k (pre j) N) →
    (∀ j x, pre j x x) → (∀ j x y z, pre j x y → pre j y z → pre j x z) →
    ((∃ (σ : Type u) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ), RelRecognizedBy k (lexProd pre) N) ∧
      (∀ x y z, lexProd pre x y → lexProd pre y z → lexProd pre x z) ∧
      (∀ x, ¬ lexProd pre x x)) ∧
    ((∀ j, WellFounded (fun y x => pre j y x ∧ ¬ pre j x y)) →
      WellFounded (lexProd pre) ∧ ∀ X0 : ℕ, ¬ ∀ n, X0 ≤ n → lexProd pre (T n) n)

/-! ## Calibration of the definitions (known values, and small values of the lemma `fM_eq`; `simp` unfolds the stages, and the conjugate is computed by `decide`) -/

example : pseq 7 = [1, 1, 1] ∧ lam 7 = {3} := by
  have h : pseq 7 = [1, 1, 1] := by simp [pseq, bitsL, stages, elimStep]
  exact ⟨h, by rw [lam, h]; decide⟩
example : pseq 11 = [2, 1] ∧ lam 11 = {2, 1} := by
  have h : pseq 11 = [2, 1] := by simp [pseq, bitsL, stages, elimStep]
  exact ⟨h, by rw [lam, h]; decide⟩
example : lam 9 = {1, 1} := by
  have h : pseq 9 = [2] := by simp [pseq, bitsL, stages, elimStep]
  rw [lam, h]; decide
example : lam 14 = {3} := by
  have h : pseq 14 = [1, 1, 1] := by simp [pseq, bitsL, stages, elimStep]
  rw [lam, h]; decide
example : lam 21 = {1, 1, 1} := by
  have h : pseq 21 = [3] := by simp [pseq, bitsL, stages, elimStep]
  rw [lam, h]; decide
example : lam 3 = {2} ∧ lam 4 = {1} ∧ lam 5 = {1, 1} ∧ lam 10 = {1, 1} ∧ lam 15 = {4} := by
  have h3 : pseq 3 = [1, 1] := by simp [pseq, bitsL, stages, elimStep]
  have h4 : pseq 4 = [1] := by simp [pseq, bitsL, stages, elimStep]
  have h5 : pseq 5 = [2] := by simp [pseq, bitsL, stages, elimStep]
  have h10 : pseq 10 = [2] := by simp [pseq, bitsL, stages, elimStep]
  have h15 : pseq 15 = [1, 1, 1, 1] := by simp [pseq, bitsL, stages, elimStep]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [lam, h3, h4, h5, h10, h15] <;> decide
/-- $\lambda(3B_\mu) = (\mu - 2, 1, 1)$ of the lemma `fM_eq` for $\mu = 5$: $3 \cdot 31 = 93$. -/
example : lam 93 = {3, 1, 1} := by
  have h : pseq 93 = [3, 1, 1] := by simp [pseq, bitsL, stages, elimStep]
  rw [lam, h]; decide
example : runs 11 = 2 ∧ runs 21 = 3 ∧ runs 15 = 1 ∧ runs 0 = 0 ∧ runs 9 = 2 := by decide

/-- The hypotheses can be satisfied simultaneously (the empty relation is automatic, transitive, and well-founded in every base). Then `H3.r6blk` and `H3.r6bar` are
meaningful claims: "$F \circ b$ ($F \circ \lambda$) does not strictly decrease at every step". -/
example (k : ℕ) : RelRecognizedBy k (fun _ _ => False) (⟨fun _ _ => (), (), ∅⟩ : DFA (ℕ × ℕ) Unit) ∧
    (∀ x y z : ℕ, (fun _ _ => False) x y → (fun _ _ => False) y z → (fun _ _ : ℕ => False) x z) ∧
    WellFounded (fun _ _ : ℕ => False) := by
  refine ⟨fun y x => ?_, fun _ _ _ h _ => h, ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩⟩
  simp [DFA.mem_accepts]

end Collatz.Buchi.R3.H3
