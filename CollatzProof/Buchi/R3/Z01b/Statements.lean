/-
Statements of proposition `Z01b.fin`, lemma `Z01b.res`, proposition `Z01b.pw`, proposition `Z01b.dec`, lemma `Z01b.mp`, and theorem `Z01b.pw3_*`.
The synchronization theorem is only a proof sketch in the written proof (no complete proof was written), so it is not included here.

Source: the setting, proposition `Z01b.fin`, lemma `Z01b.res`, proposition `Z01b.pw`, proposition `Z01b.dec`, lemma `Z01b.mp`, and theorem `Z01b.pw3_*` of the written proof.
Of the adjustments needed after checking (2621 transducers without values, the stage number $j = 2$, a remark on proposition `Z01b.fin`,
$3 \mid b$ in the balance condition), those affecting these statements are the two for `Z01b.pw3_*` (the term in `pw3_counts_stmt`, and `IsStage … 2` in
`pw3_stage_shape_stmt`). The remark on `Z01b.fin` ("neither well-founded nor automatic") and the balance condition are outside these statements.

No proofs are given here (only the statements and the definitions they need).

Reuse of existing definitions (not redefined):
* Transducers, separators, $F$, condition (C), descent at every step, (L), occurrence of values: `LTrans`, `RunVal`,
  `F`, `lam`, `DMle`, `CondC`, `DescEvery`, `LenFirst`, `Occurs`, `Trans'`, `RunsUnbounded` of `Collatz.Buchi.R3.Z01`. The reading direction is always
  from the least significant digit (`msb = false`, `wordOf false n = Nat.bits n`).
* $T$: `Collatz.Buchi.T` (`LemmaB.lean`).
* Automaticity in base 2: `Collatz.Buchi.RelRecognizedBy 2` (`Order.lean`, minimal padding by `encPair`, least-significant-digit alignment).
  The corollary on $X_0$ in the accompanying paper is `Collatz.Buchi.autoWF_X0_all` (`AutoWFWindow.lean`).
* The multiset order: `Multiset.IsDershowitzMannaLT` of Mathlib (`DMle` of `R3/Z01` is its `≤`).

**Correspondence with the paper (equivalent rewrites, and places where the statements are strengthened)**:
1. The order $\lhd$ on values (a strict partial order) is, as in `R3/Z01`, the `<` of an arbitrary `Preorder` on `RunVal Γ`.
2. Lemma `Z01b.res`: the paper has "$U \subseteq V$ is upward closed". Here only upward closure within $V$ is imposed (`UpClosed V U`: if $x \in U$,
   $y \in V$, $x \lhd y$, then $y \in U$); neither $U \subseteq V$ nor that the support of $N$ lies in $V$ is imposed (only that the support of $M$
   lies in $V$). In (b), "maximal elements of $V \setminus U$" is widened to "not below any element of $V \setminus U$ (`¬ v < w`)"
   ($v \in V$ and $v \notin U$ are not imposed). In each case the paper's proof goes through in one step (the strengthening direction). However, Mathlib's
   `IsDershowitzMannaLT` is a form in which $X, Y, Z$ may intersect, so one step transferring to the Huet–Oppen form of the paper (taking a
   maximal element among the elements of $Z$ above $y$) is needed.
3. Proposition `Z01b.pw`: the paper has $U = U_{j-1}$ and $v \in V_j$ at stage $j$. Here: any upward-closed $U$, and $v$ not below any element of $V\setminus U$
   (the strengthening direction). The paper's stage form follows from `layers_stmt` ($U_i$ is upward closed, and the elements of $V_j$ are maximal in $V \setminus U_{j-1}$)
   together with this.
4. Proposition `Z01b.dec`: the paper's "(A) is a regular language, and whether it is infinite can be determined" and "$(\mathrm B_v)$ is the set of positive values of an automaton with integer weights, and
   whether it is infinite can be determined" are written as the representation claim `RepZ` (the set of words accepted by a deterministic finite automaton `ZAut` with integer weights and with positive weight sum
   is exactly the set of words, from the least significant digit, of the elements of the set). (A) is the case of weights 0 and final weights 1. "Can be determined" is given by the fact that the criterion of lemma `Z01b.mp`
   is a condition on finite automata (the computability of a procedure is not part of the statement; in this respect it is weaker than the paper).
   **`dec_stmt` is weaker than the paper in two further respects** (adjustment needed after an independent check of the statement): `RepZ` only says "represented exactly as the positive set of some weighted machine",
   and does not include that (A) in (a) is regular (a machine with weights 0 and final weights 1), nor that the weights of the machine in (b)
   are exactly $c_v(Tm) - c_v(m)$ (a set where weights are positive is not regular in general). The form in the strength of the paper is
   `dec_full_stmt` (`RepReg`, `RepB`) in `Z01b/DecFull.lean`, and `dec_stmt` is its corollary (`dec_of_dec_full`). For checking infiniteness
   (downstream), `RepZ` suffices, so the core `F48core_stmt` keeps `dec_stmt`.
5. Lemma `Z01b.mp`: the form with final weights `fin`. The paper's (ii)
   "$\mathrm{best}(\text{start}\to s) + \mathrm{best}(s\to\text{accept}) > 0$" is written as "there are a word $x$ from the start to $s$ and a
   word $z$ from $s$ to acceptance whose weight sum (including the final weight) is positive" ($\mathrm{best}$ is the supremum of path weights, which under the first half of (ii)
   is finite and attained, so this is equivalent). The alphabet is finite (`Fintype α`; for an infinite alphabet, ⇒ is false).
6. Proposition `Z01b.fin`: the paper's "$\prec_0$ is automatic in base 2, transitive, and well-founded" as it is. (L) is not imposed on the order of values (it is not used).
   "Runs are bounded ($V$ is finite)" is stated explicitly. The state type `τ` is in `Type` (finite machines in any universe can be
   moved to `Fin` by `DFA.reindex`, so the range is the same).
7. Theorem `Z01b.pw3_*`: one counted letter (`Γ = Unit`). `pw3_close_stmt` is "for every transducer with at most 3 states" (`Fintype.card Q ≤ 3`,
   arbitrary start state), item 3 of the theorem in the paper (and the conclusion of item 1). `pw3_counts_stmt`, `pw3_stage_shape_stmt`, `pw3_split_stmt` are
   the counts and breakdowns in the paper's way of counting (start state 0, all $\delta, o$ including unreachable states, `Code q`), with the adjustments found in checking
   (2621 without values, stage $j = 2$). The order on values in the counting claims is the length order `lenPre` (since there is one counted letter, an order on values satisfying (L)
   agrees with it on the values that occur).
8. Bundling: `F48core_stmt` (the core, excluding counts, stage shapes, and breakdowns) and `F48_stmt` (the whole).
   Only `F48core_stmt` is closed in Lean (`F48_stmt` is a statement only).
9. $F(0) = \emptyset$ follows automatically from the definitions (`Nat.bits 0 = []`; the paper does not define the case $n = 0$). This is consistent with
   the convention adopted for $n = 0$.
-/
import CollatzProof.Buchi.R3.Z01.Statements
import CollatzProof.Buchi.Order

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v w

/-! ## Setting: boundedness of runs, boundedness of counts, the remaining case, stages -/

section Setting
variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

/-- "Run lengths are bounded" in the setting of the written proof (reading from the least significant digit). The same as `¬ RunsUnbounded M false`. -/
def RunsBounded (M : LTrans Q Γ) : Prop := ∃ L : ℕ, ∀ n, lam M false n ≤ L

/-- The number $c_v(n)$ of separators of value `v` is bounded. -/
def CountBdd (M : LTrans Q Γ) (v : RunVal Γ) : Prop := ∃ B : ℕ, ∀ n, (F M false n).count v ≤ B

/-- "The bounded case" in the setting of the written proof: the numbers of all values are bounded. -/
def AllBdd (M : LTrans Q Γ) : Prop := ∀ v : RunVal Γ, CountBdd M v

/-- The set $V$ of values in the setting of the written proof (the values that occur). -/
def Vals (M : LTrans Q Γ) : Set (RunVal Γ) := {v | Occurs M false v}

/-- "The numbers of the maximal values of $V$ are all bounded" in the setting of the written proof. -/
def MaxBdd [Preorder (RunVal Γ)] (M : LTrans Q Γ) : Prop :=
  ∀ v, v ∈ Vals M → (∀ w, w ∈ Vals M → ¬ v < w) → CountBdd M v

/-- The remaining case in the setting of the written proof: runs are bounded and the numbers of the maximal values are all bounded. -/
def Remaining [Preorder (RunVal Γ)] (M : LTrans Q Γ) : Prop := RunsBounded M ∧ MaxBdd M

/-- The upward-closed sets $U_i$ of the stages in the written proof: $U_0 = \emptyset$, $U_{i+1} = U_i \cup (\text{maximal elements of } V \setminus U_i)$. -/
def layerU [Preorder (RunVal Γ)] (M : LTrans Q Γ) : ℕ → Set (RunVal Γ)
  | 0 => ∅
  | i + 1 => layerU M i ∪
      {x | x ∈ Vals M ∧ x ∉ layerU M i ∧ ∀ y, y ∈ Vals M → y ∉ layerU M i → ¬ x < y}

/-- $V_j = U_j \setminus U_{j-1}$ ($j \ge 1$) in the written proof. -/
def layerV [Preorder (RunVal Γ)] (M : LTrans Q Γ) (j : ℕ) : Set (RunVal Γ) :=
  layerU M j \ layerU M (j - 1)

/-- "Stage $j$" in the written proof: $j \ge 1$, the numbers of all values of $U_{j-1}$ are bounded, and the number of some value of $V_j$ is unbounded
($j$ is then automatically the first index with this property: if $i < j$, then $V_i \subseteq U_{j-1}$). -/
def IsStage [Preorder (RunVal Γ)] (M : LTrans Q Γ) (j : ℕ) : Prop :=
  1 ≤ j ∧ (∀ x, x ∈ layerU M (j - 1) → CountBdd M x) ∧ ∃ x, x ∈ layerV M j ∧ ¬ CountBdd M x

end Setting

/-! ## Lemma `Z01b.res` and proposition `Z01b.pw` -/

section Res
variable {α : Type w}

/-- Upward closure within `V`: if $x \in U$, $y \in V$, and $x \lhd y$, then $y \in U$. -/
def UpClosed [Preorder α] (V U : Set α) : Prop := ∀ x, x ∈ U → ∀ y, y ∈ V → x < y → y ∈ U

open Classical in
/-- The restriction $N\vert_U$ of a multiset to $U$. -/
noncomputable def restr (U : Set α) (N : Multiset α) : Multiset α := N.filter (fun x => x ∈ U)

end Res

/-- **Lemma `Z01b.res`** (proved). $\lhd$ is only a strict partial order (the `<` of a `Preorder`).
(a) If $N \le_{\mathrm{mul}} M$, then $N\vert_U \le_{\mathrm{mul}} M\vert_U$. (b) If moreover $N\vert_U = M\vert_U$, then
$N(v) \le M(v)$ for every $v$ not below any element of $V\setminus U$. Hypotheses: $U$ is upward closed within $V$, and the support of $M$ lies in $V$.
(Generalized in the stronger direction than the written proof; remark 2 at the beginning.) -/
def res_stmt.{w₁} : Prop :=
  ∀ {α : Type w₁} [Preorder α] [DecidableEq α] (V U : Set α) (N M : Multiset α),
    UpClosed V U → (∀ x, x ∈ M → x ∈ V) → DMle N M →
      DMle (restr U N) (restr U M) ∧
      (restr U N = restr U M → ∀ v, (∀ y, y ∈ V → y ∉ U → ¬ v < y) → N.count v ≤ M.count v)

section PW
variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

/-- (A) in the written proof: $\{m \ge 1 : \Phi(Tm) \not\le_{\mathrm{mul}} \Phi(m)\}$, $\Phi = F\vert_U$. -/
def setA [Preorder (RunVal Γ)] (M : LTrans Q Γ) (U : Set (RunVal Γ)) : Set ℕ :=
  {m | 1 ≤ m ∧ ¬ DMle (restr U (F M false (T m))) (restr U (F M false m))}

/-- $(\mathrm B_v)$ in the written proof: $\{m \ge 1 : \Phi(Tm) = \Phi(m),\ c_v(Tm) > c_v(m)\}$. -/
def setB (M : LTrans Q Γ) (U : Set (RunVal Γ)) (v : RunVal Γ) : Set ℕ :=
  {m | 1 ≤ m ∧ restr U (F M false (T m)) = restr U (F M false m) ∧
    (F M false m).count v < (F M false (T m)).count v}

end PW

/-- **Proposition `Z01b.pw`** (proved). If (A) or $(\mathrm B_v)$ is infinite, then for every $X_0$ there is $m > X_0$ with
$F(Tm) \not\le_{\mathrm{mul}} F(m)$, and for no relation $\prec$ satisfying (C) does $T(n) \prec n$ hold for all $n > X_0$.
Transitivity, well-foundedness, automaticity, and the tie-breaking are not used (only (C) is imposed on $\prec$).
Finiteness of the number of states and of the alphabet is not imposed either. The written proof's $U = U_{j-1}$, $v \in V_j$ is widened to any upward-closed $U$ and any $v$ not below any
element of $V \setminus U$ (remark 3 at the beginning). -/
def pw_stmt.{w₁, w₂} : Prop :=
  ∀ {Q : Type w₁} {Γ : Type w₂} [DecidableEq Γ] (M : LTrans Q Γ) [Preorder (RunVal Γ)]
    (U : Set (RunVal Γ)) (v : RunVal Γ),
    UpClosed (Vals M) U → (∀ y, y ∈ Vals M → y ∉ U → ¬ v < y) →
    ((setA M U).Infinite ∨ (setB M U v).Infinite) →
      (∀ X0 : ℕ, ∃ m, X0 < m ∧ ¬ DMle (F M false (T m)) (F M false m)) ∧
      ∀ R : ℕ → ℕ → Prop, CondC M false R → ∀ X0 : ℕ, ¬ DescEvery R X0

/-- Properties of the stages in the written proof (not written in the written proof): $U_i$ is upward closed within $V$, and the elements of $V_{i+1}$ are
not below any element of $V \setminus U_i$. The written proof's form of proposition `Z01b.pw` ($U = U_{j-1}$, $v \in V_j$) follows from this and `pw_stmt`. -/
def layers_stmt.{w₁, w₂} : Prop :=
  ∀ {Q : Type w₁} {Γ : Type w₂} [DecidableEq Γ] (M : LTrans Q Γ) [Preorder (RunVal Γ)] (i : ℕ),
    UpClosed (Vals M) (layerU M i) ∧
    ∀ x, x ∈ layerV M (i + 1) → ∀ y, y ∈ Vals M → y ∉ layerU M i → ¬ x < y

/-! ## Lemma `Z01b.mp` and proposition `Z01b.dec` -/

/-- A deterministic finite automaton with integer weights (as in the written proof): transition `step`, transition weights `wt`, final weights `fin`, acceptance `acc`. -/
structure ZAut (α : Type u) (σ : Type v) where
  start : σ
  step : σ → α → σ
  wt : σ → α → ℤ
  fin : σ → ℤ
  acc : σ → Prop

namespace ZAut

variable {α : Type u} {σ : Type v} (A : ZAut α σ)

/-- The state after reading a word. -/
def runFrom : σ → List α → σ
  | s, [] => s
  | s, a :: w => runFrom (A.step s a) w

/-- The sum of transition weights while reading a word. -/
def wsum : σ → List α → ℤ
  | _, [] => 0
  | s, a :: w => A.wt s a + wsum (A.step s a) w

/-- The weight of a word (the sum of transition weights plus the final weight of the state reached). -/
def total (w : List α) : ℤ := A.wsum A.start w + A.fin (A.runFrom A.start w)

/-- $P$ in the written proof: the words that are accepted and have positive weight sum. -/
def Pos : Set (List α) := {w | A.acc (A.runFrom A.start w) ∧ 0 < A.total w}

/-- "Useful": reachable from the start and able to reach acceptance. -/
def Useful (s : σ) : Prop := (∃ x, A.runFrom A.start x = s) ∧ ∃ z, A.acc (A.runFrom s z)

end ZAut

/-- **Lemma `Z01b.mp`** (proved; the form with final weights). $P$ is infinite
$\iff$ (i) there is a cycle $y$ (a nonempty word returning to $s$) through a useful state $s$ with positive weight, or (ii) all cycles through useful states
have weight $\le 0$, and there are a useful state $s$ on a cycle $y$ of weight 0, a word $x$ from the start to $s$, and a word $z$ from $s$ to acceptance
such that the sum of the weights of $x$ and $z$ (including the final weight) is positive (remark 5 at the beginning). -/
def mp_stmt.{w₁, w₂} : Prop :=
  ∀ {α : Type w₁} {σ : Type w₂} [Fintype α] [Fintype σ] (A : ZAut α σ),
    A.Pos.Infinite ↔
      ((∃ s y, A.Useful s ∧ y ≠ [] ∧ A.runFrom s y = s ∧ 0 < A.wsum s y) ∨
       ((∀ s y, A.Useful s → y ≠ [] → A.runFrom s y = s → A.wsum s y ≤ 0) ∧
        ∃ s y x z, A.Useful s ∧ y ≠ [] ∧ A.runFrom s y = s ∧ A.wsum s y = 0 ∧
          A.runFrom A.start x = s ∧ A.acc (A.runFrom s z) ∧
          0 < A.wsum A.start x + A.wsum s z + A.fin (A.runFrom s z)))

/-- A set $S \subseteq \mathbb N_{\ge 1}$ is represented exactly by $P$ of some deterministic finite automaton with integer weights (reading from the least significant digit):
$m \in S \iff m \ge 1$ and `Nat.bits m` $\in P$, and moreover every word of $P$ is the word of some $m \ge 1$.
(Then $S$ is infinite $\iff$ $P$ is infinite, which is determined by the condition of lemma `Z01b.mp`.) -/
def RepZ (S : Set ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (A : ZAut Bool σ),
    (∀ m, m ∈ S ↔ 1 ≤ m ∧ Nat.bits m ∈ A.Pos) ∧ ∀ w, w ∈ A.Pos → ∃ m, 1 ≤ m ∧ Nat.bits m = w

/-- **Proposition `Z01b.dec`** (proved). If the number of states is finite, runs are bounded, and the numbers of all values of $U$
are bounded, then (a) (A) is `RepZ`, and (b) for every value $v$, $(\mathrm B_v)$ is `RepZ`. Whether they are infinite is determined by lemma `Z01b.mp`.
**Weaker than the written proof** (remark 4 at the beginning; adjustment needed after an independent check of the statement): besides computability, the written proof's "(A) is a regular language (a machine with weights 0 and final weights 1)"
and "the weights of the machine of $(\mathrm B_v)$ are $c_v(Tm) - c_v(m)$" are not part of the statement (only representability by some weighted machine).
The form in the strength of the written proof is `dec_full_stmt` in `DecFull.lean`. The written proof states it for $U = U_{j-1}$, $v \in V_j$; here $U$ and $v$ are arbitrary (upward closure is not used either). -/
def dec_stmt.{w₁, w₂} : Prop :=
  ∀ {Q : Type w₁} {Γ : Type w₂} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ) [Preorder (RunVal Γ)]
    (U : Set (RunVal Γ)), RunsBounded M → (∀ x, x ∈ U → CountBdd M x) →
      RepZ (setA M U) ∧ ∀ v : RunVal Γ, RepZ (setB M U v)

/-! ## Proposition `Z01b.fin` -/

/-- The lexicographic relation of the written proof: $n' \prec n :\iff F(n') <_{\mathrm{mul}} F(n)$, or $F(n') = F(n)$ and $n' \prec_0 n$. -/
def lexRel {Q : Type u} {Γ : Type v} [DecidableEq Γ] [Preorder (RunVal Γ)] (M : LTrans Q Γ)
    (R0 : ℕ → ℕ → Prop) : ℕ → ℕ → Prop :=
  fun n' n => Multiset.IsDershowitzMannaLT (F M false n') (F M false n) ∨
    (F M false n' = F M false n ∧ R0 n' n)

/-- **Proposition `Z01b.fin`** (proved; the written proof uses the corollary on $X_0$, i.e. `autoWF_X0_all`, as a black box. In Lean it is not a hypothesis:
`autoWF_X0_all` (standard three axioms) is used. Conversely, `fin_stmt` gives the corollary on $X_0$ in base 2).
Assume finitely many states, reading from the least significant digit, bounded runs ($V$ finite), and all numbers of values bounded.
Let $\prec_0$ be a relation on $\mathbb N$ that is automatic in base 2
(`RelRecognizedBy 2`, least-significant-digit alignment), transitive, and well-founded, and let $\prec$ be `lexRel`.
Then there is no $X_0$ such that $T(n) \prec n$ for all $n > X_0$. The order on values is an arbitrary strict partial order ((L) is not imposed). -/
def fin_stmt.{w₁, w₂} : Prop :=
  ∀ {Q : Type w₁} {Γ : Type w₂} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ) [Preorder (RunVal Γ)],
    RunsBounded M → AllBdd M →
    ∀ (τ : Type) [Fintype τ] (N : DFA (ℕ × ℕ) τ) (R0 : ℕ → ℕ → Prop),
      RelRecognizedBy 2 R0 N → Trans' R0 → WellFounded R0 →
      ∀ X0 : ℕ, ¬ DescEvery (lexRel M R0) X0

/-! ## Theorem `Z01b.pw3_*` (one counted letter, at most 3 states) -/

/-- The order by separator length (the order on values for one counted letter: $(\gamma,\ell) \lhd (\gamma',\ell') \iff \ell < \ell'$). -/
@[reducible] def lenPre (Γ : Type v) : Preorder (RunVal Γ) := Preorder.lift RunVal.len

/-- Codes of transducers in the written proof's way of counting: states `Fin (q+1)` (start state 0), transitions $\delta$, and whether the output is a counted letter
(`true` is $\gamma$, `false` is $\square$). All of them, including unreachable states and isomorphic duplicates. -/
abbrev Code (q : ℕ) : Type := (Fin (q + 1) → Bool → Fin (q + 1)) × (Fin (q + 1) → Bool → Bool)

/-- The transducer of a code. -/
def Code.toL {q : ℕ} (c : Code q) : LTrans (Fin (q + 1)) Unit where
  start := 0
  step := c.1
  out := fun s b => if c.2 s b then some () else none

/-- The value of a separator of length `l` (one counted letter). -/
def val1 (l : ℕ) : RunVal Unit := RunVal.mk () l

/-- No values ($F \equiv \emptyset$; the class of the 2621 transducers without values). -/
def NoVals {Q : Type u} {Γ : Type v} [DecidableEq Γ] (M : LTrans Q Γ) : Prop := ∀ n, F M false n = 0

/-- **Item 3 of theorem `Z01b.pw3_*` (and the conclusion of item 1)** (proved by a finite check on the computer).
One counted letter, at most 3 states (any finite state type, arbitrary start state), transducers reading from the least significant digit, and the order on values is any strict partial order satisfying (L)
(with one letter, it agrees with the length order on the values that occur). In the remaining case:
* if some value is unbounded (the case with a stage), then for every relation $\prec$ satisfying (C) there is no descent at every step (transitivity, well-foundedness, automaticity,
  and the tie-breaking are not used).
* if the numbers of all values are bounded (the bounded case, including the case without values), then the lexicographic relation `lexRel` that breaks ties by a $\prec_0$ automatic in base 2, transitive, and well-founded
  has no descent at every step (the case of proposition `Z01b.fin`).
In the Lean proof, the branch with a stage does not check the infiniteness of (A) and $(\mathrm B_1)$ by `Z01b.dec` and `Z01b.mp` as in the written proof; instead it derives
"$\forall X_0\,\exists m > X_0$, $F(Tm) \not\le F(m)$" directly from the table of pumping witnesses in `Defs.lean` (`certTable`, `stageOK`, `decide +kernel`).
The statement does not depend on the table and does not assume its correctness. Within this class it is equivalent to item 1 of the written proof, "(A) or $(\mathrm B_1)$ is infinite", but
this equivalence depends on the stage shape (`pw3_stage_shape_stmt`, outside the core). -/
def pw3_close_stmt.{w₁} : Prop :=
  ∀ {Q : Type w₁} [Fintype Q], Fintype.card Q ≤ 3 → ∀ (M : LTrans Q Unit) [Preorder (RunVal Unit)],
    LenFirst Unit → Remaining M →
      (¬ AllBdd M → ∀ R : ℕ → ℕ → Prop, CondC M false R → ∀ X0 : ℕ, ¬ DescEvery R X0) ∧
      (AllBdd M → ∀ (τ : Type) [Fintype τ] (N : DFA (ℕ × ℕ) τ) (R0 : ℕ → ℕ → Prop),
        RelRecognizedBy 2 R0 N → Trans' R0 → WellFounded R0 → ∀ X0 : ℕ, ¬ DescEvery (lexRel M R0) X0)

section Counts
attribute [local instance] lenPre

/-- The case with a stage (one counted letter, the length order): the remaining case, with an unbounded value. -/
def StageCase {q : ℕ} (c : Code q) : Prop := Remaining c.toL ∧ ¬ AllBdd c.toL

/-- The bounded case with values. -/
def BddCase {q : ℕ} (c : Code q) : Prop := Remaining c.toL ∧ AllBdd c.toL ∧ ¬ NoVals c.toL

/-- The case without values (contained vacuously in the remaining case and the bounded case). -/
def NoValCase {q : ℕ} (c : Code q) : Prop := NoVals c.toL

/-- **Counts in theorem `Z01b.pw3_*`** (the opening sentence of theorem `Z01b.pw3_*` in the written proof, in the adjusted form). With 1, 2, 3 states (`Code 0`, `Code 1`,
`Code 2`): with a stage 0, 0, 342; the bounded case with values 0, 5, 784; without values 1, 28, 2592.
Proved (`F48a.pw3_counts` in `F48a/Main.lean`, an exhaustive check by kernel evaluation, standard three axioms; the counts were also
recomputed independently from the definitions of the written proof, with agreement). -/
def pw3_counts_stmt : Prop :=
  {c : Code 0 | StageCase c}.ncard = 0 ∧ {c : Code 1 | StageCase c}.ncard = 0 ∧
  {c : Code 2 | StageCase c}.ncard = 342 ∧
  {c : Code 0 | BddCase c}.ncard = 0 ∧ {c : Code 1 | BddCase c}.ncard = 5 ∧
  {c : Code 2 | BddCase c}.ncard = 784 ∧
  {c : Code 0 | NoValCase c}.ncard = 1 ∧ {c : Code 1 | NoValCase c}.ncard = 28 ∧
  {c : Code 2 | NoValCase c}.ncard = 2592

/-- **Stage shape in theorem `Z01b.pw3_*`** (the parenthetical remark in the opening sentence of theorem `Z01b.pw3_*` in the written proof, in the adjusted form). All those with a stage have 3 states,
values $\{1, 2\}$, the number of $2$ bounded and the number of $1$ unbounded, and stage $j = 2$ ($U = U_1 = \{2\}$, $v = 1$).
Proved (`F48a.pw3_stage_shape` in `F48a/Main.lean`, standard three axioms). -/
def pw3_stage_shape_stmt : Prop :=
  ∀ q : ℕ, q ≤ 2 → ∀ c : Code q, StageCase c →
    q = 2 ∧ Vals c.toL = {val1 1, val1 2} ∧ CountBdd c.toL (val1 2) ∧ ¬ CountBdd c.toL (val1 1) ∧
      IsStage c.toL 2 ∧ layerU c.toL 1 = {val1 2} ∧ layerV c.toL 2 = {val1 1}

/-- **Breakdown of items 1 and 2 of theorem `Z01b.pw3_*`**. Item 1: for all 342 with a stage, (A) or $(\mathrm B_1)$ is infinite
($U = \{2\}$): both 322, only (A) 8, only $(\mathrm B_1)$ 12. Item 2: of the 789 in the bounded case with values,
the violation set $\{m : F(Tm) \not\le_{\mathrm{mul}} F(m)\}$ ((A) with $U = V$) is infinite for 541 and finite for 248 ("monotone at each point" in the
part of the written proof on proposition `Z01b.fin` means this "finite", not the literal sense. The proof in `R3/F48a` shows violation set $\subseteq \{1\}$ for the 248
(`FinPot.auPot_sound`). Of these, the violation set is empty for 238, and for the remaining 10 (`Code 2`, numbers by `UP3R.encode`: 6547, 7277,
9472, 10202, 11659, 23777, 24505, 35360, 36088, 37547) it is $\{1\}$: $F(T1) = F(2) \not\le_{\mathrm{mul}} F(1)$. This split into 238 and 10
is numerical (a computation outside the Lean statements)). The 2621 without values have $F \equiv \emptyset$ and an empty violation set.
The count 248 and the written proof's conclusion that these are closed by proposition `Z01b.fin` do not change.
Proved (`F48a.pw3_split` in `F48a/Main.lean`, standard three axioms. To put the first part of item 1 in the core, one would split it into a separate statement, but it uses
$U = \{2\}$, $v = 1$ and thus needs the stage shape, so it is placed outside the core). -/
def pw3_split_stmt : Prop :=
  (∀ c : Code 2, StageCase c →
    (setA c.toL {val1 2}).Infinite ∨ (setB c.toL {val1 2} (val1 1)).Infinite) ∧
  {c : Code 2 | StageCase c ∧ (setA c.toL {val1 2}).Infinite ∧
    (setB c.toL {val1 2} (val1 1)).Infinite}.ncard = 322 ∧
  {c : Code 2 | StageCase c ∧ (setA c.toL {val1 2}).Infinite ∧
    ¬ (setB c.toL {val1 2} (val1 1)).Infinite}.ncard = 8 ∧
  {c : Code 2 | StageCase c ∧ ¬ (setA c.toL {val1 2}).Infinite ∧
    (setB c.toL {val1 2} (val1 1)).Infinite}.ncard = 12 ∧
  {c : Code 1 | BddCase c ∧ (setA c.toL Set.univ).Infinite}.ncard +
    {c : Code 2 | BddCase c ∧ (setA c.toL Set.univ).Infinite}.ncard = 541 ∧
  {c : Code 1 | BddCase c ∧ ¬ (setA c.toL Set.univ).Infinite}.ncard +
    {c : Code 2 | BddCase c ∧ ¬ (setA c.toL Set.univ).Infinite}.ncard = 248

end Counts

/-- The core (excluding the counts, stage shape, and breakdown of theorem `Z01b.pw3_*`). -/
def F48core_stmt : Prop :=
  fin_stmt.{0, 0} ∧ res_stmt.{0} ∧ pw_stmt.{0, 0} ∧ layers_stmt.{0, 0} ∧ dec_stmt.{0, 0} ∧
    mp_stmt.{0, 0} ∧ pw3_close_stmt.{0}

/-- The conjunction `F48_stmt` of all the statements above (the synchronization theorem is not included). Statement only; what is proved in Lean is `F48core_stmt`. -/
def F48_stmt : Prop :=
  fin_stmt.{0, 0} ∧ res_stmt.{0} ∧ pw_stmt.{0, 0} ∧ layers_stmt.{0, 0} ∧ dec_stmt.{0, 0} ∧
    mp_stmt.{0, 0} ∧ pw3_close_stmt.{0} ∧ pw3_counts_stmt ∧ pw3_stage_shape_stmt ∧ pw3_split_stmt

end Collatz.Buchi.R3.Z01b
