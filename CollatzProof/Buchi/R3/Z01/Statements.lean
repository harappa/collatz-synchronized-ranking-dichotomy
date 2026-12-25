/-
Statements for `Z01L_stmt`, `Z01M_stmt`, `countMon_stmt`, the corollary `Z01I1_stmt` and the corollary `Z02L_stmt`.
None of the five statements imposes finiteness of the alphabet $\Gamma$
(the written proof states them for a finite alphabet; by not imposing it, they are stronger than the written proof).
No proofs are written (statements only). However, `dm_irrefl` (irreflexivity of the Dershowitz–Manna order), which is needed to build the order on nested multisets as a Mathlib `Preorder`,
is proved here (no `sorry`).

The statements follow the written proof (the theorems on transducers, their corollaries, and `Z01.countMon`),
with its corrections incorporated (for `Z01.countMon`, after the correction of the order of limits in step 6).

Reused existing definitions:
* `T` (`LemmaB.lean`, $T(n) = n/2$, $(3n+1)/2$ on the natural numbers). The written proof extends $T$ to $\mathbb Z_2$, but only natural-number points appear
  in the statements of the main theorems, so the $\mathbb Z_2$ side (rationals with odd denominator) is placed on the side of the lemmas used in the proofs.
* The multiset order is Mathlib's `Multiset.IsDershowitzMannaLT` (`Mathlib/Data/Multiset/DershowitzManna.lean`).
  It is not redefined. The order $\lhd$ on run values is given as `<` of an arbitrary `Preorder` on the value type `RunVal Γ` (an alias of $\Gamma\times\mathbb N$)
  (a strict partial order is exactly `<` of the preorder whose `≤` is `<` ∨ `=`, and
  `<` of a preorder is always a strict partial order, so "an arbitrary strict partial order" and "`<` of an arbitrary preorder" cover the same range).
* Mathlib's form `∃ X Y Z, Z ≠ ∅ ∧ M = X + Y ∧ N = X + Z ∧ ∀ y ∈ Y, ∃ z ∈ Z, y < z` ($M$ below $N$) and the form of the written proof, with the
  multiset that is below named $M$, "$M \ne N$ and every element of $M\setminus N$ has an element of $N\setminus M$ above it under $\lhd$", are equivalent
  for finite multisets and strict partial orders (standard; the proof of (D) in the written proof is the same single step in either form).

Reading direction: `wordOf false n = Nat.bits n` (from the bottom; the last letter is 1), `wordOf true n = (Nat.bits n).reverse` (from the top).
-/
import CollatzProof.Buchi.LemmaB
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Data.Nat.Bits

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

/-! ## Transducers and runs -/

/-- The transducer $\tau = (Q, q_0, \delta, o)$ of the written proof: complete and deterministic (`step` is a total function), one output per letter
(`out q b = some γ` is a counted letter $\gamma$, `none` is the uncounted $\square$). The number of states is only `Fintype` (no upper limit). -/
structure LTrans (Q : Type u) (Γ : Type v) where
  start : Q
  step : Q → Bool → Q
  out : Q → Bool → Option Γ

namespace LTrans

variable {Q : Type u} {Γ : Type v} (M : LTrans Q Γ)

/-- The state after reading a word. -/
def runFrom : Q → List Bool → Q
  | q, [] => q
  | q, b :: w => runFrom (M.step q b) w

/-- The output word when reading a word (one per letter). The output at position `i` depends only on the first `i+1` letters of `w`. -/
def outFrom : Q → List Bool → List (Option Γ)
  | _, [] => []
  | q, b :: w => M.out q b :: outFrom (M.step q b) w

end LTrans

/-- The type of run values $(\gamma, \ell)$ (an alias of $\Gamma\times\mathbb N$; an alias is used so that the order $\lhd$ on values can be put on it as a `Preorder`
without mixing with the order instance of `Prod`). -/
def RunVal (Γ : Type v) : Type v := Γ × ℕ

instance {Γ : Type v} [DecidableEq Γ] : DecidableEq (RunVal Γ) :=
  inferInstanceAs (DecidableEq (Γ × ℕ))

/-- The length of a run. -/
def RunVal.len {Γ : Type v} (x : RunVal Γ) : ℕ := Prod.snd (α := Γ) x

/-- Build a run value. -/
def RunVal.mk {Γ : Type v} (g : Γ) (l : ℕ) : RunVal Γ := (g, l)

/-- Cutting out the runs (reading from the left, carrying the current run `cur`). -/
def runsAux {Γ : Type v} [DecidableEq Γ] : Option (Γ × ℕ) → List (Option Γ) → List (RunVal Γ)
  | none, [] => []
  | some (g, l), [] => [RunVal.mk g l]
  | none, none :: w => runsAux none w
  | none, some g :: w => runsAux (some (g, 1)) w
  | some (g, l), none :: w => RunVal.mk g l :: runsAux none w
  | some (g, l), some g' :: w =>
      if g' = g then runsAux (some (g, l + 1)) w else RunVal.mk g l :: runsAux (some (g', 1)) w

/-- Runs as in the written proof: maximal segments of the output word on which the same $\gamma \in \Gamma$ continues. The values are $(\gamma, \text{length})$,
listed from the left. -/
def runs {Γ : Type v} [DecidableEq Γ] (w : List (Option Γ)) : List (RunVal Γ) := runsAux none w

/-- The word of the number `n`. If `msb = false`, from the bottom (`Nat.bits`); if `true`, from the top. -/
def wordOf (msb : Bool) (n : ℕ) : List Bool := if msb then (Nat.bits n).reverse else Nat.bits n

variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

/-- $\tau(\langle n\rangle)$. -/
def outWord (M : LTrans Q Γ) (msb : Bool) (n : ℕ) : List (Option Γ) :=
  M.outFrom M.start (wordOf msb n)

/-- $F(n)$ of the written proof: the multiset of run values of $\tau(\langle n\rangle)$. -/
def F (M : LTrans Q Γ) (msb : Bool) (n : ℕ) : Multiset (RunVal Γ) :=
  ((runs (outWord M msb n) : List (RunVal Γ)) : Multiset (RunVal Γ))

/-- $\lambda(n)$ of the written proof: the maximum run length (0 if there are no runs). -/
def lam (M : LTrans Q Γ) (msb : Bool) (n : ℕ) : ℕ :=
  ((runs (outWord M msb n)).map RunVal.len).foldr max 0

/-- "The run lengths of $\{\tau(\langle n\rangle)\}$ are unbounded". -/
def RunsUnbounded (M : LTrans Q Γ) (msb : Bool) : Prop := ∀ L : ℕ, ∃ n, L < lam M msb n

/-- `≤` of the multiset order: `<` of Dershowitz–Manna, or equality. -/
def DMle {α : Type*} [Preorder α] (N M : Multiset α) : Prop :=
  Multiset.IsDershowitzMannaLT N M ∨ N = M

/-- (L) of the written proof (length first): if $1 \le \ell < \ell'$, then $(\gamma, \ell) \lhd (\gamma', \ell')$.
(The set of values in the written proof is $\Gamma\times\mathbb N_{\ge1}$, so nothing is imposed on values of length 0.) -/
def LenFirst (Γ : Type v) [Preorder (RunVal Γ)] : Prop :=
  ∀ x y : RunVal Γ, 1 ≤ x.len → x.len < y.len → x < y

/-- The condition (C) of the written proof: if $n' \prec n$, then $F(n') \le_{\mathrm{mul}} F(n)$. -/
def CondC [Preorder (RunVal Γ)] (M : LTrans Q Γ) (msb : Bool) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ n' n, R n' n → DMle (F M msb n') (F M msb n)

/-- Transitive (imposes neither irreflexivity, nor well-foundedness, nor being automatic). -/
def Trans' (R : ℕ → ℕ → Prop) : Prop := ∀ x y z, R x y → R y z → R x z

/-- The form of descent of the written proof (at every step): $T(n) \prec n$ for every $n > X_0$. -/
def DescEvery (R : ℕ → ℕ → Prop) (X0 : ℕ) : Prop := ∀ n, X0 < n → R (T n) n

/-- The conclusion of "even stronger" in the written proof: for some $n > X_0$ and $J \ge 1$ ($T^i(n) > X_0$, $0 \le i < J$),
$\lambda(T^Jn) > \lambda(n)$. -/
def Climbs (M : LTrans Q Γ) (msb : Bool) (X0 : ℕ) : Prop :=
  ∃ n J, X0 < n ∧ 1 ≤ J ∧ (∀ i, i < J → X0 < T^[i] n) ∧ lam M msb n < lam M msb (T^[J] n)

/-! ## The theorems `Z01L_stmt` and `Z01M_stmt` -/

/-- The order form of `Z01L_stmt` and `Z01M_stmt` (with the direction `msb` as an argument): if the run lengths are unbounded, then for every order on values satisfying (L)
and every transitive $\prec$ satisfying (C), it is not the case that $T(n) \prec n$ for every $n > X_0$. -/
def Z01_order_stmt.{w₁, w₂} (msb : Bool) : Prop :=
  ∀ {Q : Type w₁} {Γ : Type w₂} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ)
    [Preorder (RunVal Γ)], LenFirst Γ → RunsUnbounded M msb →
    ∀ R : ℕ → ℕ → Prop, Trans' R → CondC M msb R → ∀ X0 : ℕ, 2 ≤ X0 → ¬ DescEvery R X0

/-- "Even stronger" of `Z01L_stmt` and `Z01M_stmt` (with the quantifier of the corrected form: for every $X_0$). An unconditional form that does not assume descent;
neither the order on values nor $\prec$ appears. (The written proof has $X_0 \ge 2$; here $X_0$ is arbitrary. $X_0 < 2$ follows at once
from the case $X_0 = 2$, so this is equivalent.) -/
def Z01_strong_stmt.{w₁, w₂} (msb : Bool) : Prop :=
  ∀ {Q : Type w₁} {Γ : Type w₂} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ),
    RunsUnbounded M msb → ∀ X0 : ℕ, Climbs M msb X0

/-- **The theorem `Z01L_stmt`** (proved in the written proof): reading from the bottom. The setting: $T$, base 2, a complete deterministic
transducer with one output per letter, no upper limit on the number of states, $\prec$ only transitive, (C), at every step $n > X_0$, $X_0 \ge 2$, (L). -/
def Z01L_stmt : Prop := Z01_order_stmt.{0, 0} false ∧ Z01_strong_stmt.{0, 0} false

/-- **The theorem `Z01M_stmt`** (proved in the written proof): the version reading from the top. The conclusion is the same as for `Z01L_stmt` (including "even stronger"). -/
def Z01M_stmt : Prop := Z01_order_stmt.{0, 0} true ∧ Z01_strong_stmt.{0, 0} true

/-! ## The corollary `Z02L_stmt` (nested multisets) -/

/-- Nesting of depth `j`: $\mathcal M_0 = \Gamma\times\mathbb N$, and $\mathcal M_{j+1}$ is the finite multisets over $\mathcal M_j$. -/
def NType (Γ : Type v) : ℕ → Type v
  | 0 => RunVal Γ
  | j + 1 => Multiset (NType Γ j)

/-- Irreflexivity of the Dershowitz–Manna order (on a preorder; it is not in the corresponding Mathlib file, so it is shown here
in order to build the nested `Preorder`). -/
theorem dm_irrefl {α : Type*} [Preorder α] (M : Multiset α) :
    ¬ Multiset.IsDershowitzMannaLT M M := by
  classical
  rintro ⟨X, Y, Z, hZ, h1, h2, h⟩
  have hYZ : Y = Z := by
    have : X + Y = X + Z := h1.symm.trans h2
    exact add_left_cancel this
  subst hYZ
  have hne : Y.toFinset.Nonempty := by
    rcases Multiset.exists_mem_of_ne_zero (by simpa using hZ) with ⟨a, ha⟩
    exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
  obtain ⟨m, hm⟩ := Finset.exists_maximal hne
  obtain ⟨z, hz, hlt⟩ := h m (Multiset.mem_toFinset.mp hm.1)
  exact (not_le_of_gt hlt) (hm.2 (Multiset.mem_toFinset.mpr hz) hlt.le)

/-- The preorder at each level of the nesting: level 0 is the given order on values; at level $j+1$, `<` is the Dershowitz–Manna extension of `<` of level $j$,
and `≤` is "`=` or `<`" (as in the written proof: the `U_DM` extension of the order on $\mathcal M_j$). -/
@[instance_reducible]
def nestPre (Γ : Type v) (P : Preorder (RunVal Γ)) : (j : ℕ) → Preorder (NType Γ j)
  | 0 => P
  | j + 1 =>
    letI : Preorder (NType Γ j) := nestPre Γ P j
    show Preorder (Multiset (NType Γ j)) from
    { le := fun X Y => X = Y ∨ Multiset.IsDershowitzMannaLT X Y
      lt := Multiset.IsDershowitzMannaLT
      le_refl := fun X => Or.inl rfl
      le_trans := by
        rintro X Y Z (rfl | hXY) (rfl | hYZ)
        · exact Or.inl rfl
        · exact Or.inr hYZ
        · exact Or.inr hXY
        · exact Or.inr (hXY.trans hYZ)
      lt_iff_le_not_ge := by
        intro X Y
        constructor
        · intro h
          refine ⟨Or.inr h, ?_⟩
          rintro (rfl | h')
          · exact dm_irrefl _ h
          · exact dm_irrefl _ (h.trans h')
        · rintro ⟨rfl | h, h'⟩
          · exact absurd (Or.inl rfl) h'
          · exact h }

/-- The maximum leaf length $\mathrm{ml}$ (0 if empty). -/
def ml (Γ : Type v) : (j : ℕ) → NType Γ j → ℕ
  | 0, x => RunVal.len (Γ := Γ) x
  | j + 1, X => ((show Multiset (NType Γ j) from X).map (ml Γ j)).sup

/-- Every leaf length is at least 1 ($\mathcal M_0 = \Gamma\times\mathbb N_{\ge1}$ of the written proof). -/
def LeafPos (Γ : Type v) : (j : ℕ) → NType Γ j → Prop
  | 0, x => 1 ≤ RunVal.len (Γ := Γ) x
  | j + 1, X => ∀ a ∈ (show Multiset (NType Γ j) from X), LeafPos Γ j a

/-- The statement of the corollary `Z02L_stmt` (with the direction `msb` as an argument): a nesting `V n` of depth $d \ge 1$ with leaves of positive length, whose maximum leaf length
equals $\lambda(n)$. If a transitive $\prec$ satisfies "if $n' \prec n$ then $\mathcal V(n') \le \mathcal V(n)$" and
the run lengths are unbounded, then it is not the case that $T(n) \prec n$ for every $n > X_0$.
The hypothesis `LeafPos` (leaf lengths at least 1) is part of the statement;
the statement is not claimed for leaves of length 0. -/
def Z02_stmt.{w₁, w₂} (msb : Bool) : Prop :=
  ∀ {Q : Type w₁} {Γ : Type w₂} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ)
    (P : Preorder (RunVal Γ)), @LenFirst Γ P → RunsUnbounded M msb →
    ∀ d : ℕ, 1 ≤ d → ∀ V : ℕ → NType Γ d, (∀ n, LeafPos Γ d (V n)) →
    (∀ n, ml Γ d (V n) = lam M msb n) →
    ∀ R : ℕ → ℕ → Prop, Trans' R → (∀ n' n, R n' n → (nestPre Γ P d).le (V n') (V n)) →
    ∀ X0 : ℕ, 2 ≤ X0 → ¬ DescEvery R X0

/-- **The corollary `Z02L_stmt`** (proved in the written proof): both the case of reading from the bottom and the case of reading from the top (written proof: "from (MON) below,
the proof of `Z01M_stmt` applies as is"). -/
def Z02L_stmt : Prop := Z02_stmt.{0, 0} false ∧ Z02_stmt.{0, 0} true

/-! ## The proposition `Z01.countMon` and the corollary `Z01I1_stmt` -/

/-- The automaton $A = (P, p_0, \delta, w)$ of the written proof: complete and deterministic, with weights $w\colon P\times\{0,1\}\to\mathbb N$ (bounded, being
finite). -/
structure WAut (P : Type u) where
  start : P
  step : P → Bool → P
  wt : P → Bool → ℕ

namespace WAut

variable {P : Type u} (A : WAut P)

/-- The state after reading a word. -/
def runFrom : P → List Bool → P
  | q, [] => q
  | q, b :: w => runFrom (A.step q b) w

/-- The sum of weights of the run on a word. -/
def wsum : P → List Bool → ℕ
  | _, [] => 0
  | q, b :: w => A.wt q b + wsum (A.step q b) w

/-- $W(n) := \sum_{i<\ell(n)} w(p_i, n_i)$ of the written proof (reading from the bottom). -/
def W (n : ℕ) : ℕ := A.wsum A.start (Nat.bits n)

/-- "A cycle reachable from $p_0$ with positive weight sum": from the state reached by a word $x$, a nonempty word $y$ returns to the same state,
and its weight sum is positive. -/
def PosCycle : Prop :=
  ∃ x y : List Bool, y ≠ [] ∧ A.runFrom (A.runFrom A.start x) y = A.runFrom A.start x ∧
    0 < A.wsum (A.runFrom A.start x) y

end WAut

/-- **The proposition `Z01.countMon`** (proved in the written proof, after the correction of the order of limits in step 6): if there is a cycle reachable
from $p_0$ with positive weight sum, then (MON$_C$) fails for every $X_0, C$. That is, for every $X_0, C$,
there are $n > X_0$ and $J \ge 1$ ($T^i(n) > X_0$, $i < J$) with $W(T^Jn) > W(n) + C$. Reading from the bottom, base 2, a chain at every step,
descent amount $\delta = 0$. -/
def countMon_stmt.{w₁} : Prop :=
  ∀ {P : Type w₁} [Fintype P] (A : WAut P), A.PosCycle →
    ∀ X0 C : ℕ, ∃ n J, X0 < n ∧ 1 ≤ J ∧ (∀ i, i < J → X0 < T^[i] n) ∧ A.W n + C < A.W (T^[J] n)

/-- The value `v` occurs as a run of some `n` (the set $V$ of the written proof). -/
def Occurs (M : LTrans Q Γ) (msb : Bool) (v : RunVal Γ) : Prop := ∃ n, v ∈ F M msb n

/-- **The corollary `Z01I1_stmt`** (proved in the written proof, after the correction for `Z01.countMon`): reading from the bottom. If the number $c_{v_1}(n)$ of occurrences
of a value $v_1$ that is maximal under $\lhd$ among the occurring values is unbounded, then there is no transitive $\prec$ satisfying (C) with
$T(n) \prec n$ for every $n > X_0$.

Difference from the written proof (before, after, reason): the written proof includes "runs are bounded" and (L) in its setting. Here these two are removed
from the hypotheses (strengthened). Reason: it was checked that the proof uses only the maximality of $v_1$ (the multiplicity of $v_1$ does not increase under $\le$ of `U_DM`)
and the expanded deterministic automaton (states: (the state of $\tau$, the previous output letter, the run length truncated at
$\ell_{v_1}+1$)), and uses neither the boundedness of runs nor (L). -/
def Z01I1_stmt.{w₁, w₂} : Prop :=
  ∀ {Q : Type w₁} {Γ : Type w₂} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ)
    [Preorder (RunVal Γ)], ∀ v1 : RunVal Γ, Occurs M false v1 →
    (∀ v, Occurs M false v → ¬ v1 < v) → (∀ L : ℕ, ∃ n, L < (F M false n).count v1) →
    ∀ R : ℕ → ℕ → Prop, Trans' R → CondC M false R → ∀ X0 : ℕ, 2 ≤ X0 → ¬ DescEvery R X0

/-- The conjunction of all the statements of this file. -/
def F36a_stmt : Prop :=
  Z01L_stmt ∧ Z01M_stmt ∧ countMon_stmt.{0} ∧ Z01I1_stmt.{0, 0} ∧ Z02L_stmt

end Collatz.Buchi.R3.Z01
