import CollatzProof.Buchi.R3.R5A.Statements
import CollatzProof.Buchi.R3.R5A.U_U0
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-!
# Definitions of `R3/R5E` (for `e2_*_stmt`, `e4_*_stmt`, `e5_*_stmt`, `e6_stmt`)

The family and the basic quantities are those of `R5A` (`Collatz.Buchi.R3.R5A.P2Map`)
and are not redefined.
This file contains only the quantities that are not in `R5A`:

* the space of path symbols $\Sigma_g$ (`SigmaSet`), sofic (`IsSofic`), invariant probability measures (`IsInvOn`), letter frequencies (`freq`, `FreqSet`),
  $\mathcal U$ (`phiVec`, `USet`), polytopes with rational vertices (`RatPolytope`), $f$ (`fval`), ergodic maximizing measures (`IsErgMax`).
* levels and heights of words (`levSeq`, `htSeq`, the height of a point `ht`), states (`stOf`) and the one-step rule (`succ`), choice points (`isChoice`),
  the deterministic step (`detNext`) and the certificate of the deterministic-segment lemma (`segCert`).
* $\mathcal H_k$ and $\mathcal A_k$ (`InHk`, `InAk`), and the finite checks for $\mathcal H_k$ (`HkIn`, `HkOut`).
* the abstract states of `e6_stmt` (`AbsSt`, `absOf`, `absSucc`, `absReach`) and $C_{>k}$ (`CStar`).
* halting of the procedure (`Halts`).

**Formulations not equivalent to the written proof (before, after, reason)** are in the header note of `Statements.lean`; only those on definitions are here:
* Before: $\Sigma_g$ = the path symbols of the points of $\hat{\mathbb Z}_M$. After: `SigmaSet` = the set of sequences "every prefix is a prefix of the path of a
  positive integer". Reason: no projective limit is constructed (as in `R5A`). Equivalent ($\Sigma_g$ closed, positive integers dense, following a prefix clopen).
* Before: the states are $(h, r \bmod p^{K+h}, z \bmod M')$. After: $(h, y)$, $y < p^{K+h}M'$ ($r$ and $z$ combined into one residue by CRT).
  The state of a positive integer $x$ at time $l$ is `stOf` = $(h_l(x), x_l \bmod p^{K+h_l}M')$. The reachable states are the values of `stOf`
  (the same as the informal "states reachable from the initial state", by the form of the image and the density of the positive integers).
* Before: the coordinates of $\mathcal U$ are indexed by $\{p\} \cup \mathcal P$. After: in `ℕ → ℝ`, $\iota$ at coordinate 0, $v_P(A'_s) - v_P(d'_s)$ at a prime
  $P$, and 0 elsewhere (coordinates of primes outside $\mathcal P$ and of composites are 0). An isometric embedding, preserving polytopes and rational vertices.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory

variable {p K M' : ℕ}

/-! ## §1 The space of symbol sequences, sofic shifts, invariant measures -/

/-- The left shift $S$ (on one-sided sequences). -/
def shiftSeq {α : Type*} (ω : ℕ → α) : ℕ → α := fun n => ω (n + 1)

/-- The path symbol $\omega(x) = (x_l \bmod M)_l$ of a positive integer $x$. -/
def orb (G : P2Map p K M') (x : ℕ) : ℕ → Fin (p ^ K * M') := fun l => G.cls (G.step^[l] x)

/-- Membership in $\Sigma_g$: every prefix of length $n$ is a prefix of the path of some positive integer (equivalent to the $\Sigma_g$ of the written proof; see the header note). -/
def InSigma (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) : Prop :=
  ∀ n, ∃ x, 1 ≤ x ∧ ∀ l < n, orb G x l = ω l

/-- $\Sigma_g$ (as a set). -/
def SigmaSet (G : P2Map p K M') : Set (ℕ → Fin (p ^ K * M')) := {ω | InSigma G ω}

/-- For a finite labelled graph (vertices `Fin V`, an edge `E v a v'` has one letter `a` as label), the set of labels of infinite paths starting
**at any vertex**. -/
def PathLabels {α : Type*} (V : ℕ) (E : Fin V → α → Fin V → Prop) : Set (ℕ → α) :=
  {ω | ∃ v : ℕ → Fin V, ∀ n, E (v n) (ω n) (v (n + 1))}

/-- Sofic: the set of labels of the infinite paths of a finite labelled graph (the definition of the written proof). -/
def IsSofic {α : Type*} (X : Set (ℕ → α)) : Prop :=
  ∃ (V : ℕ) (E : Fin V → α → Fin V → Prop), X = PathLabels V E

/-- An $S$-invariant probability measure on $\Sigma_g$ (`ν` puts no weight outside $\Sigma_g$; $\Sigma_g$ is closed, but the values of the measure are read as
outer measures, so measurability is not needed in the statement). -/
def IsInvOn (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M'))) : Prop :=
  IsProbabilityMeasure ν ∧ MeasurePreserving shiftSeq ν ν ∧ ν (SigmaSet G)ᶜ = 0

/-- $f(\omega) = \log(A_{\omega_0}/d_{\omega_0})$. -/
noncomputable def fval (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) : ℝ :=
  Real.log ((G.slope (ω 0) : ℚ) : ℝ)

/-- The letter frequencies $\varphi(\nu) = (\nu([s]))_s$. -/
noncomputable def freq {n : ℕ} (ν : Measure (ℕ → Fin n)) : Fin n → ℝ :=
  fun s => (ν {ω | ω 0 = s}).toReal

/-- The set of frequencies $\{\varphi(\nu)\}$ ($\nu$ an invariant probability measure on $\Sigma_g$). -/
def FreqSet (G : P2Map p K M') : Set (Fin (p ^ K * M') → ℝ) :=
  {φ | ∃ ν, IsInvOn G ν ∧ freq ν = φ}

/-- $\vec\phi(s) = (\iota(s), \vec e(s))$: $\iota(s)$ at coordinate 0, $v_P(A'_s) - v_P(d'_s)$ at the coordinate of a prime $P$, and 0 elsewhere
(see the header note). `Ap` is the $A'_s$ of `R5A` (`U_U0.lean`). -/
noncomputable def phiVec (G : P2Map p K M') (s : Fin (p ^ K * M')) : ℕ → ℤ := fun i =>
  if i = 0 then G.iota s
  else if i.Prime then (padicValNat i (G.Ap s) : ℤ) - (padicValNat i (G.dq s) : ℤ) else 0

/-- $\mathcal U = \{\int\vec\phi\,d\nu\}$ ($\vec\phi$ depends only on $\omega_0$, so this is $\sum_s\nu([s])\vec\phi(s)$). -/
def USet (G : P2Map p K M') : Set (ℕ → ℝ) :=
  {u | ∃ ν, IsInvOn G ν ∧ u = fun i => ∑ s, freq ν s * (phiVec G s i : ℝ)}

/-- A (bounded) polytope all of whose vertices have rational coordinates: the convex hull of a finite set of points with rational coordinates. -/
def RatPolytope {ι : Type*} (S : Set (ι → ℝ)) : Prop :=
  ∃ F : Finset (ι → ℝ), (∀ v ∈ F, ∀ i, ∃ q : ℚ, v i = q) ∧ S = convexHull ℝ (F : Set (ι → ℝ))

/-- An ergodic invariant probability measure on $\Sigma_g$ maximizing $f$ (the $\nu$ of `r5F_1_stmt`, `r5H_1_stmt` and `e4_*_stmt`). -/
def IsErgMax (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M'))) : Prop :=
  IsInvOn G ν ∧ Ergodic shiftSeq ν ∧
    ∀ ν', IsInvOn G ν' → ∫ ω, fval G ω ∂ν' ≤ ∫ ω, fval G ω ∂ν

/-! ## §2 Levels, heights, states -/

/-- The level of a word $\iota_l = \sum_{j<l}\iota(\omega_j)$. For positive integers, `G.lev x l = levSeq G (orb G x) l` (by definition). -/
noncomputable def levSeq (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) (l : ℕ) : ℤ :=
  ∑ j ∈ Finset.range l, G.iota (ω j)

/-- The height of a word $h_l = \iota_l - \min_{l' \le l}\iota_{l'}$ ($\ge 0$). -/
noncomputable def htSeq (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) (l : ℕ) : ℕ :=
  (levSeq G ω l - (Finset.range (l + 1)).inf' Finset.nonempty_range_add_one (levSeq G ω)).toNat

/-- The height $h_l(x)$ of a positive integer $x$ at time $l$. -/
noncomputable def ht (G : P2Map p K M') (x l : ℕ) : ℕ := htSeq G (orb G x) l

/-- The state $(h_l, x_l \bmod p^{K+h_l}M')$ of a positive integer $x$ at time $l$ (the $\xi(u)$ of the written proof, with $u$ the word of $x$ of length $l+1$). -/
noncomputable def stOf (G : P2Map p K M') (x l : ℕ) : ℕ × ℕ :=
  (ht G x l, G.step^[l] x % (p ^ (K + ht G x l) * M'))

/-- The class of a state $s(\xi) = y \bmod M$. -/
def stCls (G : P2Map p K M') (ξ : ℕ × ℕ) : Fin (p ^ K * M') := G.cls ξ.2

/-- A choice point: the class has $d' > 1$, or $h + \iota(s) < 0$. -/
def isChoice (G : P2Map p K M') (ξ : ℕ × ℕ) : Prop :=
  1 < G.dq (stCls G ξ) ∨ (ξ.1 : ℤ) + G.iota (stCls G ξ) < 0

/-- The center of the one-step image $c = (A_sy + b_s)/d_s$ (an integer: divisible by (F3) and $y \equiv s \pmod M$). -/
noncomputable def stCenter (G : P2Map p K M') (ξ : ℕ × ℕ) : ℤ :=
  (((G.br (stCls G ξ)).A : ℤ) * (ξ.2 : ℤ) + (G.br (stCls G ξ)).b) / ((G.br (stCls G ξ)).d : ℤ)

/-- The height after one step $h' = \max(h + \iota(s), 0)$. -/
noncomputable def stH' (G : P2Map p K M') (ξ : ℕ × ℕ) : ℕ := ((ξ.1 : ℤ) + G.iota (stCls G ξ)).toNat

/-- The modulus of the image $Q = p^{K+h+\iota(s)}(M'/d'_s)$ ($K + h + \iota \ge 0$). -/
noncomputable def stQ (G : P2Map p K M') (ξ : ℕ × ℕ) : ℕ :=
  p ^ ((K : ℤ) + ξ.1 + G.iota (stCls G ξ)).toNat * (M' / G.dq (stCls G ξ))

/-- The one-step rule: the successor states are $(h', y')$ with $y' < p^{K+h'}M'$ and
$y' \equiv c \pmod Q$. Exactly one for each class (determined by the next class). -/
noncomputable def succ (G : P2Map p K M') (ξ : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (p ^ (K + stH' G ξ) * M')).filter
      (fun y' : ℕ => ((y' : ℕ) : ℤ) ≡ stCenter G ξ [ZMOD (stQ G ξ : ℤ)])).image (fun y' => (stH' G ξ, y'))

/-- The deterministic step (the unique successor of a state that is not a choice point). Not used at choice points. -/
noncomputable def detNext (G : P2Map p K M') (ξ : ℕ × ℕ) : ℕ × ℕ :=
  (stH' G ξ, (stCenter G ξ % ((p ^ (K + stH' G ξ) * M' : ℕ) : ℤ)).toNat)

/-- The certificate for part 2 of the deterministic-segment lemma: along the deterministic segment from $\xi$, within $T$ steps, times $l_1 < l_2$ with the same class,
heights on $[l_1, l_2]$ at least that at $l_1$ (the same as the level condition, as the running minimum is constant within a segment), and no choice point before $l_2$. -/
def segCert (G : P2Map p K M') (ξ : ℕ × ℕ) (T : ℕ) : Prop :=
  ∃ l1 l2, l1 < l2 ∧ l2 ≤ T ∧ (∀ j < l2, ¬ isChoice G ((detNext G)^[j] ξ)) ∧
    stCls G ((detNext G)^[l1] ξ) = stCls G ((detNext G)^[l2] ξ) ∧
    ∀ j, l1 ≤ j → j ≤ l2 → ((detNext G)^[l1] ξ).1 ≤ ((detNext G)^[j] ξ).1

/-! ## §3 $\mathcal H_k$, $\mathcal A_k$, and the finite checks -/

/-- $\mathcal H_k$: all reachable states whose class has $d' > 1$ have height at most $k$. -/
def InHk (G : P2Map p K M') (k : ℕ) : Prop :=
  ∀ x, 1 ≤ x → ∀ l, 1 < G.dq (orb G x l) → ht G x l ≤ k

/-- $\mathcal A_k$: all reachable states whose class has $A' > 1$ have height at most $k$ (`e5_2_stmt`). -/
def InAk (G : P2Map p K M') (k : ℕ) : Prop :=
  ∀ x, 1 ≤ x → ∀ l, 1 < G.Ap (orb G x l) → ht G x l ≤ k

/-- The finite check for "in" (the breadth-first search of `e2_2_stmt` is exhausted): a finite set $C$ of states of height $\le T$ that contains
the initial state, contains no violation ($d' > 1$ and height $> k$), and in which every successor of each element is in
$C$, or the element is not a choice point and has a certificate of the deterministic-segment lemma within $T$ steps. -/
noncomputable def HkIn (G : P2Map p K M') (k T : ℕ) : Prop :=
  ∃ C : Finset (ℕ × ℕ), (∀ ξ ∈ C, ξ.1 ≤ T ∧ ξ.2 < p ^ (K + ξ.1) * M') ∧
    (∀ c, c < p ^ K * M' → ((0 : ℕ), c) ∈ C) ∧
    (∀ ξ ∈ C, 1 < G.dq (stCls G ξ) → ξ.1 ≤ k) ∧
    ∀ ξ ∈ C, succ G ξ ⊆ C ∨ (¬ isChoice G ξ ∧ segCert G ξ T)

/-- The finite check for "not in": a violation with $x \le T$, $l \le T$. -/
noncomputable def HkOut (G : P2Map p K M') (k T : ℕ) : Prop :=
  ∃ x, 1 ≤ x ∧ x ≤ T ∧ ∃ l ≤ T, 1 < G.dq (orb G x l) ∧ k < ht G x l

/-! ## §4 Abstract states for `e6_stmt` -/

/-- Abstract states: states of height $\le k$ as they are (`inl`), and states of height $> k$ as $(\star, y \bmod p^PM')$ (`inr`, $P = K + k + 1$). -/
abbrev AbsSt := (ℕ × ℕ) ⊕ ℕ

/-- The abstraction $\alpha_k$. -/
def absOf (k : ℕ) (ξ : ℕ × ℕ) : AbsSt :=
  if ξ.1 ≤ k then Sum.inl ξ else Sum.inr (ξ.2 % (p ^ (K + k + 1) * M'))

/-- The abstract step (in the written proof, "the union over all possibilities for the actual height $h \ge k+1$ and over all completions of the unknown digits").
At a $\star$ state, take the union over $h \in [k+1, k+1+K]$ and all lifts of $y$ to $\bmod p^{K+h}M'$ (the case $h \ge k+1+K$ gives the same destinations
as this range). -/
noncomputable def absSucc (G : P2Map p K M') (k : ℕ) : AbsSt → Finset AbsSt
  | Sum.inl ξ => (succ G ξ).image (absOf (p := p) (K := K) (M' := M') k)
  | Sum.inr y => (Finset.Icc (k + 1) (k + 1 + K)).biUnion fun h =>
      ((Finset.range (p ^ (K + h) * M')).filter (fun y' => y' % (p ^ (K + k + 1) * M') = y)).biUnion fun y' =>
        (succ G (h, y')).image (absOf (p := p) (K := K) (M' := M') k)

/-- An upper bound (finite) for all abstract states: the states of height $\le k$ and the $p^PM'$ $\star$ states. -/
def absUniv (k : ℕ) : Finset AbsSt :=
  ((Finset.range (k + 1)).biUnion fun h =>
      (Finset.range (p ^ (K + h) * M')).image fun y => (Sum.inl (h, y) : AbsSt)) ∪
    (Finset.range (p ^ (K + k + 1) * M')).image Sum.inr

/-- The reachable abstract states: from the initial state, one step of closure repeated (the total number of states) times (a finite procedure). -/
noncomputable def absReach (G : P2Map p K M') (k : ℕ) : Finset AbsSt :=
  (fun S : Finset AbsSt => S ∪ S.biUnion (absSucc G k))^[(absUniv (p := p) (K := K) (M' := M') k).card]
    ((Finset.range (p ^ K * M')).image fun c => (Sum.inl ((0 : ℕ), c) : AbsSt))

/-- $C_{>k}$: the set of classes of the reachable abstract $\star$ states. -/
noncomputable def CStar (G : P2Map p K M') (k : ℕ) : Finset (Fin (p ^ K * M')) :=
  (absReach G k).biUnion fun a => Sum.elim (fun _ => ∅) (fun y => {G.cls y}) a

/-! ## §5 Halting of the procedure -/

/-- The procedure (running side by side the check of finiteness of the tree, the search for (FG), and the search for the evidence of `r5B_1_stmt`, `r5B_2_stmt`,
`r5B_3_stmt`) halts: one of the finite certificates exists (that each is verified by a finite check is `r5A_dec_stmt` of `R5A` and `R5A/Finite.lean`). -/
def Halts (G : P2Map p K M') : Prop :=
  (∃ T, G.TreeCheck T) ∨ (∃ N, G.FG N) ∨ G.NeutralLoop ∨ G.ExpLoop ∨ G.ExpTrunc

/-! ## §6 Definitions of measure-theoretic tools (used by the lemmas of the proof of `e4_*_stmt`) -/

/-- The time-reversed measure: the $\rho$-weight of a cylinder of length $L$ equals the $\nu$-weight of the cylinder of the reversed word (used
instead of the natural extension). -/
def IsRev {n : ℕ} (ν ρ : Measure (ℕ → Fin n)) : Prop :=
  ∀ (L : ℕ) (w : ℕ → Fin n), ρ {ω | ∀ i < L, ω i = w i} = ν {ω | ∀ i < L, ω i = w (L - 1 - i)}

open Classical in
/-- The first return time to a set $A$, $r_A(x) = \min\{r \ge 1 \mid T^rx \in A\}$ (0 if there is no return). -/
noncomputable def retTime {X : Type*} (T : X → X) (A : Set X) (x : X) : ℕ :=
  if h : ∃ r, 1 ≤ r ∧ T^[r] x ∈ A then Nat.find h else 0

open Classical in
/-- The proportion of times $l < L$ satisfying the property $P$. -/
noncomputable def dens (P : ℕ → Prop) (L : ℕ) : ℝ := (((Finset.range L).filter P).card : ℝ) / L

/-- The frequency vector of a word: the proportion of the letter $s$ in a word $w$ of length $L$. -/
noncomputable def wordFreq {n : ℕ} (w : ℕ → Fin n) (L : ℕ) : Fin n → ℝ :=
  fun s => (((Finset.range L).filter (fun i => w i = s)).card : ℝ) / L

/-- A closed walk of length $L \ge 1$ in a finite labelled graph (the vertex sequence `v`, the label sequence `w`). -/
def IsClosedWalk {α : Type*} {V : ℕ} (E : Fin V → α → Fin V → Prop) (L : ℕ) (v : ℕ → Fin V) (w : ℕ → α) : Prop :=
  1 ≤ L ∧ v L = v 0 ∧ ∀ n < L, E (v n) (w n) (v (n + 1))

end Collatz.Buchi.R3.R5E
