import CollatzProof.Buchi.R3.R5E.Defs

/-!
# Statements of `R3/R5E` (`e2_*_stmt`, `e4_*_stmt`, `e5_*_stmt`, `e6_stmt`)

In the proof of `e2_1_stmt`, the edge labels follow the convention that the label of an edge is the class of its start state
(`sofic_of_InHk` in `U_SOF2.lean`); this does not appear in the statements.
The main claims here are those of `e2_*_stmt`, `e4_*_stmt`, `e5_*_stmt` and `e6_stmt` only
(four further claims, which are sketches, are outside them).
Correspondence:

* Parts 1–4 of the proposition: `e2_1_stmt`, `e2_2_stmt`, `e2_3_stmt`, `e2_4_stmt`.
* Parts 1, 2 of the lemma: `e4_1_stmt`, `e4_2_stmt`.
* Parts 1–3 of the corollary: `e5_1_stmt`, `e5_2_stmt`, `e5_3_stmt`.
* The proposition `e6_stmt`.
* Supplements for reading (outside the main claims; they follow from `R5A`): the written proof's form of
  $\mathcal O$, `O_paper_stmt`, and "the procedure halts ⇔ outside $\mathcal O$", `halts_iff_stmt`.
* Upstream statements (in neither `R5A` nor `R5N`, or components of `R5N`): `r5F_1_stmt` (with the existence of an
  ergodic maximizing measure), `r5H_1_stmt`, and the second half `r5L_2b_stmt` of a part of a proposition. The forms with these as hypotheses
  are `*_cond_stmt` (conditional; the hypotheses are to be removed once the upstream statements are proved).

**Family and hypotheses** (stated every time): (P2): $p$ prime, $K \ge 1$, $M' \ge 2$, $\gcd(p, M') = 1$, $M = p^KM'$, each class has a branch $(A_s, b_s, d_s)$
((G1), (F2)–(F4)), $\gcd(A_s, M') = 1$ for every branch, and **all classes are active** (`P2Map` of `R5A`). (a) is automatic (synchronous graph,
least-significant-digit alignment `Collatz.Buchi.encPair`), finite fibres, every step, finitely many exceptions, the pullback of $<$
(transitive, irreflexive, well-founded), in **one** base (`CondA` of `R5A`). These statements touch (a) only in the form "the procedure halts and whether it
holds is determined", and contain no claim varying the base (every base). $\mathcal O$ is `InO` of `R5A` (equivalent to the written proof's form by `O_paper_stmt`).

**Formulations not equivalent to the written proof (before, after, reason).** Except the third item of `e2_3_stmt` and `*_cond_stmt`, all are equivalent to
those of the written proof or stronger (as in `R5A`). **The third item of `e2_3_stmt` is weaker than that of the written proof**: it says only that a presenting graph **exists**;
that the graph is obtained by a finite procedure is not in the statement (defining the graph from the certificate of `HkIn` would give the informal strength).
`*_cond_stmt` are the conditional forms with the upstream `r5F_1_stmt`, `r5H_1_stmt`, `r5L_2b_stmt` as premises:
* Before: $\Sigma_g$ and the states are stated with points of $\hat{\mathbb Z}_M$. After: with positive integers (`SigmaSet`, `stOf`, `InHk`, `InAk`). Reason:
  no projective limit is constructed (as in `R5A`). Equivalent ($\Sigma_g$ is closed, the positive integers are dense, and following a prefix is clopen).
* Before: part 1 of the lemma, "almost everywhere on the natural extension, $\inf_{j \le 0}I(j) = -\infty$". After: the one-sided form "for every $k$,
  $\nu(h_m \le k) \to 0$ ($m \to \infty$)" (`e4_1_stmt`). Reason: Mathlib has no natural extension. Equivalence: by invariance under $\tilde S^{m}$,
  $\nu(h_m \le k) = \tilde\nu(-\min_{-m \le j \le 0}I(j) \le k)$ (the formula in the written proof of part 2), and the right-hand side decreases
  monotonically in $m$ to $\tilde\nu(\inf_{j \le 0}I(j) \ge -k)$. Hence "limit 0 for every $k$" ⇔ "$\tilde\nu(\inf_{j\le0}I(j) > -\infty) = 0$".
  The written proof of part 2 also uses only this one-sided form.
* Before: "determined / computed by a finite procedure" in parts 2, 3 of the proposition `e2_*_stmt` and in `e6_stmt`. After: computability (`Computable`)
  is not in the statements; as in `r5A_dec_stmt` of `R5A`, the form is "a parallel run of finite checks halts" and "the checks are correct" (`HkIn`, `HkOut`,
  `Halts`). $C_{>k}$ is `CStar`, defined by finitely many repetitions of the closure (the definition itself is a finite procedure). That each stage is a
  finite computation follows from the form of the definitions (the $C$ of `HkIn` is a search over a finite set of states of height $\le T$, and each part of
  `Halts` is a finite check by the equivalences of `Finite.lean` of `R5A`). The reading "finite checks express computability" is an assessment (as in `R5A`).
* Before: part 3 of the proposition, "also determined directly from the finite graph of part 1". After: with a graph presenting $\Sigma_g$, (a)
  ⇔ all weights of closed walks of length $\le V$ are less than 1 (the third item of `e2_3_stmt`). That the graph is computable from $(g, k)$
  is not in the statement (the form defining the graph from the certificate $C$ of `HkIn` is in neither the statements nor the lemmas shared between the modules).
  To build that form: `HkIn` does not require the elements of $C$ to be reachable, so prune to the part reachable within the graph from the initial vertex
  (by `path_realize` the pruned part consists of states of positive integers, so no change of types is needed).
* Before: the $C_{>k}$ of `e6_stmt` (the classes of the reachable abstract $\star$ states). After: `CStar` (the closure repeated as many times as there
  are abstract states). A subset of the informal set, with soundness (the first item) stated in the same form, so the statement is at least as strong. The
  one-step destinations are as in the written proof, and the iteration of `absReach` reaches a fixed point within the size of `absUniv`, so it is expected to equal
  the informal set (the statement then equivalent) (an assessment). Equality is not proved in Lean. The abstract step of a $\star$ state is the union over
  $h \in [k+1, k+1+K]$ and all lifts (`absSucc`; the same set of destinations as "all $h \ge k+1$" in the written proof).
* Before: part 1 of the corollary, "the frequencies are positive". After: the cylinder weights of $\nu$ are positive and the frequencies on typical paths tend to them (Birkhoff).

**Range of bases**: these statements have no quantification over bases ((a) is `CondA` in one base).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

/-! ## §1 Supplements for reading -/

/-- The informal $\mathcal O$: the tree is infinite, $\gamma = 1$, and there is no nonnegative loop with $\mu = 1$. Equivalent to `InO` of `R5A`
(the tree is infinite and there is neither (FG) nor any of the three kinds of evidence of `r5B_*`) (`r5C_1_stmt`, `r5C_4_stmt`, and the consequence `r5I_O`). -/
def O_paper_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), G.InO ↔ ¬ G.TreeFinite ∧ G.gam = 1 ∧ ¬ G.NeutralLoop

/-- The procedure halts ⇔ $g \notin \mathcal O$ (when it halts, the answer is correct by `r5A_stmt`, `r5B_*`, `r5C_*`, `r5I_stmt` of `R5A`).
This statement follows almost from the definitions (the definition of `InO`, and the second item and the first half of
the fourth item of `r5A_dec_stmt`). The content of the written proof's remark is obtained only together with `O_paper_stmt`. -/
def halts_iff_stmt : Prop := ∀ (p K M' : ℕ) (G : P2Map p K M'), Halts G ↔ ¬ G.InO

/-! ## §2 The proposition `e2_*_stmt` -/

/-- Part 1 of the proposition (hypotheses (P2) and all classes active, in `P2Map`): under (P2), with all classes active, if $g \in \mathcal H_k$, then $\Sigma_g$
is sofic, and the set of letter frequencies $\{\varphi(\nu)\}$ and $\mathcal U$ are polytopes with rational vertices. In particular $g \notin \mathcal O$. -/
def e2_1_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (k : ℕ), InHk G k →
    IsSofic (SigmaSet G) ∧ RatPolytope (FreqSet G) ∧ RatPolytope (USet G) ∧ ¬ G.InO

/-- Part 2 of the proposition (hypotheses (P2) and all classes active, in `P2Map`): for fixed $k$, whether $g \in \mathcal H_k$ is determined by a finite procedure: for some
$T$ the check for "in" or for "not in" passes (the parallel run halts), and both checks are correct. `HkOut G k T` bounds the witness $x$ of a violation and the time $l$ by
the same $T$, so even a shallow violation needs $T \ge x$ (at least 87568 in one example). This does not weaken the claim (it only concerns when the parallel run halts). -/
def e2_2_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (k : ℕ),
    (∃ T, HkIn G k T ∨ HkOut G k T) ∧ (∀ T, HkIn G k T → InHk G k) ∧ (∀ T, HkOut G k T → ¬ InHk G k)

/-- Part 3 of the proposition (hypotheses (P2) and all classes active, in `P2Map`; (a) is `CondA` of `R5A`: automatic (synchronous graph, least-significant-digit alignment), finite fibres, every step,
finitely many exceptions, the pullback of $<$ (transitive, irreflexive, well-founded), one base): for $g \in \mathcal H_k$, whether (a) holds is determined by a finite procedure: `Halts` holds, and (a) ⇔
(FG) for some $N$. Also directly from the finite graph of part 1: some graph with $V$ vertices presents $\Sigma_g$, and (a) ⇔ all closed walks of length $1 \le L \le V$ have label weight $\prod A/d < 1$. -/
def e2_3_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (k : ℕ), InHk G k →
    Halts G ∧ (G.CondA ↔ ∃ N, G.FG N) ∧
    ∃ (V : ℕ) (E : Fin V → Fin (p ^ K * M') → Fin V → Prop), SigmaSet G = PathLabels V E ∧
      (G.CondA ↔ ∀ L, 1 ≤ L → L ≤ V → ∀ (v : ℕ → Fin V) (w : ℕ → Fin (p ^ K * M')), v L = v 0 →
        (∀ n < L, E (v n) (w n) (v (n + 1))) → ∏ n ∈ Finset.range L, G.slope (w n) < 1)

/-- Part 4 of the proposition (hypotheses (P2) and all classes active, in `P2Map`): the maps
with $d'_s = 1$ for every class and the maps with $e_s = 0$ for every class are in $\mathcal H_0$. -/
def e2_4_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'),
    ((∀ s, G.dq s = 1) → InHk G 0) ∧ ((∀ s, padicValNat p (G.br s).A = 0) → InHk G 0)

/-! ## §3 The lemma `e4_*_stmt` and the corollary `e5_*_stmt` -/

/-- Part 1 of the lemma (the one-sided form, see the header note; hypotheses: (P2) and all classes active, built into `P2Map`): if
$g \in \mathcal O$ and $\nu$ is an ergodic invariant probability measure on $\Sigma_g$ maximizing $f$, then for every $k$, $\nu(h_m \le k) \to 0$
($m \to \infty$). Equivalent to the informal "almost everywhere on the natural extension, $\inf_{j \le 0}I(j) = -\infty$". -/
def e4_1_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M'))), G.InO → IsErgMax G ν →
    ∀ k : ℕ, Tendsto (fun m : ℕ => ν {ω | htSeq G ω m ≤ k}) atTop (𝓝 0)

/-- Part 2 of the lemma (hypotheses (P2) and all classes active, in `P2Map`): under the same hypotheses, for $\nu$-almost
every $\omega$ and every $k$, the density of the times of height $\le k$ is 0 (the null set does not depend on $k$). -/
def e4_2_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M'))), G.InO → IsErgMax G ν →
    ∀ᵐ ω ∂ν, ∀ k : ℕ,
      Tendsto (fun L : ℕ => (((Finset.range L).filter (fun l => htSeq G ω l ≤ k)).card : ℝ) / L) atTop (𝓝 0)

/-- Part 1 of the corollary (hypotheses (P2) and all classes active, in `P2Map`): under the same hypotheses, (i) on almost every path, for every $k$, the steps with $A' > 1$
and those with $d' > 1$ have frequency 0 at times of height $\le k$, (ii) the classes with $A' > 1$ and those with $d' > 1$ have positive weight (see `r5L_2b_stmt`), (iii) on
almost every path the frequencies of both kinds of steps converge to those weights (Birkhoff). Hence almost all $A'$-steps and $d'$-steps occur at unboundedly high places. -/
def e5_1_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M'))), G.InO → IsErgMax G ν →
    (∀ᵐ ω ∂ν, ∀ k : ℕ,
      Tendsto (fun L : ℕ =>
        (((Finset.range L).filter (fun l => htSeq G ω l ≤ k ∧ 1 < G.Ap (ω l))).card : ℝ) / L) atTop (𝓝 0) ∧
      Tendsto (fun L : ℕ =>
        (((Finset.range L).filter (fun l => htSeq G ω l ≤ k ∧ 1 < G.dq (ω l))).card : ℝ) / L) atTop (𝓝 0)) ∧
    0 < ν {ω | 1 < G.Ap (ω 0)} ∧ 0 < ν {ω | 1 < G.dq (ω 0)} ∧
    (∀ᵐ ω ∂ν,
      Tendsto (fun L : ℕ => (((Finset.range L).filter (fun l => 1 < G.Ap (ω l))).card : ℝ) / L) atTop
        (𝓝 (ν {ω | 1 < G.Ap (ω 0)}).toReal) ∧
      Tendsto (fun L : ℕ => (((Finset.range L).filter (fun l => 1 < G.dq (ω l))).card : ℝ) / L) atTop
        (𝓝 (ν {ω | 1 < G.dq (ω 0)}).toReal))

/-- Part 2 of the corollary (hypotheses (P2) and all classes active, in `P2Map`): if $g \in \mathcal A_k$ for some $k$, then $g \notin \mathcal O$. -/
def e5_2_stmt : Prop := ∀ (p K M' : ℕ) (G : P2Map p K M') (k : ℕ), InAk G k → ¬ G.InO

/-- Part 3 of the corollary (hypotheses (P2) and all classes active, in `P2Map`): if $g \in \mathcal H_k$, then $g \notin \mathcal O$ (another proof of `e2_1_stmt`). -/
def e5_3_stmt : Prop := ∀ (p K M' : ℕ) (G : P2Map p K M') (k : ℕ), InHk G k → ¬ G.InO

/-! ## §4 The proposition `e6_stmt` -/

/-- The proposition (hypotheses (P2) and all classes active, in `P2Map`): for the $C_{>k}$ of the finite over-approximating
graph with $P = K + k + 1$ (`CStar`, computed by a finite procedure), (i) soundness: every class that actually occurs at height
$> k$ is in $C_{>k}$, (ii) if $C_{>k}$ has no class with $A' > 1$, then $g \in \mathcal A_k$ (hence $g \notin \mathcal O$, and the
procedure halts), (iii) if it has no class with $d' > 1$, then $g \in \mathcal H_k$ (likewise). The converses are not claimed. -/
def e6_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (k : ℕ),
    (∀ x, 1 ≤ x → ∀ l, k < ht G x l → orb G x l ∈ CStar G k) ∧
    ((∀ s ∈ CStar G k, G.Ap s = 1) → InAk G k ∧ ¬ G.InO ∧ Halts G) ∧
    ((∀ s ∈ CStar G k, G.dq s = 1) → InHk G k ∧ ¬ G.InO ∧ Halts G)

/-- (i) and (iii) of `e6_stmt` (the part without measure-theoretic tools; the $g \notin \mathcal O$ of (iii)
goes by the route of `e2_1_stmt`, not through `e5_*_stmt`). Only (ii) of `e6_stmt` needs `e5_2_stmt`. -/
def e6_unc_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (k : ℕ),
    (∀ x, 1 ≤ x → ∀ l, k < ht G x l → orb G x l ∈ CStar G k) ∧
    ((∀ s ∈ CStar G k, G.dq s = 1) → InHk G k ∧ ¬ G.InO ∧ Halts G)

/-! ## §5 Upstream statements (components in neither `R5A` nor `R5N`, and components of `R5N`) and the forms with them as hypotheses -/

/-- (Also the opening of the upstream result with `r5H_1_stmt`.) Invariant probability measures on $\Sigma_g$ satisfy $\int f\,d\nu \le \log\gamma$, an ergodic
maximizing measure exists, with equality for maximizing measures. **Not among the statements of `R5A` or `R5N`** (the proofs of two results of `R5N` also use it). -/
def r5F_1_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'),
    (∀ ν, IsInvOn G ν → ∫ ω, fval G ω ∂ν ≤ Real.log G.gam) ∧ (∃ ν, IsErgMax G ν) ∧
    ∀ ν, IsErgMax G ν → ∫ ω, fval G ω ∂ν = Real.log G.gam

/-- If $g \in \mathcal O$ and $\nu$ is an ergodic measure maximizing $f$, then $\int\iota\,d\nu = 0$. **Not among the statements of `R5A` or
`R5N`** (a proof in `R5N` uses it). -/
def r5H_1_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M'))), G.InO → IsErgMax G ν →
    ∫ ω, (G.iota (ω 0) : ℝ) ∂ν = 0

/-- The second half (the "in particular" part) of part 2 of a proposition of `R5N`: if $g \in \mathcal O$ and $\nu$ is an ergodic measure maximizing $f$, then
both the classes with $A'_s > 1$ and the classes with $d'_s > 1$ have positive weight. **A component of `R5N`**. -/
def r5L_2b_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M'))), G.InO → IsErgMax G ν →
    0 < ν {ω | 1 < G.Ap (ω 0)} ∧ 0 < ν {ω | 1 < G.dq (ω 0)}

/-- Conditional: `e4_1_stmt` with the upstream `r5F_1_stmt` and `r5H_1_stmt` as hypotheses (to be removed once the upstream statements are proved). -/
def e4_1_cond_stmt : Prop := r5F_1_stmt → r5H_1_stmt → e4_1_stmt

/-- Conditional: `e4_2_stmt`. -/
def e4_2_cond_stmt : Prop := r5F_1_stmt → r5H_1_stmt → e4_2_stmt

/-- Conditional: `e5_1_stmt` (also with `r5L_2b_stmt` as a hypothesis). -/
def e5_1_cond_stmt : Prop := r5F_1_stmt → r5H_1_stmt → r5L_2b_stmt → e5_1_stmt

/-- Conditional: `e5_2_stmt`. -/
def e5_2_cond_stmt : Prop := r5F_1_stmt → r5H_1_stmt → r5L_2b_stmt → e5_2_stmt

/-- Conditional: `e6_stmt` ((ii) goes through `e5_2_stmt`). -/
def e6_cond_stmt : Prop := r5F_1_stmt → r5H_1_stmt → r5L_2b_stmt → e6_stmt

end Collatz.Buchi.R3.R5E
