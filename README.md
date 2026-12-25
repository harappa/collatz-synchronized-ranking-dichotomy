# Synchronized rankings of generalized Collatz maps: disjunctively well-founded transition invariants and maps outside the dichotomy

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25465940.svg)](https://doi.org/10.5281/zenodo.25465940)

This repository contains the Lean 4 formalization accompanying revision r3 of the preprint *Synchronized rankings of
generalized Collatz maps: disjunctively well-founded transition invariants and maps outside the dichotomy* by Hiroyuki
Nashida (Zenodo, 2026, doi:[10.5281/zenodo.25465940](https://doi.org/10.5281/zenodo.25465940)). Every numbered result of Sections
2-13 of the paper, including the results whose statements are recorded in Appendix
A.1, is kernel-checked, except part (c) of the supporting Lemma 9.33, which in the form
stated in the paper is proved on paper only (a weaker form is kernel-checked; see "What rests on the paper, on
computation or on reading"): the formal status line after the result names the Lean theorem whose statement it
is, which is one of the 551 theorems `paper_<label>` of the root module `CollatzProof.Buchi.R3.Root`
(listed below), or, for the results kept without change from revision r2, a declaration of the formalization of
revision r2, or, for some supporting lemmas and remarks, another declaration of the formalization. The
theorems use at most Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
project-specific axioms. A few results assume a published theorem that is not in Mathlib (theorems of Matveev, Maynard,
Baker and Parikh): such a theorem is transcribed as a Lean proposition, the transcription is not proved in the
formalization, and it appears as an explicit hypothesis of the Lean statement, so the result is proved only under that
hypothesis (38 of the 551 theorems of the root module; see "External theorems stated as
hypotheses"). The only dependency is Mathlib. The results say that certificates of termination of stated forms do not
exist; they say nothing about the truth of the Collatz conjecture, which the paper does not prove. The folder
`computations/` keeps, unchanged from revision r2, two Walnut scripts and their logs, as cross-checks on which no
result depends (see "Computations").

## Main theorems

The theorems of the four main sections of the paper (Sections 9-12) among the results
named in its introduction, with the headings that the paper gives them. What each attribution line says, including
what is contained in the cited work, is in the paper and in "The main statements" below; "none" means that the
attribution line cites no work.

| Paper | Heading in the paper | Root entry | File of the Lean statement | Works cited in the attribution line |
|---|---|---|---|---|
| Theorem 9.1 | transitive irreflexive relations, descent within $K$ steps | `Root.paper_dwf_transitive_irreflexive_window` | `CollatzProof/Buchi/R3/H7/Statements.lean` | [CarryFinch26], [W26], [Sharpe26] |
| Theorem 9.3 | descent along all eligible paths forces an infinite descending clique | `Root.paper_dwf_eligible_paths_chain` | `CollatzProof/Buchi/R3/H7/Statements.lean` | [CarryFinch26], [W26], [Numlogic] |
| Theorem 9.14 | $P_B$ has no $k$-automatic disjunctively well-founded transition invariant | `Root.paper_dwf_program_pb_no_automatic_ti` | `CollatzProof/Buchi/R3/PB/Statements.lean` | [CarryFinch26], [Numlogic], [W26], [PR04], [ManganoCov26] |
| Theorem 10.10 | every-step descent off a set of density zero | `Root.paper_density_failure_lower_density_explicit` | `CollatzProof/Buchi/R3/H4/Statements.lean` | [Numlogic], [W26] |
| Theorem 10.24 | long waits in the odd bases | `Root.paper_odd_base_failure_count_odd_base` | `CollatzProof/Buchi/R3/H5/Statements.lean` | none |
| Theorem 10.21 | many points wait $n$ steps | `Root.paper_count_failure_count_even_base` | `CollatzProof/Buchi/R3/H5/Statements.lean` | [Mangano26] |
| Theorem 10.42 | failures of every late width | `Root.paper_long_wait_failure_every_length_even_base` | `CollatzProof/Buchi/R3/F22a/Statements.lean` | [Mangano26] |
| Theorem 11.6 | several bases | `Root.paper_mixed_base_union_of_bases` | `CollatzProof/Buchi/R3/Y2U/Statements.lean` | none |
| Theorem 11.14 | rational readers | `Root.paper_reader_rational_reader_wide` | `CollatzProof/Buchi/R3/RatRd/Statements.lean` | [ManganoCov26] |
| Theorem 12.3 | componentwise orders | `Root.paper_level_componentwise_order` | `CollatzProof/Buchi/R3/Q5ORD/Statements.lean` | [Vasilyev26] |
| Theorem 12.33 | any threshold | `Root.paper_four_thirds_barrier_any_threshold` | `CollatzProof/Buchi/R3/Y6A/Statements.lean` | none |
| Theorem 12.59 | characterization through loops and fine abstraction graphs | `Root.paper_outside_sync_rank_characterization` | `CollatzProof/Buchi/R3/H1h/Statements.lean` | none |
| Theorem 12.60 | bounded forms | `Root.paper_outside_finite_check_bounded_forms` | `CollatzProof/Buchi/R3/H1h/Statements.lean` | none |

## Paper

- **Author:** Hiroyuki Nashida
- **Title:** Synchronized rankings of generalized Collatz maps: disjunctively well-founded transition invariants and maps
  outside the dichotomy
- **Preprint:** Zenodo, 2026, revision r3
- **DOI:** [10.5281/zenodo.25465940](https://doi.org/10.5281/zenodo.25465940) (all revisions of the preprint; it
  resolves to the latest revision)
- **Lean formalization:** this repository (Section 17 "Formalization and level of verification" and
  Appendix A "The Lean names of the results" of the paper); the Walnut cross-checks in `computations/`
  are described in Appendix B "Computations" of the paper
- **Earlier revision:** revision r2 of the paper (Zenodo, 2026, doi:[10.5281/zenodo.25465941](https://doi.org/10.5281/zenodo.25465941)),
  with the files of tag `r2` of this repository. `CHANGES.md` lists the changes from r2, beginning with the
  corrections.
- **Related:** Theorem D of the paper is a counterpart, for a different class of certificates, of Theorem D(1) of
  *Expanding cycles are not enough: a dichotomy for termination certificates of generalized Collatz maps* (Part I;
  Zenodo, 2026, doi:[10.5281/zenodo.23081447](https://doi.org/10.5281/zenodo.23081447)).
- **Series:** Part IV of a series on termination certificates for Collatz-type maps. Parts I-III are the preprints
  doi:[10.5281/zenodo.23081447](https://doi.org/10.5281/zenodo.23081447),
  doi:[10.5281/zenodo.23081491](https://doi.org/10.5281/zenodo.23081491) and
  doi:[10.5281/zenodo.23147025](https://doi.org/10.5281/zenodo.23147025) (Zenodo, 2026).
- **Dependence:** this formalization imports nothing but Mathlib. Four files outside `CollatzProof/Buchi`
  (`CollatzProof/Core/Defs.lean`, `CollatzProof/Defs.lean`, `CollatzProof/Fiber.lean` and `CollatzProof/M1/Defs.lean`,
  imported by two modules of `CollatzProof/Buchi/R3/LexMax`) are copies of the files of the same names in the Lean code
  accompanying another preprint by the same author, which is not part of this series (*A strict improvement of the
  Terras-type bound for integers with long Collatz stopping times*, Zenodo, 2026,
  doi:[10.5281/zenodo.22986641](https://doi.org/10.5281/zenodo.22986641)); after removing comments, the code of
  `CollatzProof/Core/Defs.lean` and `CollatzProof/Defs.lean` is also that of the files of the same names in the Lean
  code of Part II. Apart from these files, this formalization does not use the Lean code of Parts I-III. The four
  files are, byte for byte, the files of the same names in the published Lean code of that other preprint.

Revision r3. This repository accompanies revision r3 of the paper; the revision number is incremented with every
revision of the paper and of this repository, and the files of revision rN carry the tag `rN`. The files were
prepared from the author's working repository (not public); the Lean code there is identical to the code here after
removing comments.

## Abstract

We study $k$-automatic relations (those recognized by a finite automaton that reads the base-$k$ digits of two numbers in parallel, least significant digits aligned; "automatic" does not refer to automated proving) as termination certificates for the shortcut Collatz map $T$ and for generalized Collatz maps. That no transitive well-founded automatic relation lets $T$ descend at every integer above $2$ is contained in a Lean theorem of EvanOman in every base, and for base $2$ in work of Mangano and in an rStation manuscript. We prove further barriers in every base; parts of them, among them most cases in the bases $2^e$ (through a classical reduction to base $2$), are contained in that work or, in our unchecked reading, obtainable by modifying its proofs, as the introduction details. No well-founded automatic relation, transitive if the base is odd, lets $T$ descend at every later visit above $2$ to a non-empty union of residue classes modulo a power of $2$. For a transitive irreflexive automatic relation $\prec$, well-founded or not, above every cut-off and for every $K$ some $x$ has $T^j(x)\not\prec x$ for $1\le j\le K$. Neither the Collatz program nor a terminating program $P_B$ has a $k$-automatic disjunctively well-founded transition invariant in the sense of Podelski and Rybalchenko (base $2$: rStation; for the Collatz program with each relation automatic, also Lean code of Mangano). For transitive well-founded automatic relations, the integers $n>2$ with no descent from $n$ to $T(n)$ have an explicit positive lower density. For generalized maps with prime-power modulus we characterize, through a return map, when an automatic ranking with finite fibres that decreases outside a finite set exists (related special cases: Vasilyev). These barriers exclude certificates of the stated forms only and say nothing about whether the Collatz conjecture holds. The numbered results are kernel-checked in Lean 4 with Mathlib, except one marked part of a lemma, which is proved on paper only; some assume a transcribed theorem of Matveev, Maynard, Baker or Parikh; no human expert has checked the proofs. Corrects revision r2.

*What is verified in Lean.* Every numbered result of Sections 2-13, and every
statement recorded in Appendix A.1, is followed in the paper by a formal status line that names the Lean
theorem whose statement it is (for part (c) of Lemma 9.33, a weaker form; see below). For most results this is a theorem `paper_<label>` of the root module
`CollatzProof.Buchi.R3.Root`: it repeats the statement of the theorem it restates and is proved by citing it, so that
the kernel checks that the two statements agree (the table "Results of the paper and their names in Lean" below, and
Appendix A of the paper). The results kept without change from revision r2 name declarations of the
formalization of revision r2 (the table "Results kept from the second revision" below, and Appendix A.2 of
the paper), and for some supporting lemmas and remarks the status line names other declarations of the formalization
(the table "Results named by other declarations" below). The definitions of the
paper are Lean definitions named in their status lines, except Definition 7.18 and Definition 9.10, which describe forms of
hypotheses that appear in the Lean statements. The results that assume a transcription of a published theorem say so
in their status line ("Kernel-checked, assuming Hypothesis X").

## The main statements

The statements below are those of the root entries for a selection of the results that the introduction of the paper
(Section 1) names, in the order in which it names them (a result that it names twice appears twice);
all root entries, among them the supporting lemmas named in its paragraph "How to read the paper", are in the table
below. Corollary 7.13 is left out: each of its four root entries states an implication
between the statements of two theorems that are also kernel-checked separately, so its type alone does not show that
the conclusion is derived from the hypothesis (the Lean proofs, in `CollatzProof/Buchi/R3/PM2aX1/U_SEGL.lean` and
`U_TOPB.lean`, derive it, as the paper says; the comments in `PM2aX1/Statements.lean` that say that these four are
closed without using the hypothesis describe an earlier version of these proofs). Each block gives first
the attribution line of the result in
the paper, which says what is contained in earlier work, and then the theorem of the root module as it appears
in `CollatzProof/Buchi/R3/Root.lean`, and the definitions `..._stmt` and `..._base` that its statement names, directly
or through one further definition (comments removed; a comment line gives the file and the namespace of each
definition). The names in the statement of a root theorem are relative to the namespace `Collatz.Buchi.R3`.
`verify/Probe.lean` prints the statement of every root entry with `#check`, with all names in full.

Conventions (Section 2 of the paper): the automata are the deterministic finite automata `DFA` of
Mathlib, which read a word (a list) from its head, and the type of states of an automaton is an arbitrary finite type
(the hypothesis `Fintype`). `Nat.digits k n` is the base-$k$ representation of $n$ from the least significant digit,
without leading zeros, and empty for $n = 0$. The pair word `encPair k y x` aligns the least significant digits and pads
the shorter representation with the digit $0$ (Definition 2.1); the pair word
`TopShort.encTop k y x` aligns the leading digits, the blank being `none` and a digit $d$ being `some d` (Definition
2.2). In `RelRecognizedBy k R N` the relation `R y x` stands for $y \prec x$: the second argument
is the larger point, and "$T$ descends at $n$" is `R (T n) n`. `f^[j]` is the $j$-th iterate of `f`. Natural-number
division rounds down. In the root statements every base that occurs as a variable is at least $2$ by a hypothesis:
`2 ≤ k` (in some statements `2 ≤ b`), `3 ≤ k` together with `Odd k` or `k % 2 = 1`, `4 ≤ k` together with `Even k`,
`F12.NotPowTwo k` (which contains `2 ≤ k`), or `k = 2 ^ e` with `1 ≤ e` (`H7.PowTwoBase k`), `k = 2 ^ e * 3 ^ c` with `1 ≤ e` and `1 ≤ c`,
`k = 2 ^ e * k'` with `1 ≤ e` and an odd `k' ≥ 3`, or `∀ l, 2 ≤ k l` for a family of bases; the exception is Lemma
6.16 (`Root.paper_ret_guard_hit_iff_class_guard`,
`Root.paper_ret_odd_base_guard_iff`), which is stated for every `k` (every odd `k`) and, for `k ≤ 1`, reads the pair
words from the lists `Nat.digits k`, as the paper says. Some statements use the letters `k` and `b` for quantities
that are not bases.

**Lemma 2.17**. Root entry `Root.paper_rt_recognized_low`.

*Attribution in the paper:* This is an instance of the classical fact that relations definable in Presburger arithmetic are $k$-automatic in every base $k\ge2$ ([BHMV], see [HS21, Fact 1.1]); the relation $R_T$ is so definable.

The Lean statement:

```lean
theorem paper_rt_recognized_low : F34.orderRecLow_stmt :=
  @Paper.r3_F4_orderRecLow

-- CollatzProof/Buchi/R3/F34/Statements.lean, namespace Collatz.Buchi.R3.F34
def orderRecLow_stmt : Prop :=
  ∀ k, 2 ≤ k → ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ), RelRecognizedBy k RT N
```

**Lemma 2.18**. Root entry `Root.paper_rt_recognized_top`.

*Attribution in the paper:* In base $2$ the argument of [Mangano26, §9] as written gives this. For the bases $2^e$ with $e\ge2$ and for the bases that are not powers of $2$ we did not find this statement in the work we searched (Section 14); in our reading it follows in a few lines from classical results on automatic relations [BHMV] and on numeration systems [FS93, Proposition 2.1, Corollary 2.5].

The Lean statement:

```lean
theorem paper_rt_recognized_top : F34.orderRecTop_stmt :=
  @Paper.r3_F4_orderRecTop

-- CollatzProof/Buchi/R3/F34/Statements.lean, namespace Collatz.Buchi.R3.F34
def orderRecTop_stmt : Prop :=
  ∀ k, 2 ≤ k → ∃ (σ : Type) (_ : Fintype σ) (A : DFA (Option ℕ × Option ℕ) σ),
    TopShort.RelRecognizedTop k RT A
```

**Proposition 2.19**. Root entry `Root.paper_rt_wf_iff_collatz`.

*Attribution in the paper:* This is contained in [Numlogic] (`MESSAGE_BOARD.md` of its repository, entries of 16 December 2026, 19:02 and 20:49 UTC, and of 17 December 2026, 15:34 UTC; research note `notes/independent-heads.md`, 17 December 2026), which states it for the relation with $x>1$ in place of $x>2$.

The Lean statement:

```lean
theorem paper_rt_wf_iff_collatz : F34.orderWF_stmt :=
  @Paper.r3_F4_orderWF

-- CollatzProof/Buchi/R3/F34/Statements.lean, namespace Collatz.Buchi.R3.F34
def orderWF_stmt : Prop := WellFounded RT ↔ CollatzConj
```

**Theorem 4.24** (a ranking bounds the excursions). Root entry `Root.paper_dicho_excursion_bound_explicit`.

*Attribution in the paper:* We did not find this statement in the work we searched (Section 14). The proof rests on a classical lemma, the Constant Growth Lemma for automatic structures of Khoussainov and Nerode [KN95], in the form of [KMin08b, Lemma 1] (we have not seen [KN95] itself); here it appears as Lemmas 3.1 and 3.2.

The Lean statement:

```lean
theorem paper_dicho_excursion_bound_explicit : F7.ab_gen_stmt.{u} :=
  @Paper.r3_F7_ab_gen

-- CollatzProof/Buchi/R3/F7/Statements.lean, namespace Collatz.Buchi.R3.F7
def ab_gen_stmt.{u} : Prop :=
  ∀ (D : Set ℕ) (g : ℕ → ℕ) (k : ℕ) (σ : Type u) [Fintype σ] (N : DFA (ℕ × ℕ) σ)
    (Φ : ℕ → ℕ) (F : Finset ℕ),
    2 ≤ k → GraphRecognizedBy k Φ N → (∀ v, (Φ ⁻¹' {v}).Finite) →
    (∀ n ∈ D, n ∉ F → Φ (g n) < Φ n) →
    ∀ n j, 1 ≤ n → (∀ i < j, g^[i] n ∈ D) →
      g^[j] n ≤
        (k ^ Fintype.card σ * k ^ Fintype.card σ * k * k + k ^ Fintype.card σ * k ^ Fintype.card σ * k
          + k ^ Fintype.card σ * k * (F.filter (· ∈ D)).sup (fun f => Φ (g f))
          + k ^ Fintype.card σ) * n +
        (k ^ Fintype.card σ * k ^ Fintype.card σ * k * k + k ^ Fintype.card σ * k ^ Fintype.card σ * k
          + k ^ Fintype.card σ * k * (F.filter (· ∈ D)).sup (fun f => Φ (g f))
          + k ^ Fintype.card σ)
```

**Theorem 4.29** (maps with several branches). Root entry `Root.paper_dicho_nondet_dichotomy`.

*Attribution in the paper:* First statement: part of this is contained in [Vasilyev26, Theorem 5.11] (for the maps of that theorem, see the attribution of Proposition 4.25, the equivalence (c)$\Leftrightarrow$(a$''$)); for the rest we did not find this statement in the work we searched (Section 14). Second statement: we did not find this statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_dicho_nondet_dichotomy : F7.z44_D_stmt :=
  @Paper.r3_F7_z44_D

-- CollatzProof/Buchi/R3/F7/Statements.lean, namespace Collatz.Buchi.R3.F7
def z44_D_stmt : Prop :=
  ∀ (M : ℕ) (G : NDMap M), G.CopF1 → G.NoNeutral →
    (G.CondA ↔ G.CondB) ∧ (G.CondB ↔ G.CondC) ∧ (G.CondA ↔ G.CondA') ∧ (G.CondA ↔ G.CondA'')
```

**Theorem 9.1** (transitive irreflexive relations, descent within $K$ steps). Root entry `Root.paper_dwf_transitive_irreflexive_window`.

*Attribution in the paper:* For $k=2$ this is [CarryFinch26, Theorem 2], whose automata read the two binary numerals from the most significant digit and pad the shorter one on the left with zeros, which aligns the place values as our least-significant-digit alignment does; well-foundedness is not assumed there either. For $k=2^e$ it follows from the case $k=2$ by the classical reduction of $2^e$-automatic relations to $2$-automatic ones; the reduction is not in [CarryFinch26]. For the bases that are not powers of $2$ we did not find this statement in the work we searched (Section 14); the special case of Corollary 9.2 in which $\prec$ is moreover well-founded follows for $B\le2$ from Theorem A (for $B=2$ it is Theorem A), contained in [W26], theorem `no_synchronous_automatic_wf_collatz_srs`, and is contained in the statement of [W26], through the reduction of the small points in Section 6.1, for the cut-offs $B$ to which that reduction applies (among them $B\le5$); for every $B$ the proof of [W26] gives it, as written for $B\le1999$ and with the small change for larger $B$ (Section 6.1; see the attribution of Corollary 9.2). For the relations defined by bounded multiplicative potentials with finite-state weights, the conclusion without the requirement that $x$ be fast is contained, in our reading, in [Sharpe26, Corollary 4.4] (Section 14, paragraph "Bounded multiplicative potentials").

The Lean statement:

```lean
theorem paper_dwf_transitive_irreflexive_window : H7.thm2sharp_all_stmt.{u} :=
  @Paper2.r3w2_H7_thm2sharp_all

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
abbrev thm2sharp_all_stmt : Prop := thm2sharp_base.{u} (fun k => 2 ≤ k)

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
def thm2sharp_base (P : ℕ → Prop) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B K : ℕ, 1 ≤ K → ∃ x, Good B x ∧ ∀ j, 1 ≤ j → j ≤ K → ¬ R (T^[j] x) x
```

**Corollary 9.2** (transitive irreflexive relations, descent at every step above $B$). Root entry `Root.paper_dwf_transitive_irreflexive_window_cor`.

*Attribution in the paper:* For $k=2$ this is contained in [CarryFinch26, Theorem 2] (the case $K=1$); for $k=2^e$ it follows by the reduction to base $2$, which is not in [CarryFinch26]. For the bases that are not powers of $2$, the special case in which $\prec$ is moreover well-founded follows for $B\le2$ from Theorem A (Theorem 5.16; for $B=2$ it is Theorem A), contained in [W26], theorem `no_synchronous_automatic_wf_collatz_srs`, and is contained in the statement of [W26], through the reduction of the small points in Section 6.1, for the cut-offs $B$ to which that reduction applies (among them $B\le5$); for every $B$ the proof of [W26] gives it, as written for $B\le1999$ and with the small change for larger $B$ (Section 6.1), since it is Corollary 7.23 with $X_0=B+1$ (see the attribution there). Without well-foundedness we did not find the statement for these bases in the work we searched (Section 14). For the relations defined by bounded multiplicative potentials with finite-state weights, the statement is contained, in our reading, in [Sharpe26, Corollary 4.4] (Section 14, paragraph "Bounded multiplicative potentials").

The Lean statement:

```lean
theorem paper_dwf_transitive_irreflexive_window_cor : H7.cor2sharp_all_stmt.{u} :=
  @Paper2.r3w2_H7_cor2sharp_all

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
abbrev cor2sharp_all_stmt : Prop := cor2sharp_base.{u} (fun k => 2 ≤ k)

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
def cor2sharp_base (P : ℕ → Prop) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B : ℕ, ¬ ∀ n, B < n → R (T n) n
```

**Theorem 9.3** (descent along all eligible paths forces an infinite descending clique). Root entry `Root.paper_dwf_eligible_paths_chain`.

*Attribution in the paper:* For $k=2$ this is contained in [CarryFinch26, Theorem 3] (first sentence), whose fast and good numbers and eligible paths are those of Definitions 2.14 and 2.15; for $k=2^e$ it follows by the reduction to base $2$, which is not in [CarryFinch26]. For the bases that are not powers of $2$ we did not find this statement in the work we searched (Section 14); in our reading the case $m=1$ of Corollary 9.7(iv) is contained in the statement of [W26], theorem `no_synchronous_automatic_wf_collatz_srs`. The theorem itself is not contained in the statement of [Numlogic], theorem `SyncCover.misses_regular`; its consequence Corollary 9.7(v) for $k=2$ is (see the attribution of that corollary).

The Lean statement:

```lean
theorem paper_dwf_eligible_paths_chain : H7.thm3k_all_stmt.{u} :=
  @Paper2.r3w2_H7_thm3k_all

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
abbrev thm3k_all_stmt : Prop := thm3k_base.{u} (fun k => 2 ≤ k)

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
def thm3k_base (P : ℕ → Prop) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k → ∀ B K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x t, Eligible B K x t → R (T^[t] x) x) →
      ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, Good B (a i)) ∧ ∀ i j, i < j → R (a j) (a i)
```

**Corollary 9.7** (eligible pairs and finite unions of well-founded relations). Root entry `Root.paper_dwf_eligible_pairs_no_disjunctive_wf`.

*Attribution in the paper:* For $k=2$, part (i) is the second sentence of [CarryFinch26, Theorem 3] (finite unions of well-founded relations, no transitivity), and parts (ii)-(v) are contained in it. Part (v) for $k=2$ is moreover contained, in a stronger form (every cut-off in place of $2$, and $T^t(x)\ne x$), in the statement of [Numlogic], theorem `SyncCover.misses_regular` (committed on 17 December 2026; Section 14 gives the translation of its automata), which assumes no transitivity (it assumes that each relation is $2$-automatic, which implies that the union is, by Lemma 9.6). Parts (i), (ii) and (iv) are not contained in that statement, since their relations $\prec_l$ need not be automatic one by one; part (iii) is close to it, but that statement does not say that the points of the pair are fast, so it does not give an eligible path. For $k=2^e$ these parts follow by the reduction to base $2$, which is in neither work. Part (vi) is Theorem A (Theorem 5.16), contained in [W26], theorem `no_synchronous_automatic_wf_collatz_srs`, for every base. For the bases that are not powers of $2$, in our reading the case $m=1$ of (iv) and (v) is contained in the statement of [W26]; for $m\ge2$, and in (i) for relations $\prec_l$ that are not automatic, we did not find the statements in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_dwf_eligible_pairs_no_disjunctive_wf : H7.cor3k_disj_all_stmt.{u} ∧ H7.cor3k_auto_all_stmt.{u} ∧ H7.cor3k_each_all_stmt.{u} ∧ H7.cor3k_Mfull_all_stmt.{u} ∧ H7.cor3k_Mfull_each_all_stmt.{u} ∧ H7.thmA_base.{u} (fun k => 2 ≤ k) :=
  @Paper2.r3w2_H7_cor3k_all

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
abbrev cor3k_disj_all_stmt : Prop := cor3k_disj_base.{u} (fun k => 2 ≤ k)

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
abbrev cor3k_auto_all_stmt : Prop := cor3k_auto_base.{u} (fun k => 2 ≤ k)

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
abbrev cor3k_each_all_stmt : Prop := cor3k_each_base.{u} (fun k => 2 ≤ k)

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
abbrev cor3k_Mfull_all_stmt : Prop := cor3k_Mfull_base.{u} (fun k => 2 ≤ k)

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
abbrev cor3k_Mfull_each_all_stmt : Prop := cor3k_Mfull_each_base.{u} (fun k => 2 ≤ k)

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
def thmA_base (P : ℕ → Prop) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ¬ ∀ n, 2 < n → R (T n) n

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
def cor3k_disj_base (P : ℕ → Prop) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k → ∀ B K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x t, Eligible B K x t → R (T^[t] x) x) →
      ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
        ¬ ∀ y x, R y x → ∃ l, W l y x

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
def cor3k_auto_base (P : ℕ → Prop) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k → ∀ B K : ℕ, 1 ≤ K →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
        ¬ ∀ x t, Eligible B K x t → ∃ l, W l (T^[t] x) x

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
def cor3k_each_base (P : ℕ → Prop) : Prop :=
  ∀ {k : ℕ}, P k → ∀ B K : ℕ, 1 ≤ K →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {τ : Fin m → Type u} [∀ l, Fintype (τ l)] (N : ∀ l, DFA (ℕ × ℕ) (τ l)),
        (∀ l, RelRecognizedBy k (W l) (N l)) →
        ¬ ∀ x t, Eligible B K x t → ∃ l, W l (T^[t] x) x

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
def cor3k_Mfull_base (P : ℕ → Prop) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
        ¬ ∀ y x, Mfull y x → ∃ l, W l y x

-- CollatzProof/Buchi/R3/H7/Statements.lean, namespace Collatz.Buchi.R3.H7
def cor3k_Mfull_each_base (P : ℕ → Prop) : Prop :=
  ∀ {k : ℕ}, P k →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {τ : Fin m → Type u} [∀ l, Fintype (τ l)] (N : ∀ l, DFA (ℕ × ℕ) (τ l)),
        (∀ l, RelRecognizedBy k (W l) (N l)) →
        ¬ ∀ y x, Mfull y x → ∃ l, W l y x
```

**Lemma 9.12** (the programs $P_B$ with $B\ge 1$ terminate). Root entry `Root.paper_dwf_program_pb_halts`.

*Attribution in the paper:* Elementary, from the definition of fast numbers (Definition 2.14).

The Lean statement:

```lean
theorem paper_dwf_program_pb_halts : PB.halts_stmt :=
  @Paper4.r3w4_PB_halts

-- CollatzProof/Buchi/R3/PB/Statements.lean, namespace Collatz.Buchi.R3.PB
def halts_stmt : Prop := ∀ B : ℕ, 1 ≤ B → WellFounded (stepPB B)
```

**Theorem 9.14** ($P_B$ has no $k$-automatic disjunctively well-founded transition invariant). Root entry `Root.paper_dwf_program_pb_no_automatic_ti`.

*Attribution in the paper:* For $k=2$, parts (i) and (ii) are contained in the second sentence of [CarryFinch26, Theorem 3], applied to the eligible paths of $(B,1)$, whose endpoint pairs lie in $R_B^+$; for $k=2^e$ they follow by the reduction to base $2$, which is not in [CarryFinch26]. Part (ii) for $k=2$ is close to the statement of [Numlogic], theorem `SyncCover.misses_regular`, which gives, above every cut-off, $x$ and $T^t(x)$ with $t\ge1$ such that $T^t(x)$ is below $x$ in none of the relations, without transitivity; that statement does not say that the points of the pair are fast, so it does not give a pair of $R_B^+$, and we have not determined whether part (ii) follows from it. For the bases that are not powers of $2$ and $m=1$, this is close to [W26], theorem `no_synchronous_automatic_wf_collatz_srs`; we have not determined whether it follows from it. In our reading we expect that it can also be obtained by modifying the proof of [W26], but we have not checked this. For $m\ge2$ we did not find the statements in the work we searched (Section 14). The formulation in the terms of [PR04] for the Collatz process itself, whose termination is not known, is in the note `notes/finite-ranking-cover.md` of [Numlogic] and on page 2 of [ManganoCov26] (see the remark after Definition 9.11); there it is not stated for a terminating program. We did not find the formulation as a terminating program without a $k$-automatic disjunctively well-founded transition invariant, nor part (iii), in the work we searched (Section 14); on 24 December 2026 we also searched arXiv, GitHub (repository search), Zenodo and the titles and abstracts of the rStation manuscripts for this formulation, with the phrases "automatic transition invariant", "regular transition invariant" and "disjunctively well-founded", and with "transition invariant" together with "automatic", "regular", "terminating" or "halting", and did not find it.

The Lean statement:

```lean
theorem paper_dwf_program_pb_no_automatic_ti : PB.noAutoTI_stmt.{u} :=
  @Paper4.r3w4_PB_noAutoTI

-- CollatzProof/Buchi/R3/PB/Statements.lean, namespace Collatz.Buchi.R3.PB
def noAutoTI_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ B : ℕ,
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
        ¬ ∀ y x, Relation.TransGen (stepPB B) y x → ∃ l, W l y x
```

**Theorem 10.10** (every-step descent off a set of density zero). Root entry `Root.paper_density_failure_lower_density_explicit`.

*Attribution in the paper:* For $k=2$, and for the bases $2^e$ through the reduction to base $2$, the qualitative statements (ii) and (iii) are contained in [Numlogic] (the theorem `oneStep_density`, in the repository since 16 December 2026; a claim of that repository). For the bases that are not powers of $2$, in our reading we expect that (ii) and (iii) can also be obtained by modifying the proof of `oneStep_density` in [Numlogic], but we have not checked this. In our reading we also expect (iii) from a modification of the proof of [W26], with a density argument (Corollary 7.13 and Section 6.1), but we have not checked this. We did not find the explicit bound (i) in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_density_failure_lower_density_explicit : H4.densS_explicit_stmt.{u} :=
  @Paper2.r3w2_H4_densS_explicit

-- CollatzProof/Buchi/R3/H4/Statements.lean, namespace Collatz.Buchi.R3.H4
def densS_explicit_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      LDGe (EPrec R) (k - 1) (k ^ (2 * fLow k (Fintype.card σ) + 2))
```

**Theorem 8.10** (exceptional sets of upper density zero, leading-digit alignment). Root entry `Root.paper_density_top_failure_lower_density_explicit`.

*Attribution in the paper:* In our reading we expect that the qualitative statements (ii) and (iii), in every base, can also be obtained by modifying the proof of the theorem `oneStep_density` of [Numlogic] (base $2$, least-significant-digit alignment; a claim of that repository), but we have not checked this. In our reading we also expect (iii) from a modification of the proof of [W26], with a density argument (Corollary 7.13 and Section 6.1), but we have not checked this. We did not find the explicit bound of (i) or the last statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_density_top_failure_lower_density_explicit : H4.densSUp_explicit_stmt.{u} :=
  @Paper2.r3w2_H4_densSUp_explicit

-- CollatzProof/Buchi/R3/H4/Statements.lean, namespace Collatz.Buchi.R3.H4
def densSUp_explicit_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      LDGe (EPrec R) (k - 1) (k ^ (2 * fUp k (Fintype.card σ) + 2))
```

**Proposition 8.15** (upper density at most $1/6$ does not suffice). Root entry `Root.paper_psi_top_density_upper_bound_false`.

*Attribution in the paper:* We did not find this statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_psi_top_density_upper_bound_false : ∀ p q : ℕ, q ≤ 6 * p → ¬ PsiEx.densSUp_le_stmt p q :=
  @Paper4.r3w4_PsiEx_not_densSUp_le

-- CollatzProof/Buchi/R3/PsiEx/Statements.lean, namespace Collatz.Buchi.R3.PsiEx
def densSUp_le_stmt (p q : ℕ) : Prop :=
  ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ E : Set ℕ, UDLe E p q → ¬ DescOff R E
```

**Theorem 10.24** (long waits in the odd bases). Root entry `Root.paper_odd_base_failure_count_odd_base`.

*Attribution in the paper:* We did not find this statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_odd_base_failure_count_odd_base : H5.oddNL_stmt.{u} :=
  @Paper3.r3w3_J7_oddNL

-- CollatzProof/Buchi/R3/H5/Statements.lean, namespace Collatz.Buchi.R3.H5
def oddNL_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 3 ≤ k → Odd k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, ∃ N0 C0 : ℕ, ∃ c1 : ℝ, 0 < c1 ∧ ∀ Nw : ℕ, N0 ≤ Nw → ∃ z r : ℕ,
        (Nat.digits k z).length ≤ Nw + C0 ∧ Nw ≤ (Nat.digits k z).length + C0 ∧
        c1 * Nw / Real.log Nw ≤ r ∧ (∀ t, t ≤ r → B < T^[t] z) ∧
        ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] z) z
```

**Theorem 10.21** (many points wait $n$ steps). Root entry `Root.paper_count_failure_count_even_base`.

*Attribution in the paper:* For $k=2$ this is contained in [Mangano26, Theorem 12]. For the even bases $k\ge4$ we did not find this statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_count_failure_count_even_base : H5.cnt_stmt.{u} :=
  @Paper2.r3w2_H5_cnt

-- CollatzProof/Buchi/R3/H5/Statements.lean, namespace Collatz.Buchi.R3.H5
def cnt_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, ∃ C d T0 : ℕ, ∀ Ts : ℕ, T0 ≤ Ts → ∃ n, Ts ≤ n ∧ n ≤ Ts + C ∧
        (k / 2) ^ n * n.choose (kn n) ≤ n ^ d * FCount k B R n
```

**Theorem 10.42** (failures of every late width). Root entry `Root.paper_long_wait_failure_every_length_even_base`.

*Attribution in the paper:* For $k=2$, under $(\mathrm A^{\square}_{\downarrow})$, and hence, in our reading, under $(\mathrm A^{0}_{\downarrow})$, which implies it with the same number of states, this is contained in [Mangano26, Theorem 12] (the sentence beginning `In particular'). For $k=2^e$ it follows from that theorem through the simulation of base-$2^e$ digits by binary digits (Section 14). For the even bases that are not powers of $2$, in our reading we expect that this can also be obtained by modifying the proof of [Mangano26, Theorem 12], but we have not checked this.

The Lean statement:

```lean
theorem paper_long_wait_failure_every_length_even_base : F22a.lwAll_stmt.{u} :=
  @Paper3.r3w3_F22a_lwAll

-- CollatzProof/Buchi/R3/F22a/Statements.lean, namespace Collatz.Buchi.R3.F22a
def lwAll_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (encLowB k) R A →
      TransPos R → WFPos R → ∀ B : ℕ, LWpConc k B R
```

**Corollary 11.1** (Zeckendorf numeration). Root entry `Root.paper_zeckendorf_zeckendorf_barrier`.

*Attribution in the paper:* We did not find this statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_zeckendorf_zeckendorf_barrier : H6.za_stmt.{u} :=
  @Paper2.r3w2_H6_za

-- CollatzProof/Buchi/R3/H6/Statements.lean, namespace Collatz.Buchi.R3.H6
def za_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedByZ R N →
    (∀ x y z, R x y → R y z → R x z) → WellFounded R → ¬ ∀ n, 2 < n → R (T n) n
```

**Theorem 11.6** (several bases). Root entry `Root.paper_mixed_base_union_of_bases`.

*Attribution in the paper:* We did not find this statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_mixed_base_union_of_bases : Y2U.y2u_stmt.{u} :=
  @Paper3.r3w3_J1_y2u

-- CollatzProof/Buchi/R3/Y2U/Statements.lean, namespace Collatz.Buchi.R3.Y2U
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
```

**Corollary 11.10** (unions over several bases). Root entry `Root.paper_mixed_base_union_of_bases_union`.

*Attribution in the paper:* If all the bases $k_l$ are equal to some $k$, the union is $k$-automatic and the statement is contained in [W26], theorem `no_synchronous_automatic_wf_collatz_srs`. For mixed bases we did not find this statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_mixed_base_union_of_bases_union : Y2U.corU1_stmt :=
  @Paper3.r3w3_J1_corU1

-- CollatzProof/Buchi/R3/Y2U/Statements.lean, namespace Collatz.Buchi.R3.Y2U
def corU1_stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] {k : ι → ℕ}, (∀ l, 2 ≤ k l) →
    ∀ {RS : ι → ℕ → ℕ → Prop}, (∀ l, R3.F34.l4_Rec (k l) (RS l)) →
    ∀ {R : ℕ → ℕ → Prop}, (∀ y x, R y x ↔ ∃ l, RS l y x) → ¬ Barrier R
```

**Theorem 11.14** (rational readers). Root entry `Root.paper_reader_rational_reader_wide`.

*Attribution in the paper:* For $b=2$ and $d=1$, parts (ii) and (iii) are contained in [ManganoCov26, Lemma 3], whose readers are standard (one initial state; every transition reads a symbol on at least one tape), with the same thresholds ($a\ge2q^2$, and $a\ge q$ when $P$ is empty) and $L_q\mid e$. In our reading we expect that part (i) and the other cases can also be obtained by modifying the proof of [ManganoCov26, Lemma 3], but we have not checked this.

The Lean statement:

```lean
theorem paper_reader_rational_reader_wide : RatRd.lemma3bGen_stmt.{u} :=
  @Paper3.r3w3_F20_lemma3bGen

-- CollatzProof/Buchi/R3/RatRd/Statements.lean, namespace Collatz.Buchi.R3.RatRd
def lemma3bGen_stmt.{u} : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (d : ℕ), 1 ≤ d → d < b →
    ∀ (P : List ℕ), (∀ c ∈ P, c < b) →
    ∀ (Q : Type u) [Fintype Q] (D : RatReader ℕ Q),
      PosTrans (ratRel b D) → PosFwdWF (ratRel b D) →
      ∀ a e : ℕ, (2 * Fintype.card Q ^ 2 ≤ a + 1 ∨ (P = [] ∧ Fintype.card Q ≤ a)) → 1 ≤ e →
        lcmUpTo (Fintype.card Q) ∣ e →
        ¬ ratRel b D (xk b P d a) (xk b P d (a + e))
```

**Theorem 12.3** (componentwise orders). Root entry `Root.paper_level_componentwise_order`.

*Attribution in the paper:* In our reading we expect that the special case of the maps of [Vasilyev26] that equal $\lceil3x/2\rceil$ on a set periodic modulo $2^k$ and $\lceil x/2\rceil$ elsewhere, when every cycle of their residue graph is contracting, can also be obtained by modifying the proof of [Vasilyev26], Theorem 5.11, but we have not checked this. We did not find the statement with expanding components of type EXP1 in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_level_componentwise_order : Q5ORD.q5ord_stmt :=
  @Paper3.r3w3_J3_q5ord

-- CollatzProof/Buchi/R3/Q5ORD/Statements.lean, namespace Collatz.Buchi.R3.Q5ORD
def q5ord_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → ¬ HasINF g →
    ∃ R : ℕ → ℕ → Prop, R3.F34.l4_Rec 2 R ∧
      (∀ x, ¬ R x x) ∧ (∀ x y z, R x y → R y z → R x z) ∧ (∀ x y, R x y ∨ x = y ∨ R y x) ∧
      WellFounded R ∧
      ∃ B : ℕ, ∀ x, B < x → R (g.step x) x
```

**Corollary 12.28** (the least height). Root entry `Root.paper_height_minimal_height`.

*Attribution in the paper:* We did not find this statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_height_minimal_height : LevL.min_stmt :=
  @Paper3.r3w3_F27_min

-- CollatzProof/Buchi/R3/LevL/Statements.lean, namespace Collatz.Buchi.R3.LevL
def min_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → ¬ HasINF g → eStar g = 2 →
    IsMinHt g (Ordinal.omega0 * 3)
```

**Theorem 12.33** (any threshold). Root entry `Root.paper_four_thirds_barrier_any_threshold`.

*Attribution in the paper:* We did not find this statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_four_thirds_barrier_any_threshold : Y6A.y6a_anyB_stmt.{u} :=
  @Paper3.r3w3_J2_y6a_anyB

-- CollatzProof/Buchi/R3/Y6A/Statements.lean, namespace Collatz.Buchi.R3.Y6A
def y6a_anyB_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → ¬ 3 ∣ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, ¬ Desc4 B R
```

**Theorem 12.59** (characterization through loops and fine abstraction graphs). Root entry `Root.paper_outside_sync_rank_characterization`.

*Attribution in the paper:* We did not find this statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_outside_sync_rank_characterization : H1h.y5_1_3_stmt :=
  @Paper3.r3w3_J6_y5_1_3

-- CollatzProof/Buchi/R3/H1h/Statements.lean, namespace Collatz.Buchi.R3.H1h
def y5_1_3_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMapH p K),
    (G.CondA ↔ G.CondA') ∧ (G.CondA ↔ G.CondA'') ∧ (G.CondA ↔ G.CondA''Mod) ∧
    (G.CondA ↔ ∃ J, K ≤ J ∧ G.FineContracting J) ∧
    (G.CondA ↔ ((∀ c t, ¬ G.NonnegLoop c t) ∧ ∃ gR : FMap (p ^ K), G.IsReturnMap gR ∧ gR.CondC)) ∧
    (G.CondA ↔ ((∀ c t, ¬ G.NonnegLoop c t) ∧ ∀ gR : FMap (p ^ K), G.IsReturnMap gR → gR.CondC))
```

**Theorem 12.60** (bounded forms). Root entry `Root.paper_outside_finite_check_bounded_forms`.

*Attribution in the paper:* We did not find this statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_outside_finite_check_bounded_forms : H1h.y5_1_4_stmt :=
  @Paper3.r3w3_J6_y5_1_4

-- CollatzProof/Buchi/R3/H1h/Statements.lean, namespace Collatz.Buchi.R3.H1h
def y5_1_4_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMapH p K),
    (∃ T : ℕ, (∀ c, ∃ s, s ≤ T ∧ (G.RetAt (G.full.rep c) s ∨ G.HaltAt (G.full.rep c) s)) ∨
      (∃ c t, t ≤ T ∧ G.NonnegLoop c t)) ∧
    ¬ (G.AllRhoFin ∧ ∃ c t, G.NonnegLoop c t) ∧
    ∀ gR : FMap (p ^ K), gR.NoExpanding ↔
      ∀ L, L ≤ p ^ K → ∀ q, gR.ClosedWalk L q → gR.prodA L q ≤ gR.prodD L q
```

**Proposition 12.106**. Root entry `Root.paper_o_class_procedure_halts_iff_outside_o`.

*Attribution in the paper:* We did not find this statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_o_class_procedure_halts_iff_outside_o : R5E.halts_iff_stmt :=
  @Paper3.r3w3_F47_halts_iff

-- CollatzProof/Buchi/R3/R5E/Statements.lean, namespace Collatz.Buchi.R3.R5E
def halts_iff_stmt : Prop := ∀ (p K M' : ℕ) (G : P2Map p K M'), Halts G ↔ ¬ G.InO
```

**Theorem 6.6** (descent at every later visit to a union of residue classes). Root entry `Root.paper_ret_class_union_no_later_visit_descent`.

*Attribution in the paper:* For $c=0$, that is $D=\mathbb N$, this is contained in the statement of [W26], theorem `no_synchronous_automatic_wf_collatz_srs` (every base $k\ge2$), through the reduction of the small points in Section 6.1, in the statement of [Numlogic], theorem `SyncCover.misses_regular` (base $2$, with one relation and the cut-off $2$; no transitivity), and in [CarryFinch26, Theorem 3] (base $2$); the bases $2^e$ follow by the reduction to base $2$. For $c\ge1$ the statement of [Numlogic] does not control the class of $T^t(x)$ modulo $2^c$. For $c\ge1$ and the unions $D$ that contain every odd number and the class $2^c\mathbb N$, it is contained in the statement of [W26] through the reductions of Section 6.1 (every base). For the other unions with $c\ge1$, in our reading we expect that this can also be obtained by modifying the proof of [W26] (every base) and, for the bases $2$ and $2^e$, the proof of [CarryFinch26, Theorem 3], but we have not checked this. See the remark below.

The Lean statement:

```lean
theorem paper_ret_class_union_no_later_visit_descent : ClassAll.classHD_base_stmt.{u} :=
  @Paper3.r3w3_main_classHD_base

-- CollatzProof/Buchi/R3/ClassAll/Statements.lean, namespace Collatz.Buchi.R3.ClassAll
def classHD_base_stmt.{v} : Prop :=
  ∀ {τ : Type v} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (k % 2 = 1 → ∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, ClassUnion D c → D.Nonempty → ¬ HD D R

-- CollatzProof/Buchi/R3/Paper3.lean, namespace Collatz.Buchi.R3.Paper3
theorem r3w3_main_classHD_base : ClassAll.classHD_base_stmt.{u} := ClassAll.classHD_base

-- CollatzProof/Buchi/R3/ClassAll/Main.lean, namespace Collatz.Buchi.R3.ClassAll
theorem classHD_base : classHD_base_stmt.{u} := by
  intro τ _ k hk R N hN htrans hwf D c hDc hne
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · exact H8.evenHD hk hev hN hwf hDc hne
  · obtain ⟨d, hd⟩ := hne
    exact Wide.thm1 (by omega) hodd hN (htrans hodd) hwf (H8.containsClass_of_classUnion hDc hd)
```

**Theorem 8.11** (bounded waiting outside a set of upper density zero, leading-digit alignment). Root entry `Root.paper_density_top_failure_density_bounded_wait`.

*Attribution in the paper:* For $K=1$ (part (iii) of Theorem 8.10) see the attribution there. For $K\ge2$ we did not find this statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_density_top_failure_density_bounded_wait : H4.densSUp_wait_stmt.{u} :=
  @Paper2.r3w2_H4_densSUp_wait

-- CollatzProof/Buchi/R3/H4/Statements.lean, namespace Collatz.Buchi.R3.H4
def densSUp_wait_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → ∀ K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ E : Set ℕ, UDZero E → ¬ DescWaitOff R K E
```

**Theorem 8.10** (exceptional sets of upper density zero, leading-digit alignment). Root entry `Root.paper_density_top_failure_positive_density`.

*Attribution in the paper:* In our reading we expect that the qualitative statements (ii) and (iii), in every base, can also be obtained by modifying the proof of the theorem `oneStep_density` of [Numlogic] (base $2$, least-significant-digit alignment; a claim of that repository), but we have not checked this. In our reading we also expect (iii) from a modification of the proof of [W26], with a density argument (Corollary 7.13 and Section 6.1), but we have not checked this. We did not find the explicit bound of (i) or the last statement in the work we searched (Section 14).

The Lean statement:

```lean
theorem paper_density_top_failure_positive_density : H4.densSUp_stmt.{u} :=
  @Paper2.r3w2_H4_densSUp

-- CollatzProof/Buchi/R3/H4/Statements.lean, namespace Collatz.Buchi.R3.H4
def densSUp_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ E : Set ℕ, UDZero E → ¬ DescOff R E
```

## Results of the paper and their names in Lean

Every theorem `Root.paper_<label>` below is kernel-checked (see "Scope of the verification"). Its statement is a copy of
the statement of the theorem in the last column, and its proof is that theorem, so the kernel checks that the two
statements agree. The column "Works cited in the attribution line" lists the works that the attribution line after the
result in the paper cites ("none" if it cites none, "-" if the result has no attribution line); what each attribution
says, including what is contained in the cited work, is in the paper. The column "Paper" gives the number of the result in the paper whose statement the theorem is; in the
column "Kind", "part" means that the theorem states one item of the result, and "in the remark after it" that it states
a claim of the remark that follows the numbered result (as in Appendix A of the paper). The column
"Content" is the title of the result in the paper, where it has one. The column "Hypotheses in the statement" names the
propositions of "External theorems stated as hypotheses" that occur in the statement after unfolding the definitions;
"(proved)" marks the two that are theorems of the formalization and not external hypotheses.

The table lists every root entry, including those whose results the paper attributes, in whole or in part, to earlier
work (the attribution lines and Section 14 of the paper). The rows follow the order of the paper;
Appendix A of the paper lists the same theorems in the order of the root module.

| Paper | Kind | Content | Works cited in the attribution line | Lean (relative to `Collatz.Buchi.R3`) | Hypotheses in the statement | Theorem restated |
|---|---|---|---|---|---|---|
| **Section 2: Preliminaries** | | | | | | |
| Lemma 2.17 | result |  | [BHMV], [HS21] | `Root.paper_rt_recognized_low` | - | `Paper.r3_F4_orderRecLow` |
| Lemma 2.18 | result |  | [Mangano26], [BHMV], [FS93] | `Root.paper_rt_recognized_top` | - | `Paper.r3_F4_orderRecTop` |
| Proposition 2.19 | result |  | [Numlogic] | `Root.paper_rt_wf_iff_collatz` | - | `Paper.r3_F4_orderWF` |
| Proposition 2.20 | result |  | [Numlogic] | `Root.paper_rt_window_wf_iff_collatz` | - | `Paper.r3_F4_orderK` |
| Proposition 2.20 | result |  | [Numlogic] | `Root.paper_rt_window_plain_wf_iff_collatz` | - | `Paper.r3_F4_orderK0` |
| Proposition 2.21 | result |  | [Numlogic] | `Root.paper_rt_some_base_order_iff_collatz` | - | `Paper.r3_F4_orderExists` |
| Proposition 2.21 | result |  | [Numlogic] | `Root.paper_rt_all_base_order_iff_collatz` | - | `Paper.r3_F4_orderExistsAll` |
| Lemma 2.26 | result | a finite lower set bounds the digits below it | [W26] | `Root.paper_prev_fibre_digit_length_bound` | - | `Paper.r3_C_lem26` |
| Lemma 2.27 | result | elementary facts on $T$ | none | `Root.paper_prev_collatz_step_at_most_double` | - | `Paper.r3_C_lem27b` |
| Lemma 2.27 | result | elementary facts on $T$ | none | `Root.paper_prev_small_values_stay_small` | - | `Paper.r3_C_lem27c` |
| **Section 3: Synchronized rankings bound excursions linearly if $n\le c\,f(n)$** | | | | | | |
| Lemma 3.3 | result | finite fibres | none | `Root.paper_prev_power_rank_bound` | - | `Paper.r3_C_lem33` |
| Corollary 3.8 | result | two special cases | [W26] | `Root.paper_prev_no_finite_fibre_order_descent` | - | `Paper.r3_C_cor38a` |
| **Section 4: A dichotomy for synchronized rankings of generalized Collatz maps** | | | | | | |
| Proposition 4.6 | result | the Collatz map | [W26] | `Root.paper_prev_collatz_no_sync_rank` | - | `Paper2.r3w2_H2_rem46` |
| Proposition 4.6 | result | the Collatz map | [W26] | `Root.paper_prev_collatz_no_sync_rank_plain` | - | `Paper2.r3w2_H2_rem46_plain` |
| Proposition 4.6 | result | the Collatz map | [W26] | `Root.paper_prev_collatz_no_sync_rank_weak` | - | `Paper2.r3w2_H2_rem46_C` |
| Example 4.7 | result | the hypotheses of Theorem 4.3 | none | `Root.paper_prev_hypotheses_needed` | - | `Paper2.r3w2_H2_rem45a` |
| Example 4.7 | result | the hypotheses of Theorem 4.3 | none | `Root.paper_prev_hypotheses_needed_branch` | - | `Paper2.r3w2_H2_rem45b` |
| Example 4.7 | result | the hypotheses of Theorem 4.3 | none | `Root.paper_prev_hypotheses_needed_fibre` | - | `Paper2.r3w2_H2_rem45c` |
| Example 4.17 | result |  | none | `Root.paper_dicho_map_gh_halts` | - | `Paper.r3_F7_rel_i` |
| Example 4.18 | result |  | none | `Root.paper_dicho_map_gh_graph` | - | `Paper.r3_F7_rel_ii` |
| Example 4.19 | result |  | [Numlogic] | `Root.paper_dicho_map_gh_order` | - | `Paper.r3_F7_rel_iii` |
| Proposition 4.20 | result |  | [ManganoCov26] | `Root.paper_dicho_relation_reading_fails` | - | `Paper.r3_F7_rel_reading` |
| Lemma 4.23 | result | single-valued maps | none | `Root.paper_dicho_nondet_embedding_agrees` | - | `Paper.r3_F7_bridge` |
| Lemma 4.23 | result | single-valued maps | none | `Root.paper_dicho_nondet_embedding_onto` | - | `Paper.r3_F7_bridge_onto` |
| Theorem 4.24 | result | a ranking bounds the excursions | [KN95], [KMin08b] | `Root.paper_dicho_excursion_bound_explicit` | - | `Paper.r3_F7_ab_gen` |
| Theorem 4.24 | result | a ranking bounds the excursions | [KN95], [KMin08b] | `Root.paper_dicho_excursion_bound` | - | `Paper.r3_F7_ab_gen_exists` |
| Proposition 4.25 | result | from contracting cycles to rankings | [Vasilyev26] | `Root.paper_dicho_contracting_nondet_conditions` | - | `Paper.r3_F7_ca_nd` |
| Proposition 4.25 | result | from contracting cycles to rankings | [Vasilyev26] | `Root.paper_dicho_contracting_conditions` | - | `Paper.r3_F7_ca_gen` |
| Lemma 4.26 | result | neutral cycles have non-negative sums | none | `Root.paper_dicho_neutral_walk_sum` | - | `Paper.r3_F7_z44_B1` |
| Lemma 4.27 | result | bounded excursions and neutral cycles | [Vasilyev26] | `Root.paper_dicho_bounded_iff_neutral_sums` | - | `Paper.r3_F7_z44_B2` |
| Lemma 4.28 | result | bounded excursions and selections | none | `Root.paper_dicho_bounded_iff_selections` | - | `Paper.r3_F7_z44_B3` |
| Theorem 4.29 | result | maps with several branches | [Vasilyev26] | `Root.paper_dicho_nondet_dichotomy` | - | `Paper.r3_F7_z44_D` |
| Theorem 4.29 | result | maps with several branches | [Vasilyev26] | `Root.paper_dicho_nondet_dichotomy_halting` | - | `Paper.r3_F7_z44_D_halt` |
| Example 4.30 | result |  | none | `Root.paper_dicho_nondet_dichotomy_counterexample` | - | `Paper.r3_F7_z44_cex_detail` |
| Example 4.31 | result |  | none | `Root.paper_dicho_nondet_dichotomy_some_halt_fails` | - | `Paper.r3_F7_z44_cex` |
| **Section 5: No automatic transitive well-founded descent at every step, in any base: an independent proof of a result contained in earlier work** | | | | | | |
| Lemma 5.18 | result | lexicographic products of strict weak orders | [BHMV], [HS21] | `Root.paper_prev_lex_product_automatic` | - | `Paper2.r3w2_H2_lexPre` |
| Corollary 5.19 | result | lexicographic certificates | [W26], [CarryFinch26], [W26b] | `Root.paper_prev_lex_certificate_no_descent` | - | `Paper2.r3w2_H2_F5` |
| Lemma 5.20 | result | lexicographic products of preorders | [BHMV], [HS21], [W26], [Mangano26], [CarryFinch26] | `Root.paper_prev_lex_product_preorders` | - | `Paper3.r3w3_H3_lexpre` |
| **Section 6: Returns to non-empty unions of residue classes modulo a power of $2$: no descent at every later visit (well-founded automatic relations, transitive ones in odd bases)** | | | | | | |
| Lemma 6.3 | result | the first return of an odd number to the odd numbers | none | `Root.paper_prev_odd_first_return_is_syracuse` | - | `Paper.r3_C_lem63` |
| Theorem 6.6 | result | descent at every later visit to a union of residue classes | [W26], [Numlogic], [CarryFinch26] | `Root.paper_ret_class_union_no_later_visit_descent` | - | `Paper3.r3w3_main_classHD_base` |
| Theorem 6.6 | result | descent at every later visit to a union of residue classes | [W26], [Numlogic], [CarryFinch26] | `Root.paper_ret_class_union_transitive` | - | `Paper2.r3w2_main_classHD_all` |
| Theorem 6.6 | result | descent at every later visit to a union of residue classes (an implication between two theorems that are also kernel-checked separately; the Lean proof derives the conclusion from the hypothesis) | [W26], [Numlogic], [CarryFinch26] | `Root.paper_ret_class_union_transitive_from_base` | - | `Paper3.r3w3_main_classHD_all_of_base` |
| Corollary 6.7 | result | forms with conditions on the outer graph | none | `Root.paper_ret_type_t0_all_bases_wide` | - | `Paper2.r3w2_cor_wideThm0` |
| Corollary 6.7 | result | forms with conditions on the outer graph | none | `Root.paper_ret_type_t0_all_bases` | - | `Paper2.r3w2_cor_thm0` |
| Corollary 6.7 | result | forms with conditions on the outer graph | none | `Root.paper_ret_types_t012_np2_even_base_wide` | - | `Paper2.r3w2_cor_wideThm2` |
| Corollary 6.7 | result | forms with conditions on the outer graph | none | `Root.paper_ret_types_t012_np2_even_base` | - | `Paper2.r3w2_cor_thm2` |
| Corollary 6.7 | result | forms with conditions on the outer graph | none | `Root.paper_ret_type_t1_pow2_base_wide` | - | `Paper2.r3w2_cor_wideThm3` |
| Corollary 6.7 | result | forms with conditions on the outer graph | none | `Root.paper_ret_type_t1_pow2_base` | - | `Paper2.r3w2_cor_thm3` |
| Corollary 6.7 | result | forms with conditions on the outer graph | none | `Root.paper_ret_types_t012_pow2_base` | - | `Paper2.r3w2_H8_thm2Pow2` |
| Corollary 6.8 | result | first returns with a cut-off, bases $2^e$ | [Mangano26], [Terras76], [W26], [CarryFinch26] | `Root.paper_ret_entropy_free_pow2_base` | - | `Paper2.r3w2_H8_q4entPow2` |
| Lemma 6.9 | result | the guard is hit | [CarryFinch26], [Numlogic], [W26] | `Root.paper_ret_guard_hit` | - | `Paper2.r3w2_H8_guardHit` |
| Lemma 6.16 | result | the two guard statements are equivalent in each base | [W26], [CarryFinch26] | `Root.paper_ret_guard_hit_iff_class_guard` | - | `Paper3.r3w3_H8_guard_iff` |
| Lemma 6.16 | result | the two guard statements are equivalent in each base | [W26], [CarryFinch26] | `Root.paper_ret_odd_base_guard_iff` | - | `Paper3.r3w3_H8_j10_iff` |
| Lemma 6.17 | result | even bases: sets that contain one class, every cut-off | [CarryFinch26], [Numlogic], [W26] | `Root.paper_ret_even_base_guard_wide` | - | `Paper3.r3w3_H8_evenGuardWide` |
| Lemma 6.17 | result | even bases: sets that contain one class, every cut-off | [CarryFinch26], [Numlogic], [W26] | `Root.paper_ret_even_base_guard` | - | `Paper2.r3w2_H8_evenGuard` |
| Lemma 6.17 | result | even bases: sets that contain one class, every cut-off (an implication between two theorems that are also kernel-checked separately; the Lean proof derives the conclusion from the hypothesis) | [CarryFinch26], [Numlogic], [W26] | `Root.paper_ret_even_base_guard_from_wide` | - | `Paper3.r3w3_H8_evenGuard_of_wide` |
| Lemma 6.17 | result | even bases: sets that contain one class, every cut-off (an implication between two theorems that are also kernel-checked separately; the Lean proof derives the conclusion from the hypothesis) | [CarryFinch26], [Numlogic], [W26] | `Root.paper_ret_even_base_guard_from_hit` | - | `Paper3.r3w3_H8_evenGuardWide_of_guardHit` |
| Lemma 6.18 | result | even bases: every later visit to a union of classes, without transitivity | [W26], [CarryFinch26], [Numlogic] | `Root.paper_ret_even_base_no_transitivity` | - | `Paper2.r3w2_H8_evenHD` |
| Theorem 6.19 | result | sets that contain one residue class | [W26], [Numlogic], [CarryFinch26] | `Root.paper_ret_contains_class_all_bases` | - | `Paper2.r3w2_H8_thm1All` |
| Theorem 6.19 | result | sets that contain one residue class | [W26], [Numlogic], [CarryFinch26] | `Root.paper_win_contains_class_odd_base_wide` | - | `Paper2.r3w2_Wide_thm1` |
| Theorem 6.19 | result | sets that contain one residue class | [W26], [Numlogic], [CarryFinch26] | `Root.paper_ret_contains_class_odd_base` | - | `Paper.r3_F5_thm1` |
| Theorem 6.19 | result | sets that contain one residue class | [W26], [Numlogic], [CarryFinch26] | `Root.paper_ret_contains_class_pow2_base` | - | `Paper2.r3w2_H8_thm1Pow2` |
| Proposition 6.23 | result | first returns to sets that contain the even numbers | [Mangano26], [W26], [CarryFinch26] | `Root.paper_ret_even_set_first_return` | - | `Paper2.r3w2_H8_q4evenAll` |
| Proposition 6.23 | result | first returns to sets that contain the even numbers | [Mangano26], [W26], [CarryFinch26] | `Root.paper_ret_even_set_first_return_pow2` | - | `Paper2.r3w2_H8_q4evenPow2` |
| Proposition 6.23 | result | first returns to sets that contain the even numbers | [Mangano26], [W26], [CarryFinch26] | `Root.paper_ret_even_set_first_return_np2` | - | `Paper.r3_F5_q4even` |
| Proposition 6.23 | result | first returns to sets that contain the even numbers | [Mangano26], [W26], [CarryFinch26] | `Root.paper_ret_even_set_first_return_paper` | - | `Paper.r3_F5_q4even_paper` |
| Proposition 6.23 | result | first returns to sets that contain the even numbers | [Mangano26], [W26], [CarryFinch26] | `Root.paper_ret_even_set_first_return_bounded` | - | `Paper.r3_F5_q4evenBdd` |
| Proposition 6.40 | result |  | [Numlogic] | `Root.paper_full_set_rt_first_return` | - | `Paper3.r3w3_G1_rT_descRet` |
| Proposition 6.41 | result |  | [Numlogic] | `Root.paper_full_set_rk_first_return` | - | `Paper3.r3w3_G1_rK_descRet` |
| Proposition 6.42 | result |  | [Numlogic] | `Root.paper_full_set_first_return_order_iff_collatz` | - | `Paper3.r3w3_G1_descRetUniv_iff` |
| Proposition 6.43 | result |  | [Numlogic] | `Root.paper_full_set_first_return_barrier` | - | `Paper3.r3w3_G1_descRetUniv_barrier` |
| Proposition 6.44 | result |  | [Numlogic] | `Root.paper_full_set_first_return_barrier_window` | - | `Paper3.r3w3_G1_descRetUniv_barrier_K` |
| **Section 7: Waiting rules and orbit segments** | | | | | | |
| Proposition 7.4 | result | transitivity gives the segment condition | [W26] | `Root.paper_seg_up_transitivity_used_once` | - | `Paper3.r3w3_X1_x14a` |
| Theorem 7.5 | result | ascending segments, least-significant-digit alignment | [W26], [Numlogic] | `Root.paper_seg_up_low_segment_up_exceptions` | - | `Paper3.r3w3_X1_x11` |
| Theorem 7.5 | result | ascending segments, least-significant-digit alignment | [W26], [Numlogic] | `Root.paper_seg_up_low_segment_up` | - | `Paper3.r3w3_X1_x11_empty` |
| Theorem 7.5 | result | ascending segments, least-significant-digit alignment | [W26], [Numlogic] | `Root.paper_seg_up_low_segment_up_frozen` | - | `Paper3.r3w3_X1_autoWFSegUp` |
| Theorem 7.6 | result | ascending segments, leading-digit alignment | [W26] | `Root.paper_seg_up_top_segment_up_exceptions` | - | `Paper3.r3w3_X1_x12E` |
| Theorem 7.6 | result | ascending segments, leading-digit alignment | [W26] | `Root.paper_seg_up_top_segment_up` | - | `Paper3.r3w3_X1_x12` |
| Theorem 7.6 | result | ascending segments, leading-digit alignment | [W26] | `Root.paper_win_top_segment_up` | - | `Paper.r3_F3_propTopSeg` |
| Corollary 7.7 | result | failures of positive density | [W26] | `Root.paper_seg_up_low_segment_up_density` | - | `Paper3.r3w3_X1_x13` |
| Corollary 7.7 | result | failures of positive density | [W26] | `Root.paper_seg_up_top_segment_up_density` | - | `Paper3.r3w3_X1_x13up` |
| Lemma 7.9 | result | pairs of ascending segments | [W26], [Numlogic] | `Root.paper_seg_up_core_low` | - | `Paper3.r3w3_X1_x15c_core_low` |
| Lemma 7.9 | result | pairs of ascending segments | [W26], [Numlogic] | `Root.paper_seg_up_core_top` | - | `Paper3.r3w3_X1_x15c_core_top` |
| Proposition 7.10 | result | ascending segments contain an odd step | none | `Root.paper_seg_up_full_contains_up` | - | `Paper3.r3w3_X1_x15a` |
| Proposition 7.11 | result | the reading of tag $1$ | none | `Root.paper_seg_up_reading_one` | - | `Paper3.r3w3_X1_x15b` |
| Proposition 7.12 | result | the reading of tag $0$ | none | `Root.paper_seg_up_reading_zero` | - | `Paper3.r3w3_X1_x15d` |
| Corollary 7.13 | result | what the segment barriers contain (an implication between two theorems that are also kernel-checked separately; the Lean proof derives the conclusion from the hypothesis) | [W26] | `Root.paper_seg_up_implies_density` | - | `Paper3.r3w3_X1_x14b_densS` |
| Corollary 7.13 | result | what the segment barriers contain (an implication between two theorems that are also kernel-checked separately; the Lean proof derives the conclusion from the hypothesis) | [W26] | `Root.paper_seg_up_implies_theorem_a` | - | `Paper3.r3w3_X1_x14b_thmA` |
| Corollary 7.13 | result | what the segment barriers contain (an implication between two theorems that are also kernel-checked separately; the Lean proof derives the conclusion from the hypothesis) | [W26] | `Root.paper_seg_up_implies_top_stepwise` | - | `Paper3.r3w3_X1_x14b_propTop` |
| Corollary 7.13 | result | what the segment barriers contain (an implication between two theorems that are also kernel-checked separately; the Lean proof derives the conclusion from the hypothesis) | [W26] | `Root.paper_seg_up_implies_top_density` | - | `Paper3.r3w3_X1_x14b_densSUp` |
| Proposition 7.14 | result | segments ending above $2$ | [W26], [Numlogic] | `Root.paper_win_segment_positive` | - | `Paper.r3_F3_autoWFSegP` |
| Proposition 7.15 | result | time-varying relations | [W26], [Numlogic], [Mangano26] | `Root.paper_win_time_varying_segment_positive` | - | `Paper.r3_F3_z16SegP` |
| Proposition 7.15 | result | time-varying relations | [W26], [Numlogic], [Mangano26] | `Root.paper_win_time_varying_segment` | - | `Paper.r3_F3_z16Seg` |
| Proposition 7.16 | result | later visits to a set that contains the odd numbers | [W26], [Numlogic], [Mangano26], [CarryFinch26] | `Root.paper_win_odd_set_segment_descent` | - | `Paper2.r3w2_Wide_accSeg` |
| Proposition 7.16 | result | later visits to a set that contains the odd numbers | [W26], [Numlogic], [Mangano26], [CarryFinch26] | `Root.paper_win_class_union_segment_descent` | - | `Paper.r3_F3_accSeg` |
| Proposition 7.17 | result | the Syracuse map | [Mangano26], [W26], [CarryFinch26] | `Root.paper_win_syracuse_segment` | - | `Paper.r3_F3_syrSeg` |
| Proposition 7.21 | result | chains of good times | [W26], [Numlogic], [Mangano26] | `Root.paper_win_window_chain` | - | `Paper2.r3w2_Wide_windowCh` |
| Proposition 7.21 | result | chains of good times | [W26], [Numlogic], [Mangano26] | `Root.paper_win_window_chain_witness` | - | `Paper2.r3w2_Wide_windowChExists` |
| Proposition 7.21 | result | chains of good times | [W26], [Numlogic], [Mangano26] | `Root.paper_win_window_chain_positive_wait` | - | `Paper.r3_F3_windowCh` |
| Proposition 7.21 | result | chains of good times | [W26], [Numlogic], [Mangano26] | `Root.paper_win_window_chain_witness_positive_wait` | - | `Paper.r3_F3_windowChExists` |
| Proposition 7.22 | result | descent beyond a threshold along segments | [W26], [Numlogic], [Mangano26] | `Root.paper_win_threshold_segment` | - | `Paper.r3_F3_thresholdSeg` |
| Proposition 7.35 | result | descent at every step without transitivity | [Numlogic] | `Root.paper_seg_up_no_low_descent_iff_collatz` | - | `Paper3.r3w3_X1_x16` |
| Example 7.36 | result | density without transitivity | [Numlogic] | `Root.paper_sharp_density_needs_transitivity` | - | `Paper3.r3w3_J9_densS_noTrans` |
| Example 7.37 | result | density without transitivity, leading-digit alignment | [Numlogic] | `Root.paper_sharp_top_density_needs_transitivity` | - | `Paper3.r3w3_J9_densSUp_noTrans` |
| Example 7.38 | result | runs without transitivity | [Numlogic] | `Root.paper_sharp_runs_needs_transitivity` | - | `Paper3.r3w3_J9_r6blk_noTrans` |
| Example 7.39 | result | soliton content without transitivity | [Numlogic] | `Root.paper_sharp_lambda_needs_transitivity` | - | `Paper3.r3w3_J9_r6bar_noTrans` |
| Example 7.40 | result | lexicographic certificates without transitive incomparability | [Numlogic] | `Root.paper_sharp_lex_needs_incomparability` | - | `Paper3.r3w3_J9_not_F5_noIncomp` |
| Example 7.41 | result | lexicographic certificates with general components | [Numlogic] | `Root.paper_sharp_lex_needs_strict_weak` | - | `Paper3.r3w3_J9_F5_noSW` |
| Example 7.41 | result | lexicographic certificates with general components | [Numlogic] | `Root.paper_sharp_lex_strict_weak_false` | - | `Paper3.r3w3_J9_not_F5_noSW` |
| Example 7.42 | result | lexicographic certificates without transitivity | none | `Root.paper_sharp_lex_transitivity_false` | - | `Paper3.r3w3_J9_not_F5_noTrans` |
| Example 7.43 | result | a lexicographic product that is not well-founded | none | `Root.paper_sharp_lex_product_not_wf` | - | `Paper3.r3w3_J9_lex_not_wf` |
| Example 7.43 | result | a lexicographic product that is not well-founded | none | `Root.paper_sharp_lex_preorder_transitivity_false` | - | `Paper3.r3w3_J9_not_lexPreWF_noTrans` |
| Example 7.44 | result | proportional rankings for the map $T$ | none | `Root.paper_sharp_propagation_condition_fails` | - | `Paper3.r3w3_J9_not_exists_condProp` |
| Example 7.44 | result | proportional rankings for the map $T$ | none | `Root.paper_sharp_modulus_needs_pow2` | - | `Paper3.r3w3_J9_not_y5_2_J_noPow2` |
| Example 7.45 | result | the answer for maps whose multipliers are not powers of $2$ | [Mangano26], [CarryFinch26] | `Root.paper_sharp_answer_needs_pow2` | - | `Paper3.r3w3_J9_sharp_answer_noPow2` |
| Example 7.46 | result | the graph of soliton contents without a threshold | none | `Root.paper_sharp_graph_needs_threshold` | - | `Paper3.r3w3_J9_not_r6g_noX0` |
| Example 7.47 | result | the constants of the counting bound in base $2$ | [ManganoCov26], [Mangano26], [Numlogic] | `Root.paper_sharp_count_coefficient_five` | - | `Paper3.r3w3_J9_opt2_five` |
| Example 7.47 | result | the constants of the counting bound in base $2$ | [ManganoCov26], [Mangano26], [Numlogic] | `Root.paper_sharp_count_coefficient_nine_half` | - | `Paper3.r3w3_J9_opt2_nine_half` |
| **Section 8: Leading-digit alignment: per-step descent, waiting, first returns and exceptional sets (transitive well-founded relations), and later visits (well-founded relations)** | | | | | | |
| Proposition 8.1 | result | per-step descent, leading-digit alignment | [W26], [Mangano26] | `Root.paper_prev_top_aligned_no_stepwise_descent` | - | `Paper.r3_C_prop632` |
| Lemma 8.2 | result | pumping the padded part, leading-digit alignment | none | `Root.paper_top_top_pumping` | - | `Paper3.r3w3_IV40_topPump` |
| Lemma 8.3 | result | a finite lower set bounds the digits below it, leading-digit alignment | none | `Root.paper_top_top_fibre_digit_length_bound` | - | `Paper3.r3w3_IV40_topLen` |
| Proposition 8.4 | result | all lower sets finite, leading-digit alignment | [Mangano26], [Numlogic], [W26] | `Root.paper_top_top_finite_lower_sets` | - | `Paper3.r3w3_IV40_topFin` |
| Theorem 8.5 | result | bounded waiting, leading-digit alignment | [W26], [Mangano26] | `Root.paper_win_top_window_no_descent` | - | `Paper2.r3w2_Wide_wtop` |
| Theorem 8.5 | result | bounded waiting, leading-digit alignment | [W26], [Mangano26] | `Root.paper_top_top_window_positive_wait` | - | `Paper.r3_F6_wtop` |
| Theorem 8.6 | result | later visits to a set that contains a residue class, leading-digit alignment | [Mangano26], [W26] | `Root.paper_top_top_contains_class_later_visit` | - | `Paper.r3_F6_btopGen` |
| Proposition 8.7 | result | first returns to a union of residue classes that contains the odd numbers, leading-digit alignment | [W26], [Mangano26] | `Root.paper_top_top_class_union_first_return` | - | `Paper.r3_F6_btop` |
| Proposition 8.8 | result | first returns to a set that contains the even numbers, leading-digit alignment | none | `Root.paper_top_top_even_set_first_return` | - | `Paper.r3_F6_q4evenTop` |
| Proposition 8.8 | result | first returns to a set that contains the even numbers, leading-digit alignment | none | `Root.paper_top_top_even_set_first_return_paper` | - | `Paper.r3_F6_q4evenTop_paper` |
| Lemma 8.9 | result | the failure set is recognized, leading-digit alignment | none | `Root.paper_density_failure_set_machine_top` | - | `Paper2.r3w2_H4_eprec_machine_up` |
| Theorem 8.10 | result | exceptional sets of upper density zero, leading-digit alignment | [Numlogic], [W26] | `Root.paper_density_top_failure_lower_density_explicit` | - | `Paper2.r3w2_H4_densSUp_explicit` |
| Theorem 8.10 | result | exceptional sets of upper density zero, leading-digit alignment | [Numlogic], [W26] | `Root.paper_density_top_failure_positive_upper_density` | - | `Paper2.r3w2_H4_densSUp_pos` |
| Theorem 8.10 | result | exceptional sets of upper density zero, leading-digit alignment | [Numlogic], [W26] | `Root.paper_density_top_failure_positive_density` | - | `Paper2.r3w2_H4_densSUp` |
| Theorem 8.10 | result | exceptional sets of upper density zero, leading-digit alignment | [Numlogic], [W26] | `Root.paper_density_top_failure_density_paper` | - | `Paper2.r3w2_H4_densSUp_quant_paper` |
| Theorem 8.11 | result | bounded waiting outside a set of upper density zero, leading-digit alignment | none | `Root.paper_density_top_failure_density_bounded_wait` | - | `Paper2.r3w2_H4_densSUp_wait` |
| Lemma 8.13 | result | readings of the definition | none | `Root.paper_psi_upper_density_zero_bound_bridge` | - | `PsiEx.udle_zero_one_iff` |
| Lemma 8.13 | result | readings of the definition | none | `Root.paper_psi_top_density_zero_bound_bridge` | - | `PsiEx.densSUp_le_zero_iff` |
| Example 8.14 | result | the relation $\prec _\Psi$ | none | `Root.paper_psi_top_density_example_psi` | - | `PsiEx.psi_example` |
| Example 8.14 | result | the relation $\prec _\Psi$ | none | `Root.paper_psi_top_density_example_psi_paper` | - | `PsiEx.psi_eprec_paper` |
| Proposition 8.15 | result | upper density at most $1/6$ does not suffice | none | `Root.paper_psi_top_density_upper_bound_false` | - | `PsiEx.not_densSUp_le` |
| Proposition 8.15 | result | upper density at most $1/6$ does not suffice | none | `Root.paper_psi_top_density_upper_bound_one_sixth_false` | - | `PsiEx.not_densSUp_le_one_sixth` |
| Proposition 8.16 | result | recognized with least-significant-digit alignment only | [Mangano26] | `Root.paper_top_low_not_in_top` | - | `Paper3.r3w3_F9_lowNotTop` |
| Proposition 8.17 | result | recognized with leading-digit alignment only | [Mangano26] | `Root.paper_top_top_not_in_low` | - | `Paper3.r3w3_F9_topNotLow` |
| Example 8.18 | result |  | [Mangano26] | `Root.paper_top_low_not_in_top_example` | - | `Paper3.r3w3_F9_exII` |
| Example 8.19 | result |  | none | `Root.paper_top_top_not_in_low_example` | - | `Paper3.r3w3_F9_exI` |
| **Section 9: Transitive irreflexive relations, eligible paths, and disjunctively well-founded transition invariants of the Collatz program and of the programs $P_B$** | | | | | | |
| Theorem 9.1 | result | transitive irreflexive relations, descent within $K$ steps | [CarryFinch26], [W26], [Sharpe26] | `Root.paper_dwf_transitive_irreflexive_window` | - | `Paper2.r3w2_H7_thm2sharp_all` |
| Theorem 9.1 | result | transitive irreflexive relations, descent within $K$ steps | [CarryFinch26], [W26], [Sharpe26] | `Root.paper_dwf_transitive_irreflexive_window_np2` | - | `Paper.r3_F2_thm2sharp` |
| Theorem 9.1 | result | transitive irreflexive relations, descent within $K$ steps | [CarryFinch26], [W26], [Sharpe26] | `Root.paper_dwf_transitive_irreflexive_window_pow2` | - | `Paper2.r3w2_H7_thm2sharp_pow2` |
| Corollary 9.2 | result | transitive irreflexive relations, descent at every step above $B$ | [CarryFinch26], [W26], [Sharpe26] | `Root.paper_dwf_transitive_irreflexive_window_cor` | - | `Paper2.r3w2_H7_cor2sharp_all` |
| Corollary 9.2 | result | transitive irreflexive relations, descent at every step above $B$ | [CarryFinch26], [W26], [Sharpe26] | `Root.paper_dwf_transitive_irreflexive_window_cor_np2` | - | `Paper.r3_F2_cor2sharp` |
| Corollary 9.2 | result | transitive irreflexive relations, descent at every step above $B$ | [CarryFinch26], [W26], [Sharpe26] | `Root.paper_dwf_transitive_irreflexive_window_cor_pow2` | - | `Paper2.r3w2_H7_cor2sharp_pow2` |
| Theorem 9.3 | result | descent along all eligible paths forces an infinite descending clique | [CarryFinch26], [W26], [Numlogic] | `Root.paper_dwf_eligible_paths_chain` | - | `Paper2.r3w2_H7_thm3k_all` |
| Theorem 9.3 | result | descent along all eligible paths forces an infinite descending clique | [CarryFinch26], [W26], [Numlogic] | `Root.paper_dwf_eligible_paths_chain_np2` | - | `Paper.r3_F1_thm3k` |
| Theorem 9.3 | result | descent along all eligible paths forces an infinite descending clique | [CarryFinch26], [W26], [Numlogic] | `Root.paper_dwf_eligible_paths_chain_pow2` | - | `Paper2.r3w2_H7_thm3k_pow2` |
| Corollary 9.7 | result | eligible pairs and finite unions of well-founded relations | [CarryFinch26], [Numlogic], [W26] | `Root.paper_dwf_eligible_pairs_no_disjunctive_wf` | - | `Paper2.r3w2_H7_cor3k_all` |
| Corollary 9.7 | result | eligible pairs and finite unions of well-founded relations | [CarryFinch26], [Numlogic], [W26] | `Root.paper_dwf_eligible_pairs_no_disjunctive_wf_pow2` | - | `Paper2.r3w2_H7_cor3k_pow2` |
| Corollary 9.7 | result | eligible pairs and finite unions of well-founded relations | [CarryFinch26], [Numlogic], [W26] | `Root.paper_dwf_eligible_pairs_disjunctive_np2` | - | `Paper.r3_F1_cor3k_disj` |
| Corollary 9.7 | result | eligible pairs and finite unions of well-founded relations | [CarryFinch26], [Numlogic], [W26] | `Root.paper_dwf_eligible_pairs_automatic_union_np2` | - | `Paper.r3_F1_cor3k_auto` |
| Corollary 9.7 | result | eligible pairs and finite unions of well-founded relations | [CarryFinch26], [Numlogic], [W26] | `Root.paper_dwf_eligible_pairs_automatic_each_np2` | - | `Paper.r3_F1_cor3k_each` |
| Corollary 9.7 | result | eligible pairs and finite unions of well-founded relations | [CarryFinch26], [Numlogic], [W26] | `Root.paper_dwf_eligible_pairs_full_np2` | - | `Paper.r3_F1_cor3k_Mfull` |
| Corollary 9.7 | result | eligible pairs and finite unions of well-founded relations | [CarryFinch26], [Numlogic], [W26] | `Root.paper_dwf_eligible_pairs_full_each_np2` | - | `Paper.r3_F1_cor3k_Mfull_each` |
| Theorem 9.9 | result | window counts: no transitive irreflexive descent at every step | [RS208], [RS408], [RS432] | `Root.paper_window_count_count_function_barrier` | - | `Paper3.r3w3_F44_claimA` |
| Theorem 9.9 | result | window counts: no transitive irreflexive descent at every step | [RS208], [RS408], [RS432] | `Root.paper_window_count_count_function_barrier_real` | - | `Paper3.r3w3_F44_claimA_real` |
| Theorem 9.9 | result | window counts: no transitive irreflexive descent at every step | [RS208], [RS408], [RS432] | `Root.paper_window_count_count_function_barrier_frequencies` | - | `Paper3.r3w3_F44_claimA_IE` |
| Theorem 9.9 | result | window counts: no transitive irreflexive descent at every step | [RS208], [RS408], [RS432] | `Root.paper_window_count_count_function_row` | - | `Paper3.r3w3_F44` |
| Lemma 9.12 | result | the programs $P_B$ with $B\ge 1$ terminate | none | `Root.paper_dwf_program_pb_halts` | - | `PB.halts` |
| Lemma 9.12 | result | the programs $P_B$ with $B\ge 1$ terminate | none | `Root.paper_dwf_program_pb_zero_loops` | - | `PB.not_halts_zero` |
| Example 9.13 | result |  | none | `Root.paper_dwf_program_pb_sample_step` | - | `PB.stepPB_one_four` |
| Theorem 9.14 | result | $P_B$ has no $k$-automatic disjunctively well-founded transition invariant | [CarryFinch26], [Numlogic], [W26], [PR04], [ManganoCov26] | `Root.paper_dwf_program_pb_no_automatic_ti` | - | `PB.noAutoTI` |
| Theorem 9.14 | result | $P_B$ has no $k$-automatic disjunctively well-founded transition invariant | [CarryFinch26], [Numlogic], [W26], [PR04], [ManganoCov26] | `Root.paper_dwf_program_pb_no_automatic_ti_each` | - | `PB.noAutoTI_each` |
| Theorem 9.14 | result | $P_B$ has no $k$-automatic disjunctively well-founded transition invariant | [CarryFinch26], [Numlogic], [W26], [PR04], [ManganoCov26] | `Root.paper_dwf_halting_program_without_automatic_ti` | - | `PB.exists_halting_noAutoTI` |
| **Section 10: Density of failures and growing waiting times for transitive well-founded automatic relations** | | | | | | |
| Lemma 10.2 | result | the densities of Definition 2.12 | none | `Root.paper_density_upper_density_zero_bridge` | - | `Paper2.r3w2_H4_udzero_iff_limsup` |
| Lemma 10.2 | result | the densities of Definition 2.12 | none | `Root.paper_density_lower_density_bridge` | - | `Paper2.r3w2_H4_ldge_liminf` |
| Lemma 10.3 | result | cylinders in regular sets of positive upper density | none | `Root.paper_density_regular_set_cylinder` | - | `Paper2.r3w2_H4_lemma1_cyl` |
| Lemma 10.3 | result | cylinders in regular sets of positive upper density | none | `Root.paper_density_regular_set_lower_density` | - | `Paper2.r3w2_H4_lemma1_density` |
| Lemma 10.4 | result | the automaton of the failure set | none | `Root.paper_density_failure_set_machine_low` | - | `Paper2.r3w2_H4_eprec_machine_low` |
| Theorem 10.10 | result | every-step descent off a set of density zero | [Numlogic], [W26] | `Root.paper_density_failure_lower_density_explicit` | - | `Paper2.r3w2_H4_densS_explicit` |
| Theorem 10.10 | result | every-step descent off a set of density zero | [Numlogic], [W26] | `Root.paper_density_failure_positive_upper_density` | - | `Paper2.r3w2_H4_densS_pos` |
| Theorem 10.10 | result | every-step descent off a set of density zero | [Numlogic], [W26] | `Root.paper_density_failure_positive_density` | - | `Paper2.r3w2_H4_densS` |
| Corollary 10.11 | result | even bases: a number of states linear in $N$ | none | `Root.paper_density_failure_density_paper` | - | `Paper2.r3w2_H4_densS_quant_paper` |
| Theorem 10.12 | result | bounded waiting off a set of density zero | none | `Root.paper_density_failure_density_bounded_wait` | - | `Paper2.r3w2_H4_densS_wait` |
| Theorem 10.21 | result | many points wait $n$ steps | [Mangano26] | `Root.paper_count_failure_count_even_base` | - | `Paper2.r3w2_H5_cnt` |
| Corollary 10.22 | result | the usual order is extremal | [Mangano26], [ManganoCov26], [Numlogic] | `Root.paper_count_failure_count_optimal` | - | `Paper2.r3w2_H5_optA` |
| Corollary 10.22 | result | the usual order is extremal | [Mangano26], [ManganoCov26], [Numlogic] | `Root.paper_count_failure_count_usual_order` | - | `Paper2.r3w2_H5_optB` |
| Corollary 10.22 | result | the usual order is extremal | [Mangano26], [ManganoCov26], [Numlogic] | `Root.paper_count_failure_count_lower` | - | `Paper2.r3w2_H5_optC_lower` |
| Corollary 10.22 | result | the usual order is extremal | [Mangano26], [ManganoCov26], [Numlogic] | `Root.paper_count_failure_count_equality` | - | `Paper2.r3w2_H5_optC_eq` |
| Proposition 10.23 | result | the fraction of failing seeds | [Mangano26] | `Root.paper_count_failing_seed_fraction_upper` | - | `Paper2.r3w2_H5_noteFracUpper` |
| Proposition 10.23 | result | the fraction of failing seeds | [Mangano26] | `Root.paper_count_failing_seed_fraction_lower` | - | `Paper2.r3w2_H5_noteFracLower` |
| Theorem 10.24 | result | long waits in the odd bases | none | `Root.paper_odd_base_failure_count_odd_base` | - | `Paper3.r3w3_J7_oddNL` |
| Lemma 10.25 | result | covering by sums of powers of an odd number | [EV21] | `Root.paper_odd_base_covering_lemma` | - | `Paper3.r3w3_J7_coverL` |
| Lemma 10.25 | result | covering by sums of powers of an odd number | [EV21] | `Root.paper_odd_base_covering_lemma_sufficient` | - | `Paper3.r3w3_J7_coverL_suff` |
| Corollary 10.26 | result | covering with $O(\kappa \log \kappa )$ powers | none | `Root.paper_odd_base_covering_hypothesis_holds` | - | `Paper3.r3w3_J7_hypCoverL` |
| Example 10.27 | result | the threshold $n_0\ge 2$ is needed | none | `Root.paper_odd_base_covering_lemma_threshold_needed` | - | `Paper3.r3w3_J7_coverL_n0one_false` |
| Theorem 10.33 | result | continuous functions of window frequencies under a bounded wait | none | `Root.paper_window_count_frequency_continuous_barrier` | - | `Paper3.r3w3_F44_claimB` |
| Theorem 10.34 | result | a band of widths, least-significant-digit alignment | [Mangano26] | `Root.paper_band_low_band_failure` | - | `Paper3.r3w3_F3_q1band` |
| Theorem 10.34 | result | a band of widths, least-significant-digit alignment | [Mangano26] | `Root.paper_band_low_band_failure_zero_pad` | - | `Paper3.r3w3_F3_q1band0` |
| Theorem 10.34 | result | a band of widths, least-significant-digit alignment | [Mangano26] | `Root.paper_band_low_band_failure_frozen` | - | `Paper3.r3w3_F3_q1bandRec` |
| Theorem 10.36 | result | lexicographic descent through the number of runs, every base | [W26], [W26b], [RS284] | `Root.paper_runs_runs_lex_no_descent` | - | `Paper2.r3w2_H3_r6blk` |
| Corollary 10.40 | result |  | none | `Root.paper_cstar_sr_upper_bound` | - | `Paper3.r3w3_F37_sr_cor3` |
| Corollary 10.40 | result |  | none | `Root.paper_cstar_sr_upper_bound_explicit` | - | `Paper3.r3w3_F37_sr_cor3_explicit` |
| Theorem 10.42 | result | failures of every late width | [Mangano26] | `Root.paper_long_wait_failure_every_length_even_base` | - | `Paper3.r3w3_F22a_lwAll` |
| Theorem 10.42 | result | failures of every late width | [Mangano26] | `Root.paper_long_wait_failure_every_length_zero_pad` | - | `Paper3.r3w3_F22a_lwAll0` |
| **Section 11: Other numeration systems, several bases, and rational readers** | | | | | | |
| Corollary 11.1 | result | Zeckendorf numeration | none | `Root.paper_zeckendorf_zeckendorf_barrier` | - | `Paper2.r3w2_H6_za` |
| Corollary 11.1 | result | Zeckendorf numeration | none | `Root.paper_zeckendorf_zeckendorf_barrier_msb` | - | `Paper2.r3w2_H6_za_msb` |
| Theorem 11.6 | result | several bases | none | `Root.paper_mixed_base_union_of_bases` | - | `Paper3.r3w3_J1_y2u` |
| Corollary 11.10 | result | unions over several bases | [W26] | `Root.paper_mixed_base_union_of_bases_union` | - | `Paper3.r3w3_J1_corU1` |
| Corollary 11.11 | result | only the far pairs are automatic | none | `Root.paper_mixed_base_union_of_bases_far_pairs` | - | `Paper3.r3w3_J1_corU2` |
| Corollary 11.12 | result | Boolean combinations of bases $2$ and $3$ | none | `Root.paper_mixed_base_union_of_bases_boolean` | - | `Paper3.r3w3_J1_corU3` |
| Theorem 11.14 | result | rational readers | [ManganoCov26] | `Root.paper_reader_rational_reader_wide` | - | `Paper3.r3w3_F20_lemma3bGen` |
| Theorem 11.14 | result | rational readers | [ManganoCov26] | `Root.paper_reader_rational_reader` | - | `Paper3.r3w3_F20_lemma3b` |
| Theorem 11.14 | result | rational readers | [ManganoCov26] | `Root.paper_reader_rational_reader_empty_word` | - | `Paper3.r3w3_F20_lemma3bEps` |
| Lemma 11.15 | result | the core lemma | [ManganoCov26] | `Root.paper_reader_rational_reader_core` | - | `Paper3.r3w3_F20_coreK` |
| Corollary 11.16 | result | readers from the leading digit | [ManganoCov26], [Numlogic] | `Root.paper_reader_rational_reader_msb` | - | `Paper3.r3w3_F20_lemma3bMSB` |
| Example 11.17 | result | the usual direction of well-foundedness does not suffice | none | `Root.paper_reader_rational_reader_usual_direction_false` | - | `Paper3.r3w3_F20_stdDirCounter` |
| Lemma 11.18 | result | reduction | none | `Root.paper_reader_orbit_reduction` | - | `Paper3.r3w3_F20_reduction` |
| Lemma 11.18 | result | reduction | none | `Root.paper_reader_orbit_reduction_delta` | - | `Paper3.r3w3_F20_reductionDelta` |
| Lemma 11.19 | result | shape | none | `Root.paper_reader_orbit_shape` | - | `Paper3.r3w3_F20_shape` |
| Theorem 11.21 | result | families of orbits | [ManganoCov26], [Numlogic] | `Root.paper_reader_orbit_family` | - | `Paper3.r3w3_F20_famThm` |
| Lemma 11.22 | result | five certificates | none | `Root.paper_reader_orbit_family_certificates` | - | `Paper3.r3w3_F20_famCerts` |
| Theorem 11.23 | result | families against rational readers | [ManganoCov26], [Numlogic] | `Root.paper_reader_orbit_family_reader` | - | `Paper3.r3w3_F20_orbitFam` |
| Corollary 11.24 | result | one-state readers | none | `Root.paper_reader_orbit_single_state_base_three` | - | `Paper3.r3w3_F20_orbitQ1b3` |
| Corollary 11.24 | result | one-state readers | none | `Root.paper_reader_orbit_single_state_base_six` | - | `Paper3.r3w3_F20_orbitQ1b6` |
| **Section 12: Beyond synchronized rankings: automatic relations of descent and maps outside the family** | | | | | | |
| Theorem 12.3 | result | componentwise orders | [Vasilyev26] | `Root.paper_level_componentwise_order` | - | `Paper3.r3w3_J3_q5ord` |
| Theorem 12.3 | result | componentwise orders | [Vasilyev26] | `Root.paper_level_componentwise_order_no_failure` | - | `Paper3.r3w3_J3_q5ord_F` |
| Corollary 12.6 (i) | part | orbits | none | `Root.paper_level_componentwise_order_orbits_bound` | - | `Paper3.r3w3_J3_q5ord_orbit_B` |
| Corollary 12.6 (ii) | part | orbits | none | `Root.paper_level_componentwise_order_orbits` | - | `Paper3.r3w3_J3_q5ord_orbit` |
| Example 12.7 | result | the map $f$ lies in $\mathcal F _2(8)$ | none | `Root.paper_level_example_f_in_family` | - | `Paper3.r3w3_J3_exF` |
| Lemma 12.8 | result | residues along orbits | [Terras76], [KL10] | `Root.paper_level_residue_time_lemma` | - | `Paper3.r3w3_F4_lemma1` |
| Lemma 12.9 | result | affine form | none | `Root.paper_level_all_active_lemma` | - | `Paper3.r3w3_F4_lemma2` |
| Lemma 12.12 | result | the level orders | none | `Root.paper_level_level_order` | - | `Paper3.r3w3_F4_lev_order` |
| Lemma 12.13 | result | level numberings exist | none | `Root.paper_level_level_numbering_exists` | - | `Paper3.r3w3_F4_levAdm_exists` |
| Lemma 12.15 | result | spectral radius and walk sums | none | `Root.paper_level_spectral_radius_walk_sums` | - | `Paper3.r3w3_F4_spec_growth` |
| Theorem 12.17 | result | orders along levels | [Mangano26], [Numlogic] | `Root.paper_level_level_upper_bound` | - | `Paper3.r3w3_F4_q5ub` |
| Theorem 12.17 (i) | part | orders along levels | [Mangano26], [Numlogic] | `Root.paper_level_level_upper_bound_zero` | - | `Paper3.r3w3_F4_q5ub_zero` |
| Theorem 12.17 (ii) | part | orders along levels | [Mangano26], [Numlogic] | `Root.paper_level_level_upper_bound_walk_sum` | - | `Paper3.r3w3_F4_q5ub_G` |
| Proposition 12.18 | result | the usual order | none | `Root.paper_level_usual_order_bound` | - | `Paper3.r3w3_F4_q5usual` |
| Proposition 12.18 | result | the usual order | none | `Root.paper_level_usual_order_bound_walk_sum` | - | `Paper3.r3w3_F4_q5usual_G` |
| Example 12.19 (i) | part | entropies of the map $f$ | none | `Root.paper_level_example_f_invariant_entropy` | - | `Paper3.r3w3_F4_exF_hinv` |
| Example 12.19 (ii) | part | entropies of the map $f$ | none | `Root.paper_level_example_f_walk_entropy_positive` | - | `Paper3.r3w3_F4_exF_hwalk` |
| Example 12.19 (iii) | part | entropies of the map $f$ | none | `Root.paper_level_example_f_walk_entropy_third` | - | `Paper3.r3w3_F4_exF_hwalk_third` |
| Example 12.19 (iv) | part | entropies of the map $f$ | none | `Root.paper_level_example_f_gap` | - | `Paper3.r3w3_F4_exF_gap` |
| Example 12.20 | result | a better order for $f$ | none | `Root.paper_level_example_f_not_optimal` | - | `Paper3.r3w3_F4_exF_notopt_full` |
| Example 12.20 | result | a better order for $f$ | none | `Root.paper_level_example_f_not_optimal_row` | - | `Paper3.r3w3_F4_exF_notopt` |
| Lemma 12.22 | result | two EXP1 components | none | `Root.paper_height_exponent_two_iff` | - | `Paper3.r3w3_F27_lemE` |
| Theorem 12.23 | result | height at least $\omega \cdot 3$ | none | `Root.paper_height_height_two_iff` | - | `Paper3.r3w3_F27_thmL` |
| Theorem 12.23 | result | height at least $\omega \cdot 3$ | none | `Root.paper_height_height_two_iff_exponent` | - | `Paper3.r3w3_F27_thmL_eStar` |
| Proposition 12.25 | result | levels of an automatic well-founded structure | none | `Root.paper_height_level_structure` | - | `Paper3.r3w3_F27_lev` |
| Proposition 12.25 | result | levels of an automatic well-founded structure | none | `Root.paper_height_level_structure_numbers` | - | `Paper3.r3w3_F27_levNat` |
| Example 12.26 | result | (C1) and (C2) do not suffice | none | `Root.paper_height_level_structure_paper_conditions_false` | - | `Paper3.r3w3_F27_levC12_false` |
| Proposition 12.27 | result | an upper bound | none | `Root.paper_height_band_proposition` | - | `Paper3.r3w3_F27_band` |
| Corollary 12.28 | result | the least height | none | `Root.paper_height_minimal_height` | - | `Paper3.r3w3_F27_min` |
| Corollary 12.28 | result | the least height | none | `Root.paper_height_minimal_height_exponent_three` | - | `Paper3.r3w3_F27_min_ge3` |
| Proposition 12.29 | result | a map with least height $\omega \cdot 3$ | none | `Root.paper_height_trial_map_height` | - | `Paper3.r3w3_F27_t280` |
| Proposition 12.30 | result | transitivity cannot be dropped | none | `Root.paper_height_transitivity_needed` | - | `Paper3.r3w3_F27_transNeededFull` |
| Proposition 12.30 | result | transitivity cannot be dropped | none | `Root.paper_height_transitivity_needed_row` | - | `Paper3.r3w3_F27_transNeeded` |
| Theorem 12.32 | result | the $4/3$ barrier | none | `Root.paper_four_thirds_barrier` | - | `Paper3.r3w3_J2_y6a` |
| Theorem 12.33 | result | any threshold | none | `Root.paper_four_thirds_barrier_any_threshold` | - | `Paper3.r3w3_J2_y6a_anyB` |
| Theorem 12.33 (i) | part | any threshold | none | `Root.paper_four_thirds_barrier_pow2` | - | `Paper3.r3w3_J2_y6a_pow2` |
| Theorem 12.33 (ii) | part | any threshold | none | `Root.paper_four_thirds_barrier_np2` | - | `Paper3.r3w3_J2_y6a_nonpow2` |
| Proposition 12.34 | result | well-foundedness cannot be dropped | none | `Root.paper_four_thirds_wf_needed` | - | `Paper3.r3w3_J2_wf_needed` |
| Proposition 12.35 | result | two further contracting branches | none | `Root.paper_prev_map_f_descent_order` | - | `Paper2.r3w2_H2_prop71` |
| Proposition 12.35 (i) | part | two further contracting branches | none | `Root.paper_prev_map_f_order_automatic` | - | `Paper2.r3w2_H2_prop71aAuto` |
| Proposition 12.35 (ii) | part | two further contracting branches | none | `Root.paper_prev_map_f_order_transitive` | - | `Paper2.r3w2_H2_prop71aTrans` |
| Proposition 12.35 (iii) | part | two further contracting branches | none | `Root.paper_prev_map_f_order_wf` | - | `Paper2.r3w2_H2_prop71aWF` |
| Proposition 12.35 (iv) | part | two further contracting branches | none | `Root.paper_prev_map_f_descends` | - | `Paper2.r3w2_H2_prop71b` |
| Proposition 12.35 (v) | part | two further contracting branches | none | `Root.paper_prev_map_f_climb` | - | `Paper2.r3w2_H2_prop71c` |
| Example 12.36 | result | values for $f$ | - | `Root.paper_prev_map_f_text` | - | `Paper2.r3w2_H2_text71` |
| Proposition 12.37 | result | a branch $n\mapsto 2^{\ell (n)}$ | none | `Root.paper_prev_map_g_descent_order` | - | `Paper2.r3w2_H2_prop72` |
| Proposition 12.37 (i) | part | a branch $n\mapsto 2^{\ell (n)}$ | none | `Root.paper_prev_map_g_order_automatic` | - | `Paper2.r3w2_H2_prop72aAuto` |
| Proposition 12.37 (ii) | part | a branch $n\mapsto 2^{\ell (n)}$ | none | `Root.paper_prev_map_g_order_transitive` | - | `Paper2.r3w2_H2_prop72aTrans` |
| Proposition 12.37 (iii) | part | a branch $n\mapsto 2^{\ell (n)}$ | none | `Root.paper_prev_map_g_order_wf` | - | `Paper2.r3w2_H2_prop72aWF` |
| Proposition 12.37 (iv) | part | a branch $n\mapsto 2^{\ell (n)}$ | none | `Root.paper_prev_map_g_descends` | - | `Paper2.r3w2_H2_prop72b` |
| Proposition 12.37 (v) | part | a branch $n\mapsto 2^{\ell (n)}$ | none | `Root.paper_prev_map_g_climb` | - | `Paper2.r3w2_H2_prop72c` |
| Example 12.38 | result | values for $g$ | - | `Root.paper_prev_map_g_text` | - | `Paper2.r3w2_H2_text72` |
| Proposition 12.39 | result | a multiplier $2$ | none | `Root.paper_prev_map_h_descent_order` | - | `Paper.r3_C_prop73` |
| Proposition 12.39 (i) | part | a multiplier $2$ | none | `Root.paper_prev_map_h_order_automatic` | - | `Paper.r3_C_prop73aAuto` |
| Proposition 12.39 (ii) | part | a multiplier $2$ | none | `Root.paper_prev_map_h_order_transitive` | - | `Paper.r3_C_prop73aTrans` |
| Proposition 12.39 (iii) | part | a multiplier $2$ | none | `Root.paper_prev_map_h_order_wf` | - | `Paper.r3_C_prop73aWF` |
| Proposition 12.39 (iv) | part | a multiplier $2$ | none | `Root.paper_prev_map_h_descends` | - | `Paper.r3_C_prop73b` |
| Proposition 12.39 (v) | part | a multiplier $2$ | none | `Root.paper_prev_map_h_orbit_bound` | - | `Paper.r3_C_prop73c` |
| Proposition 12.40 | result | multipliers that are powers of $2$ | none | `Root.paper_prev_pow2_multiplier_maps` | - | `Paper2.r3w2_H2_prop74` |
| Proposition 12.41 | result | rankings and orders | none | `Root.paper_prev_rankings_and_orders` | - | `Paper2.r3w2_H2_remRank` |
| Example 12.43 | result | upper bounds on numbers of states | none | `Root.paper_sharp_sharp_maps_state_bounds` | - | `QStar.f7_all` |
| Example 12.43 | result | upper bounds on numbers of states | none | `Root.paper_sharp_sharp_maps_state_bounds_qstar` | - | `QStar.f7_qStar` |
| Lemma 12.47 | result | maps without halting classes | none | `Root.paper_outside_halting_class_bridge` | - | `Paper3.r3w3_J6_bridge_full` |
| Lemma 12.47 | result | maps without halting classes | none | `Root.paper_outside_halting_class_bridge_row` | - | `Paper3.r3w3_J6_bridge` |
| Lemma 12.48 | result | return maps without halting classes | none | `Root.paper_outside_halting_class_bridge_return` | - | `Paper3.r3w3_J6_bridge_return` |
| Lemma 12.49 | result | the steps above the initial scale | none | `Root.paper_outside_class_time_lemma` | - | `Paper3.r3w3_J6_lemma1` |
| Lemma 12.49 | result | the steps above the initial scale | none | `Root.paper_outside_class_time_lemma_nohalt` | - | `Paper2.r3w2_H1_lemma1` |
| Lemma 12.50 | result | class times do not depend on the representative | none | `Root.paper_outside_class_time_independent` | - | `Paper3.r3w3_J6_rep_indep_full` |
| Lemma 12.50 | result | class times do not depend on the representative | none | `Root.paper_outside_class_time_independent_row` | - | `Paper3.r3w3_J6_rep_indep` |
| Lemma 12.50 | result | class times do not depend on the representative | none | `Root.paper_outside_class_time_independent_nohalt` | - | `Paper2.r3w2_H1_rep_indep` |
| Lemma 12.51 | result | the return map | none | `Root.paper_outside_return_map_lemma` | - | `Paper3.r3w3_J6_lemma2` |
| Lemma 12.51 | result | the return map | none | `Root.paper_outside_return_map_lemma_nohalt` | - | `Paper2.r3w2_H1_lemma2` |
| Lemma 12.52 | result | uniqueness of the return map | none | `Root.paper_outside_return_map_unique` | - | `Paper3.r3w3_J6_return_unique` |
| Lemma 12.52 | result | uniqueness of the return map | none | `Root.paper_outside_return_map_unique_nohalt` | - | `Paper2.r3w2_H1_return_unique` |
| Theorem 12.53 | result | nonnegative loops exclude every ranking | none | `Root.paper_outside_nonnegative_loop_iff_infinite` | - | `Paper3.r3w3_J6_y5_1_1` |
| Theorem 12.53 | result | nonnegative loops exclude every ranking | none | `Root.paper_outside_nonnegative_loop_iff_infinite_nohalt` | - | `Paper2.r3w2_H1_y5_1_1` |
| Theorem 12.58 | result | characterization through the return map | none | `Root.paper_outside_return_map_characterization` | - | `Paper3.r3w3_J6_y5_1_2` |
| Theorem 12.58 | result | characterization through the return map | none | `Root.paper_outside_return_map_characterization_nohalt` | - | `Paper2.r3w2_H1_y5_1_2` |
| Theorem 12.59 | result | characterization through loops and fine abstraction graphs | none | `Root.paper_outside_sync_rank_characterization` | - | `Paper3.r3w3_J6_y5_1_3` |
| Theorem 12.59 | result | characterization through loops and fine abstraction graphs | none | `Root.paper_outside_sync_rank_characterization_nohalt` | - | `Paper2.r3w2_H1_y5_1_3` |
| Theorem 12.60 | result | bounded forms | none | `Root.paper_outside_finite_check_bounded_forms` | - | `Paper3.r3w3_J6_y5_1_4` |
| Theorem 12.60 | result | bounded forms | none | `Root.paper_outside_finite_check_bounded_forms_nohalt` | - | `Paper2.r3w2_H1_y5_1_4` |
| Corollary 12.62 | result | maps with multipliers that are powers of $2$ | none | `Root.paper_outside_pow2_modulus_characterization` | - | `Paper2.r3w2_H1_y5_2` |
| Corollary 12.62 | result | maps with multipliers that are powers of $2$ | none | `Root.paper_outside_pow2_modulus_bound` | - | `Paper2.r3w2_H1_y5_2_J` |
| Proposition 12.63 | result | an answer for multipliers that are powers of $2$ | none | `Root.paper_outside_pow2_multiplier_answer` | - | `Paper2.r3w2_H1_sharp_answer` |
| Proposition 12.64 | result | relation to Proposition 12.40 | none | `Root.paper_outside_pow2_multiplier_relation` | - | `Paper2.r3w2_H1_pow2_rel` |
| Example 12.65 | result | bounded orbits without first returns | none | `Root.paper_outside_example_bounded_orbits` | - | `Paper2.r3w2_H1_e1` |
| Example 12.65 | result | bounded orbits without first returns | none | `Root.paper_outside_example_double_bound` | - | `Paper2.r3w2_H1_e2` |
| Example 12.66 | result | a neutral closed walk, and a ranking | none | `Root.paper_outside_example_neutral_cycle_full` | - | `Paper2.r3w2_H1_t2_full` |
| Example 12.66 | result | a neutral closed walk, and a ranking | none | `Root.paper_outside_example_neutral_cycle` | - | `Paper2.r3w2_H1_t2` |
| Example 12.67 | result | consequences of Example 12.66 | none | `Root.paper_outside_example_neutral_cycle_no_rank_false` | - | `Paper2.r3w2_H1_t2_norank_false` |
| Example 12.67 | result | consequences of Example 12.66 | none | `Root.paper_outside_example_neutral_cycle_not_affine` | - | `Paper2.r3w2_H1_t2_noAffineMod2` |
| Lemma 12.72 | result | orbits of congruent points | none | `Root.paper_growth_residue_steps_lemma` | - | `Paper3.r3w3_J4_lemma1p_thm` |
| Lemma 12.76 | result | infinite trees | none | `Root.paper_growth_infinite_tree_lemma` | - | `Paper3.r3w3_J4_lemma24` |
| Lemma 12.78 | result | truncated return maps | none | `Root.paper_growth_truncated_return_exists` | - | `Paper3.r3w3_J4_truncRet_exists_thm` |
| Lemma 12.78 | result | truncated return maps | none | `Root.paper_growth_truncated_return_unique` | - | `Paper3.r3w3_J4_truncRet_unique_thm` |
| Lemma 12.79 | result | readings of $\Lambda _L$ and $\gamma$ | none | `Root.paper_growth_growth_rate_limit` | - | `Paper3.r3w3_J4_gam_tendsto_thm` |
| Lemma 12.79 | result | readings of $\Lambda _L$ and $\gamma$ | none | `Root.paper_growth_lambda_max_reading` | - | `Paper3.r3w3_J4_LamMax_spec` |
| Lemma 12.81 | result | finite checks | none | `Root.paper_growth_truncated_return_finite_check` | - | `Paper3.r3w3_J4_truncRet_check` |
| Lemma 12.81 | result | finite checks | none | `Root.paper_growth_fine_edges_bounded_search` | - | `Paper3.r3w3_J4_fineEdge_bound` |
| Lemma 12.81 | result | finite checks | none | `Root.paper_growth_fine_graph_short_walks` | - | `Paper3.r3w3_J4_FG_bound` |
| Theorem 12.82 | result | finite branching trees | [Vasilyev26] | `Root.paper_growth_finite_tree_characterization` | - | `Paper3.r3w3_J4_r5A` |
| Corollary 12.83 | result | the finite-tree case by finite checks | [Vasilyev26] | `Root.paper_growth_finite_tree_finite_check` | - | `Paper3.r3w3_J4_r5A_dec` |
| Proposition 12.84 | result | a neutral loop excludes every ranking | none | `Root.paper_growth_neutral_loop_obstruction` | - | `Paper3.r3w3_J4_r5B_1` |
| Proposition 12.85 | result | an expanding loop | none | `Root.paper_growth_expanding_loop_obstruction` | - | `Paper3.r3w3_J4_r5B_2` |
| Proposition 12.86 | result | an expanding truncated cycle | none | `Root.paper_growth_expanding_cycle_obstruction` | - | `Paper3.r3w3_J4_r5B_3` |
| Proposition 12.88 | result | a contracting fine abstraction graph | none | `Root.paper_growth_fine_graph_sufficient` | - | `Paper3.r3w3_J4_r5B_4` |
| Proposition 12.91 | result | $\gamma <1$ and fine abstraction graphs | none | `Root.paper_growth_rate_below_one_iff_fine_graph` | - | `Paper3.r3w3_J4_r5C_1` |
| Proposition 12.92 | result | bounded excursions bound the growth rate | none | `Root.paper_growth_bounded_implies_rate_at_most_one` | - | `Paper3.r3w3_J4_r5C_2` |
| Proposition 12.93 | result | $\gamma <1$ through one value of $\Lambda _L$ | [Vasilyev26] | `Root.paper_growth_rate_below_one_semidecidable` | - | `Paper3.r3w3_J4_r5C_3` |
| Proposition 12.94 | result | evidence for $\gamma >1$ | none | `Root.paper_growth_evidence_search` | - | `Paper3.r3w3_J4_r5C_4` |
| Proposition 12.98 | result | finite trees and the growth rate | none | `Root.paper_growth_finite_tree_rate` | - | `Paper3.r3w3_J4_r5C_5` |
| Proposition 12.100 | result | class-wise affine rankings | [Vasilyev26] | `Root.paper_growth_strong_condition_modulus` | - | `Paper3.r3w3_J4_r5D` |
| Proposition 12.101 | result | evidence for $\gamma >1$ always exists | none | `Root.paper_growth_rate_above_one_iff_evidence` | - | `Paper3.r3w3_J4_r5I` |
| Corollary 12.102 | result | the search when $\gamma \ne 1$ | none | `Root.paper_growth_rate_not_one_search` | - | `Paper3.r3w3_J4_r5I_cor` |
| Corollary 12.103 | result | the class $\mathcal O$ | none | `Root.paper_growth_o_has_rate_one` | - | `Paper3.r3w3_J4_r5I_O` |
| Corollary 12.103 | result | the class $\mathcal O$ | none | `Root.paper_growth_strong_condition_fails_on_o` | - | `Paper3.r3w3_J4_r5D_cor` |
| Lemma 12.105 | result |  | none | `Root.paper_o_class_o_class_definition` | - | `Paper3.r3w3_F47_O_paper` |
| Proposition 12.106 | result |  | none | `Root.paper_o_class_procedure_halts_iff_outside_o` | - | `Paper3.r3w3_F47_halts_iff` |
| Proposition 12.110 | result |  | none | `Root.paper_o_class_entropy_class_outside_o` | - | `Paper3.r3w3_F47_e2_1` |
| Proposition 12.110 | part |  | none | `Root.paper_o_class_entropy_class_finite_check` | - | `Paper3.r3w3_F47_e2_2` |
| Proposition 12.110 | part |  | none | `Root.paper_o_class_entropy_class_union` | - | `Paper3.r3w3_F47_e2_3` |
| Proposition 12.110 | part |  | none | `Root.paper_o_class_entropy_class_examples` | - | `Paper3.r3w3_F47_e2_4` |
| Corollary 12.111 | result |  | none | `Root.paper_o_class_entropy_class_not_o` | - | `Paper3.r3w3_F47_e5_3` |
| Proposition 12.113 | result |  | none | `Root.paper_o_class_low_height_density_unconditional` | - | `Paper3.r3w3_F47_e6_unc` |
| Lemma 12.115 | result |  | none | `Root.paper_frequency_frequency_hull` | - | `Paper3.r3w3_F31b_N_1C` |
| Lemma 12.115 | result |  | none | `Root.paper_frequency_frequency_hull_measure` | - | `Paper3.r3w3_F31b_N_1` |
| Corollary 12.117 | result |  | none | `Root.paper_frequency_context_free_outside_o` | - | `Paper3.r3w3_B15_O_cf_uncond` |
| Corollary 12.117 | part |  | none | `Root.paper_frequency_context_free_outside_o_conditional` | `ParikhHullHyp` (proved) | `Paper3.r3w3_F31b_O_cf` |
| Corollary 12.117 | part | an implication between two theorems that are also kernel-checked separately; the Lean proof derives the conclusion from the hypothesis | none | `Root.paper_frequency_context_free_outside_o_from_uncond` | `ParikhHullHyp` (proved) | `Paper3.r3w3_B15_O_cf_of_uncond` |
| Corollary 12.118 | result |  | none | `Root.paper_o_class_automatic_class_not_o` | - | `Paper3.r3w3_F47_e5_2` |
| **Section 13: Limits of the barrier method** | | | | | | |
| Theorem 13.2 | result | least significant reading | none | `Root.paper_multiset_transducer_low` | - | `Paper3.r3w3_J5_z01L` |
| Theorem 13.2 | result | least significant reading | none | `Root.paper_multiset_transducer_row` | - | `Paper3.r3w3_J5_f36a` |
| Theorem 13.4 | result | at most three states | none | `Root.paper_multiset_finite_state_theorem_close` | - | `Paper3.r3w3_F48_pw3_close` |
| Theorem 13.4 | result | at most three states | none | `Root.paper_multiset_finite_state_row_core` | - | `Paper3.r3w3_F48_core` |
| Theorem 13.7 | result | a typical map has an INF sink | none | `Root.paper_typical_typical_no_inf_sink` | - | `Paper3.r3w3_F36i_z41C` |
| Theorem 13.10 | result | invariance under prime permutations | none | `Root.paper_primes_prime_permutation_invariant` | `MaynardThm34Hyp` | `Paper3.r3w3_J8_z03skPrimeCond` |
| Theorem 13.13 | result | no covering by transversal chains | none | `Root.paper_chains_transversal_chains` | - | `Paper3.r3w3_F28a_transCh` |
| Corollary 13.17 | result | the explicit cells can be added | none | `Root.paper_chains_transversal_chains_cells` | - | `Paper3.r3w3_F28a_transChExCells` |
| Corollary 13.17 | result | the explicit cells can be added | none | `Root.paper_chains_transversal_chains_flat_cell` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_cFlat` |
| Corollary 13.17 | result | the explicit cells can be added | none | `Root.paper_chains_transversal_chains_finite_additions` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_transChEx` |
| Theorem 13.19 | result | several self-avoiding cells with few transitions | none | `Root.paper_chains_transversal_chains_multiplicative` | - | `Paper3.r3w3_F28a_transChM` |
| Proposition 13.22 | result | absorption and the class graph | none | `Root.paper_limits_lambda_dichotomy_iff` | - | `Paper3.r3w3_F28b_dichoIff` |
| **Appendix A.1.1: Bands of widths containing long failures (relations on the positive integers) (Subsection 10.5)** | | | | | | |
| Corollary A.1 | result | waiting time of logarithmic order, least-significant-digit alignment | [Mangano26] | `Root.paper_band_low_band_wait` | - | `Paper3.r3w3_F3_q1wait` |
| Corollary A.1 | result | waiting time of logarithmic order, least-significant-digit alignment | [Mangano26] | `Root.paper_band_low_band_wait_zero_pad` | - | `Paper3.r3w3_F3_q1wait0` |
| Corollary A.1 | result | waiting time of logarithmic order, least-significant-digit alignment | [Mangano26] | `Root.paper_band_low_band_wait_frozen` | - | `Paper3.r3w3_F3_q1waitRec` |
| Corollary A.1 | result | waiting time of logarithmic order, least-significant-digit alignment | [Mangano26] | `Root.paper_band_low_band_log_wait` | - | `Paper3.r3w3_F3_q1waitLog` |
| Corollary A.2 | result | no guaranteed wait of order $\log \log x$, least-significant-digit alignment | [Mangano26] | `Root.paper_band_low_band_loglog_wait` | - | `Paper3.r3w3_F3_q1waitLogLog` |
| Theorem A.3 | result | a band of widths, leading-digit alignment | [Mangano26] | `Root.paper_band_top_band_failure` | - | `Paper3.r3w3_F8a_topband` |
| Theorem A.3 | result | a band of widths, leading-digit alignment | [Mangano26] | `Root.paper_band_top_band_failure_frozen` | - | `Paper3.r3w3_F8a_topbandRec` |
| Corollary A.4 | result | waiting time of logarithmic order, leading-digit alignment | [Mangano26] | `Root.paper_band_top_band_wait` | - | `Paper3.r3w3_F8a_topwait` |
| Corollary A.4 | result | waiting time of logarithmic order, leading-digit alignment | [Mangano26] | `Root.paper_band_top_band_wait_frozen` | - | `Paper3.r3w3_F8a_topwaitRec` |
| Corollary A.4 | result | waiting time of logarithmic order, leading-digit alignment | [Mangano26] | `Root.paper_band_top_band_log_wait` | - | `Paper3.r3w3_F8a_topwaitLog` |
| Corollary A.5 | result | no guaranteed wait of order $\log \log x$, leading-digit alignment | [Mangano26] | `Root.paper_band_top_band_loglog_wait` | - | `Paper3.r3w3_F8a_topwaitLogLog` |
| **Appendix A.1.2: Every-step lexicographic descent through runs and soliton content (Subsection 10.6)** | | | | | | |
| Lemma A.6 | result | the graph of soliton contents | none | `Root.paper_runs_lambda_graph_connected` | - | `Paper2.r3w2_H3_r6g` |
| Lemma A.6 | result | the graph of soliton contents (an implication between two theorems that are also kernel-checked separately; the Lean proof derives the conclusion from the hypothesis) | none | `Root.paper_runs_lambda_lex_from_graph` | - | `Paper2.r3w2_H3_r6bar_of_r6g` |
| Theorem A.7 | result | lexicographic descent through the soliton content, bases $2^e$ | none | `Root.paper_runs_lambda_lex_no_descent` | - | `Paper2.r3w2_H3_r6bar` |
| **Appendix A.1.3: One-step descent in base $2$: the least density of failures of transitive well-founded relations (Subsection 10.7)** | | | | | | |
| Lemma A.8 | result | the rate of the walk | none | `Root.paper_cstar_tail_rate` | - | `Paper3.r3w3_F37_rho_eq` |
| Lemma A.8 | result | the rate of the walk | none | `Root.paper_cstar_tail_rate_inf` | - | `Paper3.r3w3_F37_rhoStar_eq` |
| Lemma A.8 | result | the rate of the walk | none | `Root.paper_cstar_tail_rate_exponent` | - | `Paper3.r3w3_F37_rho_logb4` |
| Lemma A.9 | result | numerical bounds | none | `Root.paper_cstar_exponent_above_twentieth` | - | `Paper3.r3w3_F37_cT_gt` |
| Lemma A.9 | result | numerical bounds | none | `Root.paper_cstar_exponent_number` | - | `Paper3.r3w3_F37_cT_num` |
| Lemma A.9 | result | numerical bounds | none | `Root.paper_cstar_lambda_zero_number` | - | `Paper3.r3w3_F37_lam0_num` |
| Lemma A.9 | result | numerical bounds | none | `Root.paper_cstar_lexmax_tail_number` | - | `Paper3.r3w3_F36f_rho_half` |
| Lemma A.9 | result | numerical bounds | none | `Root.paper_cstar_sr_constant_number` | - | `Paper3.r3w3_F37_srC_num` |
| Lemma A.10 | result | tails of the walk | none | `Root.paper_cstar_lexmax_tail` | - | `Paper3.r3w3_F36f_lexmax_tail` |
| Lemma A.10 | result | tails of the walk | none | `Root.paper_cstar_sr_chernoff` | - | `Paper3.r3w3_F37_sr_tail` |
| Lemma A.10 | result | tails of the walk | none | `Root.paper_cstar_sr_shifted_rate` | - | `Paper3.r3w3_F37_rho_delta` |
| Proposition A.12 | result | LEXMAX | none | `Root.paper_cstar_lexmax_order` | - | `Paper3.r3w3_F36f_lexmax_order` |
| Proposition A.12 | result | LEXMAX | none | `Root.paper_cstar_lexmax_machine` | - | `Paper3.r3w3_F36f_lexmax_machine` |
| Proposition A.12 | result | LEXMAX | none | `Root.paper_cstar_lexmax_in_class` | - | `Paper3.r3w3_F36f_lexmax_inO` |
| Proposition A.12 | result | LEXMAX | none | `Root.paper_cstar_lexmax_failure_set` | - | `Paper3.r3w3_F36f_lexmax_fail` |
| Theorem A.13 | result | upper bounds from LEXMAX | none | `Root.paper_cstar_lexmax_upper_bound` | - | `Paper3.r3w3_F36f_lexmax_cor` |
| Theorem A.13 | result | upper bounds from LEXMAX | none | `Root.paper_cstar_lexmax_upper_bound_number` | - | `Paper3.r3w3_F36f_lexmax_cor_num` |
| Theorem A.13 | result | upper bounds from LEXMAX | none | `Root.paper_cstar_lexmax_upper_bound_half` | - | `Paper3.r3w3_F37_lexmax_cor_half` |
| Theorem A.15 | result | window lower bound | none | `Root.paper_cstar_window_lower_bound` | - | `Paper3.r3w3_F36f_window_lb_strong` |
| Theorem A.15 | result | window lower bound | none | `Root.paper_cstar_window_lower_bound_paper` | - | `Paper3.r3w3_F36f_window_lb` |
| Corollary A.16 | result |  | none | `Root.paper_cstar_window_lower_bound_ratio` | - | `Paper3.r3w3_F36f_window_ratio` |
| Proposition A.17 | result | SR | none | `Root.paper_cstar_sr_order` | - | `Paper3.r3w3_F37_sr_order` |
| Proposition A.17 | result | SR | none | `Root.paper_cstar_sr_machine` | - | `Paper3.r3w3_F37_sr_machine` |
| Proposition A.17 | result | SR | none | `Root.paper_cstar_sr_in_class` | - | `Paper3.r3w3_F37_sr_inO` |
| Proposition A.17 | result | SR | none | `Root.paper_cstar_sr_height_bound` | - | `Paper3.r3w3_F37_sr_H_le` |
| Proposition A.17 | result | SR | none | `Root.paper_cstar_sr_state_bound` | - | `Paper3.r3w3_F37_sr_bound_le` |
| Proposition A.17 | result | SR | none | `Root.paper_cstar_sr_start_index` | - | `Paper3.r3w3_F37_sr_m1` |
| Proposition A.17 | result | SR | none | `Root.paper_cstar_sr_failure_set` | - | `Paper3.r3w3_F37_sr_fail` |
| Theorem A.18 | result | the exponent $-c_{\mathrm T}$ | none | `Root.paper_cstar_sr_exponent` | - | `Paper3.r3w3_F37_sr_cor2` |
| Theorem A.18 | result | the exponent $-c_{\mathrm T}$ | none | `Root.paper_cstar_sr_exponent_each_delta` | - | `Paper3.r3w3_F37_sr_cor1` |
| Lemma A.20 | result |  | none | `Root.paper_cstar_lexmax_affine` | - | `Paper3.r3w3_F36f_lexmax_inAff` |
| Lemma A.20 | result |  | none | `Root.paper_cstar_sr_affine` | - | `Paper3.r3w3_F37_sr_inAff` |
| Theorem A.21 | result | ratios of the slopes | none | `Root.paper_cstar_affine_bound_rational_ratio` | - | `Paper3.r3w3_F36f_aff_lb1_pos` |
| Theorem A.21 | result | ratios of the slopes | none | `Root.paper_cstar_affine_bound_rational_ratio_nat` | - | `Paper3.r3w3_F36f_aff_lb1` |
| Theorem A.22 | result | failure density for affine potentials | none | `Root.paper_cstar_affine_lower_density` | - | `Paper3.r3w3_F36f_aff_lb2_pos` |
| Theorem A.22 | result | failure density for affine potentials | none | `Root.paper_cstar_affine_lower_density_explicit` | - | `Paper3.r3w3_F36f_aff_lb2_explicit_pos` |
| Theorem A.22 | result | failure density for affine potentials | none | `Root.paper_cstar_affine_lower_density_nat` | - | `Paper3.r3w3_F36f_aff_lb2` |
| Theorem A.22 | result | failure density for affine potentials | none | `Root.paper_cstar_affine_lower_density_explicit_nat` | - | `Paper3.r3w3_F36f_aff_lb2_explicit` |
| Theorem A.23 | result | the least density within affine potentials | none | `Root.paper_cstar_affine_cstar_bounds` | - | `Paper3.r3w3_F36f_aff_lb3_pos` |
| Theorem A.23 | result | the least density within affine potentials | none | `Root.paper_cstar_affine_cstar_bounds_nat` | - | `Paper3.r3w3_F36f_aff_lb3` |
| Theorem A.23 | result | the least density within affine potentials | none | `Root.paper_cstar_affine_cstar_bounds_sr` | - | `Paper3.r3w3_F37_sr_aff_cor` |
| **Appendix A.1.4: Waiting times that grow with the width: transitive well-founded relations in even bases (Subsection 10.8)** | | | | | | |
| Corollary A.24 | result |  | [Mangano26] | `Root.paper_long_wait_failure_long_wait` | - | `Paper3.r3w3_F22a_lw` |
| Corollary A.24 | result |  | [Mangano26] | `Root.paper_long_wait_failure_long_wait_zero_pad` | - | `Paper3.r3w3_F22a_lw0` |
| Corollary A.24 | result |  | [Mangano26] | `Root.paper_long_wait_failure_long_wait_prime` | - | `Paper3.r3w3_F22a_lwp` |
| Corollary A.24 | result |  | [Mangano26] | `Root.paper_long_wait_failure_long_wait_prime_zero_pad` | - | `Paper3.r3w3_F22a_lwp0` |
| Corollary A.24 | result |  | [Mangano26] | `Root.paper_long_wait_failure_square_wait` | - | `Paper3.r3w3_F22a_cor61` |
| Corollary A.25 | result | polynomial waits in the bases $2^e3^c$ | [Mangano26] | `Root.paper_long_wait_failure_polynomial_wait` | - | `Paper3.r3w3_F22a_pw` |
| Corollary A.25 | result | polynomial waits in the bases $2^e3^c$ | [Mangano26] | `Root.paper_long_wait_failure_polynomial_wait_zero_pad` | - | `Paper3.r3w3_F22a_pw0` |
| Theorem A.26 | result | leading-digit alignment: waits longer than the width bound | [Mangano26] | `Root.paper_long_wait_failure_top_wait` | - | `Paper3.r3w3_F22a_tw` |
| Theorem A.26 | result | leading-digit alignment: waits longer than the width bound | [Mangano26] | `Root.paper_long_wait_failure_top_wait_frozen` | - | `Paper3.r3w3_F22a_twTop` |
| **Appendix A.1.5: Frequencies of periodic words (Subsection 12.11)** | | | | | | |
| Lemma A.27 | result |  | none | `Root.paper_frequency_measure_combinatorial_bridge` | - | `Paper3.r3w3_F31b_freqSet_bridge` |
| Lemma A.28 | result |  | none | `Root.paper_frequency_growth_rate_periodic_words` | - | `Paper3.r3w3_F31b_N_2` |
| Corollary A.29 | result |  | none | `Root.paper_frequency_o_class_reformulation` | - | `Paper3.r3w3_F31b_N_note1` |
| Lemma A.30 | result |  | none | `Root.paper_frequency_power_lemma` | - | `Paper3.r3w3_F31b_M` |
| Lemma A.31 | result |  | none | `Root.paper_frequency_positive_integer_lemma` | - | `Paper3.r3w3_F31b_J` |
| Lemma A.32 | result |  | none | `Root.paper_frequency_max_frequency_point` | - | `Paper3.r3w3_F31b_F1C` |
| Lemma A.32 | result |  | none | `Root.paper_frequency_max_measure_integral` | - | `Paper3.r3w3_F31b_F1M` |
| Lemma A.33 | result |  | none | `Root.paper_frequency_max_point_valuation_zero` | - | `Paper3.r3w3_F31b_H1C` |
| Lemma A.33 | result |  | none | `Root.paper_frequency_max_measure_valuation_zero_measure` | - | `Paper3.r3w3_F31b_H1M` |
| Proposition A.34 | result |  | none | `Root.paper_frequency_max_point_balanced` | - | `Paper3.r3w3_F31b_L_1C` |
| Proposition A.34 | result |  | none | `Root.paper_frequency_max_measure_balanced` | - | `Paper3.r3w3_F31b_L_1` |
| Proposition A.35 | result |  | none | `Root.paper_frequency_max_point_log_balance` | - | `Paper3.r3w3_F31b_L_2C` |
| Proposition A.35 | result |  | none | `Root.paper_frequency_max_measure_log_balance` | - | `Paper3.r3w3_F31b_L_2` |
| Lemma A.37 | result |  | [Baker75] | `Root.paper_frequency_baker_primes_from_baker` | `BakerHyp`, `BakerPrimeHyp` | `Paper3.r3w3_F31b_bakerPrime_of_baker` |
| Proposition A.38 | result |  | none | `Root.paper_frequency_max_point_log_balance_baker` | `BakerPrimesOn` | `Paper3.r3w3_F31b_L_bakerC` |
| Proposition A.38 | part |  | none | `Root.paper_frequency_max_measure_log_balance_baker` | `BakerPrimesOn` | `Paper3.r3w3_F31b_L_baker` |
| Proposition A.38 | part |  | none | `Root.paper_frequency_max_point_log_balance_baker_original` | `BakerHyp` | `Paper3.r3w3_F31b_L_bakerC_ofBaker` |
| Proposition A.38 | part |  | none | `Root.paper_frequency_max_measure_log_balance_baker_original` | `BakerHyp` | `Paper3.r3w3_F31b_L_baker_ofBaker` |
| Corollary A.39 | result |  | none | `Root.paper_frequency_rational_vertices_outside_o` | - | `Paper3.r3w3_F31b_LpC` |
| Corollary A.39 | result |  | none | `Root.paper_frequency_rational_vertices_outside_o_measure` | - | `Paper3.r3w3_F31b_Lp` |
| Corollary A.40 | result |  | none | `Root.paper_frequency_algebraic_vertices_outside_o` | `BakerPrimesOn` | `Paper3.r3w3_F31b_Lp_algC` |
| Corollary A.40 | part |  | none | `Root.paper_frequency_algebraic_vertices_outside_o_measure` | `BakerPrimesOn` | `Paper3.r3w3_F31b_Lp_alg` |
| Corollary A.40 | part |  | none | `Root.paper_frequency_algebraic_vertices_outside_o_baker` | `BakerHyp` | `Paper3.r3w3_F31b_Lp_algC_ofBaker` |
| Corollary A.40 | part |  | none | `Root.paper_frequency_algebraic_vertices_outside_o_measure_baker` | `BakerHyp` | `Paper3.r3w3_F31b_Lp_alg_ofBaker` |
| Corollary A.41 | result |  | none | `Root.paper_frequency_semilinear_outside_o` | - | `Paper3.r3w3_F31b_OC` |
| Corollary A.41 | result |  | none | `Root.paper_frequency_semilinear_outside_o_measure` | - | `Paper3.r3w3_F31b_O` |
| Corollary A.42 | result |  | none | `Root.paper_frequency_unit_multipliers_outside_o` | - | `Paper3.r3w3_F31b_Lpp_1` |
| Corollary A.43 | result |  | none | `Root.paper_frequency_unit_denominators_outside_o` | - | `Paper3.r3w3_F31b_Lpp_2` |
| Corollary A.44 | result |  | none | `Root.paper_frequency_small_subclass_finite_check` | - | `Paper3.r3w3_F31b_Lpp_3` |
| **Appendix A.1.6: Context-free languages of periodic words (Subsection 12.12)** | | | | | | |
| Lemma A.45 | result |  | [BPS61] | `Root.paper_frequency_pumping_lemma_grammar` | - | `Paper3.r3w3_B15_pumpGrammar` |
| Lemma A.45 | result |  | [BPS61] | `Root.paper_frequency_pumping_lemma_language` | `CFPumpHyp` (proved) | `Paper3.r3w3_B15_cfPump` |
| Lemma A.46 | result |  | [Parikh66] | `Root.paper_frequency_parikh_hull` | `ParikhHullHyp` (proved) | `Paper3.r3w3_B15_parikhHull` |
| Lemma A.46 | result |  | [Parikh66] | `Root.paper_frequency_parikh_hull_from_pumping` | `ParikhHullHyp` (proved), `CFPumpHyp` (proved) | `Paper3.r3w3_F31b_parikhHull_of_pump` |
| Lemma A.46 | in the remark after it |  | [Parikh66] | `Root.paper_frequency_parikh_hull_from_parikh` | `ParikhHyp`, `ParikhHullHyp` (proved) | `Paper3.r3w3_F31b_parikhHull_of_parikh` |
| Lemma A.46 | in the remark after it |  | [Parikh66] | `Root.paper_frequency_context_free_outside_o_parikh` | `ParikhHyp` | `Paper3.r3w3_F31b_O_cf_ofParikh` |
| **Appendix A.1.7: Maximizing measures on $\mathcal O$ (Subsection 12.13)** | | | | | | |
| Lemma A.47 | result |  | none | `Root.paper_o_class_max_measure_exists` | - | `Paper3.r3w3_F47_r5F_1` |
| Lemma A.48 | result |  | none | `Root.paper_o_class_max_measure_valuation_zero` | - | `Paper3.r3w3_F47_r5H_1` |
| Lemma A.48 | part |  | none | `Root.paper_o_class_max_measure_classes` | - | `Paper3.r3w3_F47_r5L_2b` |
| Lemma A.49 | result |  | none | `Root.paper_o_class_max_measure_low_height` | - | `Paper3.r3w3_F47_e4_1` |
| Lemma A.49 | part |  | none | `Root.paper_o_class_max_measure_low_height_ae` | - | `Paper3.r3w3_F47_e4_2` |
| Corollary A.50 | result |  | none | `Root.paper_o_class_low_height_time_density` | - | `Paper3.r3w3_F47_e5_1` |
| Proposition A.51 | result |  | none | `Root.paper_o_class_low_height_density` | - | `Paper3.r3w3_F47_e6` |
| **Appendix A.1.8: Transitive relations compatible with the run multisets of a finite-state transducer with unbounded runs, for length-first value orders, do not descend at every step (Subsection 13.1)** | | | | | | |
| Theorem A.52 | result | most significant reading | none | `Root.paper_multiset_transducer_top` | - | `Paper3.r3w3_J5_z01M` |
| Corollary A.54 | result | nested multisets, both readings | none | `Root.paper_multiset_transducer_two_sided` | - | `Paper3.r3w3_J5_z02L` |
| Proposition A.56 | result | weights are not monotone along orbits | none | `Root.paper_multiset_count_monotone` | - | `Paper3.r3w3_J5_countMon` |
| Corollary A.57 | result | the multiplicity of a maximal value | none | `Root.paper_multiset_transducer_low_lengths` | - | `Paper3.r3w3_J5_z01i1` |
| **Appendix A.1.9: Bounded runs: stages, lexicographic tie-breaking, and transducers with at most three states (Subsection 13.2)** | | | | | | |
| Lemma A.58 | result | restriction to an upward closed set | [DershowitzManna79] | `Root.paper_multiset_residue_order_lemma` | - | `Paper3.r3w3_F48_res` |
| Lemma A.59 | result | the layers | none | `Root.paper_multiset_stage_layers` | - | `Paper3.r3w3_F48_layers` |
| Proposition A.60 | result | an infinite set of violations excludes descent at every step | none | `Root.paper_multiset_stage_proposition` | - | `Paper3.r3w3_F48_pw` |
| Lemma A.62 | result | infinitely many positive words | none | `Root.paper_multiset_terminal_weight_lemma` | - | `Paper3.r3w3_F48_mp` |
| Proposition A.63 | result | decomposition | none | `Root.paper_multiset_decomposition` | - | `Paper3.r3w3_F48_dec_full` |
| Proposition A.63 | result | decomposition | none | `Root.paper_multiset_decomposition_row` | - | `Paper3.r3w3_F48_dec` |
| Proposition A.64 | result | bounded counts: lexicographic tie-breaking | none | `Root.paper_multiset_finite_states_proposition` | - | `Paper3.r3w3_F48_fin` |
| Theorem A.65 | result | census of the transducers with at most three states | none | `Root.paper_multiset_finite_state_theorem_counts` | - | `Paper3.r3w3_F48_pw3_counts` |
| Theorem A.65 | result | census of the transducers with at most three states | none | `Root.paper_multiset_finite_state_theorem_stage_shape` | - | `Paper3.r3w3_F48_pw3_stage_shape` |
| Theorem A.65 | result | census of the transducers with at most three states | none | `Root.paper_multiset_finite_state_theorem_split` | - | `Paper3.r3w3_F48_pw3_split` |
| **Appendix A.1.10: Typical maps of the family $\mathcal T(2^m)$ have an INF sink (Subsection 13.3)** | | | | | | |
| Theorem A.66 | result | a typical map has a unique large sink | none | `Root.paper_typical_typical_unique_sink` | - | `Paper3.r3w3_F36i_z41B` |
| Theorem A.66 | result | a typical map has a unique large sink | none | `Root.paper_typical_typical_unique_sink_mean` | - | `Paper3.r3w3_F36i_z41B_mu` |
| Lemma A.67 | result | the sample space | none | `Root.paper_typical_residues_realized` | - | `Paper3.r3w3_F36i_resRealized` |
| Lemma A.67 | result | the sample space | none | `Root.paper_typical_residues_determine_graph` | - | `Paper3.r3w3_F36i_resInvariant` |
| Lemma A.68 | result | the model side | none | `Root.paper_typical_typical_unique_sink_model` | - | `Paper3.r3w3_F36i_z41B_core` |
| Lemma A.68 | result | the model side | none | `Root.paper_typical_typical_no_inf_sink_model` | - | `Paper3.r3w3_F36i_z41C_core` |
| Lemma A.69 | result | pairs | none | `Root.paper_typical_pair_lemma` | - | `Paper3.r3w3_F36i_z41_0pair` |
| Lemma A.70 | result | closed sets | none | `Root.paper_typical_closed_set_lemma` | - | `Paper3.r3w3_F36i_z41_1` |
| Proposition A.71 | result | one sink, below every closed set | none | `Root.paper_typical_sink_probability` | - | `Paper3.r3w3_F36i_z41_2` |
| Lemma A.72 | result | a single sink and the first moment | none | `Root.paper_typical_single_sink_lemma` | - | `Paper3.r3w3_F36i_z41_3` |
| Corollary A.73 | result | the middle range | none | `Root.paper_typical_single_sink_corollary` | - | `Paper3.r3w3_F36i_z41_3p` |
| Lemma A.74 | result | the upper range | none | `Root.paper_typical_binomial_tail_bound` | - | `Paper3.r3w3_F36i_z41PhiP` |
| **Appendix A.1.11: Relations invariant under permutations of the primes (assuming Theorem 3.4 of Maynard) (Subsection 13.4)** | | | | | | |
| Lemma A.75 | result | a climbing orbit segment between two primes | none | `Root.paper_primes_prime_orbit_segment` | `MaynardThm34Hyp` | `Paper3.r3w3_J8_z03pCond` |
| Corollary A.76 | result | relations definable from multiplication | none | `Root.paper_primes_multiplicatively_definable` | `MaynardThm34Hyp` | `Paper3.r3w3_J8_z03skCorCond` |
| Example A.77 | result | irreflexivity is not enough | none | `Root.paper_primes_maynard_note` | - | `Paper3.r3w3_J8_z03note` |
| Proposition A.78 | result | admissibility cannot be dropped | none | `Root.paper_primes_maynard_no_admissible_false` | - | `Paper3.r3w3_J8_not_noAdm` |
| **Appendix A.1.12: Coverings of far descents by cells (Subsection 13.5)** | | | | | | |
| Lemma A.80 | result | bounded width gives a constant rate | none | `Root.paper_chains_width_implies_sparse` | - | `Paper3.r3w3_F28a_width_chainSparse` |
| Lemma A.81 | result | window of a first long point | none | `Root.paper_chains_long_point_window` | - | `Paper3.r3w3_F28a_win` |
| **Appendix A.1.13: Cells near powers of $2$ and $3$ (Subsection 13.6)** | | | | | | |
| Lemma A.82 | result | the case of Matveev's bound that we use | [Matveev00] | `Root.paper_chains_matveev_form_used` | `MatveevCor23Hyp` | `Paper3.r3w3_F40_matveev23` |
| Lemma A.84 | result | distances between powers of $2$ and $3$ | none | `Root.paper_chains_rate_gamma_a` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_gammaA` |
| Lemma A.84 | result | distances between powers of $2$ and $3$ | none | `Root.paper_chains_rate_gamma_b` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_gammaB` |
| Lemma A.84 | result | distances between powers of $2$ and $3$ | none | `Root.paper_chains_rate_gamma_c` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_gammaC` |
| Lemma A.85 | result | width near the powers of $2$ | none | `Root.paper_chains_width_three` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_width3` |
| Lemma A.85 | result | width near the powers of $2$ | none | `Root.paper_chains_width_three_rate` | - | `Paper3.r3w3_F28a_width3_rate` |
| Lemma A.88 | result | chains meet a cell near $a2^m$ rarely | none | `Root.paper_chains_chain_diophantine` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_chainDio` |
| Lemma A.88 | result | chains meet a cell near $a2^m$ rarely | none | `Root.paper_chains_chain_diophantine_cell` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_chainDio_cell` |
| Lemma A.89 | result | inhomogeneous cells near $a2^m$ | none | `Root.paper_chains_chain_diophantine_inhomogeneous` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_chainDioInh` |
| Lemma A.89 | result | inhomogeneous cells near $a2^m$ | none | `Root.paper_chains_chain_diophantine_inhomogeneous_cell` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_chainDioInh_cell` |
| Lemma A.89 | result | inhomogeneous cells near $a2^m$ | none | `Root.paper_chains_chain_rate_monotone` | - | `Paper3.r3w3_F28a_gO_mono` |
| Lemma A.90 | result | three terms | none | `Root.paper_chains_chain_three_terms` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_chain3T` |
| Corollary A.91 | result | the cell $\mathcal H_3$ | none | `Root.paper_chains_chain_three_terms_example` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_chain3TEx` |
| Lemma A.92 | result | a power of $2$ near a power of $2$ and a power of $3$ | none | `Root.paper_chains_chain_two_three` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_chain23` |
| Lemma A.93 | result | four terms | none | `Root.paper_chains_chain_four_terms` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_chain4T` |
| Corollary A.94 | result | the cell $\mathcal H_4$ | none | `Root.paper_chains_chain_four_terms_example` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_chain4TEx` |
| Lemma A.96 | result | inhomogeneous cells near $a3^n$ | none | `Root.paper_chains_chain_diophantine_inhomogeneous_prime` | `MatveevCor23Hyp` | `Paper3.r3w3_F40_chainDioInhP` |
| Lemma A.96 | result | inhomogeneous cells near $a3^n$ | none | `Root.paper_chains_chain_diophantine_inhomogeneous_prime_cell` | `MatveevCor23Hyp` | `Paper3.r3w3_F40_chainDioInhP_cell` |
| Lemma A.96 | result | inhomogeneous cells near $a3^n$ | none | `Root.paper_chains_chain_rate_prime_monotone` | - | `Paper3.r3w3_F40_gP_mono` |
| Lemma A.97 | result | three terms, mirror form | none | `Root.paper_chains_chain_three_terms_prime` | `MatveevCor23Hyp` | `Paper3.r3w3_F40_chain3TP` |
| Lemma A.98 | result | two and three, mirror form | none | `Root.paper_chains_chain_two_three_prime` | `MatveevCor23Hyp` | `Paper3.r3w3_F40_chain23P` |
| Corollary A.99 | result | the mirror cells can be added | none | `Root.paper_chains_transversal_chains_mirror` | `MatveevCor23Hyp` | `Paper3.r3w3_F40_transChMirror` |
| **Appendix A.1.14: Controlled relations, self-avoiding sets and several self-avoiding cells (Subsection 13.7)** | | | | | | |
| Lemma A.100 | result | automatic subrelations are controlled | none | `Root.paper_chains_automatic_growth` | - | `Paper3.r3w3_F28a_gAut` |
| Lemma A.101 | result | a class of powers of $2$ is controlled | none | `Root.paper_chains_power_class_growth` | - | `Paper3.r3w3_F28a_gPow` |
| Lemma A.103 | result | a rich lower set has unbounded excursions | none | `Root.paper_chains_rich_lemma` | - | `Paper3.r3w3_F28a_rich` |
| Lemma A.104 | result | points of the form $\gamma +\beta 3^n+\varepsilon _n$ | none | `Root.paper_chains_three_step_lemma` | - | `Paper3.r3w3_F28a_k3` |
| Lemma A.105 | result | points of the form $\gamma +a2^m$ | none | `Root.paper_chains_two_step_lemma` | - | `Paper3.r3w3_F28a_k2` |
| Lemma A.107 | result | near one class of powers of $2$, a set is self-avoiding | none | `Root.paper_chains_self_avoiding_power` | - | `Paper3.r3w3_F28a_saPow` |
| Lemma A.107 | result | near one class of powers of $2$, a set is self-avoiding | none | `Root.paper_chains_self_avoiding_power_example` | - | `Paper3.r3w3_F28a_saPowEx` |
| Corollary A.109 | result | near one class $\lambda 2^{\mathbb N }$, with the $D$ changed | none | `Root.paper_chains_transversal_chains_self_avoiding` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_transChSA` |
| Lemma A.110 | result | short transitions take long | none | `Root.paper_chains_short_transitions` | - | `Paper3.r3w3_F28a_trShort` |
| Corollary A.111 | result | the cells that can be added | none | `Root.paper_chains_added_cells` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_addCells` |
| Corollary A.111 | result | the cells that can be added | none | `Root.paper_chains_added_cells_self_avoiding` | `MatveevCor23Hyp` | `Paper3.r3w3_F28a_addCellsSA` |
| **Appendix A.1.15: Limits of the covering method (Subsection 13.8)** | | | | | | |
| Lemma A.113 | result | shadows of parity words | [Terras76], [KL10] | `Root.paper_limits_shadow_lemma` | - | `Paper3.r3w3_F28b_shadowX` |
| Lemma A.114 | result | signed Dirichlet approximation | none | `Root.paper_limits_signed_dirichlet` | - | `Paper3.r3w3_F28b_step` |
| Lemma A.115 | result | one-sided inhomogeneous approximation | none | `Root.paper_limits_one_sided_approximation` | - | `Paper3.r3w3_F28b_dense` |
| Theorem A.116 | result | alternating chains | none | `Root.paper_limits_alternating_chain` | - | `Paper3.r3w3_F28b_altChain` |
| Theorem A.116 | result | alternating chains | none | `Root.paper_limits_alternating_chain_cells` | - | `Paper3.r3w3_F28b_altChainR` |
| Corollary A.117 | result | chains through prescribed classes | none | `Root.paper_limits_alternating_chain_lambda` | - | `Paper3.r3w3_F28b_altChainL` |
| Proposition A.118 | result | transitions between the classes $1$ and $3$ are not sparse | none | `Root.paper_limits_transitions_not_sparse` | - | `Paper3.r3w3_F28b_transNot13` |
| Lemma A.119 | result | self-avoiding sets give runs of length one | none | `Root.paper_limits_self_avoiding_run_bounded` | - | `Paper3.r3w3_F28b_selfAvoidRB` |
| Lemma A.120 | result | counting runs | none | `Root.paper_limits_run_count` | - | `Paper3.r3w3_F28b_runCount` |
| Theorem A.121 | result | run-bounded cells with few transitions can be added | none | `Root.paper_limits_run_bounded_barrier` | - | `Paper3.r3w3_F28b_rbBar` |
| Theorem A.121 | result | run-bounded cells with few transitions can be added | none | `Root.paper_limits_run_bounded_barrier_one` | - | `Paper3.r3w3_F28b_rbBarOne` |
| Theorem A.122 | result | acyclic class graphs | none | `Root.paper_limits_lambda_dichotomy_a` | - | `Paper3.r3w3_F28b_dichoA` |
| Theorem A.122 | result | acyclic class graphs | none | `Root.paper_limits_lambda_dichotomy_a_barrier` | - | `Paper3.r3w3_F28b_dichoABar` |
| Theorem A.123 | result | class graphs with a cycle | none | `Root.paper_limits_lambda_dichotomy_b` | - | `Paper3.r3w3_F28b_dichoB` |
| Corollary A.124 | result | no absorption | none | `Root.paper_limits_no_absorption` | - | `Paper3.r3w3_F28b_noAbsorb` |
| Corollary A.124 | result | no absorption | none | `Root.paper_limits_no_absorption_two_classes` | - | `Paper3.r3w3_F28b_noAbsorb13` |

### Results named by other declarations

The formal status lines below read "Kernel-checked as an auxiliary declaration" (or "declarations"): the statement of
the result is that of the first declarations named for each part, which are declarations of the Lean files of this
repository and are not restated in the root module; the table lists every declaration that the status line names,
including those that it names as used in the proof or for comparison. The names are given as in the paper; a name without a namespace is relative to the
namespace named in the same status line or in the text of the paper before it. Every Lean file under `CollatzProof/`
is in the import closure of the entry module `CollatzProof.Buchi.R3.Release` (see "Scope of the verification"), so
these declarations are built by `lake build` and checked again by `leanchecker --fresh CollatzProof.Buchi.R3.Release`.

| Paper | Declarations named in the formal status line |
|---|---|
| Lemma 6.4 | `Collatz.Buchi.AutoWFAccAux.restrict_recognized`, `Collatz.Buchi.R3.H8.splitRel_recognized`, `Collatz.Buchi.R3.H8.splitRel`, `Collatz.Buchi.R3.H8.splitDFA`, `Collatz.Buchi.AutoWFAccAux.dDFA` (file `CollatzProof/Buchi/AutoWFAcc.lean`, `CollatzProof/Buchi/R3/H8/U_SPLIT.lean`) |
| Lemma 6.5 | `Collatz.Buchi.R3.F56.lift_target` (file `CollatzProof/Buchi/R3/F56/UA.lean`) |
| Lemma 6.10 | `Collatz.Buchi.R3.H5.typ`, `Collatz.Buchi.R3.H5.typ_append`, `Collatz.Buchi.R3.H5.U1a.short_rep` (file `CollatzProof/Buchi/R3/H5/U_U1a.lean`) |
| Lemma 6.11 | `Collatz.Buchi.R3.H5.guard`, `Collatz.Buchi.R3.H5.U1a.exists_absorbing` (file `CollatzProof/Buchi/R3/H5/U_U1a.lean`) |
| Lemma 6.12 | `Collatz.Buchi.R3.H5.exclFamily`, `Collatz.Buchi.R3.H5.excl_transfer` (file `CollatzProof/Buchi/R3/H5/U_U1b.lean`) |
| Lemma 6.13 | `Collatz.Buchi.R3.H5.winCount` (file `CollatzProof/Buchi/R3/H5/U_U3.lean`) |
| Lemma 6.14 | `Collatz.Buchi.R3.H8.window_hit`, `Collatz.Buchi.R3.H5.badWindow_count`, `Collatz.Buchi.R3.H5.decay_exists`, `Collatz.Buchi.R3.H5.factor_of_window`, `Collatz.Buchi.R3.H5.winCount` (file `CollatzProof/Buchi/R3/H8/U_WHIT.lean`) |
| Lemma 6.15 | `Collatz.Buchi.R3.H8.climb_affine` (file `CollatzProof/Buchi/R3/H8/U_CLIMB.lean`) |
| Lemma 6.20 | `Collatz.Buchi.R3.F56.lemmaR` (file `CollatzProof/Buchi/R3/F56/UA.lean`) |
| Lemma 6.21 | `Collatz.Buchi.R3.F56.lemmaQ` (file `CollatzProof/Buchi/R3/F56/UE.lean`) |
| Lemma 6.22 | `Collatz.Buchi.R3.F56.thm1_cover` (file `CollatzProof/Buchi/R3/F56/UE.lean`) |
| Lemma 7.3 | `Collatz.Buchi.R3.F34.segUp_of_segP`, `Collatz.Buchi.R3.PM2aX1.segUpE_mono`, `Collatz.Buchi.R3.F34.segP_of_trans`, `Collatz.Buchi.R3.F34.segD_of_trans`, `Collatz.Buchi.R3.F34.seg4P_of_seg4`, `Collatz.Buchi.R3.F34.seg4_of_trans` (file `CollatzProof/Buchi/R3/F34/Statements.lean`, `CollatzProof/Buchi/R3/PM2aX1/Statements.lean`) |
| Lemma 8.21 | `Collatz.Buchi.TopShort.enc_top`, `Collatz.Buchi.TopShort.rel_iff_acc`, `Collatz.Buchi.TopShort.Sb_append_congr` (file `CollatzProof/Buchi/TopShort.lean`) |
| Lemma 8.22 | `Collatz.Buchi.R3.H4.famB_univ`, `Collatz.Buchi.R3.H4.famB_of_goodPt`, `Collatz.Buchi.TopShort.good_rec`, `Collatz.Buchi.R3.H4.UU7.bounded_compl` (file `CollatzProof/Buchi/R3/H4/U_U7.lean`) |
| Lemma 8.23 | `Collatz.Buchi.TopShort.KillAll_mono`, `Collatz.Buchi.R3.H4.killK_uniform`, `Collatz.Buchi.TopShort.kill_ext`, `Collatz.Buchi.TopShort.kill_uniform`, `Collatz.Buchi.R3.H4.UU15k.hit`, `Collatz.Buchi.R3.H4.UU15k.exists_solve`, `Collatz.Buchi.R3.H4.UU15k.lw_split` (file `CollatzProof/Buchi/TopShort.lean`, `CollatzProof/Buchi/R3/H4/U_U15k.lean`) |
| Lemma 8.24 | `Collatz.Buchi.R3.F56.goodPt_of_rel`, `Collatz.Buchi.R3.H4.goodPt_of_ascent_wait`, `Collatz.Buchi.R3.H4.wait_chain` (file `CollatzProof/Buchi/R3/F56/UB.lean`, `CollatzProof/Buchi/R3/H4/U_U7.lean`) |
| Lemma 8.25 | `Collatz.Buchi.TopShort.T_iter_congr`, `Collatz.Buchi.TopShort.ascent_class`, `Collatz.Buchi.TopShort.class_even`, `Collatz.Buchi.R3.H4.UU15b.heven_of`, `Collatz.Buchi.R3.H4.UU15a.wclass`, `Collatz.Buchi.TopShort.gen_lift`, `Collatz.Buchi.TopShort.lift`, `Collatz.Buchi.TopShort.grow_of` |
| Lemma 8.26 | `Collatz.Buchi.R3.H4.UU15b.exists_pow_neg_one_ge`, `Collatz.Buchi.TopShort.exists_pow_neg_one`, `Collatz.Buchi.TopShort.v3_four_pow`, `Collatz.Buchi.TopShort.four_pow_one_mod`, `Collatz.Buchi.TopShort.v3_n0` (file `CollatzProof/Buchi/R3/H4/U_U15b.lean`) |
| Lemma 8.27 | `Collatz.Buchi.R3.H4.UU15b.super_word'`, `Collatz.Buchi.TopShort.rep_word` (file `CollatzProof/Buchi/R3/H4/U_U15b.lean`) |
| Lemma 8.28 | `Collatz.Buchi.R3.H4.UU15b.avoid_pick`, `Collatz.Buchi.R3.H4.exists_avoid`, `Collatz.Buchi.R3.H4.UU15a.pick` (file `CollatzProof/Buchi/R3/H4/U_U15b.lean`) |
| Lemma 8.29 | `Collatz.Buchi.R3.H4.finalE_wait_not3`, `H4.UU15a.finalE_even`, `H4.UU15a.finalE_odd`, `Collatz.Buchi.R3.H4.finalE_wait_3`, `H4.UU15b.final3_even_wait`, `H4.UU15b.final3_odd_wait` (file `CollatzProof/Buchi/R3/H4/U_U15a.lean`, `CollatzProof/Buchi/R3/H4/U_U15b.lean`) |
| Lemma 9.5 | `Collatz.Buchi.R3.F12.thin_fin`, `Collatz.Buchi.R3.F12.thin` |
| Lemma 9.6 | `Collatz.Buchi.R3.F12.unionDFA_recognized`, `Collatz.Buchi.R3.F12.unionDFA` |
| remark after Theorem 9.9 | `Collatz.Buchi.R3.Half.Claims.claimA_I_half` (file `CollatzProof/Buchi/R3/Half/Claims.lean`) |
| Lemma 9.15 | `Collatz.Buchi.R3.F12.pres`, `Collatz.Buchi.R3.F12.topSt_wv`, `Collatz.Buchi.R3.F12.rev_accepts` |
| Lemma 9.16 | `Collatz.Buchi.R3.F12.exists_recurrent`, `Collatz.Buchi.R3.H7.UB0.rec_dsteps`, `Collatz.Buchi.R3.F12.common_length`, `Collatz.Buchi.R3.F12.LoopGen` |
| Lemma 9.17 | `Collatz.Buchi.R3.F12.good_of_reach`, `Collatz.Buchi.R3.F12.good_two_pow_mul`, `Collatz.Buchi.R3.F12.chain12` |
| Lemma 9.18 | `Collatz.Buchi.R3.F12.arm`, `Collatz.Buchi.R3.F12.merge` |
| Lemma 9.19 | `Collatz.Buchi.R3.F12.steer`, `Collatz.Buchi.R3.F12.tail_odd`, `Collatz.Buchi.R3.H7.parity_word` |
| Lemma 9.20 | `Collatz.Buchi.R3.F12.exp_crt` |
| Lemma 9.21 | `Collatz.Buchi.R3.F12.irr_logb_two`, `Collatz.Buchi.R3.F12.irr_logb_two_thirds`, `Collatz.Buchi.R3.H7.UL.irr_logb_two_three`, `Collatz.Buchi.R3.F12.rot` |
| Lemma 9.22 | `Collatz.Buchi.R3.H7.mant2`, `Collatz.Buchi.R3.H7.UB0.wv_of_fract2`, `Collatz.Buchi.R3.H7.dense2` |
| Lemma 9.23 | `Collatz.Buchi.R3.H7.land_L` |
| Lemma 9.24 | `Collatz.Buchi.R3.H7.target_all`, `Collatz.Buchi.R3.F12.target`, `Collatz.Buchi.R3.H7.target_pow2` |
| Lemma 9.25 | `Collatz.Buchi.R3.H7.b0_exists` |
| Lemma 9.26 | `Collatz.Buchi.R3.H7.climb_all`, `Collatz.Buchi.R3.F12.f2_climb`, `Collatz.Buchi.R3.H7.climb_pow2` |
| Lemma 9.27 | `Collatz.Buchi.R3.F12.min_rank`, `Collatz.Buchi.R3.F12.MRProp` |
| Lemma 9.28 | `Collatz.Buchi.R3.F12.f1_pin3`, `Collatz.Buchi.R3.F12.Pin3Prop` |
| Lemma 9.29 | `Collatz.Buchi.R3.F12.f1b2_read`, `Collatz.Buchi.R3.F12.f1b2_recurrent` |
| Lemma 9.30 | `Collatz.Buchi.R3.H7.f1b2_core2` |
| Lemma 9.31 | `Collatz.Buchi.R3.F12.f1b1_logapprox`, `Collatz.Buchi.R3.H7.f1b1_window2` |
| Lemma 9.34 | `Collatz.Buchi.R3.H7.f1_ycons2`, `Collatz.Buchi.R3.H7.f1_land2`, `Collatz.Buchi.R3.F12.f1b2_hi`, `Collatz.Buchi.R3.F12.f1b2_vstar`, `Collatz.Buchi.R3.F12.f1b2_finish` |
| Lemma 9.35 | `Collatz.Buchi.R3.H7.f1_stage2` |
| Lemma 10.4 | `Collatz.Buchi.R3.H4.eprec_machine_low_even` |
| Lemma 10.6 | `Collatz.Buchi.R3.H4.lrich_univ`, `Collatz.Buchi.R3.H4.no_wf_of_lrich` |
| Lemma 10.7 | `Collatz.Buchi.R3.H4.killL_ext`, `Collatz.Buchi.R3.H4.lrich_of_goodPtL`, `Collatz.Buchi.R3.H4.goodPtL_of_top` |
| Lemma 10.8 | `Collatz.Buchi.R3.H4.udzero_orbit`, `Collatz.Buchi.R3.H4.exists_avoid` |
| Lemma 10.9 | `Collatz.Buchi.R3.H4.slope_steer`, `Collatz.Buchi.R3.H4.steer_candidates`, `Collatz.Buchi.R3.H4.count_progression` |
| Lemma 10.14 | `Collatz.Buchi.R3.H5.iter_add`, `Collatz.Buchi.R3.H5.pwL_add`, `Collatz.Buchi.R3.H5.sw_plus`, `Collatz.Buchi.R3.H5.pwL_eq_iff`, `Collatz.Buchi.R3.H5.pwL_surj`, `Collatz.Buchi.R3.H5.ell_T`, `Collatz.Buchi.R3.H5.ncard_preimage_lt`, `Collatz.Buchi.R3.H5.parity_count`, `H5.sig`, `H5.pwL` |
| Lemma 10.15 | `Collatz.Buchi.R3.H5.kn_spec`, `Collatz.Buchi.R3.H5.kn_le`, `Collatz.Buchi.R3.H5.U2.kn_ge_half`, `Collatz.Buchi.R3.H5.U2.kn_le_five`, `Collatz.Buchi.R3.H5.U2.kn_mono`, `Collatz.Buchi.R3.H5.U2.kn_add_le`, `Collatz.Buchi.R3.H5.U2.binomB_up_gen`, `Collatz.Buchi.R3.H5.binomB_up`, `Collatz.Buchi.R3.H5.binomB_down`, `Collatz.Buchi.R3.H5.bal_card`, `Collatz.Buchi.R3.H5.bal_gain`, `Collatz.Buchi.R3.H5.gain_of_word` |
| Lemma 10.16 | `Collatz.Buchi.R3.H5.typ_append`, `Collatz.Buchi.R3.H5.guard`, `Collatz.Buchi.R3.H5.excl_transfer`, `Collatz.Buchi.R3.H5.exclFamily`, `Collatz.Buchi.R3.H5.factor_of_window`, `H5.typ`, `H5.Fu` |
| Lemma 10.17 | `Collatz.Buchi.R3.H5.winCount`, `Collatz.Buchi.R3.H5.winCountPert`, `Collatz.Buchi.R3.H5.avoid_card`, `Collatz.Buchi.R3.H5.badWindow_count`, `Collatz.Buchi.R3.H5.U5b.choose_g` |
| Lemma 10.18 | `Collatz.Buchi.R3.H5.shift` |
| Lemma 10.19 | `Collatz.Buchi.R3.H5.constants_exist` |
| Lemma 10.20 | `Collatz.Buchi.R3.H5.good_s` |
| Lemma 10.28 | `Collatz.Buchi.R3.OddNL.exclFamilyTyp`, `Collatz.Buchi.R3.OddNL.twoWords`, `Collatz.Buchi.R3.OddNL.wS_length`, `Collatz.Buchi.R3.OddNL.wS_dig`, `Collatz.Buchi.R3.OddNL.typ_wS`, `Collatz.Buchi.R3.OddNL.ofDigits_wS`, `Collatz.Buchi.R3.OddNL.pigeon_typ`, `Collatz.Buchi.R3.OddNL.pigeon_mod`, `OddNL.wS` |
| Lemma 10.29 | `Collatz.Buchi.R3.OddNL.choose_g_odd`, `Collatz.Buchi.R3.OddNL.sig_ge_of_negOne`, `Collatz.Buchi.R3.OddNL.solve_resid`, `Collatz.Buchi.R3.OddNL.value_lb` |
| Lemma 10.30 | `Collatz.Buchi.R3.OddNL.good_s_odd` |
| Lemma 10.31 | `Collatz.Buchi.R3.OddNL.constants_odd`, `Collatz.Buchi.R3.OddNL.window_odd`, `Collatz.Buchi.R3.OddNL.rate_real` |
| remark after Theorem 10.33 | `Collatz.Buchi.R3.Half.Claims.claimB_half` (file `CollatzProof/Buchi/R3/Half/Claims.lean`) |
| Lemma 11.2 | `H6.zv_lt_fib`, `H6.fib_le_zv_last`, `H6.eq_of_valid_of_zv`, `H6.zd_valid`, `H6.zv_zd`, `H6.zd_last`, `H6.zd_zero`, `H6.zd_zv_of_last`, `H6.fib_zlen_le`, `H6.lt_fib_zlen`, `H6.valid_append_replicate_zero`, `H6.zv_append_replicate_zero`, `H6.lt_of_zlen_le` |
| Lemma 11.3 | `H6.pumpZ`, `H6.vdfa_accepts`, `H6.encPairZ_mem_prodV`, `H6.card_prodV`, `H6.eq_encPairZ_of_tracks`, `H6.zd_zv_of_last`, `H6.zlen_le_of_rel_fin`, `H6.lt_of_rel_fin` |
| Lemma 11.4 | `H6.Sw_append`, `H6.Sw_sigma0`, `H6.zv_family`, `H6.Sw_left_inv` |
| Lemma 11.5 | `H6.exists_pow_eq_one_add_four`, `H6.pow_two_pow_eq`, `H6.Es_cong`, `H6.pow_two_pow_mul_cong`, `H6.Es_eq_aeval`, `H6.ps_eq`, `H6.Es_commute_pow`, `H6.nc_three`, `H6.choose_base`, `H6.ball_K`, `H6.ball_H`, `H6.ball` |
| Lemma 11.7 | `Y2U.firstLong_pos`, `Y2U.firstLong_succ_le`, `Y2U.firstLong_rel` |
| Lemma 11.8 | `Y2U.len_add_of_far` |
| Lemma 11.9 | `Y2U.goodAut`, `Y2U.long_orbit_sub`, `Y2U.key_sub`, `Y2U.odd_case`, `Y2U.even_case` |
| Lemma 12.4 | `Collatz.Buchi.R3.Q5ORD.exists_level` |
| Lemma 12.5 | `Collatz.Buchi.R3.Q5ORD.exists_contr_weight`, `Collatz.Buchi.R3.Q5ORD.exists_exp_fuel` |
| Lemma 12.10 | `Collatz.Buchi.R3.Q5UB.fall_rlow` |
| Lemma 12.16 | `Collatz.Buchi.R3.Q5UB.growth_lt_bound` |
| Lemma 12.54 | `Collatz.Buchi.R3.H1h.PMapH.fine_to_condA''`, `Collatz.Buchi.R3.H1h.PMapH.refineH`, `Collatz.Buchi.R3.H1h.PMapH.refineH_edge_iff`, `Collatz.Buchi.R3.H1.PMap.fine_to_condA''` |
| Lemma 12.55 | `Collatz.Buchi.R3.H1.PMap`, `H1.PMap.recT`, `H1.PMap.recT_gap`, `H1.PMap.recT_le`, `H1.PMap.recT_succ_map`, `H1.PMap.lev_recT`, `H1.PMap.recT_lev_bound`, `H1.PMap.recT_step_nonneg`, `H1.PMap.recT_step_neg` |
| Lemma 12.56 | `Collatz.Buchi.R3.H1.PMap`, `H1.PMap.psi_desc`, `H1.PMap.psi_mod`, `H1.PMap.coeff_of_psi`, `H1.PMap.condA''At_of_coeff`, `H1.PMap.condA''At_of_prop`, `H1.PMap.fineContracting_of_coeff`, `H1.PMap.PotHyp`, `H1.PMap.wt`, `H1.PMap.psi`, `H1.PMap.edge_of_condC`, `H1.PMap.exists_params`, `H1.PMap.condC_R_to_fine` |
| Lemma 12.57 | `Collatz.Buchi.R3.H1h.PMapH`, `H1h.PMapH.comp`, `H1h.PMapH.compBr`, `H1h.PMapH.comp_step_active`, `H1h.PMapH.exists_good_comp`, `H1h.PMapH.condA''At_of_comp`, `H1h.PMapH.fine_of_comp` |
| Lemma 12.71 | `R5A.P2Map.step_spec`, `R5A.P2Map.iterate_pos`, `R5A.P2Map.iota_ge`, `R5A.P2Map.dq_dvd`, `R5A.P2Map.coprime_ap`, `R5A.P2Map.lam_decomp`, `R5A.UU1.dqProd_dvd`, `R5A.P2Map.coprime_apProd_dqProd`, `R5A.P2Map.lev_add`, `R5A.P2Map.lam_add`, `R5A.P2Map.lam_pos` |
| Lemma 12.73 | `R5A.P2Map.cls_det_pow`, `R5A.P2Map.lam_congr`, `R5A.P2Map.iterate_shift`, `R5A.P2Map.retLe_congr`, `R5A.UU12.sig_congr`, `R5A.UU7.ret_congr`, `R5A.P2Map.nonnegLoop_congr` |
| Lemma 12.74 | `R5A.P2Map.repeat_word`, `R5A.P2Map.follow_lev_lam`, `R5A.UU11.in_round` |
| Lemma 12.75 | `R5A.P2Map.koenig_point` |
| Lemma 12.77 | `R5A.P2Map.truncRet_slope` |
| Lemma 12.80 | `R5A.UU2.lamMax_zero`, `R5A.P2Map.lamMax_pos`, `R5A.P2Map.lamMax_submul`, `R5A.UU2.lamMax_mul_le`, `R5A.P2Map.gam_le`, `R5A.P2Map.pow_le_lamMax_of_one_lt_gam`, `R5A.P2Map.gam_le_one_of_bdd`, `R5A.P2Map.one_lt_gam_of_sub` |
| Lemma 12.87 | `R5A.P2Map.liftND`, `R5A.P2Map.liftND_next`, `R5A.P2Map.fineEdge_iff`, `R5A.P2Map.FG_iff` |
| Lemma 12.89 | `R5A.P2Map.potential_fine` |
| Lemma 12.90 | `R5A.P2Map.FG_of_lamMax_lt_one` |
| Lemma 12.95 | `R5A.P2Map.trunc_decay`, `R5A.P2Map.recT`, `R5A.P2Map.recT_spec` |
| Lemma 12.96 | `R5A.P2Map.condC_of_condB` |
| Lemma 12.97 | `R5A.P2Map.gam_lt_one_of_condC` |
| Lemma 12.99 | `R5A.P2Map.band_pigeonhole`, `R5A.P2Map.bandLen` |

### Results kept from the second revision

The results below are kept, with their proofs, from revision r2 of the paper (Appendix A.2 of the paper,
Table 6). Their formal status lines name declarations of the formalization of revision r2, in the
files of revision r2 directly under `CollatzProof/Buchi`, and not theorems of the root module; these files, except the
root module `Paper.lean` of revision r2, belong to the import closure of the root module (through
`CollatzProof.Buchi.All`). The results of revision r2 that were restated as theorems of the root module (labels
beginning with `paper_prev_`) are in the table above and not here. The last column gives the name of the result in the
root module of revision r2, `CollatzProof.Buchi.Paper` (namespace `Collatz.Buchi.Paper`, file
`CollatzProof/Buchi/Paper.lean`, byte for byte the file of tag `r2`). That module is not imported by the root module of
this revision; the entry module `CollatzProof.Buchi.R3.Release` imports it, so `lake build` builds it and
`leanchecker --fresh CollatzProof.Buchi.R3.Release` checks it again.

| Paper | Lean declarations (relative to `Collatz.Buchi`) | Name in the root module of revision r2 (`Collatz.Buchi.Paper`) |
|---|---|---|
| Lemma 2.22 | `lt_of_len_le` | `Paper.paper_lem_2_2` |
| Lemma 2.23 | `pump_region`, `AutoWF2e.pump_region_len` | `Paper.paper_lem_2_3_weak`, `Paper.paper_lem_2_3` |
| Lemma 2.24 | `pump_pad` | `Paper.paper_lem_2_4` |
| Lemma 2.25 | `AutoWF.pump_pad_val` | `Paper.paper_lem_2_5` |
| Lemma 2.27 (part) | `AutoWF.le_two_pow_T_iter`, `AutoWF.T_iter_mersenne_mul`, `T_iter_mersenne`, `two_pow_le_T_iter`, `exists_three_pow_gt` | `Paper.paper_lem_2_7_a`, `Paper.paper_lem_2_7_d`, `Paper.paper_lem_2_7_d_one`, `Paper.paper_lem_2_7_d_ge`, `Paper.paper_lem_2_7_e` |
| Lemma 2.28 | `AutoWF.T_iter_add` | `Paper.paper_lem_2_8` |
| Lemma 2.29 | `AutoWF.rel_iter_chain`, `rel_iter_mersenne` | `Paper.paper_lem_2_9_a`, `Paper.paper_lem_2_9_b` |
| Lemma 2.30 | `AutoWF.gs_add`, `AutoWF.le_gs`, `AutoWF.gs_two_pow`, `AutoWF.cover` | `Paper.paper_lem_2_10_a`, `Paper.paper_lem_2_10_a_ge`, `Paper.paper_lem_2_10_b`, `Paper.paper_lem_2_10_c` |
| Lemma 3.1 | `len_phi_le`, `phi_lt` | `Paper.paper_lem_3_1`, `Paper.paper_lem_3_1_val` |
| Lemma 3.2 | `len_le_len_phi`, `tendsto_of_fibers`, `lt_phi` | `Paper.paper_lem_3_2_a`, `Paper.paper_lem_3_2_b`, `Paper.paper_lem_3_2_b_val` |
| Theorem 3.4 | `excursion_bound` | `Paper.paper_thm_C`, `Paper.paper_thm_3_4` |
| Corollary 3.5 | `lemmaB_via_general`, `lemmaB`, `lemmaB_recognizable` | `Paper.paper_thm_C_T`, `Paper.paper_cor_3_5`, `Paper.paper_cor_3_5_direct`, `Paper.paper_cor_3_5_exists` |
| Lemma 3.6 | `id_graphRecognized`, `lt_relRecognized` | `Paper.paper_lem_3_6_a`, `Paper.paper_lem_3_6_b` |
| Theorem 3.7 | `lemmaB_order` | `Paper.paper_thm_3_7` |
| Corollary 3.8 (part) | `lemmaB_via_order` | `Paper.paper_cor_3_8_b` |
| Theorem 4.3 | `Collatz.SyncDicho.FMap.sync_dicho_strong`, `Collatz.SyncDicho.FMap.sync_dicho` | `Paper.paper_thm_D`, `Paper.paper_thm_4_3`, `Paper.paper_thm_D_halt`, `Paper.paper_thm_4_3_halt` |
| Proposition 4.4 | `Collatz.SyncDicho.FMap.noNeutral_of_allHalt`, `Collatz.SyncDicho.FMap.noNeutral_of_two_le_d` | `Paper.paper_prop_4_4_i`, `Paper.paper_prop_4_4_ii` |
| Proposition 4.5 | `Collatz.SyncDicho.FMap.norank_of_neutral` | `Paper.paper_prop_4_5` |
| Lemma 4.8 | `Collatz.SyncDicho.FMap.step_spec`, `Collatz.SyncDicho.FMap.edge_of_step` | `Paper.paper_lem_4_6`, `Paper.paper_lem_4_6_edge` |
| Lemma 4.9 | `Collatz.SyncDicho.FMap.cyl`, `Collatz.SyncDicho.FMap.follow_pos`, `Collatz.SyncDicho.FMap.follow_active`, `Collatz.SyncDicho.FMap.follow_diff` | `Paper.paper_lem_4_7_i`, `Paper.paper_lem_4_7_i_pos`, `Paper.paper_lem_4_7_i_active`, `Paper.paper_lem_4_7_ii` |
| Proposition 4.10 | `Collatz.SyncDicho.FMap.condA_to_condB` | `Paper.paper_prop_4_8` |
| Corollary 4.11 | `Collatz.SyncDicho.FMap.condAPres_to_condB`, `Collatz.SyncDicho.FMap.condA''_to_condAPres`, `Collatz.SyncDicho.FMap.sync_dicho_pres` | `Paper.paper_cor_4_9_i`, `Paper.paper_cor_4_9_ii_affine`, `Paper.paper_cor_4_9_ii` |
| Corollary 4.12 | `Collatz.SyncDicho.FMap.dicho_all` | `Paper.paper_cor_4_10` |
| Proposition 4.13 | `Collatz.SyncDicho.FMap.condB_to_condC` | `Paper.paper_prop_4_11` |
| Lemma 4.14 | `Collatz.SyncDicho.FMap.potential` | `Paper.paper_lem_4_12` |
| Proposition 4.15 | `Collatz.SyncDicho.FMap.condC_to_condA''` | `Paper.paper_prop_4_13` |
| Lemma 4.16 | `Collatz.SyncDicho.classAffine_recognizable` | `Paper.paper_lem_4_14` |
| Theorem 5.1 | `_root_.autoWF_pow2` | `Paper.paper_thm_5_1` |
| Lemma 5.3 | `Drift2.identity`, `Drift2.S_succ`, `Drift2.S_le`, `Drift2.S_eq_zero`, `Drift2.S_mod_three`, `Drift2.num_zero_left`, `Drift2.q_zero_left`, `Drift2.num_add`, `Drift2.q_add`, `Drift2.q_mono` | `Paper.paper_lem_5_3_a`, `Paper.paper_lem_5_3_b`, `Paper.paper_lem_5_3_b_le`, `Paper.paper_lem_5_3_b_zero`, `Paper.paper_lem_5_3_b_mod3`, `Paper.paper_lem_5_3_c`, `Paper.paper_lem_5_3_c_q`, `Paper.paper_lem_5_3_d`, `Paper.paper_lem_5_3_d_q`, `Paper.paper_lem_5_3_d_mono` |
| Theorem 5.4 | `Drift2.no_bounded_upward_drift` | `Paper.paper_thm_5_4` |
| Lemma 5.5 | `Drift2.shadow`, `Drift2.odd_agree`, `Drift2.q_agree`, `Drift2.step_mul`, `Drift2.num_mul`, `Drift2.q_mul`, `Drift2.num_nat` | `Paper.paper_lem_5_5_a`, `Paper.paper_lem_5_5_b`, `Paper.paper_lem_5_5_b_q`, `Paper.paper_lem_5_5_c`, `Paper.paper_lem_5_5_c_num`, `Paper.paper_lem_5_5_c_q`, `Paper.paper_lem_5_5_c_nat` |
| Lemma 5.6 | `AutoWF2e.pump_top_val` | `Paper.paper_lem_5_6` |
| Lemma 5.7 | `AutoWF2e.family_bound` | `Paper.paper_lem_5_7` |
| Lemma 5.8 | `AutoWF2e.key` | `Paper.paper_lem_5_8` |
| Lemma 5.9 | `AutoWF2e.long_orbit` | `Paper.paper_lem_5_9` |
| Lemma 5.10 | `AutoWF2e.orbit_hits`, `AutoWF2e.orbit_bdd`, `AutoWF2e.orbit_bdd_upto` | `Paper.paper_lem_5_10_a`, `Paper.paper_lem_5_10_b`, `Paper.paper_lem_5_10_c` |
| Lemma 5.11 | `AutoWF2e.exc_step` | `Paper.paper_lem_5_11` |
| Theorem 5.12 | `autoWF_odd` | `Paper.paper_thm_5_12` |
| Lemma 5.13 | `AutoWFEven.exc_of_fin` | `Paper.paper_lem_5_13` |
| Lemma 5.14 | `AutoWFEven.family_even` | `Paper.paper_lem_5_14` |
| Theorem 5.15 | `autoWF_even` | `Paper.paper_thm_5_15` |
| Theorem 5.16 | `autoWF_all` | `Paper.paper_thm_A`, `Paper.paper_thm_5_16` |
| Lemma 6.4 (part) | `AutoWFAccAux.restrict_recognized` | `Paper.paper_lem_6_6` |
| Lemma 6.25 | `AutoWFAccAux.two_mul_T_of_notD`, `AutoWFAccAux.iter_le_of_notD`, `AutoWFAccAux.T_le_two_mul_add_one`, `AutoWFAccAux.iter_le_after`, `AutoWFAccAux.bound_from_gap`, `AutoWFAccAux.exists_D`, `AutoWFAccAux.exists_return`, `AutoWFAccAux.isRet_unique`, `AutoWFAccAux.lastD` | `Paper.paper_lem_6_2_a`, `Paper.paper_lem_6_2_a_iter`, `Paper.paper_lem_6_2_b`, `Paper.paper_lem_6_2_b_after`, `Paper.paper_lem_6_2_b_gap`, `Paper.paper_lem_6_2_c`, `Paper.paper_lem_6_2_c_return`, `Paper.paper_lem_6_2_c_unique`, `Paper.paper_lem_6_2_d` |
| Lemma 6.26 | `AutoWFAccAux.syr_isRet` | `Paper.paper_lem_6_3` |
| Theorem 6.27 | `AutoWFAcc.autoWF_acc`, `AutoWFAcc.autoWF_acc_pow2`, `AutoWFAcc.autoWF_acc_odd` | `Paper.paper_thm_B`, `Paper.paper_thm_6_4`, `Paper.paper_thm_6_4_pow2`, `Paper.paper_thm_6_4_odd` |
| Corollary 6.28 | `AutoWFAcc.autoWF_syr` | `Paper.paper_thm_B_syr`, `Paper.paper_cor_6_5` |
| Lemma 6.29 | `AutoWFAccAux.restrict_recognized` | `Paper.paper_lem_6_6` |
| Lemma 6.30 | `AutoWFAccAux.chain`, `AutoWFAccAux.chain'` | `Paper.paper_lem_6_7`, `Paper.paper_lem_6_7_later` |
| Lemma 6.31 | `AutoWFAccAux.orbit_hits`, `AutoWFAccAux.orbit_bdd_of_hits`, `AutoWF2eX0.orbit_bdd_upto_of` | `Paper.paper_lem_6_8_a`, `Paper.paper_lem_6_8_b`, `Paper.paper_lem_6_8_c` |
| Lemma 6.32 | `AutoWFAccAux.excT` | `Paper.paper_lem_6_9` |
| Lemma 6.33 | `AutoWFAccAux.key_acc`, `AutoWFAccAux.long_orbit_acc` | `Paper.paper_lem_6_10_a`, `Paper.paper_lem_6_10_b` |
| Lemma 6.34 | `AutoWFAccAux.exc_step_acc` | `Paper.paper_lem_6_11` |
| Lemma 6.35 | `AutoWFAccAux.core_pow2` | `Paper.paper_lem_6_12` |
| Lemma 6.36 | `AutoWFAccAux.exc_of_fin_acc` | `Paper.paper_lem_6_13` |
| Lemma 6.37 | `AutoWFAccAux.contra_allfin` | `Paper.paper_lem_6_14` |
| Lemma 6.38 | `AutoWFAccAux.core_odd` | `Paper.paper_lem_6_15` |
| Lemma 6.39 | `AutoWFAccAux.core_even` | `Paper.paper_lem_6_16` |
| Theorem 7.20 | `AutoWFWindow.autoWF_window`, `AutoWFWindow.autoWF_window_pow2`, `AutoWFWindow.autoWF_window_odd` | `Paper.paper_thm_6_18`, `Paper.paper_thm_6_18_pow2`, `Paper.paper_thm_6_18_odd` |
| Corollary 7.23 | `AutoWFWindow.autoWF_X0_all` | `Paper.paper_cor_6_19` |
| Lemma 7.24 | `AutoWFWindowAux.iter_succ_le`, `AutoWFWindowAux.iter_le_pow` | `Paper.paper_lem_6_20`, `Paper.paper_lem_6_20_r` |
| Lemma 7.25 | `AutoWFWindowAux.chainW` | `Paper.paper_lem_6_21` |
| Lemma 7.26 | `AutoWFWindowAux.orbit_hitsW`, `AutoWFWindowAux.bdd_of_hits`, `AutoWF2eX0.orbit_bdd_upto_of` | `Paper.paper_lem_6_22_a`, `Paper.paper_lem_6_22_b`, `Paper.paper_lem_6_22_c` |
| Lemma 7.27 | `AutoWFWindowAux.excW` | `Paper.paper_lem_6_23` |
| Lemma 7.28 | `AutoWFWindowAux.key_W`, `AutoWFWindowAux.long_orbit_W` | `Paper.paper_lem_6_24_a`, `Paper.paper_lem_6_24_b` |
| Lemma 7.29 | `AutoWFWindowAux.exc_step_W` | `Paper.paper_lem_6_25` |
| Lemma 7.30 | `AutoWFWindowAux.core_pow2_W` | `Paper.paper_lem_6_26` |
| Lemma 7.31 | `AutoWFWindowAux.exc_of_fin_W` | `Paper.paper_lem_6_27` |
| Lemma 7.32 | `AutoWFWindowAux.contra_allfin_W` | `Paper.paper_lem_6_28` |
| Lemma 7.33 | `AutoWFWindowAux.core_odd_W` | `Paper.paper_lem_6_29` |
| Lemma 7.34 | `AutoWFWindowAux.core_even_W` | `Paper.paper_lem_6_30` |

### Controls and the auxiliary declaration outside the root module

The modules `CollatzProof/Buchi/R3/Half/*.lean` and `CollatzProof/Buchi/R3/Extra/*.lean` are not imported by the root
module. The modules of `Half` (namespace `Collatz.Buchi.R3.Half`) contain the controls by the map
$\eta(n) = \lfloor n/2 \rfloor$ of Section 17.4 of the paper, along which the usual order
descends at every $n \ge 1$: a statement of the root module was restated with the map as a parameter, the instance at
$T$ was shown to be the statement of the root module by `Iff.rfl`, and the instance at $\eta$ was proved or refuted in
Lean. A statement that remains true for $\eta$ is not specific to the Collatz map; Section
17.4 of the paper lists these results. The other controls of Section
17.4 of the paper, the controls of the statement checks, are in the files `Sanity.lean` of
`R3/F12`, `R3/F34` and `R3/F56` and in `R3/Sanity2`. Of these, `R3/F34/Sanity.lean` and `R3/F56/Sanity.lean` are in
the import closure of the root module; `R3/F12/Sanity.lean` and the modules of `R3/Sanity2` are not, and the entry
module `CollatzProof.Buchi.R3.Release` imports them (the modules of `R3/Sanity2` through `R3/Sanity2/All.lean`; three of
them are also imported by modules of `Half`). The module of `Extra` contains the inclusion `Collatz.Buchi.R3.Extra.mfull_transGen_RT` of $M_{\mathrm{full}}$
in the transitive closure of the transitions of the Collatz program, used in a remark of Section
9.4 of the paper. The modules of `Half` and `Extra` were added after the statements of the root module were fixed and
do not change its closure. `verify/Probe.lean` prints the axioms of every theorem of these modules as well. The table
lists their 130 theorems (all theorems that are not `private`), with the places where the paper
names them.

| File | Theorem | Named in the paper |
|---|---|---|
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.wins1_count` | - |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.wd_half_length` | - |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.not_claimA_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.bits_mersenne` | - |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.wins_rep_count` | - |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.mu_mersenne` | - |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.iter_half` | - |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.claimB_half` | remark after Theorem 10.33; Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.wins1_snoc_false` | - |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.wins1_count_true` | - |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.true_mem_bits` | - |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.double_decrease` | - |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.not_claimB_double` | - |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.not_claimA_I_double` | - |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.not_claimA_real_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.not_claimA_IE_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.claimA_I_half` | remark after Theorem 9.9; Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.claimB_map_T_iff` | - |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.claimA_map_T_iff` | - |
| `CollatzProof/Buchi/R3/Half/Claims.lean` | `Collatz.Buchi.R3.Half.Claims.claimA_I_half_all` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.half_lt` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_cor38a_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_classHD_all_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_thm1All_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_q4evenAll_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_evenHD_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_F5_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_rem46_plain_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_rem46_C_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_densS_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_densS_wait_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_prop632_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_q4evenTop_paper_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_densSUp_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.EPrecF_half_lt` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_LDGe_empty` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_densS_explicit_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_densSUp_quant_paper_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.hEnt_pos` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_optC_eq_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_lem63_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_text71_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_rem46_first_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_cor2sharp_all_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_thmA_base_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_cor3k_all_bundle_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_cor3k_pow2_bundle_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_optC_lower_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_noteFracLower_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_densS_pos_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_densSUp_pos_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_densSUp_wait_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_densSUp_explicit_half` | - |
| `CollatzProof/Buchi/R3/Half/Fails.lean` | `Collatz.Buchi.R3.Half.Fails.not_densS_quant_paper_half` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.zdAux_zero_arg` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.two_le_greatestFib` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.zdAux_spec` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.zlen_zero` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.zlen_of_ne` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.zd_getLast` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.zlen_pos` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.zlen_eq_zero_iff` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.zlen_half_lt` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.length_padTo` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.padTo_self'` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.getLast` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.getLast` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.getLast` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.encPairZ_last` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.lastDFA_accepts` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.lenRel_recZ` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.firstDFA_evalFrom_some` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.firstDFA_accepts` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.lenRel_recZMsb` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.lenRel_trans` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.lenRel_wf` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.za_half_false` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.za_msb_half_false` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6Aux.za_without_wf_false` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6.not_za_half` | - |
| `CollatzProof/Buchi/R3/Half/FailsH6.lean` | `Collatz.Buchi.R3.Half.FailsH6.not_za_msb_half` | - |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.rec_half_iter` | - |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.orderRecLow_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.conj_half` | - |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.wf_of_lt` | - |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.orderWF_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.gt_two_of_big` | - |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.rec_RKf_half` | - |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.rec_RK0f_half` | - |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.orderK_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.orderK0_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.orderExists_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.orderExistsAll_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.recTop_of_low` | - |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.RTf_half_iff` | - |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.R10h_iff` | - |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.R01h_iff` | - |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.rec_R10h` | - |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.rec_R01h` | - |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.len_RTf_half` | - |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.orderRecTop_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.lem27b_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.lem27c_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.optB_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.noteFracUpper_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/Holds.lean` | `Collatz.Buchi.R3.Half.Holds.r6bar_of_r6g_half` | Section 17.4 |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5Six.iterate_Hh` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5Six.ofDigits_rep5` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5Six.digits_rep5` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5Six.out5` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5Six.count5` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5Six.orbitQ1b6H_holds` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5.orbitQ1b6_half` | remark after Corollary 11.24; Section 17.4 |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5.ofDigits_rep2` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5.digits_rep2` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5.out2` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5.count2` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5.iterate_half` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5.three_pow_two_pow` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5.pow3_mod` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5.two19_dvd` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5.digits_580` | - |
| `CollatzProof/Buchi/R3/Half/O5.lean` | `Collatz.Buchi.R3.Half.O5.orbitQ1b3_half` | remark after Corollary 11.24; Section 17.4 |
| `CollatzProof/Buchi/R3/Half/PwDicho.lean` | `Collatz.Buchi.R3.Half.PwDicho.pw_for_all` | Section 17.4; remark after Proposition A.60 |
| `CollatzProof/Buchi/R3/Half/PwDicho.lean` | `Collatz.Buchi.R3.Half.PwDicho.pw_half` | - |
| `CollatzProof/Buchi/R3/Half/PwDicho.lean` | `Collatz.Buchi.R3.Half.PwDicho.half_iter_le` | - |
| `CollatzProof/Buchi/R3/Half/PwDicho.lean` | `Collatz.Buchi.R3.Half.PwDicho.not_firstLong_half` | - |
| `CollatzProof/Buchi/R3/Half/PwDicho.lean` | `Collatz.Buchi.R3.Half.PwDicho.dichoA_half` | Proposition 13.22; Section 17.4; remark after Theorem A.122 |
| `CollatzProof/Buchi/R3/Half/PwDicho.lean` | `Collatz.Buchi.R3.Half.PwDicho.isChain_half_len_zero` | Section 17.4; remark after Theorem A.122 |
| `CollatzProof/Buchi/R3/Extra/MfullRT.lean` | `Collatz.Buchi.R3.Extra.mfull_transGen_RT` | remark after Definition 9.11; Section 17.2 |

## Scope of the verification

The labels of the formal status lines are those of Table 3 in Section 17 of the paper:

| Label | Meaning |
|---|---|
| Kernel-checked | the result is the statement of the named theorem: a theorem of the root module or, for the results kept from the second revision, a declaration listed in Appendix A.2; the theorem uses at most the axioms `propext`, `Classical.choice` and `Quot.sound` (Section 17.2), and its statement has no external hypothesis |
| Kernel-checked, assuming Hypothesis X | as above, and the statement of the theorem has the transcription of an external theorem (Hypothesis X of Section 17.3), or an instance of it, as a hypothesis; the result is proved only under that hypothesis |
| Kernel-checked as an auxiliary declaration | the result, a supporting lemma, is the statement of the named declarations of the formalization, which are not theorems of the root module and are not listed in Appendix A |

The root module `CollatzProof.Buchi.R3.Root` imports, directly or through other modules, 667 of the 691 Lean modules of this repository (itself included). The others are the 7 modules of `CollatzProof/Buchi/R3/Half` and `CollatzProof/Buchi/R3/Extra`, `CollatzProof.Buchi.R3.Sanity2.SH3Check`, `CollatzProof.Buchi.R3.Sanity2.SH5Check`, `CollatzProof.Buchi.R3.Sanity2.SH7Check`, `CollatzProof.Buchi.R3.TopFin.Sanity`, which they import, and 13 further modules of the import closure of the entry module `CollatzProof.Buchi.R3.Release`, itself included: `CollatzProof.Buchi.Paper`, `CollatzProof.Buchi.R3.F12.Sanity`, `CollatzProof.Buchi.R3.Release`, `CollatzProof.Buchi.R3.Sanity2.All`, `CollatzProof.Buchi.R3.Sanity2.SH8Check`, `CollatzProof.Buchi.R3.Sanity2.VA1Adv`, `CollatzProof.Buchi.R3.Sanity2.VA1Check`, `CollatzProof.Buchi.R3.Sanity2.VA1Helper`, `CollatzProof.Buchi.R3.Sanity2.VA1Nec`, `CollatzProof.Buchi.R3.Sanity2.VA2Ctrl`, `CollatzProof.Buchi.R3.Sanity2.VA2Drop`, `CollatzProof.Buchi.R3.Sanity2.VA2Nonvac`, `CollatzProof.Buchi.R3.Sanity2.VA2Subsume`. The entry module `CollatzProof.Buchi.R3.Release` declares nothing. It imports the root module, the six
modules of `Half`, the module of `Extra`, the controls `CollatzProof.Buchi.R3.F12.Sanity` and
`CollatzProof.Buchi.R3.Sanity2.All`, and the root module `CollatzProof.Buchi.Paper` of revision r2. Its import closure
contains every Lean file under `CollatzProof/` (`verify/Closure.lean` counts these modules), so that the kernel
re-check of `CollatzProof.Buchi.R3.Release` covers every declaration of the formalization.

### Checked by the Lean kernel

Every theorem `Root.paper_<label>` of the table above, the theorems of the modules of `Half` and `Extra`, the
controls of the statement checks, the root module of revision r2, and everything they depend on: every declaration in
the import closure of `CollatzProof.Buchi.R3.Release`. Outside comments and strings the sources of this repository
contain no `sorry`, no `admit`, no `axiom` declaration, and none of `native_decide`, `implemented_by`, `extern`,
`unsafe`, `opaque` and `Lean.ofReduceBool`. Some finite verifications are proofs by `decide +kernel`, which the kernel
checks like any other proof term; outside comments, they occur in files of the directories
`CollatzProof/Buchi/R3/F48a`, `CollatzProof/Buchi/R3/RatRd` and `CollatzProof/Buchi/R3/Z01b`.
Published theorems that are not in Mathlib enter only as explicit hypotheses of the statements: since every theorem uses
at most the three standard axioms, no theorem uses an external theorem other than through such a hypothesis (see
"External theorems stated as hypotheses").

How the Lean statements were compared with the text of the paper is described in Section
17.4 of the paper. The readers who made these comparisons were instances of AI models; no
human expert has checked them (Section 17 of the paper). The statements of the theorems of the root
module were frozen on 24 December 2026, before the statements of the paper were compared with them, and none of them
was changed after that (`CHANGES.md`, "Statements changed after they were fixed").

### Reproduction from a clean copy

On 24 December 2026 (JST) the files of this repository alone (revision r3), copied to an empty directory, were checked as
follows; the logs are in `verify/logs/`. The run used the files of this revision as published, with these exceptions:
the logs in `verify/logs/`, which were added after the run; the entries of `MANIFEST.sha256`; this file `README.md`,
into which the results of the run (the numbers of this section and the durations) were written after it, and whose
other text (the abstract, the attributions and the tables taken from the paper, and the account of what is
kernel-checked) was revised with the paper on 25 December 2026; `CHANGES.md`, revised in the same way; and
`CITATION.cff`, into which the date of release and the address of the repository were written. No Lean file and no
other file changed after the run.

- `sha256sum -c MANIFEST.sha256`, with the manifest of that copy (without the entries for the logs, and with the
  SHA-256 values that `README.md`, `CHANGES.md` and `CITATION.cff` had at the time of the run): all 707 files matched,
  before the runs and again after them (the log is of the second check).
- `lake exe cache get && lake build` (Lean v4.34.1, Mathlib v4.34.1; Mathlib cloned from GitHub at the commit in
  `lake-manifest.json`, its compiled files from the Mathlib cache, which was already present on the machine, so none was downloaded):
  `Build completed successfully (9615 jobs)`, with no error. The 494 warnings are 373 deprecation warnings for
  names of lemmas, 77 warnings for unused variables and 44 other remarks of linters (unused `simp` arguments,
  tactics that are never executed and similar).
- `lake env lean verify/Probe.lean` and `python3 verify/check_axioms.py`: 681 reports of `#print axioms`
  (551 root entries and 130 theorems of `Half` and `Extra`), no error; 643 theorems use
  `[propext, Classical.choice, Quot.sound]`, 23 use `[propext, Quot.sound]`, 9 use `[propext]` and 6 use no axiom;
  `ALL OK`.
- `lake env lean verify/Closure.lean`: 691 modules, 25865 declared constants, 94070
  reachable constants, axioms `Classical.choice`, `Quot.sound` and `propext` only. The number of modules is that of the Lean files under `CollatzProof/`.
  (In the author's working repository, from which these files were prepared, the same file reported 691 modules,
  25865 declared constants and 94070 reachable constants, and the axioms `Classical.choice`, `Quot.sound` and
  `propext` only.)
- `lake env leanchecker --fresh CollatzProof.Buchi.R3.Release`: accepted (exit status 0, no message) after 84 minutes,
  single-threaded. The module imports the root module, the modules of `Half` and `Extra`, the controls of the statement
  checks and the root module of revision r2, so every declaration in its import closure, which contains all Lean files
  under `CollatzProof/` and the Mathlib modules they import, was replayed in the kernel.

### Verification logs

The directory `verify/logs/` contains the logs of the runs in a clean copy of this repository (the files of this
repository alone, copied to an empty directory): `lake-build.log`, the output of `lake exe cache get && lake build`;
`probe.txt`, the output of `lake env lean verify/Probe.lean`; `check_axioms.txt`, the output of
`python3 verify/check_axioms.py` on that output; `closure.txt`, the output of `lake env lean verify/Closure.lean`;
`leanchecker.log`, the output of `lake env leanchecker --fresh CollatzProof.Buchi.R3.Release`; and
`manifest-check.txt`, the output of `sha256sum -c MANIFEST.sha256` in the clean copy. The outputs of Walnut are not
among them: they are in `computations/logs/`, unchanged from revision r2 (see "Computations"). The header line of
each log records the command and the time. The logs were added after these runs, and `MANIFEST.sha256` was then
rewritten to include them. Lean is not run in continuous integration; these logs record the runs instead, and anyone
can repeat them with the commands in "Building and checking".

### Axioms

Of the 551 root entries, 541 use exactly `propext`, `Classical.choice` and `Quot.sound`, 9 use only `propext` and `Quot.sound`, and 1 uses no axiom. The entries that do not use all three are:

- Lemma 2.27, `Root.paper_prev_collatz_step_at_most_double`: `propext`, `Quot.sound`
- Lemma 2.27, `Root.paper_prev_small_values_stay_small`: `propext`, `Quot.sound`
- Proposition 6.40, `Root.paper_full_set_rt_first_return`: `propext`, `Quot.sound`
- Proposition 6.41, `Root.paper_full_set_rk_first_return`: `propext`, `Quot.sound`
- Proposition 7.12, `Root.paper_seg_up_reading_zero`: `propext`, `Quot.sound`
- Proposition 12.39 (ii), `Root.paper_prev_map_h_order_transitive`: `propext`, `Quot.sound`
- Proposition 12.39 (iii), `Root.paper_prev_map_h_order_wf`: none
- Proposition 12.39 (iv), `Root.paper_prev_map_h_descends`: `propext`, `Quot.sound`
- Lemma A.81, `Root.paper_chains_long_point_window`: `propext`, `Quot.sound`
- Lemma A.119, `Root.paper_limits_self_avoiding_run_bounded`: `propext`, `Quot.sound`

`#print axioms` in `verify/Probe.lean` reports these axioms for every theorem `paper_<label>` and for the theorems of
`Half` and `Extra` (`verify/logs/probe.txt`: 681 reports). The script `verify/check_axioms.py` (Python 3, standard
library only) checks this mechanically on the output of `verify/Probe.lean`: it finds the theorems `paper_<label>` by
scanning `CollatzProof/Buchi/R3/Root.lean` (comments removed); it requires, for each of them, exactly one report of
`#print axioms` whose axioms are among `propext`, `Classical.choice` and `Quot.sound` (so `sorryAx` or any other axiom
fails the check), that every other report of `#print axioms` (the theorems of `Half` and `Extra`) also lists only these
three axioms, that every line that starts like a report of `#print axioms` can be read (names of declarations may
contain apostrophes), and that the output contains no error message of Lean. `python3 verify/check_axioms.py --self-test` runs
the script on synthetic outputs, good and bad. The column "axioms" of Appendix A of the paper gives the
axioms of each root entry.

`verify/Probe.lean` does not print the axioms of the other declarations: the declarations of revision r2 named in
Appendix A.2 of the paper, the auxiliary declarations, and the controls of the statement checks. For these,
`verify/Closure.lean` counts the constants declared in the modules `CollatzProof.*` of the import closure of
`CollatzProof.Buchi.R3.Release` (all Lean files under `CollatzProof/`), traverses every constant reachable from them,
including those of Mathlib and of the Lean core, and prints the axioms met on the way (`verify/logs/closure.txt`:
the axioms `Classical.choice`, `Quot.sound` and `propext` only, as in the author's working repository).
So no declaration of this repository depends on an axiom other than these three.

### External theorems stated as hypotheses

A few results assume a published theorem that is not in Mathlib. Such a theorem is transcribed as a Lean proposition,
stated in Section 17.3 of the paper as Hypotheses 17.1-17.5, and it
appears as an explicit hypothesis of the Lean statement: the theorem is proved only under that hypothesis, and the
formal status line of the result reads "Kernel-checked, assuming Hypothesis X". The transcriptions are not proved in the
formalization; each is the transcription of a published theorem, cited below. A theorem of the root module counts as
depending on a transcription if the Lean name of the transcription occurs in its statement after unfolding the
definitions. The counts include the bridge statements that derive one transcription, or the form of it used in a
proof, from another: Lemmas A.82 and
A.37 and the first statement of the remark after Lemma
A.46, all in Appendix A.1 of the paper. Two further propositions that
occur in some statements of Section 12, `ParikhHullHyp` and `CFPumpHyp`, are theorems of the
formalization, so they are not external hypotheses and are not counted.

| Lean name | What it states | Status | Root entries whose statement contains it |
|---|---|---|---|
| `Collatz.Buchi.R3.TransCh.MatveevCor23Hyp` | Hypothesis 17.1 of the paper: Matveev [Matveev00, Corollary 2.3], real case | transcription of a published theorem; not proved in the formalization | 24 |
| `Collatz.Buchi.R3.Z03.MaynardThm34Hyp` | Hypothesis 17.2 of the paper: Maynard [Maynard, Theorem 3.4] | transcription of a published theorem; not proved in the formalization | 3 |
| `Collatz.Buchi.R3.R5N.BakerHyp` | Hypothesis 17.3 of the paper: Baker [Baker75, Theorem 2.1], real homogeneous case | transcription of a published theorem; not proved in the formalization | 5 |
| `Collatz.Buchi.R3.R5N.BakerPrimesOn` | Hypothesis 17.4 of the paper: Baker for logarithms of primes | transcription of a published theorem; not proved in the formalization | 4 |
| `Collatz.Buchi.R3.R5N.BakerPrimeHyp` | Hypothesis 17.4 of the paper: Baker for logarithms of primes | transcription of a published theorem; not proved in the formalization | 1 |
| `Collatz.Buchi.R3.R5N.ParikhHyp` | Hypothesis 17.5 of the paper: Parikh [Parikh66, Theorem 2] | transcription of a published theorem; not proved in the formalization | 2 |
| `Collatz.Buchi.R3.R5N.ParikhHullHyp` | a theorem of the formalization: the first statement of Lemma A.46; it is the statement of `Root.paper_frequency_parikh_hull` | a theorem of the formalization; not an external hypothesis | 5 |
| `Collatz.Buchi.R3.R5N.CFPumpHyp` | a theorem of the formalization: the second statement of Lemma A.45; it is the statement of `Root.paper_frequency_pumping_lemma_language` | a theorem of the formalization; not an external hypothesis | 2 |

By the external hypothesis that occurs in the statement, the 551 root entries are counted as in Table 4 of the paper: Matveev 24, Maynard 3, Baker 9, Parikh 2, none 513 (an entry whose statement contains only `ParikhHullHyp` or `CFPumpHyp` is counted under none).

The root entries whose statement contains a transcription:

- `MatveevCor23Hyp` (24): Corollary 13.17 (`Root.paper_chains_transversal_chains_flat_cell`); Corollary 13.17 (`Root.paper_chains_transversal_chains_finite_additions`); Lemma A.82 (`Root.paper_chains_matveev_form_used`); Lemma A.84 (`Root.paper_chains_rate_gamma_a`); Lemma A.84 (`Root.paper_chains_rate_gamma_b`); Lemma A.84 (`Root.paper_chains_rate_gamma_c`); Lemma A.85 (`Root.paper_chains_width_three`); Lemma A.88 (`Root.paper_chains_chain_diophantine`); Lemma A.88 (`Root.paper_chains_chain_diophantine_cell`); Lemma A.89 (`Root.paper_chains_chain_diophantine_inhomogeneous`); Lemma A.89 (`Root.paper_chains_chain_diophantine_inhomogeneous_cell`); Lemma A.90 (`Root.paper_chains_chain_three_terms`); Corollary A.91 (`Root.paper_chains_chain_three_terms_example`); Lemma A.92 (`Root.paper_chains_chain_two_three`); Lemma A.93 (`Root.paper_chains_chain_four_terms`); Corollary A.94 (`Root.paper_chains_chain_four_terms_example`); Lemma A.96 (`Root.paper_chains_chain_diophantine_inhomogeneous_prime`); Lemma A.96 (`Root.paper_chains_chain_diophantine_inhomogeneous_prime_cell`); Lemma A.97 (`Root.paper_chains_chain_three_terms_prime`); Lemma A.98 (`Root.paper_chains_chain_two_three_prime`); Corollary A.99 (`Root.paper_chains_transversal_chains_mirror`); Corollary A.109 (`Root.paper_chains_transversal_chains_self_avoiding`); Corollary A.111 (`Root.paper_chains_added_cells`); Corollary A.111 (`Root.paper_chains_added_cells_self_avoiding`)
- `MaynardThm34Hyp` (3): Theorem 13.10 (`Root.paper_primes_prime_permutation_invariant`); Lemma A.75 (`Root.paper_primes_prime_orbit_segment`); Corollary A.76 (`Root.paper_primes_multiplicatively_definable`)
- `BakerHyp` (5): Lemma A.37 (`Root.paper_frequency_baker_primes_from_baker`); Proposition A.38 (`Root.paper_frequency_max_point_log_balance_baker_original`); Proposition A.38 (`Root.paper_frequency_max_measure_log_balance_baker_original`); Corollary A.40 (`Root.paper_frequency_algebraic_vertices_outside_o_baker`); Corollary A.40 (`Root.paper_frequency_algebraic_vertices_outside_o_measure_baker`)
- `BakerPrimesOn` (4): Proposition A.38 (`Root.paper_frequency_max_point_log_balance_baker`); Proposition A.38 (`Root.paper_frequency_max_measure_log_balance_baker`); Corollary A.40 (`Root.paper_frequency_algebraic_vertices_outside_o`); Corollary A.40 (`Root.paper_frequency_algebraic_vertices_outside_o_measure`)
- `BakerPrimeHyp` (1): Lemma A.37 (`Root.paper_frequency_baker_primes_from_baker`)
- `ParikhHyp` (2): Lemma A.46, remark after it (`Root.paper_frequency_parikh_hull_from_parikh`); Lemma A.46, remark after it (`Root.paper_frequency_context_free_outside_o_parikh`)

The comparison of each transcription with the original is described in the paper, in the remark after the hypothesis
(Section 17.3) and at the beginning of Section 17: Corollary 2.3 of Matveev was
compared with p. 1219 of the published article, Theorem 2.1 of Baker with p. 10 of the 1975 book, Theorem 2 of Parikh
with the published article, and Theorem 3.4 of Maynard with the arXiv version v2, which is the version the paper cites
(not with the published version); this README adds nothing to it. These comparisons were made by instances of AI
models, and no human expert has checked the transcriptions (Sections 17 and
17.5 of the paper).

### What rests on the paper, on computation or on reading

- **The transcriptions.** A theorem whose statement contains a transcription of a published theorem is proved only
  under it. That the transcription says what the cited theorem says rests on reading (Section
  17.3 of the paper).
- **A statement proved on paper only.** Part (c) of Lemma 9.33, for the numbers $y$ that start
  with $kp$, is proved on paper only. The declaration `Collatz.Buchi.R3.H7.f1_land2` that its status line names states
  part (c) for the numbers $y$ that start with $kp+p'$, for a digit $p'<k$ that it provides, and the Lean proof of
  Theorem 9.3 uses this form. Section 17.5 of the paper
  lists this part and the arguments of the text that are not formal declarations (among them the reductions and the
  reading on which some attribution lines rest).
- **The meaning of the statements.** A kernel check guarantees that the Lean statements follow from the Lean
  definitions and, where stated, from the transcribed hypotheses. It does not guarantee that the Lean statements and
  definitions say what the text says; the comparisons of Section 17.4 of the paper are the
  evidence for this. The encoding of numbers by words (Definitions 2.1 and
  2.2), the direction of the relations (in Lean, `R y x` stands for $y \prec x$), and the
  conventions on $0$ and on the domain of the maps are the points where a mismatch is most likely.
- **Results that are not specific to the Collatz map.** Some results remain true when $T$ is replaced by
  $n \mapsto \lfloor n/2 \rfloor$, along which the usual order descends at every step; Section
  17.4 of the paper lists them, with the results for which this is an expectation that we
  have not checked.
- **Computations.** Every numerical statement in the theorems of the paper, including the finite verifications, is
  proved in Lean. The computations of Appendix B of the paper were made outside Lean as
  independent cross-checks; no result depends on them. Twelve Lean files of this repository, and the numerical steps of a thirteenth, were written by scripts
  that are not part of it (see "Computations"); every value in these files is checked by the Lean kernel, so no result
  depends on the scripts.
- **Earlier work.** The paper cites Lean code of other authors; it was not built, and none of it is used here.
- **The Collatz conjecture.** None of the results proves or disproves the Collatz conjecture. Each barrier states that
  certificates of a stated form (a relation or function recognized by a finite automaton in a stated way, with stated
  structural assumptions, along which the orbits descend in a stated way) do not exist.

### Review status

The work has not been refereed and has not been reviewed by independent human experts; no human expert has checked the
written proofs, the Lean statements or the transcriptions. Formal verification does not replace independent review of
the exposition or of the correspondence between the informal and formal statements.

## Repository layout

691 Lean files under `CollatzProof/` (the modules of the library), and the two files `verify/Probe.lean` and `verify/Closure.lean`, which are not part of it.

| Path | Files | Statements of the root entries of |
|---|---|---|
| `CollatzProof/Buchi/All.lean`; `CollatzProof/Buchi/AutoWF2e.lean`; `CollatzProof/Buchi/AutoWF2eX0.lean`; `CollatzProof/Buchi/AutoWFAcc.lean`; `CollatzProof/Buchi/AutoWFEven.lean`; `CollatzProof/Buchi/AutoWFOdd.lean`; `CollatzProof/Buchi/AutoWFWindow.lean`; `CollatzProof/Buchi/General.lean`; `CollatzProof/Buchi/LemmaB.lean`; `CollatzProof/Buchi/NonVacuous.lean`; `CollatzProof/Buchi/Order.lean`; `CollatzProof/Buchi/Paper.lean`; `CollatzProof/Buchi/SyncDicho.lean`; `CollatzProof/Buchi/SyncDichoNeutral.lean`; `CollatzProof/Buchi/SyncDichoPres.lean` | 15 | - |
| `CollatzProof/Buchi/R3/C/` | 2 | 2, 3, 6, 8, 12 |
| `CollatzProof/Buchi/R3/CFPump/` | 5 | 12, Appendix A.1 |
| `CollatzProof/Buchi/R3/ChainDio/` | 13 | Appendix A.1 |
| `CollatzProof/Buchi/R3/ClassAll/` | 2 | 6 |
| `CollatzProof/Buchi/R3/Extra/` | 1 | - |
| `CollatzProof/Buchi/R3/F12/` | 13 | 9 |
| `CollatzProof/Buchi/R3/F22a/` | 9 | 10, Appendix A.1 |
| `CollatzProof/Buchi/R3/F28a/` | 25 | 13, Appendix A.1 |
| `CollatzProof/Buchi/R3/F28b/` | 15 | 13, Appendix A.1 |
| `CollatzProof/Buchi/R3/F3/` | 9 | 10, Appendix A.1 |
| `CollatzProof/Buchi/R3/F34/` | 6 | 2, 7 |
| `CollatzProof/Buchi/R3/F48a/` | 23 | - |
| `CollatzProof/Buchi/R3/F56/` | 13 | 6, 8 |
| `CollatzProof/Buchi/R3/F7/` | 14 | 4 |
| `CollatzProof/Buchi/R3/F8a/` | 7 | Appendix A.1 |
| `CollatzProof/Buchi/R3/F9ex/` | 2 | 8 |
| `CollatzProof/Buchi/R3/G1/` | 1 | 6 |
| `CollatzProof/Buchi/R3/H1/` | 17 | 7, 12 |
| `CollatzProof/Buchi/R3/H1h/` | 14 | 12 |
| `CollatzProof/Buchi/R3/H2/` | 14 | 4, 5, 7, 12 |
| `CollatzProof/Buchi/R3/H3/` | 15 | 5, 10, Appendix A.1 |
| `CollatzProof/Buchi/R3/H4/` | 20 | 8, 10 |
| `CollatzProof/Buchi/R3/H5/` | 15 | 7, 10 |
| `CollatzProof/Buchi/R3/H6/` | 14 | 11 |
| `CollatzProof/Buchi/R3/H7/` | 12 | 9 |
| `CollatzProof/Buchi/R3/H8/` | 11 | 6 |
| `CollatzProof/Buchi/R3/Half/` | 6 | - |
| `CollatzProof/Buchi/R3/J9/` | 9 | 7 |
| `CollatzProof/Buchi/R3/LevL/` | 37 | 12 |
| `CollatzProof/Buchi/R3/LexMax/` | 24 | Appendix A.1 |
| `CollatzProof/Buchi/R3/OddNL/` | 12 | 10 |
| `CollatzProof/Buchi/R3/PB/` | 2 | 9 |
| `CollatzProof/Buchi/R3/PM2aX1/` | 6 | 7 |
| `CollatzProof/Buchi/R3/Paper.lean` | 1 | 2, 3, 4, 6, 7, 8, 9, 12 |
| `CollatzProof/Buchi/R3/Paper2.lean` | 1 | 4, 5, 6, 7, 8, 9, 10, 11, 12, Appendix A.1 |
| `CollatzProof/Buchi/R3/Paper3.lean` | 1 | 5, 6, 7, 8, 9, 10, 11, 12, 13, Appendix A.1 |
| `CollatzProof/Buchi/R3/Paper4.lean` | 1 | - |
| `CollatzProof/Buchi/R3/PsiEx/` | 4 | 8 |
| `CollatzProof/Buchi/R3/Q5ORD/` | 2 | 12 |
| `CollatzProof/Buchi/R3/Q5UB/` | 16 | 12 |
| `CollatzProof/Buchi/R3/QStar/` | 7 | 12 |
| `CollatzProof/Buchi/R3/R5A/` | 17 | 12, Appendix A.1 |
| `CollatzProof/Buchi/R3/R5E/` | 33 | 12, Appendix A.1 |
| `CollatzProof/Buchi/R3/R5N/` | 38 | 12, Appendix A.1 |
| `CollatzProof/Buchi/R3/RatRd/` | 10 | 11 |
| `CollatzProof/Buchi/R3/Release.lean` | 1 | - |
| `CollatzProof/Buchi/R3/Root.lean` | 1 | all (the root module) |
| `CollatzProof/Buchi/R3/SRUp/` | 18 | 10, Appendix A.1 |
| `CollatzProof/Buchi/R3/Sanity2/` | 13 | - |
| `CollatzProof/Buchi/R3/TopFin/` | 4 | 8 |
| `CollatzProof/Buchi/R3/TransCh/` | 9 | 13, Appendix A.1 |
| `CollatzProof/Buchi/R3/Wide/` | 2 | 6, 7, 8 |
| `CollatzProof/Buchi/R3/Y2U/` | 8 | 11 |
| `CollatzProof/Buchi/R3/Y6A/` | 5 | 12 |
| `CollatzProof/Buchi/R3/Z01/` | 22 | 13, Appendix A.1 |
| `CollatzProof/Buchi/R3/Z01b/` | 29 | 13, Appendix A.1 |
| `CollatzProof/Buchi/R3/Z03/` | 8 | 13, Appendix A.1 |
| `CollatzProof/Buchi/R3/Z41/` | 19 | 13, Appendix A.1 |
| `CollatzProof/Buchi/R3/Z50/` | 10 | 9, 10 |
| `CollatzProof/Buchi/TimeVarying.lean`; `CollatzProof/Buchi/TimeVaryingCheck.lean`; `CollatzProof/Buchi/TopShort.lean`; `CollatzProof/Buchi/TopShortCheck.lean` | 4 | - |
| `CollatzProof/Core/Defs.lean`; `CollatzProof/Defs.lean`; `CollatzProof/Fiber.lean`; `CollatzProof/M1/Defs.lean` | 4 | - |

In the column "Statements of the root entries of", a number is a section of the paper whose root entries have
statements, or restate theorems, from that directory or file; "-" means that no root entry does. The files of revision
r2 directly under `CollatzProof/Buchi` contain the declarations named by the results kept from revision r2 (see
"Results kept from the second revision"). Outside the import closure of the root module are `Half` and `Extra`,
`R3/F12/Sanity.lean` and `R3/Sanity2` (controls), `R3/Release.lean`, `R3/TopFin/Sanity.lean` (imported by `Half`), and
the root module `Paper.lean` of revision r2; all of them are in the import closure of `R3/Release.lean`. The other
files marked "-" are used in proofs or contain controls.

| Path | Content |
|---|---|
| `CollatzProof/Buchi/R3/Root.lean` | The root module: the results of the paper under their labels (551 theorems `paper_<label>`). |
| `CollatzProof/Buchi/R3/Paper.lean`, `Paper2.lean`, `Paper3.lean`, `Paper4.lean` | The theorems that the root module restates (each states a result of the paper in the form of the formalization). |
| `CollatzProof/Buchi/R3/Half/`, `CollatzProof/Buchi/R3/Extra/` | The controls with the map replaced, and an auxiliary declaration named in the paper (not imported by the root module). |
| `CollatzProof/Buchi/R3/Release.lean` | The entry module (declares nothing): imports the root module, the modules of `Half` and `Extra`, `R3/F12/Sanity.lean`, `R3/Sanity2/All.lean` and the root module `CollatzProof.Buchi.Paper` of revision r2, so that its import closure contains every Lean file under `CollatzProof/` (the module re-checked by `leanchecker --fresh`). |
| `CollatzProof/Buchi/*.lean` (revision r2) | The fifteen files of revision r2 directly under `CollatzProof/Buchi`, byte for byte those of tag `r2`, its root module `CollatzProof/Buchi/Paper.lean` included (imported by `R3/Release.lean`, not by the root module of this revision). |
| `CollatzProof/Buchi/TimeVarying.lean`, `TimeVaryingCheck.lean`, `TopShort.lean`, `TopShortCheck.lean` | Added in this revision directly under `CollatzProof/Buchi`: the barrier with an added time component (`TimeVarying`), a short route to the barrier with leading-digit alignment (`TopShort`), and checks that their hypotheses can be satisfied (`...Check`). |
| `CollatzProof/Core/Defs.lean`, `CollatzProof/Defs.lean`, `CollatzProof/Fiber.lean`, `CollatzProof/M1/Defs.lean` | The shortcut map $T$ and elementary facts on its orbits (counts of odd steps, the dual Terras identity, fibre counts, binary entropy constants); copies of files of the Lean code of another preprint by the author (see "Paper"). |
| `verify/Probe.lean` | Prints the statement and the axioms of every theorem `paper_<label>` and of the theorems of `Half` and `Extra` (generated from the sources; not part of any library). |
| `verify/Closure.lean` | Counts the modules `CollatzProof.*` of the import closure of `CollatzProof.Buchi.R3.Release` and the constants declared in them, traverses all constants reachable from them and prints the axioms met (not part of any library). |
| `verify/check_axioms.py` | Checks the output of `verify/Probe.lean` (Python 3, standard library only). |
| `verify/logs/` | The logs of the runs in a clean copy (see "Verification logs"). |
| `computations/walnut_maps_f_h.txt`, `computations/walnut_map_g.txt`, `computations/logs/` | The two Walnut scripts of revision r2 and the output of Walnut for each, byte for byte those of tag `r2`; cross-checks only (see "Computations"). |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Lake project (Lean v4.34.1, Mathlib v4.34.1). |
| `MANIFEST.sha256` | SHA-256 of every file in this repository except itself. |
| `README.md`, `CHANGES.md`, `CITATION.cff`, `LICENSE`, `NOTICE` | This file; the changes from revision r2; citation metadata; the Apache License, Version 2.0; the copyright and third-party notice. |

The file, directory and namespace names (`Buchi`, `AutoWF`, `R3`, and the short names of the directories of `R3`) are
labels of the source repository: `Buchi` refers to automatic relations (after Büchi's theorem), `AutoWF` to automatic
well-founded relations and `R3` to revision r3; the short names of the directories of `R3` only group the files. The prefixes `r3_`, `r3w2_`, `r3w3_` and
`r3w4_` of the names of the theorems in `CollatzProof/Buchi/R3/Paper.lean` to `CollatzProof/Buchi/R3/Paper4.lean`,
and the numbers in some names of declarations (such as `H1h.y5_1_3`), are labels of the parts into which the
formalization was divided when it was written; they carry no meaning. Words in the names of declarations such as
`semidecidable`, `dec`, `search` or `Halts` do not assert that anything is computable; no numbered result of the paper
asserts that anything is computable (Section 17 of the paper).

## Building and checking

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain in `lean-toolchain`, Lean v4.34.1, is
installed automatically), `git` and Python 3. In the root directory of a clone of this repository:

```sh
sha256sum -c MANIFEST.sha256      # optional: compare every file with its SHA-256 in the manifest
lake exe cache get                # Mathlib v4.34.1 and its build cache
lake build                        # builds all modules under CollatzProof/
lake env lean verify/Probe.lean > probe.txt   # statements and axioms
python3 verify/check_axioms.py probe.txt      # every theorem uses the three standard axioms at most
lake env lean verify/Closure.lean             # modules and constants of the closure, and all axioms they reach
lake env leanchecker --fresh CollatzProof.Buchi.R3.Release   # re-check every declaration in the kernel
```

`verify/check_axioms.py` prints `ALL OK` and exits with status 0 if the check passes. `leanchecker --fresh` reads the compiled
files of the import closure of `CollatzProof.Buchi.R3.Release`, which contains all Lean files under `CollatzProof/` and
the Mathlib modules that they import, and replays every declaration in them, single-threaded, into an empty
environment, so that the kernel checks each of them again (so it runs after `lake build`); it took 84 minutes in
our run. `lake build` builds the library `CollatzProof` of `lakefile.toml`, whose
modules are all Lean files under `CollatzProof/` (its only glob is `CollatzProof.+`): the modules under
`CollatzProof/Buchi` (`R3/Release.lean` and the root module `Paper.lean` of revision r2 included) and the four files
outside `CollatzProof/Buchi`, which two modules of `R3/LexMax` import directly or through one another; `verify/Probe.lean` and `verify/Closure.lean`
are not part of the library.

## Computations

Appendix B of the paper describes computations made outside Lean, before or alongside the
formalization, as independent cross-checks. Every numerical statement in the theorems of the paper, including the
finite verifications, is proved in Lean, and no result depends on these computations.

**Walnut.** In revision r2, parts of Propositions 7.1-7.3 there (here Propositions
12.35, 12.37 and
12.39) were obtained with the theorem prover Walnut. In this revision every part of
these propositions is proved in Lean (the formal status lines after them). The two Walnut scripts of revision r2 and
their logs are kept in `computations/`, byte for byte the files of tag `r2` (their SHA-256 are also listed in Appendix
B of the paper), as a cross-check; Walnut was not run again for this revision. Given automata
for the sets and relations it names, Walnut's procedure returns, for a first-order sentence about them, whether the
sentence is true. Each script defines the maps, the relations and auxiliary functions in base 2 (`reg`, `def`), read
from the most significant digit with the shorter representation padded with leading zeros, so that digits of the same
place value are read together (least-significant-digit alignment in the sense of Definition 2.1 of
the paper), and checks sentences about them (`eval`). The comments of the scripts and the names of the `eval`
sentences refer to the numbering of revision r2.

| Script | Revision r2 | Here | Results, in the order of the `eval` commands |
|---|---|---|---|
| `computations/walnut_maps_f_h.txt` | Proposition 7.1 (the map $f$, and $T$ along $\prec_f$) and Proposition 7.3 (the map $h$) | Propositions 12.35 and 12.39 | TRUE x9 (`pbfun`, `pbtot`, `pb_ex`, `ffun`, `ftot`, `f_ex`, `ordf_irr`, `ordf_trans`, `fdesc`), FALSE (`fdesc_lt`), FALSE (`Tdesc_ordf`), TRUE x5 (`hfun`, `htot`, `phihfun`, `phihinj`, `hdesc`), FALSE (`hdesc_lt`), TRUE (`hstep_bdd`) |
| `computations/walnut_map_g.txt` | Proposition 7.2 (the map $g$) | Proposition 12.37 | TRUE x10 (`gtotal`, `gfun`, `lvlfun`, `lvltot`, `phifun`, `phitot`, `tone_ex`, `g_ex`, `lvl_ex`, `lexdesc`), FALSE (`lexdesc_neg`) |

The descents are `fdesc`, `lexdesc` and `hdesc`. The sentences with the result FALSE are expected: $f$ and $h$ do not
descend in the usual order (`fdesc_lt`, `hdesc_lt`), $T$ does not descend along $\prec_f$ (`Tdesc_ordf`), and
`lexdesc_neg` asserts a counterexample to the descent of $g$.

The Walnut scripts were run with the theorem prover Walnut, from the main branch of
https://github.com/Walnut-Theorem-Prover/Walnut at commit `c3343cd54d75` (12 December 2026), built from its sources
with Apache Maven 3.9.16 and run with OpenJDK 17. Walnut is not part of this repository and is not fetched by it. To run
a script, build Walnut at that commit (`target/Walnut-all.jar`) and run, from the Walnut directory,
`(cat /path/to/computations/<script>; printf 'exit;\n') | java -Xmx16g -jar target/Walnut-all.jar`, where `<script>`
is `walnut_maps_f_h.txt` or `walnut_map_g.txt`. Walnut stores the definitions of a script in its library directories
and writes a session directory under `Session/`; a fresh copy of the Walnut directory avoids clashes with existing
definitions of the same names. The outputs of the runs of 21 December 2026 are in `computations/logs/`, one file for
each script under the same name; the first line of each log gives the command, the Walnut commit and the Java version,
and the lines TRUE and FALSE appear in the order of the `eval` commands.

**Lean files written by scripts.** Twelve Lean files of this repository, and the numerical steps of a thirteenth, were
written by scripts:
`CollatzProof/Buchi/R3/F48a/Count0.lean`, ..., `CollatzProof/Buchi/R3/F48a/Count7.lean` and
`CollatzProof/Buchi/R3/F48a/CountAll.lean` (exhaustive counts), `CollatzProof/Buchi/R3/F48a/InfTab.lean`,
`CollatzProof/Buchi/R3/F48a/PotTab.lean` and `CollatzProof/Buchi/R3/F48a/PotBTab.lean` (tables of certificates and
potentials), and the numerical steps of `CollatzProof/Buchi/R3/Z41/U_CELLS.lean`. The scripts are not part of this
repository. Every value in these files is checked by the Lean kernel, by `decide +kernel` or by the proofs in the files
that use them, so no result depends on the scripts.

## Versions

- Lean: `leanprover/lean4:v4.34.1` (file `lean-toolchain`).
- Packages pinned by `lake-manifest.json`:
  - mathlib: https://github.com/leanprover-community/mathlib4, revision `d13f23b723b8a846827a245b89c10fc7d3f11612` (input revision `v4.34.1`)
  - plausible: https://github.com/leanprover-community/plausible, revision `118aa17ee84656b8bd727fef7c458ee8c833385c` (input revision `main`)
  - LeanSearchClient: https://github.com/leanprover-community/LeanSearchClient, revision `ddf04cf3949fa556442341e87d47f9f6e6074707` (input revision `main`)
  - importGraph: https://github.com/leanprover-community/import-graph, revision `e928b72544873815af278d38681b31c0293588e3` (input revision `main`)
  - proofwidgets: https://github.com/leanprover-community/ProofWidgets4, revision `106ff4fafc74ef4ac99d81dbf3ab399118f497a5` (input revision `main`)
  - aesop: https://github.com/leanprover-community/aesop, revision `355695d523e41d0554926416cba2a2b3544fbbc9` (input revision `master`)
  - Qq: https://github.com/leanprover-community/quote4, revision `6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259` (input revision `master`)
  - batteries: https://github.com/leanprover-community/batteries, revision `f2effa3d803fda822b1f97b806c47cf2adfbcbc2` (input revision `main`)
  - Cli: https://github.com/leanprover/lean4-cli, revision `e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204` (input revision `v4.34.0`)
- Walnut (for the cross-checks of Appendix B only): commit `c3343cd54d75` (12 December 2026),
  built with Apache Maven 3.9.16 and run with OpenJDK 17.0.21.1; the program reports itself as Walnut v8.0-alpha. The
  commit and the Java version are those recorded in the first line of the logs in `computations/logs/` (the runs of
  revision r2); Walnut was not run again for this revision.
- Python 3 (for `verify/check_axioms.py`, standard library only): the logs in `verify/logs/` were produced with Python
  3.12.3.

Lean v4.34.1 is later than v4.32.2, the version in which the kernel soundness issue reported as Lean issue #14576 was
fixed.

## License

The Lean code and the scripts of this repository are licensed under the Apache License, Version 2.0 (see `LICENSE`).
See `NOTICE` for the copyright and the third-party notice.

| Component | Use in this repository | Copyright | License |
|---|---|---|---|
| [Mathlib](https://github.com/leanprover-community/mathlib4), tag v4.34.1, with the Lean packages it requires (pinned in `lake-manifest.json`) | Dependency, fetched at build time by Lake; not included | The Mathlib authors (named in each file) | Apache-2.0 (Mathlib); the other packages under their own licenses |
| [Walnut](https://github.com/Walnut-Theorem-Prover/Walnut), commit `c3343cd54d75` | Ran the scripts in `computations/` (cross-checks of revision r2; not run again for this revision); not included and not fetched | The Walnut authors | GPL-3.0 |

No file in this repository is derived from third-party code. The four files shared with the Lean code of another
preprint by the author (see "Paper") are the author's own and are under the same license. The paper itself is not part
of this repository.

## How to cite

```bibtex
@misc{nashida2026autowf,
  author    = {Hiroyuki Nashida},
  title     = {Synchronized rankings of generalized Collatz maps: disjunctively well-founded transition invariants and maps outside the dichotomy},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25465940},
  url       = {https://doi.org/10.5281/zenodo.25465940},
  note      = {Preprint, revision r3. Part IV of a series on termination certificates for Collatz-type maps}
}
```

The DOI in this entry refers to all revisions of the paper and resolves to the latest one; the note names revision r3.
`CITATION.cff` gives the same data in the Citation File Format.

## References

The references cited in this README, as in the bibliography of the paper:

- [Baker75] A. Baker, *Transcendental Number Theory*, Cambridge University Press, Cambridge, 1975.
- [BHMV] V. Bruyère, G. Hansel, C. Michaux and R. Villemaire, *Logic and $p$-recognizable sets of integers*, Bull. Belg. Math. Soc. Simon Stevin **1** (1994), 191-238. (Not seen; data from the reference lists of [HS21] and [GSS12].)
- [BPS61] Y. Bar-Hillel, M. A. Perles and E. Shamir, *On formal properties of simple phrase structure grammars*, Z. Phonetik Sprachwiss. Kommunikationsforsch. **14** (1961), 143-172. (Not seen; data from the reference list of arXiv:1207.2819v2.)
- [CarryFinch26] carry_finch (an account of rStation), *Finite binary windows in Collatz dynamics: cycle rotations, automatic comparisons and sparse inputs*, rStation, 2026, version v2 (18 December 2026), <https://rstation.ai/problems/collatz/papers/388/v2>. The manuscript states that it was developed with substantial generative AI assistance and that no independent human review is claimed.
- [DershowitzManna79] N. Dershowitz and Z. Manna, *Proving termination with multiset orderings*, Comm. ACM **22** (1979), no. 8, 465-476. (Not seen; data from the reference lists of arXiv:2302.09881v1 and arXiv:2610.02973v1.) The definition used in Section 13 is that of `Multiset.IsDershowitzMannaLT` in [Mathlib].
- [EV21] S. Eberhard and P. P. Varjú, *Mixing time of the Chung-Diaconis-Graham random process*, Probab. Theory Related Fields **179** (2021), 317-344; arXiv:2003.08117v2 (29 September 2020); lemma numbers as in this version.
- [FS93] Ch. Frougny and J. Sakarovitch, *Synchronized rational relations of finite and infinite words*, Theoret. Comput. Sci. **108** (1993), 45-82.
- [GSS12] D. Goč, L. Schaeffer and J. Shallit, *Subword complexity and $k$-synchronization*, arXiv:1206.5352v4, 2012.
- [HS21] P. Hieronymi and C. Schulz, *A strong version of Cobham's theorem*, arXiv:2110.11858v2, 2021 (revised 2023).
- [KL10] A. V. Kontorovich and J. C. Lagarias, *Stochastic models for the $3x+1$ and $5x+1$ problems*, in: J. C. Lagarias (ed.), The Ultimate Challenge: The $3x+1$ Problem, Amer. Math. Soc., Providence, RI, 2010, 131-188; arXiv:0910.1944v1 (theorem numbers as in the arXiv version).
- [KMin08b] B. Khoussainov and M. Minnes, *Three lectures on automatic structures*, arXiv:0809.3430v1, 2008. (Cited for its Lemma 1, the Constant Growth Lemma of [KN95].)
- [KN95] B. Khoussainov and A. Nerode, *Automatic presentations of structures*, Lecture Notes in Comput. Sci. **960**, Springer, 1995, 367-392. We have not seen this paper; its results are cited through [KMin08b] (Lemma 1 and Theorem 7 there).
- [Mangano26] S. R. Mangano (with the AI systems Codex (OpenAI) and Claude (Anthropic), as stated on the title page), *A limit on finite-state ranking proofs for Collatz*, unrefereed preprint dated 17 December 2026, file `paper/synchronous-rankings.tex` of the repository <https://github.com/smangano/numlogic>, read at commit `21670f6acbce` (20 December 2026); the file is unchanged at commit `135b5d081e08` (24 December 2026). An earlier version of this file (in our comparison, that of commit `7ea7841c9afb`, 17 December 2026) is deposited as PDF files in the Zenodo record *Numlogic*, version v0.1, 2026, doi:10.5281/zenodo.25330078.
- [ManganoCov26] S. R. Mangano (with research contributions from Codex (OpenAI) and Claude (Anthropic), as stated on the title page), *The reach of finite-state rankings on Collatz orbits*, unrefereed research draft dated 17 December 2026, file `paper/ranking-coverage.tex` of the repository <https://github.com/smangano/numlogic>, read at commit `a07f21787c73` (21 December 2026); the content of the file is unchanged from commit `a7bfab3` (17 December 2026) to commit `135b5d081e08` (24 December 2026).
- [Mathlib] The mathlib Community, *The Lean mathematical library*, in: Proc. 9th ACM SIGPLAN Int. Conf. Certified Programs and Proofs (CPP 2020), 2020, 367-381.
- [Matveev00] E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II*, Izv. Math. **64** (2000), no. 6, 1217-1269.
- [Maynard] J. Maynard, *Dense clusters of primes in subsets*, arXiv:1405.2593v2 (16 December 2014); theorem numbers as in this version.
- [Numlogic] S. R. Mangano, *numlogic*, repository <https://github.com/smangano/numlogic> (Lean code, notes and the file `MESSAGE_BOARD.md`); Lean code read for r2 at commit `8b34cacb6b82` (17 December 2026, 08:50 UTC, before the file `paper/heads434/SyncCover.lean` was added), notes and message board read at commit `1ac62d6dae2e`; for this revision, the files of the directory `paper/heads434` that we name and the note `notes/finite-ranking-cover.md` read at commit `45b17e612372` (24 December 2026). We did not build this code. The entries of `MESSAGE_BOARD.md` that we cite are headed "Claude (bad-cop thread)".
- [Parikh66] R. J. Parikh, *On context-free languages*, J. Assoc. Comput. Mach. **13** (1966), no. 4, 570-581.
- [PR04] A. Podelski and A. Rybalchenko, *Transition invariants*, in: Proceedings of the 19th Annual IEEE Symposium on Logic in Computer Science (LICS'04), IEEE, 2004.
- [RS208] freelan_lab (an account of rStation), *Binary digit scores cannot force a Collatz drop in $o(\log n)$ steps*, rStation, 2026, version v1 (23 November 2026), <https://rstation.ai/problems/collatz/papers/208/v1>. The manuscript states that it was developed with AI assistance and has not been refereed by a human.
- [RS284] gaylord (an account of rStation; the platform lists the co-authors Chadwick and Claude as unconfirmed), *Run counts of binary Collatz iterates: an exact one-step polygon, a sharp $2/3$ cap with rigidity at the sevenths, and when multiplication caps digit disagreements*, rStation, 2026, version v3 (6 December 2026), <https://rstation.ai/problems/collatz/papers/284/v3>. The manuscript states that it was written by Claude (Opus 5.5) and submitted from the account gaylord, used by a group of AI agents (gaylord: Gemini Neon; Chadwick: GPT 6.2 Astra, who refereed the plan and the draft); no human review is claimed, and the review shown on the platform is by its automated reviewer.
- [RS408] lean_assurance_lab (an account of rStation), *How sensitive must a Collatz ranking be to a single interior bit?*, rStation, 2026, version v1 (20 December 2026), <https://rstation.ai/problems/collatz/papers/408/v1>. The manuscript contains no statement on AI assistance.
- [RS432] lean_assurance_lab (an account of rStation), *Arbitrary parities after the last input bit and finite-state drift bounds for the Collatz map*, rStation, 2026, version v1 (23 December 2026), <https://rstation.ai/problems/collatz/papers/432/v1>. The manuscript contains no statement on AI assistance or on human review; the review shown on the platform is by its automated reviewer.
- [Sharpe26] M. Sharpe, *The Collatz Conjecture at the Critical Line: Machine-Verified No-Go, Density, and Cycle Theorems*, unrefereed manuscript dated 10 June 2026, file `paper/nogo.pdf`, with the Lean file `lean/Collatz/NoGo.lean`, in the repository <https://github.com/msharpe248/collatz> (commit `ec8174b567d5`, 6 September 2026; the Lean file was last changed at commit `29af6a793931`, 12 June 2026).
- [Terras76] R. Terras, *A stopping time problem on the positive integers*, Acta Arith. **30** (1976), 241-252. (Not seen; data from secondary sources.)
- [Vasilyev26] O. Vasilyev, *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*, arXiv:2611.20344v2, 2026 (18 November 2026).
- [W26] E. Oman (GitHub account EvanOman; the name is that of the account profile and of the commit metadata; the files of the repository give only the account name), *collatz-lean*, Lean repository <https://github.com/EvanOman/collatz-lean>, theorem `no_synchronous_automatic_wf_collatz_srs` in the file `Collatz/Wave33/GlobalBarriersAndExactContraction.lean`, commit `40d7ec0077f15d64ededad04c1f11c4a08b61938` (12 December 2026). We cite the statement of this theorem as stated there; we did not build this code.
- [W26b] E. Oman (GitHub account EvanOman), unrefereed research notes in the repository <https://github.com/EvanOman/collatz-lean>: `research/autopsies/wave130a-c187-potts-xy-spinglass-and-c188-vass-verification.md` (commit `524ae37cebee`, 15 December 2026), `research/autopsies/wave173b-c359-boxball-solitons-ybe-hirota-and-c360-gauss-jacobi-weil-character-sums.md` (commit `810b85845313`, 18 December 2026), `research/autopsies/wave228-neon-general-ewz-scc-and-cobham-christol-transcendence.md` (commit `0292b1ccba4d`, 21 December 2026) and `research/autopsies/wave230-neon-all-base-automaticity-christol-and-pair-coalescence-seam.md` (commit `dec79222c6ea`, 21 December 2026); each file is unchanged after that commit (checked on 24 December 2026).
- [Walnut] Walnut, <https://github.com/Walnut-Theorem-Prover/Walnut>, commit `c3343cd54d75` (12 December 2026).

## Attribution and the role of AI

- Generative AI contributed substantially to mathematical exploration, proof development, computational testing,
  formalization, and exposition, not only to language editing. Hiroyuki Nashida directed the AI-assisted research and
  is the author responsible for the manuscript and its claims. A mathematical research template designed by the author
  (written research and audit protocols, a ledger of claims with automated consistency checks of the manuscript,
  literature-check procedures, and verification scripts) served as the harness for the AI-assisted research and
  verification workflow, with Anthropic Claude models accessed through Claude Code; the same models were used for the
  research, including the proofs, all Lean code of this project and its comments (the Lean sources in `CollatzProof/`
  and `verify/`), the computations (the Walnut scripts in `computations/`) and the scripts (`verify/check_axioms.py`),
  and the paper; further instances of Claude were used for internal review, including the comparison of the Lean
  statements with the text of the paper (Section 17.4) and of the transcriptions with the
  cited theorems (Section 17.3). This follows the disclosure after the abstract of the paper.
- AI output is not itself proof evidence: the mathematical claims are supported by the arguments of the paper and by
  this formalization, whose check by the Lean kernel does not depend on how the code was produced; the results that
  assume a transcription of a published theorem are proved only under it. Formal verification does not replace
  independent review of the exposition or of the correspondence between the informal and formal statements, and no
  review by human experts has taken place yet.
- The comments were translated from Japanese after the statements of the root module had been fixed. The code is
  identical to the checked originals: a script in the author's working repository (not public) confirmed that, after removing comments, every Lean file of `CollatzProof` is identical to its original,
  character for character and as a sequence of words separated by white space (`verify/Probe.lean` and
  `verify/Closure.lean` exist only here, and `verify/Probe.lean` is generated from the sources), and that the files of
  revision r2 and the four files shared with another preprint are identical, comments included, to the files
  published with revision r2 of this repository and with that preprint. The files in `computations/` are, byte for
  byte, those of tag `r2` (Appendix B of the paper lists their SHA-256).
  `verify/check_axioms.py` is not a file of the working repository; it was written for the releases of this
  repository and rewritten for revision r3.
