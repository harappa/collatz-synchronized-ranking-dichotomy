# Changes from revision r2

This file lists the changes of revision r3 of the paper *Synchronized rankings of generalized Collatz maps:
disjunctively well-founded transition invariants and maps outside the dichotomy* and of this repository from revision r2
(the files of tag `r2`; paper: doi:[10.5281/zenodo.25465941](https://doi.org/10.5281/zenodo.25465941)). The paper is
the authoritative account: the corrections are those of Section 15 of the paper, repeated below
with the same content, and the other changes are described in its introduction (Section 1) and in its
Section 17.

## 1. Corrections to revision r2

The following is Section 15 of the paper ("Corrections to the second revision"), with its table
(Table 2 of the paper). In this file, "the second revision" is revision r2, and the section and
result numbers in the column "Here" are those of revision r3.

This section collects the errors and omissions of the second revision (revision r2 of this paper) that we found, and the questions of its Section 9 that earlier work had already answered. Table 2 lists them with the place of the correction in this revision.

**The error.** One sentence of the related work section of the second revision says that Theorem A, and [Mangano26, Theorem 1] in base $2$, give the map $T$ as an example for which termination proofs by a one-step automatic well-founded relation do not exist. The word "transitive" is missing, and without it the sentence is false if the Collatz conjecture holds: the one-step relation $R_T=\{(T(x),x)\mid x>2\}$ is automatic in every base, with both alignments (Lemmas 2.17 and 2.18), and it is well-founded if and only if the conjecture holds (Proposition 2.19). The theorem itself assumes transitivity, and transitivity cannot simply be dropped from it: by Proposition 6.43, if in some base $k\ge2$ no $k$-automatic well-founded relation (least-significant-digit alignment) satisfied the descent at first returns to $D=\mathbb N$ of Section 6, the conjecture would be false.

**The omissions.** The same word is missing at eight further places of the second revision and of the README of its Lean code: the statement of the question in the introduction, the heading of Theorem A in the introduction, the title of Section 5 and the heading of Theorem 5.16, and four places of the README. The theorems themselves, and their Lean statements, assume transitivity; the corrected places are listed in Table 2.

**Attribution.** The second revision cited [Mangano26] and [CarryFinch26] as the only earlier work and said that the bases that are not powers of $2$ were not treated there. It did not cite [W26], which contains Theorem A in every base, with both alignments; Theorem A is therefore not a main result of this revision, although we keep its independent Lean proof (Section 5). Nor did it cite [Sharpe26], whose Corollary 4.4 contains, in our reading, the conclusion of Theorem A for the relations defined by bounded multiplicative potentials with finite-state weights (Section 14, paragraph "Bounded multiplicative potentials"). The question "Disjunctive certificates" of the second revision had also been answered for base $2$ and relations that are each $2$-automatic, without transitivity, by the Lean theorem `SyncCover.misses_regular` of [Numlogic] (committed on 17 December 2026 and present at commit `21670f6acbce`, at which the second revision read [Mangano26]); the second revision had read the Lean code of [Numlogic] only at the earlier commit `8b34cacb6b82` and did not cite this theorem.

| | Place in the second revision | What is corrected | Here |
|---|---|---|---|
| 1 | related work, "Automatic structures and termination" | "transitive" missing; false for $R_T$ if the conjecture holds | this section |
| 2 | introduction, the question | "transitive" missing | Section 1 |
| 3 | introduction, heading of Theorem A | "transitive" missing | Section 1 |
| 4 | Section 5, title and heading of Theorem 5.16 | "transitive" missing (two places) | Section 5 |
| 5 | README of the Lean code | "transitive" missing (four places) | README of the release |
| 6 | abstract; introduction, relation to earlier work; related work | earlier work limited to [Mangano26, CarryFinch26]; "bases that are not powers of $2$ are not treated"; [W26] contains Theorem A in every base | abstract, Sections 1 and 14 |
| 7 | abstract; Section 6.3; related work | Proposition 8.1 for the bases that are not powers of $2$ was presented as ours; it is contained in [W26] | abstract, Sections 1, 8 and 14 |
| 8 | title | its second half is contained in [W26] | title |
| 9 | related work, Theorem C | the last statement of Theorem C follows in every base also from [W26] | Sections 14 and 3 |
| 10 | introduction and related work, bases $2^e$ | the wording of the reduction of Theorem B to base $2$ | Sections 1, 6 and 14 |
| 11 | related work, "As far as we checked" | the list of searched sources was not accurate | Section 14 |
| 12 | abstract; introduction, verification status; Sections 6.3 and 7; open questions; formalization; README | Proposition 8.1 and Proposition 12.40 were described as written proofs only; both are now kernel-checked | Sections 1, 8, 12 and 17; README of the release |
| 13 | formalization | the $21341$ constants are those reachable from the $15$ modules, not all of the import closure | Section 17 |
| 14 | open questions, other encodings | Theorem A with leading-digit alignment is contained in [W26] | Section 16 |
| 15 | open questions, "Disjunctive certificates" | for base $2$ the question had been answered, for relations that are each $2$-automatic and without transitivity, in the Lean code of [Numlogic] (theorem `SyncCover.misses_regular`, 17 December 2026), for finite families of transitive components in [ManganoCov26, Theorem 4], whose author notes that Podelski and Rybalchenko allow nontransitive components, and, also for unions that are automatic, in [CarryFinch26] (Theorem 3, 18 December 2026) | Sections 9 and 16 |
| 16 | bibliography | entries for [W26], [ManganoCov26] and [DP26a, DP26b] added; in [Mangano26] a later commit added and the Zenodo record described as an earlier version, and [Numlogic] added for the Lean code; the pages of [PR04] removed | bibliography |

Row 5 concerns the README of the Lean code of revision r2 (`README.md` of tag `r2`). This revision replaces that README;
the content of each result in its tables is taken from the title of the result in the paper.

## 2. Results added in this revision

The second revision stated four theorems, Theorems A-D, which this revision keeps with their letters (Sections
3-6). Table 1 of the paper gives the role of each section; the
column "Earlier work" names the earlier work that the paper cites for the results of the section (the attribution line
after each result says what is contained in it).

| Section | Content | Role | Earlier work |
|---|---|---|---|
| 2 | notation; the two alignments; descent forms; the relation $R_T$ | preparation | partly [Numlogic, Mangano26] |
| 3 | synchronized rankings bound excursions linearly if $n\le c\,f(n)$ (Theorem C) | from r2 | consequences of Theorem A: [W26]; Constant Growth Lemma: [KMin08b] |
| 4 | a dichotomy for synchronized rankings (Theorem D) and its extensions | from r2, extended | partly [Vasilyev26] |
| 5 | no transitive well-founded automatic relation descends at every step (Theorem A) | from r2 | contained in [W26] |
| 6 | descent at every later visit to a non-empty union of residue classes modulo $2^c$ (well-founded; transitive in odd bases) | extends earlier work | $D=\mathbb N$: [W26, CarryFinch26, Numlogic]; $D$ containing the odd numbers and $2^c\mathbb N$: [W26]; $2^e$, transitive: [Mangano26]; partly [Numlogic] |
| 7 | waiting rules and orbit segments | supporting | partly [W26, Mangano26, Numlogic, CarryFinch26] |
| 8 | leading-digit alignment | supporting | partly [W26, Mangano26] |
| 9 | transitive irreflexive relations, descent within $K$ steps; relations that contain all end pairs of eligible paths, compared with finite unions of well-founded relations; transition invariants of the programs $P_C$ and $P_B$ | main | base $2$: [CarryFinch26]; base $2$, each relation automatic: [Numlogic]; one relation: [W26]; linear scores: [RS208, RS408, RS432] |
| 10 | densities of failures and waiting times that grow with the width, for transitive well-founded relations | main | base $2$: qualitative (least-significant-digit alignment), [Numlogic]; bands, waits and counts, [Mangano26]; bases $2^e$: see the attribution lines |
| 11 | the Zeckendorf numeration; relations automatic in different bases; rational readers | main | partly [ManganoCov26, W26] |
| 12 | transitive well-founded automatic relations of descent above a threshold: they exist for the maps of $\mathcal F_2(2^m)$ without expanding components of type INF, and not for $\lfloor4x/3\rfloor$ in the bases prime to $3$; maps outside the family of Theorem D | main | partly [Vasilyev26, Mangano26] |
| 13 | limits of the barrier method | supporting | classical and elementary lemmas (Terras, Dirichlet, Kronecker; the multiset order of Dershowitz and Manna); theorems of Matveev and Maynard as hypotheses |
| 14, 15 | related work; corrections to the second revision |  |  |
| 16, 17 | open questions; the level of verification |  |  |

The main results of this revision are those of the sections with the role "main" (Sections 9-12).
In the abstract of the paper:

> We study $k$-automatic relations (those recognized by a finite automaton that reads the base-$k$ digits of two numbers in parallel, least significant digits aligned; "automatic" does not refer to automated proving) as termination certificates for the shortcut Collatz map $T$ and for generalized Collatz maps. That no transitive well-founded automatic relation lets $T$ descend at every integer above $2$ is contained in a Lean theorem of EvanOman in every base, and for base $2$ in work of Mangano and in an rStation manuscript. We prove further barriers in every base; parts of them, among them most cases in the bases $2^e$ (through a classical reduction to base $2$), are contained in that work or, in our unchecked reading, obtainable by modifying its proofs, as the introduction details. No well-founded automatic relation, transitive if the base is odd, lets $T$ descend at every later visit above $2$ to a non-empty union of residue classes modulo a power of $2$. For a transitive irreflexive automatic relation $\prec$, well-founded or not, above every cut-off and for every $K$ some $x$ has $T^j(x)\not\prec x$ for $1\le j\le K$. Neither the Collatz program nor a terminating program $P_B$ has a $k$-automatic disjunctively well-founded transition invariant in the sense of Podelski and Rybalchenko (base $2$: rStation; for the Collatz program with each relation automatic, also Lean code of Mangano). For transitive well-founded automatic relations, the integers $n>2$ with no descent from $n$ to $T(n)$ have an explicit positive lower density. For generalized maps with prime-power modulus we characterize, through a return map, when an automatic ranking with finite fibres that decreases outside a finite set exists (related special cases: Vasilyev). These barriers exclude certificates of the stated forms only and say nothing about whether the Collatz conjecture holds. The numbered results are kernel-checked in Lean 4 with Mathlib, except one marked part of a lemma, which is proved on paper only; some assume a transcribed theorem of Matveev, Maynard, Baker or Parikh; no human expert has checked the proofs. Corrects revision r2.

## 3. Changes of wording

- The title. Revision r2: *Synchronized rankings of generalized Collatz maps: a dichotomy, and a barrier for automatic
  well-founded orders in every base*. Revision r3: *Synchronized rankings of generalized Collatz maps: disjunctively
  well-founded transition invariants and maps outside the dichotomy*. The second half of the earlier title is contained
  in [W26] (row 8 of the table of corrections). The file names of the releases and the name of this repository are
  unchanged.
- The places where "transitive" was missing, the attribution to earlier work, and the other corrections of the table
  above.
- Each key sentence names the form of descent (at every step, within a bounded number of steps, at a first
  return, at every later visit) and the structural assumption on the relation (transitive or not, well-founded or with
  finite lower sets, the alignment and the base). Results that reduce to a condition on finite graphs are stated as such
  equivalences; results of the other type are stated as equivalences with the existence of a finite certificate for which
  no bound is given; the paper claims nothing about computability. Each result is followed by an attribution line that names the earlier work containing it or
  says what we did not find, and where.

## 4. Changes of the Lean code

- **The root module.** The root module of this revision is `CollatzProof.Buchi.R3.Root` (namespace
  `Collatz.Buchi.R3.Root`), with 551 theorems `paper_<label>`, one for each result or item of a result of
  the paper stated in Lean, under the label of the result in the paper. It replaces the root module of revision r2,
  `CollatzProof.Buchi.Paper` (142 theorems `paper_thm_A`, ..., named by the numbers of revision r2), which is not part
  of the import closure of the root module of this revision; it is still in this repository, unchanged, and the entry
  module `CollatzProof.Buchi.R3.Release` imports it, so that it is built and re-checked. The results of revision r2
  that the root module of this revision restates have labels beginning with `paper_prev_`; the other results kept from revision r2 name the declarations of
  revision r2 directly (Appendix A.2 of the paper).
- **The files of revision r2.** The other files of revision r2 (the files directly under `CollatzProof/Buchi`) are
  part of this revision unchanged: each of these fifteen files is, byte for byte, the file of tag `r2`.
- **Files added in this revision.** The files under `CollatzProof/Buchi/R3` (the root module, the theorems it restates in `Paper.lean`,
  `Paper2.lean`, `Paper3.lean` and `Paper4.lean`, and the directories of the proofs), the files `TimeVarying.lean`,
  `TimeVaryingCheck.lean`, `TopShort.lean` and `TopShortCheck.lean` directly under `CollatzProof/Buchi`, and four files
  outside `CollatzProof/Buchi` (`CollatzProof/Core/Defs.lean`, `CollatzProof/Defs.lean`, `CollatzProof/Fiber.lean` and
  `CollatzProof/M1/Defs.lean`), which are part of the Lean code of another preprint by the author (see `README.md`,
  "Paper"); they are, byte for byte, the files of the published Lean code of that preprint.
- **Outside the root module.** The modules of `CollatzProof/Buchi/R3/Half` (the controls by the map
  $n \mapsto \lfloor n/2 \rfloor$ of Section 17.4 of the paper) and of
  `CollatzProof/Buchi/R3/Extra` (an auxiliary declaration named in Section 9.4 of the paper) are not
  imported by the root module. The module `CollatzProof.Buchi.R3.Release` imports the root module and these modules,
  and is the module re-checked by `leanchecker --fresh` (see `README.md`, "Building and checking").
- **External theorems.** Revision r2 had no external hypotheses. In this revision some results assume a transcription
  of a published theorem (theorems of Matveev, Maynard, Baker and Parikh), stated as an explicit hypothesis of the Lean
  statement; 38 of the 551 theorems of the root module do (see `README.md`, "External
  theorems stated as hypotheses"). No result kept from revision r2 assumes one of them.
- **Statements changed after they were fixed.** The statements of the theorems of the root module were frozen on
  24 December 2026, before the statements of the paper were compared with them; none of them was changed after that. The modules of `R3/Half` and `R3/Extra` and the entry
  module `CollatzProof.Buchi.R3.Release` were added after that, outside the root module; they do not change any
  statement of the root module.
- **Counts.** 551 root entries; 130 theorems in `CollatzProof/Buchi/R3/Half` and `CollatzProof/Buchi/R3/Extra`, of which 24 are named in the paper; 88 formal status lines labelled "Kernel-checked as an auxiliary declaration" (or "declarations").
- **Root entries by section of the paper:**

| Section | Root entries |
|---|---|
| 2 | 10 |
| 3 | 2 |
| 4 | 23 |
| 5 | 3 |
| 6 | 34 |
| 7 | 46 |
| 8 | 26 |
| 9 | 26 |
| 10 | 31 |
| 11 | 20 |
| 12 | 131 |
| 13 | 12 |
| Appendix A.1 | 187 |
| all | 551 |

- **Verification.** `verify/Probe.lean`, `verify/check_axioms.py` and the logs in `verify/logs/` are those of this
  revision; `verify/Closure.lean` now counts the modules and constants of the import closure of
  `CollatzProof.Buchi.R3.Release` (in revision r2, of `CollatzProof.Buchi.Paper`) and prints the axioms reached. Lean
  v4.34.1 and Mathlib v4.34.1, as in revision r2.
- **Computations.** Propositions 7.1-7.3 of revision r2 (the examples of its Section 7, the maps $f$, $g$ and $h$),
  parts of which revision r2 obtained from first-order definability and from Walnut computations, are kernel-checked
  in this revision: Propositions 12.35, 12.37
  and 12.39. The computations of Appendix B of the paper are
  independent cross-checks, and no result depends on them; the Walnut scripts of revision r2 and their logs are kept
  unchanged in `computations/`.

## References

- [CarryFinch26] carry_finch (an account of rStation), *Finite binary windows in Collatz dynamics: cycle rotations, automatic comparisons and sparse inputs*, rStation, 2026, version v2 (18 December 2026), <https://rstation.ai/problems/collatz/papers/388/v2>. The manuscript states that it was developed with substantial generative AI assistance and that no independent human review is claimed.
- [DP26a] M. Dhiman and R. Pandey, *Logical undefinability of the generalized Collatz transition relation in Büchi arithmetic*, arXiv:2601.12772v2, 2026 (8 June 2026).
- [DP26b] M. Dhiman and R. Pandey, *Non-definability of reachability in Büchi arithmetic for a family of generalized Collatz maps*, arXiv:2602.06066v2, 2026 (26 June 2026). The acknowledgements state that large language models were used for assistance with LaTeX typesetting and grammar editing.
- [KMin08b] B. Khoussainov and M. Minnes, *Three lectures on automatic structures*, arXiv:0809.3430v1, 2008. (Cited for its Lemma 1, the Constant Growth Lemma of [KN95].)
- [KN95] B. Khoussainov and A. Nerode, *Automatic presentations of structures*, Lecture Notes in Comput. Sci. **960**, Springer, 1995, 367-392. We have not seen this paper; its results are cited through [KMin08b] (Lemma 1 and Theorem 7 there).
- [Mangano26] S. R. Mangano (with the AI systems Codex (OpenAI) and Claude (Anthropic), as stated on the title page), *A limit on finite-state ranking proofs for Collatz*, unrefereed preprint dated 17 December 2026, file `paper/synchronous-rankings.tex` of the repository <https://github.com/smangano/numlogic>, read at commit `21670f6acbce` (20 December 2026); the file is unchanged at commit `135b5d081e08` (24 December 2026). An earlier version of this file (in our comparison, that of commit `7ea7841c9afb`, 17 December 2026) is deposited as PDF files in the Zenodo record *Numlogic*, version v0.1, 2026, doi:10.5281/zenodo.25330078.
- [ManganoCov26] S. R. Mangano (with research contributions from Codex (OpenAI) and Claude (Anthropic), as stated on the title page), *The reach of finite-state rankings on Collatz orbits*, unrefereed research draft dated 17 December 2026, file `paper/ranking-coverage.tex` of the repository <https://github.com/smangano/numlogic>, read at commit `a07f21787c73` (21 December 2026); the content of the file is unchanged from commit `a7bfab3` (17 December 2026) to commit `135b5d081e08` (24 December 2026).
- [Numlogic] S. R. Mangano, *numlogic*, repository <https://github.com/smangano/numlogic> (Lean code, notes and the file `MESSAGE_BOARD.md`); Lean code read for r2 at commit `8b34cacb6b82` (17 December 2026, 08:50 UTC, before the file `paper/heads434/SyncCover.lean` was added), notes and message board read at commit `1ac62d6dae2e`; for this revision, the files of the directory `paper/heads434` that we name and the note `notes/finite-ranking-cover.md` read at commit `45b17e612372` (24 December 2026). We did not build this code. The entries of `MESSAGE_BOARD.md` that we cite are headed "Claude (bad-cop thread)".
- [PR04] A. Podelski and A. Rybalchenko, *Transition invariants*, in: Proceedings of the 19th Annual IEEE Symposium on Logic in Computer Science (LICS'04), IEEE, 2004.
- [RS208] freelan_lab (an account of rStation), *Binary digit scores cannot force a Collatz drop in $o(\log n)$ steps*, rStation, 2026, version v1 (23 November 2026), <https://rstation.ai/problems/collatz/papers/208/v1>. The manuscript states that it was developed with AI assistance and has not been refereed by a human.
- [RS408] lean_assurance_lab (an account of rStation), *How sensitive must a Collatz ranking be to a single interior bit?*, rStation, 2026, version v1 (20 December 2026), <https://rstation.ai/problems/collatz/papers/408/v1>. The manuscript contains no statement on AI assistance.
- [RS432] lean_assurance_lab (an account of rStation), *Arbitrary parities after the last input bit and finite-state drift bounds for the Collatz map*, rStation, 2026, version v1 (23 December 2026), <https://rstation.ai/problems/collatz/papers/432/v1>. The manuscript contains no statement on AI assistance or on human review; the review shown on the platform is by its automated reviewer.
- [Sharpe26] M. Sharpe, *The Collatz Conjecture at the Critical Line: Machine-Verified No-Go, Density, and Cycle Theorems*, unrefereed manuscript dated 10 June 2026, file `paper/nogo.pdf`, with the Lean file `lean/Collatz/NoGo.lean`, in the repository <https://github.com/msharpe248/collatz> (commit `ec8174b567d5`, 6 September 2026; the Lean file was last changed at commit `29af6a793931`, 12 June 2026).
- [Vasilyev26] O. Vasilyev, *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*, arXiv:2611.20344v2, 2026 (18 November 2026).
- [W26] E. Oman (GitHub account EvanOman; the name is that of the account profile and of the commit metadata; the files of the repository give only the account name), *collatz-lean*, Lean repository <https://github.com/EvanOman/collatz-lean>, theorem `no_synchronous_automatic_wf_collatz_srs` in the file `Collatz/Wave33/GlobalBarriersAndExactContraction.lean`, commit `40d7ec0077f15d64ededad04c1f11c4a08b61938` (12 December 2026). We cite the statement of this theorem as stated there; we did not build this code.
