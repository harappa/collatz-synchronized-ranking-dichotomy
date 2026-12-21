# Synchronized rankings of generalized Collatz maps: a dichotomy, and a barrier for automatic well-founded orders in every base

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25465940.svg)](https://doi.org/10.5281/zenodo.25465940)

This repository contains the Lean 4 formalization and the computations accompanying the preprint
*Synchronized rankings of generalized Collatz maps: a dichotomy, and a barrier for automatic well-founded orders in every base* by Hiroyuki Nashida (Zenodo, 2026, doi:[10.5281/zenodo.25465940](https://doi.org/10.5281/zenodo.25465940)). It
formalizes the results of Sections 2-6 of the paper, except those of Section 6.3 (comparators aligned at the leading
digit) and Corollary 3.8 (a): Theorem A (in no base $k \ge 2$ is there a $k$-automatic, transitive and well-founded
relation along which the shortcut Collatz map $T$ descends at every integer above $2$), Theorem B (the same for the
return maps of $T$ to a union of residue classes modulo a power of 2 that contains the odd numbers, among them the
Syracuse map), Theorem C (a ranking
function with $k$-automatic graph that decreases along a map which does not shrink its argument by more than a
constant factor bounds its excursions linearly), Theorem D (a dichotomy for generalized Collatz maps that branch
modulo $M$ into affine maps, with its Presburger form, and, for every map of the family, the criterion with neutral
cycles: Proposition 4.5 and Corollary 4.10), the theorem on bounded waiting rules and thresholds (Theorem
6.18 and Corollary 6.19), and all lemmas used in their proofs. The theorems use only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no project-specific axioms or unproved hypotheses. The only
dependency is Mathlib. The examples of Section 7 are decided by the Walnut scripts in `computations/`.

## Paper

- **Author:** Hiroyuki Nashida
- **Title:** Synchronized rankings of generalized Collatz maps: a dichotomy, and a barrier for automatic well-founded orders in every base
- **Preprint:** Zenodo, 2026
- **DOI:** [10.5281/zenodo.25465940](https://doi.org/10.5281/zenodo.25465940)
- **Lean formalization and computations:** this repository (Section 10 "Formalization" and Appendix A "Lean
  statements" of the paper; the Walnut scripts of Section 7)
- **Related:** Theorem D is a counterpart, for a different class of certificates, of Theorem D(1) of *Expanding cycles are not enough: a dichotomy for termination
  certificates of generalized Collatz maps* (Part I; Zenodo, 2026,
  doi:[10.5281/zenodo.23081447](https://doi.org/10.5281/zenodo.23081447)).
- **Series:** Part IV of a series on termination certificates for Collatz-type maps. Parts I-III are the preprints
  doi:[10.5281/zenodo.23081447](https://doi.org/10.5281/zenodo.23081447),
  doi:[10.5281/zenodo.23081491](https://doi.org/10.5281/zenodo.23081491) and
  doi:[10.5281/zenodo.23147025](https://doi.org/10.5281/zenodo.23147025) (Zenodo, 2026).
- **Dependence:** this formalization does not use the Lean code of the earlier papers; it imports nothing but
  Mathlib.

Revision r2. This repository accompanies revision r2 of the paper; the revision number is incremented with every
revision of the paper and of this repository, and the files of revision rN carry the tag `rN`. The files were prepared from the author's working repository (not public);
the Lean code there is identical to the code here after removing comments.

## Abstract

A finite automaton that reads the base-$k$ digits of two numbers in parallel recognizes a $k$-automatic relation. We
show that in no base $k\ge2$ is there a $k$-automatic, transitive and well-founded relation along which the shortcut
Collatz map $T$ descends at every integer above $2$. The same holds for the return maps of $T$ to a union of residue
classes modulo a power of $2$ that contains the odd numbers, among them the Syracuse map, for descent required only at
one of the next $r$ steps of each point whose orbit stays above a threshold, and, by a written proof, for automata
that align the leading digits. In base $2$, and hence in the bases $2^e$, the result for $T$ was obtained earlier by
Mangano, and, for irreflexive instead of well-founded relations, in a preprint on the research platform rStation; in
these bases the result for the return maps follows from a quantitative theorem of Mangano by a short reduction, which
we give, and the bases that are not powers of $2$ are not treated in these works. We also show that a ranking function
with $k$-automatic graph that decreases along a map which does not shrink its argument by more than a constant factor
bounds its excursions linearly, and we prove a dichotomy for generalized Collatz maps that branch modulo $M$ into
affine maps $x \mapsto (Ax+b)/d$ with $A$ prime to $M$ and $d \mid M$: if the abstraction graph on the residues has no
neutral cycle, a ranking function with automatic graph and finite fibres exists if and only if the excursions are
linearly bounded, if and only if the graph has no expanding cycle; its existence does not depend on the base and is
equivalent to the existence of one definable in Presburger arithmetic. Examples in base $2$ show that three of the
properties of $T$ used in the proof cannot be dropped one at a time. All these results except the one on leading-digit
alignment and the examples are kernel-checked in Lean 4 with Mathlib, using only the three standard axioms. None of
the results settles the Collatz conjecture, and certificates in which each point need only descend at some later step,
with no bound on the number of steps, are not excluded in general.

*What is verified in Lean.* Every numbered result of Sections 2-6 of the paper except Corollary 3.8 (a) (derived in one
line from kernel-checked results) and the results of Section 6.3 (written proofs) is a theorem of this formalization,
restated under its number in the root module `CollatzProof.Buchi.Paper` (142 theorems `paper_*`, listed below), or,
where the formal status line of the paper says so, a step in the proof of one (see "Results without a theorem `paper_*`").
This covers Theorems A-D, Proposition 4.5, Theorem 6.18, Corollaries 3.5, 4.9, 4.10, 6.5 and 6.19, and all lemmas used in their proofs. The
definitions of these sections are Lean definitions, except Definition 6.17 (descent within $r$ steps), which appears
in the Lean theorems as a hypothesis. Section 7 is not formalized in Lean (Walnut computations and written proofs).

## The main statements

The statements below are the aliases of the root module `CollatzProof/Buchi/Paper.lean` for Theorems A-D (with the
Syracuse map of Theorem B, the consequence of Theorem C for $T$, and the Presburger form of Theorem D), Theorem 6.18
and Corollary 6.19. Each is a copy of the statement of the theorem it restates, written in the same scope (the
`open ... in` line; the aliases are declared in the namespace `Collatz.Buchi.Paper`, so the names of `Collatz.Buchi`
need no prefix), and its proof is that theorem. `verify/Probe.lean` prints them with all names in full, and the
definitions they use: `T`, `padTo`, `encPair`, `RelRecognizedBy`, `GraphRecognizedBy`, `KRecognizable` (namespace
`Collatz.Buchi`), `IsReturn` and `syr` (namespace `Collatz.Buchi.AutoWFAcc`), and the structure `FMap` with the
conditions `CondA`, `CondA'`, `CondA''`, `CondB`, `CondC`, `CondAPres` and the definitions they use (namespace
`Collatz.SyncDicho`).

Conventions (Appendix A of the paper): the automata are the deterministic finite automata `DFA` of Mathlib, which read
a word (a list) from its head; `Nat.digits k n` is the base-$k$ representation of $n$ from the least significant digit,
without leading zeros, and empty for $n = 0$; so the pair word `encPair k y x` is read from the least significant
digits, the shorter representation padded with the digit $0$. In `RelRecognizedBy k R N` the relation `R y x` stands
for $y \prec x$. The type of states of an automaton is an arbitrary finite type. `f^[j]` is the $j$-th iterate of
`f`. Natural-number division rounds down, and `FMap.step` truncates negative values to $0$; these values do not occur at
active points.

```lean
theorem paper_thm_A {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n :=
  Collatz.Buchi.autoWF_all hk hN htrans hwf

open Collatz.Buchi.AutoWFAcc Collatz.Buchi in
theorem paper_thm_B {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, IsReturn D n j → R (T^[j] n) n :=
  Collatz.Buchi.AutoWFAcc.autoWF_acc hk hN htrans hwf hper hodd

open Collatz.Buchi.AutoWFAcc Collatz.Buchi in
theorem paper_thm_B_syr {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, n % 2 = 1 → 3 ≤ n → R (syr n) n :=
  Collatz.Buchi.AutoWFAcc.autoWF_syr hk hN htrans hwf

theorem paper_thm_C {σ : Type*} [Fintype σ] {k : ℕ} {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ} (hk : 2 ≤ k)
    (hM : GraphRecognizedBy k Φ M) (f : ℕ → ℕ) (F : Finset ℕ) {c : ℕ} (hc : 1 ≤ c)
    (H1 : ∀ n, n ∉ F → Φ (f n) < Φ n) (H2 : ∀ n, n ≤ c * f n) (n j : ℕ)
    (hout : ∀ i, i < j → f^[i] n ∉ F) :
    f^[j] n < k ^ Fintype.card σ * (k * (k ^ Fintype.card σ * (k * n + 1)) + 1) :=
  Collatz.Buchi.excursion_bound hk hM f F hc H1 H2 n j hout

theorem paper_thm_C_T {σ : Type*} [Fintype σ] {k : ℕ} {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ} (hk : 2 ≤ k)
    (hM : GraphRecognizedBy k Φ M) : ¬ ∀ n, 2 < n → Φ (T n) < Φ n :=
  Collatz.Buchi.lemmaB_via_general hk hM

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
theorem paper_thm_D {M : ℕ} (g : FMap M) (hn : g.NoNeutral) :
    (g.CondA ↔ g.CondB) ∧ (g.CondB ↔ g.CondC) ∧ (g.CondA ↔ g.CondA') ∧
      (g.CondA ↔ g.CondA'') :=
  Collatz.SyncDicho.FMap.sync_dicho_strong g hn

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
theorem paper_thm_D_halt {M : ℕ} (g : FMap M) (hh : g.AllHalt) :
    (g.CondA ↔ g.CondB) ∧ (g.CondB ↔ g.CondC) ∧ (g.CondA ↔ g.CondA') ∧
      (g.CondA ↔ g.CondA'') :=
  Collatz.SyncDicho.FMap.sync_dicho g hh

open Collatz.SyncDicho.FMap Collatz.SyncDicho FirstOrder FirstOrder.Language in
theorem paper_thm_D_pres {M : ℕ} (g : FMap M) (hn : g.NoNeutral) : g.CondA ↔ g.CondAPres :=
  Collatz.SyncDicho.FMap.sync_dicho_pres g hn

open Collatz.Buchi.AutoWFWindow Collatz.Buchi in
theorem paper_thm_6_18 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    (B r : ℕ) (hr : 1 ≤ r) :
    ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x :=
  Collatz.Buchi.AutoWFWindow.autoWF_window hk hN htrans hwf B r hr

open Collatz.Buchi.AutoWFWindow Collatz.Buchi in
theorem paper_cor_6_19 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (X0 : ℕ) :
    ¬ ∀ n, X0 ≤ n → R (T n) n :=
  Collatz.Buchi.AutoWFWindow.autoWF_X0_all hk hN htrans hwf X0
```

## Results of the paper and their names in Lean

Every theorem `paper_*` below is kernel-checked (see "Scope of the verification"). The statement of each is a copy of
the statement of the theorem in the last column, and its proof is that theorem applied to its arguments, so the
kernel checks that the two statements agree; they are identical up to the names of bound variables, except for Lemma
3.3, where an instance of the lattice structure on $\mathbb N$ is found through a different (definitionally equal)
path. Where a result of the paper is formalized by several Lean theorems, the suffix of the name tells them apart.
Lemmas 6.8 (b), (c) and 6.22 (b), (c) are formalized in a general form that the proofs apply: `orbit_bdd_of_hits`
derives (b) from (a), `AutoWFWindowAux.bdd_of_hits` is applied with the bound $B + 1$, and
`AutoWF2eX0.orbit_bdd_upto_of`, applied to (b), is the same theorem for 6.8 (c) and 6.22 (c).

| Paper | Content | Lean (namespace `Collatz.Buchi.Paper`) | Theorem restated |
|---|---|---|---|
| **Introduction: Theorems A to D** | | | |
| Theorem A | no automatic well-founded descent for $T$ in any base $k \ge 2$ (Theorem 5.16) | `paper_thm_A` | `Collatz.Buchi.autoWF_all` |
| Theorem B | returns to residue classes: no automatic well-founded descent of the return maps $T_D$ (Theorem 6.4) | `paper_thm_B` | `Collatz.Buchi.AutoWFAcc.autoWF_acc` |
| Theorem B | the Syracuse map (Corollary 6.5) | `paper_thm_B_syr` | `Collatz.Buchi.AutoWFAcc.autoWF_syr` |
| Theorem C | synchronized rankings bound excursions (Theorem 3.4) | `paper_thm_C` | `Collatz.Buchi.excursion_bound` |
| Theorem C | no synchronized ranking for $T$ (Corollary 3.5) | `paper_thm_C_T` | `Collatz.Buchi.lemmaB_via_general` |
| Theorem D | the dichotomy, maps without neutral cycle (Theorem 4.3) | `paper_thm_D` | `Collatz.SyncDicho.FMap.sync_dicho_strong` |
| Theorem D | the dichotomy, maps that halt at every positive integer (Theorem 4.3) | `paper_thm_D_halt` | `Collatz.SyncDicho.FMap.sync_dicho` |
| Theorem D | Presburger-definable rankings: (a) holds iff a ranking with Presburger-definable graph exists (Corollary 4.9 (ii)) | `paper_thm_D_pres` | `Collatz.SyncDicho.FMap.sync_dicho_pres` |
| **Section 2: preliminaries** | | | |
| Lemma 2.2 | from digits to values | `paper_lem_2_2` | `Collatz.Buchi.lt_of_len_le` |
| Lemma 2.3 | pumping inside a region, with $\lvert V_1V_2V_3\rvert = N$ | `paper_lem_2_3` | `Collatz.Buchi.AutoWF2e.pump_region_len` |
| Lemma 2.3 | pumping inside a region, without the length equation | `paper_lem_2_3_weak` | `Collatz.Buchi.pump_region` |
| Lemma 2.4 | pumping the padded part | `paper_lem_2_4` | `Collatz.Buchi.pump_pad` |
| Lemma 2.5 | pumping with an explicit recurrence | `paper_lem_2_5` | `Collatz.Buchi.AutoWF.pump_pad_val` |
| Lemma 2.6 | a finite lower set bounds the digits below it | `paper_lem_2_6` | `Collatz.Buchi.AutoWF.len_le_of_rel_fin` |
| Lemma 2.6 | the same, when every lower set is finite | `paper_lem_2_6_allFin` | `Collatz.Buchi.len_lt_of_rel` |
| Lemma 2.7 (a) | elementary facts on $T$: lower bound for iterates | `paper_lem_2_7_a` | `Collatz.Buchi.AutoWF.le_two_pow_T_iter` |
| Lemma 2.7 (c) | elementary facts on $T$: iterates of small numbers stay small | `paper_lem_2_7_c` | `Collatz.Buchi.AutoWF2e.iter_small` |
| Lemma 2.7 (d) | elementary facts on $T$: iterates of $\lambda 2^m - 1$ | `paper_lem_2_7_d` | `Collatz.Buchi.AutoWF.T_iter_mersenne_mul` |
| Lemma 2.7 (d) | the case $\lambda = 1$ | `paper_lem_2_7_d_one` | `Collatz.Buchi.T_iter_mersenne` |
| Lemma 2.7 (d) | the case $\lambda = 1$, lower bound | `paper_lem_2_7_d_ge` | `Collatz.Buchi.two_pow_le_T_iter` |
| Lemma 2.7 (e) | elementary facts on $T$: powers of $3$ | `paper_lem_2_7_e` | `Collatz.Buchi.exists_three_pow_gt` |
| Lemma 2.8 | Terras translation | `paper_lem_2_8` | `Collatz.Buchi.AutoWF.T_iter_add` |
| Lemma 2.9 (a) | chains of descents | `paper_lem_2_9_a` | `Collatz.Buchi.AutoWF.rel_iter_chain` |
| Lemma 2.9 (b) | chains of descents along $2^m - 1$ | `paper_lem_2_9_b` | `Collatz.Buchi.rel_iter_mersenne` |
| Lemma 2.10 (a) | $2$-adic covering: the sums $g_s$ | `paper_lem_2_10_a` | `Collatz.Buchi.AutoWF.gs_add` |
| Lemma 2.10 (a) | $2$-adic covering: lower bound | `paper_lem_2_10_a_ge` | `Collatz.Buchi.AutoWF.le_gs` |
| Lemma 2.10 (b) | $2$-adic covering: powers of $2$ | `paper_lem_2_10_b` | `Collatz.Buchi.AutoWF.gs_two_pow` |
| Lemma 2.10 (c) | $2$-adic covering | `paper_lem_2_10_c` | `Collatz.Buchi.AutoWF.cover` |
| **Section 3: synchronized rankings bound excursions** | | | |
| Lemma 3.1 | upper digit bound | `paper_lem_3_1` | `Collatz.Buchi.len_phi_le` |
| Lemma 3.1 | upper bound on values | `paper_lem_3_1_val` | `Collatz.Buchi.phi_lt` |
| Lemma 3.2 (a) | lower digit bound | `paper_lem_3_2_a` | `Collatz.Buchi.len_le_len_phi` |
| Lemma 3.2 (b) | finite fibres force growth | `paper_lem_3_2_b` | `Collatz.Buchi.tendsto_of_fibers` |
| Lemma 3.2 (b) | lower bound on values | `paper_lem_3_2_b_val` | `Collatz.Buchi.lt_phi` |
| Lemma 3.3 | finite fibres | `paper_lem_3_3` | `Collatz.Buchi.le_pow_rank` |
| Theorem 3.4 | synchronized rankings bound excursions | `paper_thm_3_4` | `Collatz.Buchi.excursion_bound` |
| Corollary 3.5 | no synchronized ranking for $T$ | `paper_cor_3_5` | `Collatz.Buchi.lemmaB_via_general` |
| Corollary 3.5 | the same, direct proof | `paper_cor_3_5_direct` | `Collatz.Buchi.lemmaB` |
| Corollary 3.5 | the same, with the automaton existentially quantified | `paper_cor_3_5_exists` | `Collatz.Buchi.lemmaB_recognizable` |
| Lemma 3.6 (a) | the identity is synchronized (two-state automaton `eqDFA`) | `paper_lem_3_6_a` | `Collatz.Buchi.id_graphRecognized` |
| Lemma 3.6 (b) | the order $<$ is automatic (two-state automaton `ltDFA`) | `paper_lem_3_6_b` | `Collatz.Buchi.lt_relRecognized` |
| Theorem 3.7 | the order form | `paper_thm_3_7` | `Collatz.Buchi.lemmaB_order` |
| Corollary 3.8 (b) | two special cases | `paper_cor_3_8_b` | `Collatz.Buchi.lemmaB_via_order` |
| **Section 4: a dichotomy for synchronized rankings of generalized Collatz maps** | | | |
| Theorem 4.3 | the dichotomy, maps without neutral cycle | `paper_thm_4_3` | `Collatz.SyncDicho.FMap.sync_dicho_strong` |
| Theorem 4.3 | the dichotomy, maps that halt at every positive integer | `paper_thm_4_3_halt` | `Collatz.SyncDicho.FMap.sync_dicho` |
| Proposition 4.4 (i) | halting at every positive integer excludes neutral cycles | `paper_prop_4_4_i` | `Collatz.SyncDicho.FMap.noNeutral_of_allHalt` |
| Proposition 4.4 (ii) | divisors at least $2$ exclude neutral cycles | `paper_prop_4_4_ii` | `Collatz.SyncDicho.FMap.noNeutral_of_two_le_d` |
| Proposition 4.5 | a neutral cycle excludes every ranking function | `paper_prop_4_5` | `Collatz.SyncDicho.FMap.norank_of_neutral` |
| Lemma 4.6 | the step on active points | `paper_lem_4_6` | `Collatz.SyncDicho.FMap.step_spec` |
| Lemma 4.6 | a step follows an edge of the graph | `paper_lem_4_6_edge` | `Collatz.SyncDicho.FMap.edge_of_step` |
| Lemma 4.7 (i) | cylinders | `paper_lem_4_7_i` | `Collatz.SyncDicho.FMap.cyl` |
| Lemma 4.7 (i) | positivity of the iterates | `paper_lem_4_7_i_pos` | `Collatz.SyncDicho.FMap.follow_pos` |
| Lemma 4.7 (i) | activity of the iterates | `paper_lem_4_7_i_active` | `Collatz.SyncDicho.FMap.follow_active` |
| Lemma 4.7 (ii) | differences along a walk | `paper_lem_4_7_ii` | `Collatz.SyncDicho.FMap.follow_diff` |
| Proposition 4.8 | (a) implies (b) | `paper_prop_4_8` | `Collatz.SyncDicho.FMap.condA_to_condB` |
| Corollary 4.9 (i) | Presburger rankings: a ranking with Presburger-definable graph implies (b) | `paper_cor_4_9_i` | `Collatz.SyncDicho.FMap.condAPres_to_condB` |
| Corollary 4.9 (ii) | Presburger rankings: without neutral cycle, (a) iff a ranking with Presburger-definable graph exists | `paper_cor_4_9_ii` | `Collatz.SyncDicho.FMap.sync_dicho_pres` |
| Corollary 4.9 (ii) | class-wise affine rankings are Presburger-definable | `paper_cor_4_9_ii_affine` | `Collatz.SyncDicho.FMap.condA''_to_condAPres` |
| Corollary 4.10 | all maps of the family: (a), (a'), (a'') and the Presburger form each iff no expanding and no neutral cycle | `paper_cor_4_10` | `Collatz.SyncDicho.FMap.dicho_all` |
| Proposition 4.11 | (b) implies (c) | `paper_prop_4_11` | `Collatz.SyncDicho.FMap.condB_to_condC` |
| Lemma 4.12 | the potential | `paper_lem_4_12` | `Collatz.SyncDicho.FMap.potential` |
| Proposition 4.13 | (c) implies (a'') | `paper_prop_4_13` | `Collatz.SyncDicho.FMap.condC_to_condA''` |
| Lemma 4.14 | class-wise affine functions are synchronized | `paper_lem_4_14` | `Collatz.SyncDicho.classAffine_recognizable` |
| **Section 5: no automatic well-founded descent in any base** | | | |
| Theorem 5.1 | bases $2^e$ | `paper_thm_5_1` | `autoWF_pow2` |
| Lemma 5.3 (a) | the identity for the numerator | `paper_lem_5_3_a` | `Collatz.Buchi.Drift2.identity` |
| Lemma 5.3 (b) | the sum $S$: recurrence | `paper_lem_5_3_b` | `Collatz.Buchi.Drift2.S_succ` |
| Lemma 5.3 (b) | the sum $S$: upper bound | `paper_lem_5_3_b_le` | `Collatz.Buchi.Drift2.S_le` |
| Lemma 5.3 (b) | the sum $S$: vanishing | `paper_lem_5_3_b_zero` | `Collatz.Buchi.Drift2.S_eq_zero` |
| Lemma 5.3 (b) | the sum $S$ modulo $3$ | `paper_lem_5_3_b_mod3` | `Collatz.Buchi.Drift2.S_mod_three` |
| Lemma 5.3 (c) | the numerator at $a = 0$ | `paper_lem_5_3_c` | `Collatz.Buchi.Drift2.num_zero_left` |
| Lemma 5.3 (c) | the count $q$ at $a = 0$ | `paper_lem_5_3_c_q` | `Collatz.Buchi.Drift2.q_zero_left` |
| Lemma 5.3 (d) | additivity of the numerator | `paper_lem_5_3_d` | `Collatz.Buchi.Drift2.num_add` |
| Lemma 5.3 (d) | additivity of $q$ | `paper_lem_5_3_d_q` | `Collatz.Buchi.Drift2.q_add` |
| Lemma 5.3 (d) | monotonicity of $q$ | `paper_lem_5_3_d_mono` | `Collatz.Buchi.Drift2.q_mono` |
| Theorem 5.4 | no bounded upward drift | `paper_thm_5_4` | `Collatz.Buchi.Drift2.no_bounded_upward_drift` |
| Lemma 5.5 (a) | the shadow | `paper_lem_5_5_a` | `Collatz.Buchi.Drift2.shadow` |
| Lemma 5.5 (b) | parities agree | `paper_lem_5_5_b` | `Collatz.Buchi.Drift2.odd_agree` |
| Lemma 5.5 (b) | the counts agree | `paper_lem_5_5_b_q` | `Collatz.Buchi.Drift2.q_agree` |
| Lemma 5.5 (c) | scaling the step | `paper_lem_5_5_c` | `Collatz.Buchi.Drift2.step_mul` |
| Lemma 5.5 (c) | scaling the numerator | `paper_lem_5_5_c_num` | `Collatz.Buchi.Drift2.num_mul` |
| Lemma 5.5 (c) | scaling $q$ | `paper_lem_5_5_c_q` | `Collatz.Buchi.Drift2.q_mul` |
| Lemma 5.5 (c) | the numerator is a natural number | `paper_lem_5_5_c_nat` | `Collatz.Buchi.Drift2.num_nat` |
| Lemma 5.6 | pumping the top digits | `paper_lem_5_6` | `Collatz.Buchi.AutoWF2e.pump_top_val` |
| Lemma 5.7 | the family bound | `paper_lem_5_7` | `Collatz.Buchi.AutoWF2e.family_bound` |
| Lemma 5.8 | the key lemma | `paper_lem_5_8` | `Collatz.Buchi.AutoWF2e.key` |
| Lemma 5.9 | long orbits | `paper_lem_5_9` | `Collatz.Buchi.AutoWF2e.long_orbit` |
| Lemma 5.10 (a) | orbits hit $\{1,2\}$ | `paper_lem_5_10_a` | `Collatz.Buchi.AutoWF2e.orbit_hits` |
| Lemma 5.10 (b) | orbits are bounded | `paper_lem_5_10_b` | `Collatz.Buchi.AutoWF2e.orbit_bdd` |
| Lemma 5.10 (c) | orbits are bounded uniformly up to a bound | `paper_lem_5_10_c` | `Collatz.Buchi.AutoWF2e.orbit_bdd_upto` |
| Lemma 5.11 | the excursion step | `paper_lem_5_11` | `Collatz.Buchi.AutoWF2e.exc_step` |
| Theorem 5.12 | odd bases | `paper_thm_5_12` | `Collatz.Buchi.autoWF_odd` |
| Lemma 5.13 | finite lower sets bound excursions | `paper_lem_5_13` | `Collatz.Buchi.AutoWFEven.exc_of_fin` |
| Lemma 5.14 | families in even bases | `paper_lem_5_14` | `Collatz.Buchi.AutoWFEven.family_even` |
| Theorem 5.15 | even bases that are not powers of $2$ | `paper_thm_5_15` | `Collatz.Buchi.autoWF_even` |
| Theorem 5.16 | no automatic well-founded descent in any base | `paper_thm_5_16` | `Collatz.Buchi.autoWF_all` |
| **Section 6.1: return maps and the Syracuse map** | | | |
| Lemma 6.2 (a) | returns: one step outside $D$ | `paper_lem_6_2_a` | `Collatz.Buchi.AutoWFAccAux.two_mul_T_of_notD` |
| Lemma 6.2 (a) | returns: iterates outside $D$ | `paper_lem_6_2_a_iter` | `Collatz.Buchi.AutoWFAccAux.iter_le_of_notD` |
| Lemma 6.2 (b) | returns: $T(n) \le 2n + 1$ | `paper_lem_6_2_b` | `Collatz.Buchi.AutoWFAccAux.T_le_two_mul_add_one` |
| Lemma 6.2 (b) | returns: iterates after a return | `paper_lem_6_2_b_after` | `Collatz.Buchi.AutoWFAccAux.iter_le_after` |
| Lemma 6.2 (b) | returns: bound from a gap | `paper_lem_6_2_b_gap` | `Collatz.Buchi.AutoWFAccAux.bound_from_gap` |
| Lemma 6.2 (c) | returns: the orbit enters $D$ | `paper_lem_6_2_c` | `Collatz.Buchi.AutoWFAccAux.exists_D` |
| Lemma 6.2 (c) | returns: a return time exists | `paper_lem_6_2_c_return` | `Collatz.Buchi.AutoWFAccAux.exists_return` |
| Lemma 6.2 (c) | returns: the return time is unique | `paper_lem_6_2_c_unique` | `Collatz.Buchi.AutoWFAccAux.isRet_unique` |
| Lemma 6.2 (d) | returns: the last visit to $D$ | `paper_lem_6_2_d` | `Collatz.Buchi.AutoWFAccAux.lastD` |
| Lemma 6.3 | the Syracuse map is a return map | `paper_lem_6_3` | `Collatz.Buchi.AutoWFAccAux.syr_isRet` |
| Theorem 6.4 | returns to residue classes | `paper_thm_6_4` | `Collatz.Buchi.AutoWFAcc.autoWF_acc` |
| Theorem 6.4 | returns to residue classes, bases $2^e$ | `paper_thm_6_4_pow2` | `Collatz.Buchi.AutoWFAcc.autoWF_acc_pow2` |
| Theorem 6.4 | returns to residue classes, odd bases | `paper_thm_6_4_odd` | `Collatz.Buchi.AutoWFAcc.autoWF_acc_odd` |
| Corollary 6.5 | the Syracuse map | `paper_cor_6_5` | `Collatz.Buchi.AutoWFAcc.autoWF_syr` |
| Lemma 6.6 | restriction to $D \times D$ | `paper_lem_6_6` | `Collatz.Buchi.AutoWFAccAux.restrict_recognized` |
| Lemma 6.7 | chains of returns | `paper_lem_6_7` | `Collatz.Buchi.AutoWFAccAux.chain` |
| Lemma 6.7 | chains of returns, second statement | `paper_lem_6_7_later` | `Collatz.Buchi.AutoWFAccAux.chain'` |
| Lemma 6.8 (a) | orbits hit $\{1,2\}$ | `paper_lem_6_8_a` | `Collatz.Buchi.AutoWFAccAux.orbit_hits` |
| Lemma 6.8 (b) | orbits are bounded (from (a)) | `paper_lem_6_8_b` | `Collatz.Buchi.AutoWFAccAux.orbit_bdd_of_hits` |
| Lemma 6.8 (c) | orbits are bounded uniformly up to a bound (general form, applied to (b)) | `paper_lem_6_8_c` | `Collatz.Buchi.AutoWF2eX0.orbit_bdd_upto_of` |
| Lemma 6.9 | from returns to all points | `paper_lem_6_9` | `Collatz.Buchi.AutoWFAccAux.excT` |
| Lemma 6.10 (a) | the key lemma for returns | `paper_lem_6_10_a` | `Collatz.Buchi.AutoWFAccAux.key_acc` |
| Lemma 6.10 (b) | long orbits for returns | `paper_lem_6_10_b` | `Collatz.Buchi.AutoWFAccAux.long_orbit_acc` |
| Lemma 6.11 | the excursion step for returns | `paper_lem_6_11` | `Collatz.Buchi.AutoWFAccAux.exc_step_acc` |
| Lemma 6.12 | bases $2^e$ | `paper_lem_6_12` | `Collatz.Buchi.AutoWFAccAux.core_pow2` |
| Lemma 6.13 | finite lower sets bound excursions | `paper_lem_6_13` | `Collatz.Buchi.AutoWFAccAux.exc_of_fin_acc` |
| Lemma 6.14 | all lower sets finite | `paper_lem_6_14` | `Collatz.Buchi.AutoWFAccAux.contra_allfin` |
| Lemma 6.15 | odd bases | `paper_lem_6_15` | `Collatz.Buchi.AutoWFAccAux.core_odd` |
| Lemma 6.16 | even bases that are not powers of $2$ | `paper_lem_6_16` | `Collatz.Buchi.AutoWFAccAux.core_even` |
| **Section 6.2: bounded waiting rules and thresholds** | | | |
| Theorem 6.18 | bounded waiting | `paper_thm_6_18` | `Collatz.Buchi.AutoWFWindow.autoWF_window` |
| Theorem 6.18 | bounded waiting, bases $2^e$ | `paper_thm_6_18_pow2` | `Collatz.Buchi.AutoWFWindow.autoWF_window_pow2` |
| Theorem 6.18 | bounded waiting, odd bases | `paper_thm_6_18_odd` | `Collatz.Buchi.AutoWFWindow.autoWF_window_odd` |
| Corollary 6.19 | descent beyond a threshold | `paper_cor_6_19` | `Collatz.Buchi.AutoWFWindow.autoWF_X0_all` |
| Lemma 6.20 | climbs within $r$ steps | `paper_lem_6_20` | `Collatz.Buchi.AutoWFWindowAux.iter_succ_le` |
| Lemma 6.20 | climbs within $r$ steps, iterated | `paper_lem_6_20_r` | `Collatz.Buchi.AutoWFWindowAux.iter_le_pow` |
| Lemma 6.21 | chains of good times | `paper_lem_6_21` | `Collatz.Buchi.AutoWFWindowAux.chainW` |
| Lemma 6.22 (a) | orbits fall to $B$ or below | `paper_lem_6_22_a` | `Collatz.Buchi.AutoWFWindowAux.orbit_hitsW` |
| Lemma 6.22 (b) | orbits are bounded (general form, applied with $B + 1$) | `paper_lem_6_22_b` | `Collatz.Buchi.AutoWFWindowAux.bdd_of_hits` |
| Lemma 6.22 (c) | orbits are bounded uniformly up to a bound (general form; same Lean theorem as Lemma 6.8 (c)) | `paper_lem_6_22_c` | `Collatz.Buchi.AutoWF2eX0.orbit_bdd_upto_of` |
| Lemma 6.23 | from good times to all points | `paper_lem_6_23` | `Collatz.Buchi.AutoWFWindowAux.excW` |
| Lemma 6.24 (a) | the key lemma for bounded waiting | `paper_lem_6_24_a` | `Collatz.Buchi.AutoWFWindowAux.key_W` |
| Lemma 6.24 (b) | long orbits for bounded waiting | `paper_lem_6_24_b` | `Collatz.Buchi.AutoWFWindowAux.long_orbit_W` |
| Lemma 6.25 | the excursion step for bounded waiting | `paper_lem_6_25` | `Collatz.Buchi.AutoWFWindowAux.exc_step_W` |
| Lemma 6.26 | bases $2^e$ | `paper_lem_6_26` | `Collatz.Buchi.AutoWFWindowAux.core_pow2_W` |
| Lemma 6.27 | finite lower sets bound excursions | `paper_lem_6_27` | `Collatz.Buchi.AutoWFWindowAux.exc_of_fin_W` |
| Lemma 6.28 | all lower sets finite | `paper_lem_6_28` | `Collatz.Buchi.AutoWFWindowAux.contra_allfin_W` |
| Lemma 6.29 | odd bases | `paper_lem_6_29` | `Collatz.Buchi.AutoWFWindowAux.core_odd_W` |
| Lemma 6.30 | even bases that are not powers of $2$ | `paper_lem_6_30` | `Collatz.Buchi.AutoWFWindowAux.core_even_W` |

### Results without a theorem `paper_*`

- **Definitions 2.1, 4.1, 4.2, 5.2 and 6.1** are Lean definitions (`RelRecognizedBy` and `GraphRecognizedBy`; `Branch`,
  `FMap` and the definitions of its graph; `Drift2.step`, `Drift2.num`, `Drift2.odd`, `Drift2.q`, `Drift2.S`;
  `AutoWFAcc.IsReturn`). **Definition 6.17** (descent within $r$ steps) is not a Lean definition: it is the hypothesis
  of the theorems of Section 6.2. **Definition 6.31** (Section 6.3) is not formalized.
- **Lemma 2.7 (b)** is a step of the proof of `Collatz.Buchi.AutoWF2e.exc_step` without a name of its own; the
  consequence in **Lemma 2.7 (c)** and the bound on values in **Lemma 2.6** are steps of the proofs that use these
  lemmas; the finiteness of the fibres in **Lemma 3.3** is a step of the proof of `Collatz.Buchi.excursion_bound`.
- **Corollary 3.8 (a)** is derived in one line from Theorem 3.7 and Lemma 3.6 (a); the same derivation is a step of
  the proofs of `Collatz.Buchi.autoWF_odd` and `Collatz.Buchi.autoWF_even`.
- **Section 6.3** (Definition 6.31, Proposition 6.32 and Lemmas 6.33-6.37, comparators aligned at the leading digit)
  consists of written proofs that are not formalized.
- **Section 7**: Propositions 7.1-7.3 are established by the Walnut computations in `computations/` together with
  written arguments (see "Computations"); Proposition 7.4 is a written proof. None of them is formalized in Lean.
- **Remarks without numbers** are written arguments.
- **Auxiliary lemmas** that the formal status lines of the paper name besides the main Lean theorem of a result (for
  example `T_add_two_pow`, `ofDigits_pump`, the steps of Theorem 5.4, `autoWF_odd_or_pow2`, `acc_all`, `syr_desc`,
  `window_core`, and the lemmas of `SyncDicho.lean` named with Lemma 4.12) have no alias; they are in the import
  closure of the root module and are kernel-checked as well.

## Scope of the verification

The verification classes are those of Table 2 in Section 10 of the paper.

| Verification class | Meaning | Results |
|---|---|---|
| kernel-checked | a theorem of the Lean formalization; it uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no project-specific axioms or unproved hypotheses, and every declaration in the import closure of the root module, including the declarations of the Mathlib modules that it imports, has been replayed in the kernel by `leanchecker --fresh`; or, where the formal status line says so, a step in the proof of such a theorem | Theorems A-D; all numbered results of Sections 2-6 except Corollary 3.8 (a) and those of Section 6.3 |
| derived from kernel-checked results | a written argument of a few lines that combines kernel-checked theorems | Corollary 3.8 (a) |
| computation | a computation with a published tool (Walnut) on finite automata; it proves the stated property for all natural numbers, relying on the correctness of the tool | the descents and the auxiliary properties in Propositions 7.1, 7.2 and 7.3 |
| written proof | a complete written proof that is not a Lean theorem | Proposition 6.32 and the lemmas of Section 6.3; Proposition 7.4; well-foundedness, automaticity and the closed formulas in Propositions 7.1, 7.2 and 7.3; the remarks without numbers |
| open | not settled | the questions of Section 9 |

The root module `CollatzProof.Buchi.Paper` imports every file of `CollatzProof/Buchi` (through `All.lean`), so the
kernel re-check of the root module covers every declaration of the formalization.

### Checked by the Lean kernel

Every theorem `paper_*` of the table above, and everything they depend on. There is no `sorry`, no `admit`, no `axiom`
declaration and no `native_decide` in the sources of this repository, and no result from the literature is assumed as
a hypothesis. The statements of Theorems B and D, of Theorem 6.18 and of Corollaries 6.5, 6.19, 4.9 and 4.10 and of Proposition 4.5 were fixed in a
file before their proofs were written; the statements in the final files (for Theorem D also the definitions) agree
character for character with the fixed ones (comments aside). This describes how the formalization was made; the files
with the fixed statements are not part of this release.

### Reproduction from a clean copy

On 2026-12-21 the files of this repository alone (revision r2), copied to an empty directory, were checked as
follows; the logs are in `verify/logs/`. The run used the files of this revision as published, except the six logs
in `verify/logs/` and their entries in `MANIFEST.sha256`, which were added after the run.

- `sha256sum -c MANIFEST.sha256`, with the manifest of that copy (the published `MANIFEST.sha256` without the entries
  for the six logs): all 29 files matched, before the runs and again after them (the log is of the second check).
- `lake exe cache get && lake build` (Lean v4.34.1, Mathlib v4.34.1; Mathlib cloned from GitHub at the commit in
  `lake-manifest.json`, its compiled files from the Mathlib cache, which was already present on the machine, so none
  was downloaded): `Build completed successfully (1963 jobs)`, with no error. The 62 warnings are all deprecation
  warnings for names of lemmas (`if_pos`, `if_neg`, `Finset.card_univ_diff`, `Set.mem_setOf_eq`) in `AutoWF2e.lean`
  and `SyncDicho.lean`.
- `lake env lean verify/Probe.lean` and `python3 verify/check_axioms.py`: 142 reports of `#print axioms`, no error;
  119 theorems use `[propext, Classical.choice, Quot.sound]`, 18 use `[propext, Quot.sound]`, 3 use `[propext]` and 2
  use no axiom; `ALL OK`.
- `lake env lean verify/Closure.lean`: 15 modules, 1363 declared constants, 21341 reachable constants, axioms
  `Classical.choice`, `Quot.sound` and `propext` only.
- `lake env leanchecker --fresh CollatzProof.Buchi.Paper`: accepted (exit status 0, no message), single-threaded.
  The root module imports all files, so every declaration in its import closure, which contains all files of this
  repository and the Mathlib modules they import, was replayed in the kernel.

### Verification logs

The directory `verify/logs/` contains the logs of the runs in a clean copy of this repository (the files of this
repository alone, copied to an empty directory): `lake-build.log`, the output of `lake exe cache get && lake build`;
`probe.txt`, the output of `lake env lean verify/Probe.lean`; `check_axioms.txt`, the output of
`python3 verify/check_axioms.py` on that output; `closure.txt`, the output of `lake env lean verify/Closure.lean`;
`leanchecker.log`, the output of `lake env leanchecker --fresh CollatzProof.Buchi.Paper`; and `manifest-check.txt`, the
output of `sha256sum -c MANIFEST.sha256` in the clean copy. The header line of each log records the command and the
time. The logs were added after these runs, and `MANIFEST.sha256` was then rewritten to include them.
Lean is not run in continuous integration; these logs record the runs instead, and anyone can repeat them with the
commands in "Building and checking".

### Axioms

`#print axioms` in `verify/Probe.lean` reports, for every theorem `paper_*`, the axioms `propext`,
`Classical.choice` and `Quot.sound` or a subset of them (`verify/logs/probe.txt`: 119 theorems with all three, 18 with
`propext` and `Quot.sound`, 3 with `propext` only, 2 with none). The script `verify/check_axioms.py` (Python 3, standard
library only) checks this mechanically on the output of `verify/Probe.lean`: it finds the theorems `paper_*` by
scanning `CollatzProof/Buchi/Paper*.lean` (142 theorems), and it requires, for each of them, exactly one report
of `#print axioms` whose axioms are among `propext`, `Classical.choice` and `Quot.sound` (so `sorryAx` or any other
axiom fails the check), and no error message of Lean. `python3 verify/check_axioms.py --self-test` runs the script on
synthetic outputs, good and bad. Beyond the theorems `paper_*`, `verify/Closure.lean` counts the constants declared in
the modules `CollatzProof.Buchi.*`, traverses every constant reachable from them, including those of Mathlib and of
the Lean core, and prints the axioms met on the way; it reports 15 modules, 1363 declared constants, 21341 reachable
constants and the axioms `Classical.choice`, `Quot.sound` and `propext` only (`verify/logs/closure.txt`).

### What rests on the paper, on computation or on reading

- **Section 6.3** (Theorem A for comparators aligned at the leading digit, Proposition 6.32, with Lemmas 6.33-6.37)
  is a written proof; it is not formalized.
- **Corollary 3.8 (a)** is a written argument of one line from kernel-checked results.
- **Section 7.** The descents and the auxiliary properties of Propositions 7.1-7.3 rely on the correctness of Walnut;
  well-foundedness, automaticity and the closed formulas in these propositions, and Proposition 7.4, rest on written
  proofs.
- **The meaning of the statements.** A kernel check guarantees that the Lean statements follow from the Lean
  definitions. That the Lean statements and definitions say what the paper says rests on reading them (Appendix A of
  the paper and `verify/Probe.lean`); the encoding of numbers by words (Definition 2.1) and the conventions on $0$ and
  on the domain of the maps are the points where a mismatch is most likely.

### Review status

The work has not been refereed and has not yet been reviewed by independent human experts; no human mathematician has
reviewed the proofs. Formal verification does not replace independent review of the exposition or of the
correspondence between the informal and formal statements.

## Repository layout

| Path | Content |
|---|---|
| `CollatzProof/Buchi/LemmaB.lean` | Pair words (`padTo`, `encPair`), synchronized functions (`GraphRecognizedBy`, `KRecognizable`), the map `T`, linear bounds on numbers of digits, pumping, and the absence of a synchronized ranking for `T` proved directly (Corollary 3.5, `lemmaB`). |
| `CollatzProof/Buchi/NonVacuous.lean` | The graph of the identity is synchronized (Lemma 3.6 (a), `eqDFA`). |
| `CollatzProof/Buchi/Order.lean` | Automatic relations (`RelRecognizedBy`), the order $<$ (Lemma 3.6 (b), `ltDFA`), and the order form (Theorem 3.7, Corollary 3.8 (b)). |
| `CollatzProof/Buchi/General.lean` | Synchronized rankings bound excursions (Lemmas 3.1-3.3, Theorem 3.4 = Theorem C, Corollary 3.5). |
| `CollatzProof/Buchi/AutoWFOdd.lean` | Tools for every base (Section 2.4) and odd bases (Theorem 5.12). |
| `CollatzProof/Buchi/AutoWF2e.lean` | The numerator identity and the absence of bounded upward drift (Definition 5.2, Lemma 5.3, Theorem 5.4, Lemma 5.5), and bases $2^e$ (Lemmas 5.6-5.11, Theorem 5.1). |
| `CollatzProof/Buchi/AutoWFEven.lean` | Even bases that are not powers of 2 (Lemmas 5.13 and 5.14, Theorem 5.15) and all bases (Theorem 5.16 = Theorem A). |
| `CollatzProof/Buchi/AutoWF2eX0.lean` | Bounds on orbits used in Section 6 (`orbit_bdd_upto_of`), and the form of Theorem 5.1 with a threshold. |
| `CollatzProof/Buchi/SyncDicho.lean` | The family of maps modulo $M$, its graph and the dichotomy (Section 4: Definitions 4.1 and 4.2, Theorem 4.3 = Theorem D, Proposition 4.4, Lemmas 4.6, 4.7, 4.12, 4.14, Propositions 4.8, 4.11, 4.13). |
| `CollatzProof/Buchi/SyncDichoPres.lean` | Presburger rankings (Corollary 4.9). |
| `CollatzProof/Buchi/SyncDichoNeutral.lean` | Neutral cycles exclude every ranking function (Proposition 4.5); the criterion for all maps of the family (Corollary 4.10). |
| `CollatzProof/Buchi/AutoWFAcc.lean` | Return maps and the Syracuse map (Section 6.1: Definition 6.1, Lemmas 6.2-6.16, Theorem 6.4 = Theorem B, Corollary 6.5). |
| `CollatzProof/Buchi/AutoWFWindow.lean` | Bounded waiting rules and thresholds (Section 6.2: Lemmas 6.20-6.30, Theorem 6.18, Corollary 6.19). |
| `CollatzProof/Buchi/All.lean` | Imports all files above. |
| `CollatzProof/Buchi/Paper.lean` | The root module: the results of the paper under their numbers (142 theorems `paper_*`). |
| `verify/Probe.lean` | Prints the main statements and the definitions they use, and the statement and the axioms of every theorem `paper_*` (not part of any library). |
| `verify/Closure.lean` | Counts the constants declared in `CollatzProof/Buchi`, traverses all constants reachable from them and prints the axioms met (not part of any library). |
| `verify/check_axioms.py` | Checks the output of `verify/Probe.lean`: every theorem `paper_*` depends on `propext`, `Classical.choice` and `Quot.sound` at most (Python 3, standard library only). |
| `verify/logs/` | The logs of `verify/Probe.lean`, of the axiom check and of `verify/Closure.lean`, and later those of the run in a clean copy (see "Verification logs"). |
| `computations/walnut_maps_f_h.txt`, `computations/walnut_map_g.txt` | The Walnut scripts of Section 7 (Propositions 7.1 and 7.3, and Proposition 7.2). |
| `computations/logs/` | The output of Walnut for each script. |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Lake project (Lean v4.34.1, Mathlib v4.34.1). |
| `MANIFEST.sha256` | SHA-256 of every file in this repository except itself. |
| `README.md`, `LICENSE`, `NOTICE` | This file; the Apache License, Version 2.0; the copyright and third-party notice. |

The file and namespace names (`Buchi`, `LemmaB`, `AutoWF`, `AutoWF2e`, `AutoWFAcc`, `Drift2`, `SyncDicho`, ...) are
labels of the source repository: `Buchi` refers to automatic relations (after Buchi's theorem), `AutoWF` to automatic
well-founded relations, `2e` to the bases $2^e$, `Acc` to return maps, and `SyncDicho` to the dichotomy for
synchronized rankings.

## Building and checking

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain in `lean-toolchain`, Lean v4.34.1, is
installed automatically) and `git`. In the root directory of a clone of this repository:

```sh
sha256sum -c MANIFEST.sha256      # optional: compare every file with its SHA-256 in the manifest
lake exe cache get                # Mathlib v4.34.1 and its build cache
lake build                        # builds all modules of CollatzProof/Buchi
lake env lean verify/Probe.lean > probe.txt   # statements, definitions and axioms
python3 verify/check_axioms.py probe.txt      # every theorem paper_* uses the three standard axioms at most
lake env lean verify/Closure.lean             # constants of CollatzProof/Buchi and all axioms they reach
lake env leanchecker --fresh CollatzProof.Buchi.Paper   # re-check every declaration in the kernel
```

`verify/check_axioms.py` prints `ALL OK` and exits with status 0 if the check passes. `leanchecker --fresh` replays,
single-threaded and without the compiled files, every declaration in the import closure of the root module
`CollatzProof.Buchi.Paper`, which contains all files of `CollatzProof/Buchi` and the Mathlib modules that they import.

## Computations (Section 7)

The examples of Section 7 (Propositions 7.1-7.3) were decided with the theorem prover Walnut, from the main branch of
https://github.com/Walnut-Theorem-Prover/Walnut at commit `c3343cd54d75` (the program reports itself as version
8.0-alpha), run with OpenJDK 17. Walnut is not part of this repository and is not fetched by it. Each script reads base-2
representations from the most significant digit; it defines the maps, relations and auxiliary functions (`reg`,
`def`) and decides sentences of Walnut's logic about them (`eval`). The names of the `eval` sentences are those cited in the
paper.

| Script | Paper | Results, in the order of the `eval` commands |
|---|---|---|
| `computations/walnut_maps_f_h.txt` | Proposition 7.1 (the map $f$, and $T$ along $\prec_f$) and Proposition 7.3 (the map $h$) | TRUE x9 (`pbfun`, `pbtot`, `pb_ex`, `ffun`, `ftot`, `f_ex`, `ordf_irr`, `ordf_trans`, `fdesc`), FALSE (`fdesc_lt`), FALSE (`Tdesc_ordf`), TRUE x5 (`hfun`, `htot`, `phihfun`, `phihinj`, `hdesc`), FALSE (`hdesc_lt`), TRUE (`hstep_bdd`) |
| `computations/walnut_map_g.txt` | Proposition 7.2 (the map $g$) | TRUE x10 (`gtotal`, `gfun`, `lvlfun`, `lvltot`, `phifun`, `phitot`, `tone_ex`, `g_ex`, `lvl_ex`, `lexdesc`), FALSE (`lexdesc_neg`) |

The descents are `fdesc`, `lexdesc` and `hdesc`. The sentences decided FALSE are expected: $f$ and $h$ do not descend
in the usual order (`fdesc_lt`, `hdesc_lt`), $T$ does not descend along $\prec_f$ (`Tdesc_ordf`), and `lexdesc_neg`
asserts a counterexample to the descent of $g$.

To run a script, build Walnut at that commit (its `build.sh` produces `target/Walnut-all.jar`) and run, from the
Walnut directory:

```sh
(cat /path/to/computations/walnut_maps_f_h.txt; printf 'exit;\n') | java -Xmx16g -jar target/Walnut-all.jar
(cat /path/to/computations/walnut_map_g.txt; printf 'exit;\n') | java -Xmx16g -jar target/Walnut-all.jar
```

Each run takes about a second. Walnut stores the definitions of a script (`reg`, `def`) in its library directories
and writes a session directory under `Session/`; a fresh copy of the Walnut directory avoids clashes with existing
definitions of the same names. The outputs of our runs are in `computations/logs/` (the header line records
the command); the lines TRUE and FALSE appear in the order of the `eval` commands.

## Versions

Lean v4.34.1 (`lean-toolchain`) and Mathlib tag v4.34.1, commit `d13f23b723b8a846827a245b89c10fc7d3f11612` (pinned by
`lake-manifest.json`). Walnut commit `c3343cd54d75` for the computations.

## License

The Lean code and the Walnut scripts in `computations/` are licensed under the Apache License, Version 2.0 (see
`LICENSE`). See `NOTICE` for the copyright and the third-party notice.

| Component | Use in this repository | Copyright | License |
|---|---|---|---|
| [Mathlib](https://github.com/leanprover-community/mathlib4), tag v4.34.1, with the Lean packages it requires (pinned in `lake-manifest.json`) | Dependency, fetched at build time by Lake; not included | The Mathlib authors (named in each file) | Apache-2.0 (Mathlib); the other packages under their own licenses |
| [Walnut](https://github.com/Walnut-Theorem-Prover/Walnut), commit `c3343cd54d75` | Runs the scripts in `computations/`; not included and not fetched | The Walnut authors | GPL-3.0 |

No file in this repository is derived from third-party code. The paper itself is not part of this repository.

## How to cite

```bibtex
@misc{nashida2026autowf,
  author    = {Hiroyuki Nashida},
  title     = {Synchronized rankings of generalized Collatz maps: a dichotomy, and a barrier for automatic well-founded orders in every base},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25465940},
  url       = {https://doi.org/10.5281/zenodo.25465940},
  note      = {Preprint, revision r2. Part IV of a series on termination certificates for Collatz-type maps}
}
```

## Attribution and the role of AI

- Generative AI contributed substantially to mathematical exploration, proof development, computational testing,
  formalization, and exposition, not only to language editing. Hiroyuki Nashida directed the AI-assisted research and
  is the author responsible for the manuscript and its claims. A mathematical research template designed by the author
  (written research and audit protocols, a ledger of claims with automated consistency checks of the manuscript,
  literature-check procedures, and verification scripts) served as the harness for the AI-assisted research and
  verification workflow, with Anthropic Claude models accessed through Claude Code; the same models were used for the
  research, including the proofs, all Lean code of this project (the Lean sources in `CollatzProof/` and `verify/`),
  the computations (the Walnut scripts and `verify/check_axioms.py`), and the paper; further instances of Claude were
  used for internal review.
- AI output is not itself proof evidence: the mathematical claims are supported by the arguments of the paper and, for
  the results marked as kernel-checked, by this formalization, whose check by the Lean kernel does not depend on how
  the code was produced. Formal verification does not replace independent review of the exposition or of the
  correspondence between the informal and formal statements, and no review by human experts has taken place yet.
- The comments were translated from Japanese. The code is identical to the checked originals: a script in the source
  repository (`check_lean_bundle.py`, in the directory of the paper) confirms that, after removing comments, every
  Lean file of `CollatzProof/Buchi` is byte-for-byte identical to its original (`verify/Probe.lean` and
  `verify/Closure.lean` exist only here), that the fixed statements (Theorems B and D, Proposition 4.5, Theorem 6.18, Corollaries 4.9,
  4.10, 6.5 and 6.19) are unchanged, and that the commands of the Walnut scripts are those of the scripts of the source
  repository, up to the names of some definitions (`reg`, `def`); the names of the `eval` sentences, which the paper
  cites, are unchanged. `verify/check_axioms.py` was written for these releases.
