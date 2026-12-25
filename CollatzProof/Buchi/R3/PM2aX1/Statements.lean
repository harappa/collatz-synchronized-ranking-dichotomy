import CollatzProof.Buchi.R3.H4.Statements
import CollatzProof.Buchi.R3.F34.Statements

/-!
# Statements of `R3/PM2aX1` for the accompanying paper: the form X1 without transitivity (for automatic relations that are only well-founded, descent on ascending segments (Seg↑$_E$) fails)

(This file has only definitions, the statements `def <name>_stmt : Prop`, and sanity checks of the statements
(`example` and short lemmas); it has no proofs of the claims.)

Source: the written proofs of the claims `PM2aX1.x11` to `PM2aX1.x16`.



Notation: `R y x` is `y ≺ x`. `T` is `Collatz.Buchi.T` (`LemmaB.lean`, `T 0 = 0`). Well-foundedness is `WellFounded R` (Mathlib;
`WellFounded.has_min` gives "every nonempty set has a minimal element"). **Neither transitivity nor irreflexivity is assumed** (well-foundedness implies irreflexivity, so
"irreflexivity is not assumed" has no content). Recognition with least-significant-digit alignment is `RelRecognizedBy` (`Order.lean`, the minimal pair word `encPair`,
the letters of the machine are `ℕ × ℕ`, the state type is a finite `Fintype`); leading-digit alignment is `TopShort.RelRecognizedTop` (`encTop`, the blank is `none`).
Lean's `DFA` has total transitions, so the questions of totality and of extending the alphabet do not arise.
Upper density 0 is `H4.UDZero` (for every `m ≥ 1`, eventually `m · #(S ∩ [0,X)) ≤ X`; the equivalence with the `limsup` form is
`H4.udzero_iff_limsup_stmt`, proved in Lean as `Paper2.r3w2_H4_udzero_iff_limsup`).

Bases: every statement here that has a base quantifies over every `k` with `2 ≤ k` ($k = 2^e$, the even bases that are not powers of 2, and all odd bases).

**Where well-foundedness is used directly**: only the minimal elements in `PM2aX1.x11` and `PM2aX1.x12E`, and (iii)⇒(i)(ii) of `PM2aX1.x16`.
`PM2aX1.x13`, `PM2aX1.x14*` (b), `PM2aX1.x15*` (c) use it through `PM2aX1.x11` and `PM2aX1.x12`(E). **Transitivity is used as a hypothesis only in `PM2aX1.x14*` (a)**.

Correspondence (claim labels → Lean names):

* `PM2aX1.x11` (least-significant-digit alignment, with $E$): `x11_stmt`. Its case $E = \emptyset$ is the statement `F34.autoWFSegUp_stmt` (`x11_empty_stmt`).
* `PM2aX1.x12` (leading-digit alignment, $E = \emptyset$): `x12_stmt` (= `F34.propTopSeg_stmt`, proved in Lean as `Paper.r3_F3_propTopSeg`).
* `PM2aX1.x12E` (leading-digit alignment, with $E$): `x12E_stmt`.
* `PM2aX1.x13`, `PM2aX1.x13up` (corollaries in density form): `x13_stmt`, `x13up_stmt` ($E^\uparrow_\prec$ is `EUp`).
* `PM2aX1.x14*` (a): `x14a_stmt`. (b): `x14b_densS_stmt`, `x14b_thmA_stmt`, `x14b_propTop_stmt`, `x14b_densSUp_stmt` (in the form of implications).
* `PM2aX1.x15*` (a): `x15a_stmt` (unconditional). (b), (d): the forms `x15b_stmt`, `x15d_stmt`, in which the reading (W2) of the prior Lean development collatz-lean is written as **our own definitions** `M1read`, `M0read`
  (that the reading agrees with `MarkedCanonicalSegment` of collatz-lean is a condition, outside Lean).
  (c): the definitions of collatz-lean are not copied, so (W) itself is outside this list. The mathematical core (no well-founded automatic relation contains $M_\uparrow$) is
  written as `x15c_core_low_stmt`, `x15c_core_top_stmt`.
* `PM2aX1.x16`: `x16_stmt` (for each base, with both least-significant-digit and leading-digit alignment: there is no well-founded automatic relation satisfying (D) ⟺ the negation of the conjecture).

**Changes of formulation from the paper (before, after, reason)**:
* Upper density 0: before (written proof) $\bar d(E) = 0$. After: `H4.UDZero E`. Reason: to use the same definition as the statement of `H4.densS` (`H4.densS_stmt`) and
  to write the implications of `PM2aX1.x14*` (b) without changing definitions. The bridging equivalence is proved in Lean (see the notation above).
* `PM2aX1.x13`: before (written proof) "a reformulation of density". After: only `¬ UDZero (EUp R)`, as a corollary of `PM2aX1.x11` (no equivalence is claimed).
  Reason: (Seg↑$_E$) requires the whole of the segment to avoid $E$, so `EUp` is not the minimal set of failures.
* `PM2aX1.x14*` (b): before (written proof) "`H4.densS` and theorem A follow from `PM2aX1.x11`", etc. After: implications such as `x11_stmt → H4.densS_stmt`.
  Reason: each conclusion is already proved in Lean. **Hence these four are closed without using the hypothesis** (e.g. `fun _ => Paper2.r3w2_H4_densS`),
  and the statements do not guarantee the content of the derivation. The content of the derivation (from relations outside descent to (Seg↑$_E$)) is carried by `x14a_stmt`. `H4.densSUp` is only the form with the wait bound $K = 1$,
  `H4.densSUp_stmt` (the bounded-wait form `densSUp_wait_stmt` is not claimed).
* `PM2aX1.x15*` (b)(d): before: "with the reading (W2) of collatz-lean as a condition". After: the reading (W2) is made into the definitions `M1read`, `M0read`, and the conclusions are about them.
  Reason: the authoritative $M_t$ is the Lean definition of collatz-lean, which is not copied. With the reading fixed as a definition, Lean checks "the conclusion under the reading",
  and the correctness of the reading (a condition) remains conditional, outside Lean ((b) needs the direction "the pairs of $M_\uparrow$ have a derivation with tag 1",
  (d) needs the direction "the pairs with tag 0 contain an even step"; equality of the whole reading is not needed). `M1read`, `M0read` are written with "some $m$"
  for the representation $m$: membership in `M1read` is weak (of the two inclusions of (b), `M1read ⊆ MFull` is the strong direction and `MUp ⊆ M1read` the weak one), and membership in `M0read` is also weak (the non-membership in (d) is strong). (b) for the reading "every representation"
  follows from the second half of (a).
* `PM2aX1.x15*` (c): before: the tag 1 of (W) under the conditions (W1)(W2). After: only the core forms (`x15c_core_*`) are in Lean; the bridge to the statement of (W) is outside this list.
  Reason: the statement and the definitions of (W) (`SynchronouslyAutomatic`, `padPairWord`, `repMSB`, `WellFounded (fun y x => R x y)`) are in the Lean of collatz-lean, which is not copied.
  The content of the bridge (`.left` → least-significant-digit alignment, `.right` → conversion of the leading-digit-aligned machine) remains conditional in the written proof. The condition (W1) of this bridge
  also includes the sentence of (W) itself (the order of the quantifiers). Direction of the core: for `R' x y` of (W) (`x` is the start),
  setting `≺ := fun y x => R' x y`, `∀ p ∈ MUp, R p.2 p.1` says "all pairs of $M_\uparrow$ are oriented".
* `PM2aX1.x16`: before (written proof) "dropping only transitivity gives a statement equivalent to the negation of the conjecture". After: the equivalences for (D) with $E = \emptyset$, for each base, with both least-significant-digit and leading-digit alignment.
  The universe of the state type is all of `Type u` (independent of the universe). The paper's parenthetical remark "if $E$ contains a divergent orbit, (i) does not follow from (iii)"
  describes why the argument of the written proof does not go through for the (D$_E$) version; it does not show that the implication is false (heuristic).
  The (D$_E$) form is not claimed.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.PM2aX1

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

/-! ## Definitions -/

/-- **(Seg↑$_E$)** (written proof): descent only at the two ends of ascending segments. For every `y` and `M ≥ 1`,
if `T^i y > 2` and `T^i y ∉ E` for `0 ≤ i < M`, and `T^M y > y`, then `T^M y ≺ y`. Neither descent at every step nor a bounded wait.
`E = ∅` gives `F34.SegUp` (`segUpE_empty_iff`). -/
def SegUpE (R : ℕ → ℕ → Prop) (E : Set ℕ) : Prop :=
  ∀ y M, 1 ≤ M → (∀ i, i < M → 2 < T^[i] y ∧ T^[i] y ∉ E) → y < T^[M] y → R (T^[M] y) y

/-- $E^\uparrow_\prec$ (written proof, `PM2aX1.x13`): the set of starting points that have an ascending segment that does not go down. -/
def EUp (R : ℕ → ℕ → Prop) : Set ℕ :=
  {n | ∃ M, 1 ≤ M ∧ (∀ i, i < M → 2 < T^[i] n) ∧ n < T^[M] n ∧ ¬ R (T^[M] n) n}

/-- $M_\uparrow$ (written proof): the set of pairs (start, end) of ascending segments. -/
def MUp : Set (ℕ × ℕ) :=
  {p | ∃ m, 1 ≤ m ∧ (∀ i, i < m → 2 < T^[i] p.1) ∧ p.1 < T^[m] p.1 ∧ p.2 = T^[m] p.1}

/-- $M_{\mathrm{full}}$ (written proof, `PM2aX1.x15*`; the formula of the reading of collatz-lean): the set of pairs of segments whose intermediate points are at least 3. -/
def MFull : Set (ℕ × ℕ) :=
  {p | ∃ m, 1 ≤ m ∧ (∀ i, i < m → 3 ≤ T^[i] p.1) ∧ p.2 = T^[m] p.1}

/-- $M_1$ of the reading (W2) of collatz-lean (**our own definition**; that it agrees with `MarkedCanonicalSegment 1` of collatz-lean is a condition, outside Lean):
the pairs of $M_{\mathrm{full}}$ for which some representation contains an odd step. -/
def M1read : Set (ℕ × ℕ) :=
  {p | ∃ m, 1 ≤ m ∧ (∀ i, i < m → 3 ≤ T^[i] p.1) ∧ p.2 = T^[m] p.1 ∧ ∃ i, i < m ∧ T^[i] p.1 % 2 = 1}

/-- $M_0$ of the reading (W2) of collatz-lean (**our own definition**; the condition is as for `M1read`):
the pairs of $M_{\mathrm{full}}$ for which some representation contains an even step. -/
def M0read : Set (ℕ × ℕ) :=
  {p | ∃ m, 1 ≤ m ∧ (∀ i, i < m → 3 ≤ T^[i] p.1) ∧ p.2 = T^[m] p.1 ∧ ∃ i, i < m ∧ T^[i] p.1 % 2 = 0}

/-- `PM2aX1.x16` (i): in base `k` with least-significant-digit alignment, there is no relation that is recognized by a deterministic finite automaton (with state type in `Type u`), is well-founded, and
satisfies (D) "`T n ≺ n` for every `n > 2`". Transitivity is not assumed. -/
def NoLowWFDesc (k : ℕ) : Prop :=
  ¬ ∃ (σ : Type u) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop),
    RelRecognizedBy k R N ∧ WellFounded R ∧ ∀ n, 2 < n → R (T n) n

/-- `PM2aX1.x16` (ii): the same with leading-digit alignment. -/
def NoTopWFDesc (k : ℕ) : Prop :=
  ¬ ∃ (σ : Type u) (_ : Fintype σ) (A : DFA (Option ℕ × Option ℕ) σ) (R : ℕ → ℕ → Prop),
    RelRecognizedTop k R A ∧ WellFounded R ∧ ∀ n, 2 < n → R (T n) n

/-! ## `PM2aX1.x11`, `PM2aX1.x12`, `PM2aX1.x12E` -/

/-- **`PM2aX1.x11`** (written proof): `k ≥ 2` (every base $k \ge 2$). For a relation `≺` recognized in base `k` with least-significant-digit alignment by a deterministic finite automaton and
well-founded (neither transitivity nor (D) is assumed), and `E ⊆ ℕ` of upper density 0 (regularity is not assumed), (Seg↑$_E$) fails. -/
def x11_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
      ∀ E : Set ℕ, H4.UDZero E → ¬ SegUpE R E

/-- **`PM2aX1.x11` with `E = ∅`**: the statement `F34.autoWFSegUp_stmt`. A corollary of `x11_stmt`. -/
def x11_empty_stmt : Prop := F34.autoWFSegUp_stmt.{u}

/-- **`PM2aX1.x12`** (written proof): leading-digit alignment, `E = ∅`. The statement (proved in Lean as `Paper.r3_F3_propTopSeg`). -/
def x12_stmt : Prop := F34.propTopSeg_stmt.{u}

/-- **`PM2aX1.x12E`** (written proof; the form with $E$, which contains `H4.densSUp`):
`k ≥ 2` (every base $k \ge 2$; the written proof splits into the cases $3 \nmid k$ and $3 \mid k$). For a relation recognized in base `k` with leading-digit alignment by a deterministic finite automaton and
well-founded, and `E` of upper density 0, (Seg↑$_E$) fails. -/
def x12E_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A → WellFounded R →
      ∀ E : Set ℕ, H4.UDZero E → ¬ SegUpE R E

/-! ## `PM2aX1.x13`, `PM2aX1.x13up` -/

/-- **`PM2aX1.x13`** (written proof; a corollary in density form): for `≺` recognized with least-significant-digit alignment and well-founded,
$E^\uparrow_\prec$ has positive upper density (`¬ UDZero`). A corollary obtained by applying `PM2aX1.x11` to `E = EUp R`; equivalence with `PM2aX1.x11` is not claimed. -/
def x13_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
      ¬ H4.UDZero (EUp R)

/-- **`PM2aX1.x13up`** (written proof; a corollary of `PM2aX1.x12E`; equivalence is not claimed): the same with leading-digit alignment. -/
def x13up_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A → WellFounded R →
      ¬ H4.UDZero (EUp R)

/-! ## `PM2aX1.x14*` -/

/-- **`PM2aX1.x14*` (a)** (written proof; the only place where transitivity is used as a hypothesis): if `≺` is transitive and satisfies (D$_E$) (`H4.DescOff R E`:
`T n ≺ n` for `n > 2`, `n ∉ E`), then (Seg↑$_E$). Recognition, well-foundedness and the ascent condition are not used. -/
def x14a_stmt : Prop :=
  ∀ (R : ℕ → ℕ → Prop) (E : Set ℕ), (∀ x y z, R x y → R y z → R x z) → H4.DescOff R E → SegUpE R E

/-- The statement of the accompanying paper's theorem that no transitive well-founded automatic relation descends at every step (the type of `Collatz.Buchi.Paper.paper_thm_A` made into a `_stmt`):
a relation recognized with least-significant-digit alignment, transitive and well-founded does not satisfy (D). -/
def thmA_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ¬ ∀ n, 2 < n → R (T n) n

/-- The statement of the accompanying paper's proposition for leading-digit alignment (the type of `TopShort.prop_top` made into a `_stmt`). -/
def propTop_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ¬ ∀ n, 2 < n → R (T n) n

/-- **`H4.densS` in `PM2aX1.x14*` (b)** (written proof): `H4.densS` (theorem `H4.densS` and its corollary; the statement `H4.densS_stmt`)
follows from `PM2aX1.x11`. -/
def x14b_densS_stmt : Prop := x11_stmt.{u} → H4.densS_stmt.{u}

/-- **Theorem A in `PM2aX1.x14*` (b)**: `thmA_stmt` follows from `PM2aX1.x11` (`E = ∅`). The hypothesis closer to the paper is `x11_empty_stmt` (the paper's "with $E = \emptyset$");
since `x11_empty_stmt` is a corollary of `x11_stmt`,
the form with `x11_empty_stmt` as the hypothesis is stronger. Both forms have conclusions already proved in Lean, so they are closed without using the hypothesis (see the note on `PM2aX1.x14*` (b) at the head of this file). -/
def x14b_thmA_stmt : Prop := x11_stmt.{u} → thmA_stmt.{u}

/-- **`propTop_stmt` in `PM2aX1.x14*` (b)**: `propTop_stmt` follows from `PM2aX1.x12`. -/
def x14b_propTop_stmt : Prop := x12_stmt.{u} → propTop_stmt.{u}

/-- **`H4.densSUp` in `PM2aX1.x14*` (b)**: the qualitative form of `H4.densSUp` (only the form with the wait bound $K = 1$;
the statement `H4.densSUp_stmt`) follows from `PM2aX1.x12E`. -/
def x14b_densSUp_stmt : Prop := x12E_stmt.{u} → H4.densSUp_stmt.{u}

/-! ## `PM2aX1.x15*` -/

/-- **`PM2aX1.x15*` (a)** (written proof; unconditional): $M_\uparrow \subseteq M_{\mathrm{full}}$. Moreover, for a pair `(x, y)` of $M_\uparrow$,
under **every representation** `y = T^[m] x` (`m ≥ 1`), the intermediate points are at least 3 and there is an odd step. -/
def x15a_stmt : Prop :=
  MUp ⊆ MFull ∧ ∀ p ∈ MUp, ∀ m, 1 ≤ m → p.2 = T^[m] p.1 →
    (∀ i, i < m → 3 ≤ T^[i] p.1) ∧ ∃ i, i < m ∧ T^[i] p.1 % 2 = 1

/-- **`PM2aX1.x15*` (b)** (written proof; a conditional claim, written with the reading of the condition (W2) as the definition `M1read`):
$M_\uparrow \subseteq M_1 \subseteq M_{\mathrm{full}}$. Since the reading is fixed as `M1read`, it is an immediate corollary of `x15a_stmt`. -/
def x15b_stmt : Prop := MUp ⊆ M1read ∧ M1read ⊆ MFull

/-- **`PM2aX1.x15*` (d)** (written proof; a conditional claim, written with the reading (W2) as the definition `M0read`):
`(3, 5)` is in $M_\uparrow$ and not in $M_0$. Hence $M_\uparrow \not\subseteq M_0$. -/
def x15d_stmt : Prop := ((3, 5) : ℕ × ℕ) ∈ MUp ∧ ((3, 5) : ℕ × ℕ) ∉ M0read ∧ ¬ MUp ⊆ M0read

/-- **The core of `PM2aX1.x15*` (c) (least-significant-digit alignment)** (the mathematical content of the written proof; the bridge to (W) is outside this list):
a well-founded relation recognized with least-significant-digit alignment does not orient all pairs of $M_\uparrow$ (it is not the case that `∀ p ∈ MUp, p.2 ≺ p.1`).
A reformulation of `PM2aX1.x11` (`E = ∅`). -/
def x15c_core_low_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
      ¬ ∀ p ∈ MUp, R p.2 p.1

/-- **The core of `PM2aX1.x15*` (c) (leading-digit alignment)**: the same with leading-digit alignment. A reformulation of `PM2aX1.x12`, equivalent to `x12_stmt`. -/
def x15c_core_top_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A → WellFounded R →
      ¬ ∀ p ∈ MUp, R p.2 p.1

/-! ## `PM2aX1.x16` -/

/-- **`PM2aX1.x16`** (written proof): for each `k ≥ 2`, (i) `NoLowWFDesc k` ⟺ (iii) the negation of the Collatz conjecture, and
(ii) `NoTopWFDesc k` ⟺ (iii). Hence (i) ⟺ (ii) ⟺ (iii). Only (D) with `E = ∅`. Transitivity is not assumed.
The (D$_E$) form is not claimed (the written proof's parenthetical remark is heuristic). -/
def x16_stmt : Prop :=
  ∀ k, 2 ≤ k → (NoLowWFDesc.{u} k ↔ ¬ F34.CollatzConj) ∧ (NoTopWFDesc.{u} k ↔ ¬ F34.CollatzConj)

/-! ## Sanity checks of the statements (with proofs) -/

/-- (Seg↑$_E$) with `E = ∅` is (Seg↑) of `R3/F34`. -/
lemma segUpE_empty_iff (R : ℕ → ℕ → Prop) : SegUpE R ∅ ↔ F34.SegUp R := by
  constructor
  · intro h y M hM hgt hasc
    exact h y M hM (fun i hi => ⟨hgt i hi, by simp⟩) hasc
  · intro h y M hM hgt hasc
    exact h y M hM (fun i hi => (hgt i hi).1) hasc

/-- Enlarging the exceptions weakens (Seg↑$_E$). -/
lemma segUpE_mono {R : ℕ → ℕ → Prop} {E E' : Set ℕ} (hEE : E ⊆ E') (h : SegUpE R E) : SegUpE R E' :=
  fun y M hM hgt hasc => h y M hM (fun i hi => ⟨(hgt i hi).1, fun hE => (hgt i hi).2 (hEE hE)⟩) hasc

/-- If `E = EUp R`, (Seg↑$_E$) holds automatically (a step of the written proof: only the term `i = 0` is used). -/
lemma segUpE_EUp (R : ℕ → ℕ → Prop) : SegUpE R (EUp R) := by
  intro y M hM hgt hasc
  by_contra hR
  have h0 := (hgt 0 (by omega)).2
  exact h0 ⟨M, hM, fun i hi => (hgt i hi).1, by simpa using hasc, by simpa using hR⟩

/-- (Seg↑) is the same as "orienting all pairs of $M_\uparrow$" (the basis of the reformulation in the core of `PM2aX1.x15*` (c)). -/
lemma segUp_iff_MUp (R : ℕ → ℕ → Prop) : F34.SegUp R ↔ ∀ p ∈ MUp, R p.2 p.1 := by
  constructor
  · rintro h ⟨x, y⟩ ⟨m, hm, hgt, hasc, hy⟩
    simp only at hgt hasc hy ⊢
    rw [hy]
    exact h x m hm hgt hasc
  · intro h y M hM hgt hasc
    exact h (y, T^[M] y) ⟨M, hM, hgt, hasc, rfl⟩

/-- The empty set has upper density 0 (the hypothesis on `E` in `x11_stmt` is not vacuous). -/
example : H4.UDZero (∅ : Set ℕ) := H4.udzero_empty

/-- The hypotheses can be satisfied together (least-significant-digit alignment): `(<)` is recognized and well-founded. The conclusion `¬ SegUpE (<) E` is correct (`y = 3`, `M = 1`). -/
example (k : ℕ) (hk : 2 ≤ k) : RelRecognizedBy k (· < ·) ltDFA ∧ WellFounded (· < · : ℕ → ℕ → Prop) :=
  ⟨lt_relRecognized hk, Nat.lt_wfRel.wf⟩

/-- (Seg↑$_E$) is not vacuous: `(<)` does not satisfy (Seg↑$_E$) with `E = ∅` (`T 3 = 5 > 3`). -/
example : ¬ SegUpE (· < · : ℕ → ℕ → Prop) ∅ := by
  intro h
  have := h 3 1 le_rfl (fun i hi => ⟨by interval_cases i; decide, by simp⟩) (by decide)
  revert this; decide

/-- A note on `PM2aX1.x16` (written proof): $R_T$ is not transitive (`4 ≺ 8 ≺ 5` but `¬ 4 ≺ 5`). -/
example : F34.RT 4 8 ∧ F34.RT 8 5 ∧ ¬ F34.RT 4 5 := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  rintro ⟨-, h⟩
  revert h; decide

/-- A note on `PM2aX1.x16` (written proof): $R_T$ does not satisfy (Seg↑) (`y = 3`, `M = 2`: `T 3 = 5`, `T^2 3 = 8 > 3`, but `8 ≠ T 3`).
This does not contradict `PM2aX1.x11`. -/
example : ¬ F34.SegUp F34.RT := by
  intro h
  have := h 3 2 (by omega) (fun i hi => by interval_cases i <;> decide) (by decide)
  obtain ⟨-, h8⟩ := this
  revert h8; decide

/-- The first half of the witness of `PM2aX1.x15*` (d): `(3, 5)` is in $M_\uparrow$ (`m = 1`). -/
example : ((3, 5) : ℕ × ℕ) ∈ MUp :=
  ⟨1, le_rfl, fun i hi => by interval_cases i; decide, by decide, by decide⟩

end Collatz.Buchi.R3.PM2aX1
