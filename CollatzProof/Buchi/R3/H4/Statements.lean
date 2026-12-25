import CollatzProof.Buchi.All
import CollatzProof.Buchi.TopShort

/-!
# Statements of `R3/H4`: `H4.densS` and `H4.densSUp` (no descent that allows an exceptional set of density 0)

Written proof:
* `H4.densS` (least-significant-digit alignment): the theorem, with its lemma on cylinders and lower density, and its corollaries;
  the source also covers the regularity of $\downarrow x$ in leading-digit alignment
  and bounded waiting for odd bases.
* `H4.densSUp` (leading-digit alignment): the theorem `H4.densSUp` with its lemmas, the lemma for leading-digit alignment,
  and its quantitative corollary (proof sketch).
* The pumping with widened windows (the route of the qualitative form): proof sketch.

Correspondence:

* The cylinder lemma, first half (cylinders): `lemma1_cyl_stmt`; second half (lower density): `lemma1_density_stmt`.
* Theorem `H4.densS` and its corollary for odd bases: `densS_stmt`, `densS_pos_stmt` (every base $k \ge 2$).
* The quantitative corollary ($k$ even): `densS_quant_paper_stmt`. Explicit form (every base $k \ge 2$): `eprec_machine_low_stmt`,
  `densS_explicit_stmt`.
* The corollary with bounded waiting, and the corollary for odd bases: `densS_wait_stmt` (every base $k \ge 2$, $K \ge 1$).
* Theorem `H4.densSUp` ($K = 1$): `densSUp_stmt`, `densSUp_pos_stmt`. Bounded waiting: `densSUp_wait_stmt`.
* The quantitative corollary of `H4.densSUp` (proof sketch): `densSUp_quant_paper_stmt`. Explicit form: `eprec_machine_up_stmt`,
  `densSUp_explicit_stmt`.
* Bridges for the density definitions (independent reading): `udzero_iff_limsup_stmt`, `ldge_liminf_stmt`.

Notation: `R y x` means `y ≺ x`. `T` is `Collatz.Buchi.T` (`LemmaB.lean`, `T 0 = 0`). Well-founded is `WellFounded R`.
Recognition in least-significant-digit alignment is `RelRecognizedBy` (`Order.lean`, minimal pair words `encPair`); in leading-digit alignment it is
`TopShort.RelRecognizedTop` (`encTop`, blanks are `none`). A machine for a $k$-regular set reads from the least significant digit and
treats all words with 0s added on top alike (`RegRecognized`: the paper's "deterministic machine reading from the least significant digit, padding included").

**Changes of formulation from the paper (before, after, reason)**:
* Upper and lower density (we did not find a definition of the upper density of a set of natural numbers in Mathlib; `Nat.count` exists):
  Before (written proof): $\bar d(S) := \limsup_X \#(S \cap [0, X))/X$, and $\underline d$ with $\liminf$.
  After: `UDZero S` (for every $m \ge 1$, from some $X_0$ on, $m \cdot \#(S \cap [0,X)) \le X$); positive upper density is
  `¬ UDZero S`; "lower density at least $p/q$" is `LDGe S p q` (from some $X_0$ on, $pX \le q\,\#(S \cap [0,X))$).
  Reason: this is written with natural numbers only, without real limits. `UDZero` is equivalent to "upper density 0" (bridge `udzero_iff_limsup_stmt`).
  `LDGe` is **stronger** than "$\liminf \ge p/q$" ($\liminf \ge c$ does not mean "$\ge c$ from some point on").
  The paper's proof of the cylinder lemma gives $k^{-\lvert v\rvert-b-1} > (k-1)k^{-2M-2}$, so the strong form does not weaken the paper
  (the bridge `ldge_liminf_stmt` goes from the strong form to the paper's form).
* $M$ in the cylinder lemma: Before (written proof): the number of states of the minimal deterministic machine. After: that of **any** complete machine satisfying `RegRecognized`.
  Reason: the form for any machine includes the minimal machine, which has at most as many states as any machine, so the two are equivalent.
* $N$ in the quantitative corollary: Before (written proof): the number of states of the machine $\mathcal A$ whose accepted language
  is exactly $\{\langle y,x\rangle(0,0)^m\}$ ($N \le 2N_0$). After: the number of states `Fintype.card σ` of any machine satisfying
  `RelRecognizedBy`. Reason: $\mathcal A$ satisfies `RelRecognizedBy`, so the new form includes the old one (it is stronger or the same).
* Explicit quantities: the paper's quantitative corollary of `H4.densS` does not make $C_k$ explicit, and that of `H4.densSUp` does not make $c(k,N)$ explicit.
  After: the upper bounds on the numbers of states are fixed as `fLow`, `fUp` (explicit values chosen with slack for our construction).
  This is weaker than the value $2^{-16N-4}$ for base 2 obtained in the written proof.
* (D): Before (written proof): "if $n > 2$ and $n \notin E$ then $T(n) \prec n$". After: `DescOff R E` (the same).
  (D$_K$): `DescWaitOff R K E` (the same).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

/-! ## Density definitions (our own) -/

/-- The number of elements of `S ∩ [0, X)`. -/
noncomputable def cnt (S : Set ℕ) (X : ℕ) : ℕ := (S ∩ Set.Iio X).ncard

/-- **Upper density 0**: for every `m ≥ 1`, from some `X0` on, `m · #(S ∩ [0,X)) ≤ X`. -/
def UDZero (S : Set ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ X0 : ℕ, ∀ X, X0 ≤ X → m * cnt S X ≤ X

/-- **Lower density at least `p/q`** (strong form): from some `X0` on, `p · X ≤ q · #(S ∩ [0,X))`. -/
def LDGe (S : Set ℕ) (p q : ℕ) : Prop :=
  ∃ X0 : ℕ, ∀ X, X0 ≤ X → p * X ≤ q * cnt S X

/-- The set of failures of descent at every step, $E_\prec := \{n > 2 \mid \neg(T(n) \prec n)\}$. -/
def EPrec (R : ℕ → ℕ → Prop) : Set ℕ := {n | 2 < n ∧ ¬ R (T n) n}

/-- **(D)**: if `n > 2` and `n ∉ E`, then `T n ≺ n`. -/
def DescOff (R : ℕ → ℕ → Prop) (E : Set ℕ) : Prop :=
  ∀ n, 2 < n → n ∉ E → R (T n) n

/-- **(D$_K$)**: if `n > 2` and `n ∉ E`, then `T^j n ≺ n` for some `1 ≤ j ≤ K`. -/
def DescWaitOff (R : ℕ → ℕ → Prop) (K : ℕ) (E : Set ℕ) : Prop :=
  ∀ n, 2 < n → n ∉ E → ∃ j, 1 ≤ j ∧ j ≤ K ∧ R (T^[j] n) n

/-- The set `S` is recognized by a machine `D` reading from the least significant digit (on all digit words, including words with 0s added on top). -/
def RegRecognized {τ : Type*} (k : ℕ) (S : Set ℕ) (D : DFA ℕ τ) : Prop :=
  ∀ w, Dig k w → (w ∈ D.accepts ↔ Nat.ofDigits k w ∈ S)

/-- An upper bound for the number of states of the machine for $E_\prec$ in least-significant-digit alignment (explicit, our choice). `N` is the number of states
of the recognizing machine. Estimate (cardinality of the product type): for even bases $2N \cdot 2 \cdot k^2 \cdot 3 \cdot 10 + 1 \le 128k^2N$ (the machine dropping
trailing 0s, parity, the pair of lagging digits, carry, tracking "$n > 2$"); for odd bases $2N\cdot2\cdot2N\cdot3\cdot2\cdot2\cdot10 \le 1024N^2$ (two branches). -/
def fLow (k N : ℕ) : ℕ := 1024 * k ^ 2 * N ^ 2

/-- An explicit upper bound for the number of states of the machine for $E_\prec$ in leading-digit alignment (our choice).
That it bounds the construction is proved in `bound_even` and `bound_odd`. -/
def fUp (k N : ℕ) : ℕ := 2 ^ (12 * N + 32) * k ^ 3

/-! ## Bridges for the density definitions (independent reading) -/

/-- Bridge 1: `UDZero S` is equivalent to "upper density 0" written with the upper limit in `ENNReal`. -/
def udzero_iff_limsup_stmt : Prop :=
  ∀ S : Set ℕ, UDZero S ↔
    Filter.limsup (fun X : ℕ => ((cnt S X : ENNReal) / (X : ENNReal))) Filter.atTop = 0

/-- Bridge 2: if `LDGe S p q` (`q ≥ 1`), then the lower density written with the lower limit in `ENNReal` is at least `p/q` (the written proof's form). -/
def ldge_liminf_stmt : Prop :=
  ∀ (S : Set ℕ) (p q : ℕ), 1 ≤ q → LDGe S p q →
    (p : ENNReal) / (q : ENNReal) ≤
      Filter.liminf (fun X : ℕ => ((cnt S X : ENNReal) / (X : ENNReal))) Filter.atTop

/-! ## The cylinder lemma -/

/-- **The cylinder lemma, first half**: if $R \subseteq \mathbb N$ is $k$-regular with $\bar d(R) > 0$, then
there are a word $v$, an integer $b$ and a map $\varphi$ with $\mathrm{val}(v\,z\,\varphi(z)) \in R$ for every $z$. If the machine has
$M$ states, then $\lvert v\rvert < M$ and $b < M$. -/
def lemma1_cyl_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ (D : DFA ℕ τ) (S : Set ℕ),
    RegRecognized k S D → ¬ UDZero S →
    ∃ (v : List ℕ) (φ : List ℕ → List ℕ) (b : ℕ),
      Dig k v ∧ v.length < Fintype.card τ ∧ b < Fintype.card τ ∧
      ∀ z, Dig k z → Dig k (φ z) ∧ (φ z).length ≤ b ∧ Nat.ofDigits k (v ++ z ++ φ z) ∈ S

/-- **The cylinder lemma, second half**: under the same hypotheses, the lower density of $R$ is at least $(k-1)k^{-2M-2}$ (strong form `LDGe`). -/
def lemma1_density_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ (D : DFA ℕ τ) (S : Set ℕ),
    RegRecognized k S D → ¬ UDZero S →
    LDGe S (k - 1) (k ^ (2 * Fintype.card τ + 2))

/-! ## Qualitative `H4.densS` and `H4.densSUp` (every base $k \ge 2$) -/

/-- **Theorem `H4.densS` and its corollary for odd bases** (proved along the window-widening route): $k \ge 2$. A $\prec$ that is automatic in
base $k$ in least-significant-digit alignment, transitive and well-founded, never satisfies (D) together with an $E$ of upper density 0. -/
def densS_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ E : Set ℕ, UDZero E → ¬ DescOff R E

/-- A reformulation of Theorem `H4.densS`: $E_\prec$ has positive upper density. -/
def densS_pos_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ¬ UDZero (EPrec R)

/-- **Theorem `H4.densSUp`** ($K = 1$): $k \ge 2$. A $\prec$ that is automatic in base $k$ in leading-digit alignment, transitive and well-founded,
never satisfies (D) together with an $E$ of upper density 0. -/
def densSUp_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ E : Set ℕ, UDZero E → ¬ DescOff R E

/-- The "in particular" of Theorem `H4.densSUp`: $E_\prec$ in leading-digit alignment has positive upper density. -/
def densSUp_pos_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ¬ UDZero (EPrec R)

/-! ## Bounded waiting -/

/-- **The corollaries with bounded waiting and for odd bases**: $k \ge 2$, $K \ge 1$.
Even with (D) weakened to (D$_K$), there is no $\prec$ that is automatic in base $k$ in least-significant-digit alignment, transitive and well-founded,
satisfying (D$_K$) with an $E$ of upper density 0. -/
def densS_wait_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → ∀ K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ E : Set ℕ, UDZero E → ¬ DescWaitOff R K E

/-- **Theorem `H4.densSUp`** ($K \ge 1$): the same in leading-digit alignment. -/
def densSUp_wait_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → ∀ K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ E : Set ℕ, UDZero E → ¬ DescWaitOff R K E

/-! ## Explicit quantities -/

/-- **First half of the quantitative corollary (explicit form, every base $k \ge 2$)**: for $\prec$ recognized in base $k$ in least-significant-digit alignment
by `N` (with `card σ` states) (transitivity and well-foundedness are not needed), $E_\prec$ is recognized by a machine with at most `fLow k (card σ)` states. -/
def eprec_machine_low_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      ∃ n : ℕ, ∃ D : DFA ℕ (Fin n), n ≤ fLow k (Fintype.card σ) ∧ RegRecognized k (EPrec R) D

/-- **First half of the quantitative corollary of `H4.densSUp` (explicit form)**: the same in leading-digit alignment (bound `fUp`). -/
def eprec_machine_up_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A →
      ∃ n : ℕ, ∃ D : DFA ℕ (Fin n), n ≤ fUp k (Fintype.card σ) ∧ RegRecognized k (EPrec R) D

/-- **The quantitative corollary (explicit form, every base $k \ge 2$)**: for $\prec$ automatic in base $k \ge 2$ in least-significant-digit
alignment, transitive and well-founded, the lower density of $E_\prec$ is at least $(k-1)k^{-2f-2}$ ($f$ = `fLow k (card σ)`). -/
def densS_explicit_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      LDGe (EPrec R) (k - 1) (k ^ (2 * fLow k (Fintype.card σ) + 2))

/-- **The quantitative corollary of `H4.densSUp` (explicit form)**: the same in leading-digit alignment ($f$ = `fUp k (card σ)`). -/
def densSUp_explicit_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      LDGe (EPrec R) (k - 1) (k ^ (2 * fUp k (Fintype.card σ) + 2))

/-- **The quantitative corollary (written-proof form)**: $k$ even. There is $C_k$ (depending only on $k$) such that, under the hypotheses of Theorem `H4.densS`, $E_\prec$ is
recognized by a machine with at most $C_k N$ states and has lower density at least $(k-1)k^{-2C_kN-2}$. The part on the number of states is equivalent to the written proof under
$\exists C$ (from any machine one can build a closed machine with at most twice as many states); only the `LDGe` form of the lower density is stronger than the written proof. -/
def densS_quant_paper_stmt : Prop :=
  ∃ C : ℕ → ℕ, ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → k % 2 = 0 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      (∃ n : ℕ, ∃ D : DFA ℕ (Fin n), n ≤ C k * Fintype.card σ ∧ RegRecognized k (EPrec R) D) ∧
      LDGe (EPrec R) (k - 1) (k ^ (2 * (C k * Fintype.card σ) + 2))

/-- **The quantitative corollary of `H4.densSUp` (paper form, proof sketch)**: $E_\prec$ is $k$-regular and its lower density is at least $c(k,N) > 0$.
`c(k,N)` is written in the form `1 / g k N`. -/
def densSUp_quant_paper_stmt : Prop :=
  ∃ g : ℕ → ℕ → ℕ, ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      (∃ n : ℕ, ∃ D : DFA ℕ (Fin n), RegRecognized k (EPrec R) D) ∧
      1 ≤ g k (Fintype.card σ) ∧ LDGe (EPrec R) 1 (g k (Fintype.card σ))

/-! ## Sanity checks of the statements (with proofs) -/

/-- `DescOff R (EPrec R)` holds by definition (`densS_pos_stmt` is a special case of `densS_stmt`). -/
lemma descOff_EPrec (R : ℕ → ℕ → Prop) : DescOff R (EPrec R) := by
  intro n hn hE
  by_contra h
  exact hE ⟨hn, h⟩

/-- `densS_pos_stmt` follows from `densS_stmt`. -/
lemma densS_pos_of_densS (h : densS_stmt.{u}) : densS_pos_stmt.{u} := by
  intro σ _ k hk R N hN htrans hwf hE
  exact h hk hN htrans hwf (EPrec R) hE (descOff_EPrec R)

/-- `densSUp_pos_stmt` follows from `densSUp_stmt`. -/
lemma densSUp_pos_of_densSUp (h : densSUp_stmt.{u}) : densSUp_pos_stmt.{u} := by
  intro σ _ k hk R A hA htrans hwf hE
  exact h hk hA htrans hwf (EPrec R) hE (descOff_EPrec R)

/-- (D) is (D$_1$). `densS_stmt` follows from `densS_wait_stmt` with `K = 1`. -/
lemma densS_of_wait (h : densS_wait_stmt.{u}) : densS_stmt.{u} := by
  intro σ _ k hk R N hN htrans hwf E hE hD
  refine h hk 1 le_rfl hN htrans hwf E hE ?_
  intro n hn hnE
  exact ⟨1, le_rfl, le_rfl, by simpa using hD n hn hnE⟩

/-- The empty set has upper density 0 (so the hypothesis `UDZero E` is satisfiable). -/
lemma udzero_empty : UDZero (∅ : Set ℕ) := by
  intro m _
  exact ⟨0, fun X _ => by simp [cnt]⟩

end Collatz.Buchi.R3.H4
