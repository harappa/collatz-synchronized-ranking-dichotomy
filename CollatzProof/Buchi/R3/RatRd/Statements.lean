import CollatzProof.Buchi.R3.RatRd.Defs

/-!
# Statements for the theorem on rational readers

Paper: the definitions, the standard form of the theorem, its form with $P$ empty, the core lemma, and the orbit lemmas, theorems and corollaries (reduction,
the core lemma, the remarks on initial sets, thresholds and $(\varepsilon,\varepsilon)$ transitions, the corollary for reading from the leading digit, the side
of orbits, the computer-assisted part). On paper, the claims on the side of readers and the orbit reduction, shape and family results are proved, and the family
certificates and the one-state corollary are computer-assisted proofs.


Only the statements (`def …_stmt : Prop`) are placed here. The definitions are in `Defs.lean`. No proofs are written.

**The direction of well-foundedness.** The well-foundedness in "transitive and well-founded" is **forward** (`PosFwdWF`: there is no infinite sequence of
positive integers with `R (z i) (z (i+1))`). Read in the usual direction (`PosStdWF`), the claim is false: `stdDirCounter_stmt` ("strictly fewer digits", a
reader with two states; another example is a reader for "$x < y$" with 3 to 4 states).

**Conventions and scope** (where written in docstrings): the reading conventions (from the low digit, at most one letter per tape per
transition, no end marker, canonical words) are at the head of `Defs.lean`. The remark on sets of initial states is included in the statement of the core lemma
(`coreK_stmt`). The side of orbits covers only bases 3 and 6. Readers using an end marker can be simulated by readers with $4q$ states carrying a flag per tape,
and are expected to give the same conclusion with threshold $2(4q)^2 = 32q^2$ and $L_{4q} \mid e$ (proof sketch; not made a statement here). Nothing is claimed
for the same $q$. Readers whose transitions are labelled by strings of letters have $q$ states after normalization. Reading the families of base $2^e$ by binary
readers is outside this claim. Readers mixing the two directions (one tape from the low end, the other from the high end) are also outside.

**Differences from the paper (before, after, reason)**
* The type of letters: the standard form in the written proof is about readers over $\Sigma_b = \{0, …, b-1\}$. Here the letters are `ℕ` (the digits of `Nat.digits`).
  Restricting a reader over `ℕ` to letters `< b` gives a reader over $\Sigma_b$ expressing the same relation (all letters of canonical words are
  `< b`). Conversely, a reader over $\Sigma_b$ is a reader over `ℕ` (with no transitions on letters `≥ b`). So this is equivalent.
* The set of letters of the core lemma: the paper has a finite $\Sigma$. Here an arbitrary type `σ` (finiteness not assumed; stronger).
* Readers: both the statements for standard readers (one initial state, no `(ε,ε)`), `lemma3b_stmt` and `lemma3bEps_stmt`, and the statements for wide readers
  (a set of initial states, `(ε,ε)` allowed), `lemma3bGen_stmt`, `coreK_stmt`, `lemma3bMSB_stmt`, are given.
  The wide ones include the remarks on initial sets, on `(ε,ε)` transitions and on the threshold $2q^2 - 1$, and imply the statements for standard readers.
* "$w \ge w_{\min}$" of the orbit-family theorem is written as `WminCond` ("$w \ge a$ and $b^w(2^t\delta - K\ell_a) \ge C + K$").
  It is monotone under (c4), so this is equivalent. $x_w$ is written as "the positive integer $x$ with $K(x+1) = 2^t\delta b^w - C$" (unique).
* The corollary on one-state readers writes "a reader with one state" as a wide reader with `Fintype.card Q = 1` (including standard one-state readers).
* Further differences: (i) `orbitFam_stmt` extends the proof form of the one-state corollary to the whole family (no separate claim in the written proof).
  (ii) "∀ N ∃ x ≥ N" of `orbitQ1b3_stmt` and `orbitQ1b6_stmt` follows the wording of the claim, and is weaker than "for every element of the family" of its
  proof (the latter follows from `famThm_stmt` and `lemma3bGen_stmt`; not made a statement). (iii) An empty state type `Q` (`q = 0`)
  is included in the quantification (no acceptance, trivially true). (iv) The base `b` of `reductionDelta_stmt` is unrestricted (it stays true, and wider).
  (v) `coreK_stmt` is strengthened by the set of initial states, `(ε,ε)`, an arbitrary type of letters, the threshold $2q^2 - 1$, and arbitrary $d$.
* Statements not specific to the map: the 6 reader-side statements (`lemma3b`, `lemma3bEps`, `lemma3bGen`, `coreK`, `lemma3bMSB`, `stdDirCounter`) are claims
  about relations and do not involve the map (by contrast, dropping either the direction of well-foundedness or transitivity makes them false, checked in Lean).
  The two statements of the one-state corollary stay true when `T` is replaced by `⌊n/2⌋` (base 6 proved in Lean; base 3 a proof sketch with numerics), so they
  do not distinguish the map. What is specific to `T` is in `famThm_stmt` ($T^t x_w = x_w + \delta b^w$ and the shape of the digits) and `famCerts_stmt`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.RatRd

open Collatz.Buchi (T)

/-! ## The side of readers -/

/-- **The theorem on rational readers, for readers exactly as in the written proof's statement.**
Statement in the written proof: "for every base $b \ge 2$, every digit $d \in \{1, …, b-1\}$, every word $P \in \Sigma_b^*$, every
$q \ge 1$, and every standard reader $D$ with $q$ states, if $R_D$ is transitive and well-founded on the positive integers, then
$\neg R_D(x_a, x_{a+e})$ for every $a \ge 2q^2$ and every $e \ge 1$ with $L_q \mid e$."
All assumptions: base `b ≥ 2` (both bases that are not powers of 2 and bases `2^e`, by one and the same proof), `1 ≤ d < b`, the letters of `P` are `< b`;
the reader is standard (one initial state `SingleStart`, no `(ε,ε)` `NoEps`, at most one letter per tape per transition, one-way, non-deterministic, with two
independent heads, no end marker) with finitely many states (`q = Fintype.card Q`), reading from the low digits; `R_D` is transitive on the positive integers
(`PosTrans`) and **forward** well-founded (`PosFwdWF`). Irreflexivity, automaticity and alignment are not assumed
(irreflexivity follows from well-foundedness). The threshold `2q^2` and `L_q` depend only on `q`. -/
def lemma3b_stmt.{u} : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (d : ℕ), 1 ≤ d → d < b →
    ∀ (P : List ℕ), (∀ c ∈ P, c < b) →
    ∀ (Q : Type u) [Fintype Q] (D : RatReader ℕ Q), D.SingleStart → D.NoEps →
      PosTrans (ratRel b D) → PosFwdWF (ratRel b D) →
      ∀ a e : ℕ, 2 * Fintype.card Q ^ 2 ≤ a → 1 ≤ e → lcmUpTo (Fintype.card Q) ∣ e →
        ¬ ratRel b D (xk b P d a) (xk b P d (a + e))

/-- **The threshold when $P$ is empty.**
Statement in the written proof: "if $P = \varepsilon$, the same conclusion holds for every $a \ge q$." The assumptions are those of `lemma3b_stmt` (with `P = []`). -/
def lemma3bEps_stmt.{u} : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (d : ℕ), 1 ≤ d → d < b →
    ∀ (Q : Type u) [Fintype Q] (D : RatReader ℕ Q), D.SingleStart → D.NoEps →
      PosTrans (ratRel b D) → PosFwdWF (ratRel b D) →
      ∀ a e : ℕ, Fintype.card Q ≤ a → 1 ≤ e → lcmUpTo (Fintype.card Q) ∣ e →
        ¬ ratRel b D (xk b [] d a) (xk b [] d (a + e))

/-- **The wide form of the theorem on rational readers** (the standard form and the form with $P$ empty, combined with the remarks on initial sets, on `(ε,ε)`
transitions and on the threshold). The reader may have a set of initial states and may have `(ε,ε)` transitions (with the same `q`). The threshold is
`2q^2 - 1` (`2q^2 ≤ a + 1`), and `q ≤ a` if `P` is empty. The other assumptions are those of `lemma3b_stmt`
(from the low digits, transitive, forward well-founded, every base `b ≥ 2`). `lemma3b_stmt` and `lemma3bEps_stmt` are special cases. -/
def lemma3bGen_stmt.{u} : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (d : ℕ), 1 ≤ d → d < b →
    ∀ (P : List ℕ), (∀ c ∈ P, c < b) →
    ∀ (Q : Type u) [Fintype Q] (D : RatReader ℕ Q),
      PosTrans (ratRel b D) → PosFwdWF (ratRel b D) →
      ∀ a e : ℕ, (2 * Fintype.card Q ^ 2 ≤ a + 1 ∨ (P = [] ∧ Fintype.card Q ≤ a)) → 1 ≤ e →
        lcmUpTo (Fintype.card Q) ∣ e →
        ¬ ratRel b D (xk b P d a) (xk b P d (a + e))

/-- **The core lemma** (with the remark on sets of initial states included in the statement).
Statement in the written proof: "for every finite set of letters $\Sigma$, word $P \in \Sigma^*$, letter $d \in \Sigma$, $q \ge 1$ and
reader $D$ over $\Sigma$ with $q$ states, put $S(k, l) :\iff D$ accepts $(Pd^k, Pd^l)$. If $S$ is transitive and
well-founded on $\{k \ge 1\}$, then $\neg S(a, a+e)$ for $a \ge 2q^2$ ($a \ge q$ if $P = \varepsilon$), $e \ge 1$, $L_q \mid e$."
All assumptions: the type of letters `σ` is arbitrary (finiteness not assumed; stronger than the written proof), `d` may be 0, the reader is wide (a set of initial
states, `(ε,ε)` allowed), and `S` is transitive and forward well-founded on `{k ≥ 1}`. The threshold is `2q^2 - 1` (`2q^2 ≤ a + 1`), and
`q ≤ a` if `P` is empty. Neither bases nor values occur. -/
def coreK_stmt.{u, v} : Prop :=
  ∀ (σ : Type v) (Q : Type u) [Fintype Q] (D : RatReader σ Q) (P : List σ) (d : σ),
    PosTrans (kRel D P d) → PosFwdWF (kRel D P d) →
    ∀ a e : ℕ, (2 * Fintype.card Q ^ 2 ≤ a + 1 ∨ (P = [] ∧ Fintype.card Q ≤ a)) → 1 ≤ e →
      lcmUpTo (Fintype.card Q) ∣ e →
      ¬ kRel D P d a (a + e)

/-- **Corollary: reading from the leading digit**. Statement in the written proof: "if the reader reads the canonical words from the leading digit ($R'_D(x,y) :\iff D$
accepts $(\langle x\rangle_b^{\mathrm{rev}}, \langle y\rangle_b^{\mathrm{rev}})$), and $R'_D$ is transitive and well-founded, then $\neg R'_D(x_a, x_{a+e})$ for
the same $a$ and $e$." The assumptions are those of `lemma3bGen_stmt` (only the reading direction differs; wide readers, threshold $2q^2 - 1$). Mixed-direction
readers are not treated. The proof uses the transposed reader (its initial states are the accepting states of `D`) and the remark on initial sets. -/
def lemma3bMSB_stmt.{u} : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (d : ℕ), 1 ≤ d → d < b →
    ∀ (P : List ℕ), (∀ c ∈ P, c < b) →
    ∀ (Q : Type u) [Fintype Q] (D : RatReader ℕ Q),
      PosTrans (ratRelMSB b D) → PosFwdWF (ratRelMSB b D) →
      ∀ a e : ℕ, (2 * Fintype.card Q ^ 2 ≤ a + 1 ∨ (P = [] ∧ Fintype.card Q ≤ a)) → 1 ≤ e →
        lcmUpTo (Fintype.card Q) ∣ e →
        ¬ ratRelMSB b D (xk b P d a) (xk b P d (a + e))

/-- **Support for the forward direction of well-foundedness**. Read with well-foundedness in the usual direction (`PosStdWF`),
the theorem on rational readers is false: for every base `b ≥ 2` there is a standard reader with two states (one initial state, no `(ε,ε)`) whose relation is
transitive and well-founded in the usual direction on the positive integers, and satisfies `R(x_a, x_{a+e})` for all `d ≥ 1`, `P`, `a` and `e ≥ 1`
(the reader for "strictly fewer digits"; it plays the same role as a reader for "$x < y$"). -/
def stdDirCounter_stmt : Prop :=
  ∀ (b : ℕ), 2 ≤ b →
    ∃ D : RatReader ℕ (Fin 2), D.SingleStart ∧ D.NoEps ∧
      PosTrans (ratRel b D) ∧ PosStdWF (ratRel b D) ∧
      ∀ (d : ℕ), 1 ≤ d → d < b → ∀ (P : List ℕ), (∀ c ∈ P, c < b) →
        ∀ a e : ℕ, 1 ≤ e → ratRel b D (xk b P d a) (xk b P d (a + e))

/-! ## The side of orbits (up to families with `Q = 1`, bases 3 and 6) -/

/-- **The orbit reduction lemma**. Statement in the written proof: "let $t \ge 1$, $v \in \{0,1\}^t$, $p :=$
(the number of 1s of $v$), and $C(v)$ given by the recursion. For a positive integer $x$ and an integer $y$: 'the parity word of the first $t$ steps of $x$ is
$v$ and $T^tx = y$' $\iff$ '$3^p(x+1) + C(v) = 2^t(y+1)$'." The map is the existing `Collatz.Buchi.T`. -/
def reduction_stmt : Prop :=
  ∀ (v : List Bool) (x : ℕ) (y : ℤ), 1 ≤ v.length → 0 < x →
    ((ParWord x v ∧ ((T^[v.length] x : ℕ) : ℤ) = y) ↔
      (3 : ℤ) ^ v.count true * ((x : ℤ) + 1) + (parC v : ℤ) = 2 ^ v.length * (y + 1))

/-- **The corollary of the orbit reduction lemma with $\delta$**. Statement in the written proof: "with $K := 3^p - 2^t$, $\delta \ge 1$, $w \ge 0$: 'the parity word is $v$
and $T^t(x) = x + \delta b^w$' $\iff$ '$K(x+1) = 2^t\delta b^w - C(v)$'." `x` is a positive integer, `t ≥ 1`. -/
def reductionDelta_stmt : Prop :=
  ∀ (v : List Bool) (x b δ w : ℕ), 1 ≤ v.length → 0 < x → 1 ≤ δ →
    ((ParWord x v ∧ T^[v.length] x = x + δ * b ^ w) ↔
      famK v * ((x : ℤ) + 1) = 2 ^ v.length * (δ : ℤ) * (b : ℤ) ^ w - (parC v : ℤ))

/-- **The orbit shape lemma**. Statement in the written proof: "let $b \ge 2$, $d \in \{1, …, b-1\}$, $a \ge 1$, $e \ge 1$,
$w \ge a$. For an integer $x$, $\ell_a b^w \le x < (\ell_a + b^{-a})b^w \iff$ there is a word $P$ of length $w - a$ with
$\langle x\rangle_b = Pd^a$. In that case $\langle x + \delta b^w\rangle_b = Pd^{a+e}$."
`x` is written as a natural number (for negative integers neither side holds, so this is equivalent). -/
def shape_stmt : Prop :=
  ∀ (b d a e w : ℕ), 2 ≤ b → 1 ≤ d → d < b → 1 ≤ a → 1 ≤ e → a ≤ w → ∀ x : ℕ,
    ((ellA b d a * (b : ℚ) ^ w ≤ (x : ℚ) ∧ (x : ℚ) < (ellA b d a + 1 / (b : ℚ) ^ a) * (b : ℚ) ^ w) ↔
      ∃ P : List ℕ, P.length = w - a ∧ (∀ c ∈ P, c < b) ∧ Nat.digits b x = P ++ List.replicate a d) ∧
    (∀ P : List ℕ, P.length = w - a → Nat.digits b x = P ++ List.replicate a d →
      Nat.digits b (x + deltaE b d e * b ^ w) = P ++ List.replicate (a + e) d)

/-- **The orbit-family theorem**. Statement in the written proof: "assume (c1) to (c4). For every integer $k \ge 0$ with $w := w_0 + kM \ge w_{\min}$,
$x_w := (2^t\delta b^w - C)/K - 1$ is a positive integer with parity word $v$,
$T^t(x_w) = x_w + \delta b^w$, and for some word $P_w$ of length $w - a$, $\langle x_w\rangle_b = P_wd^a$ and $\langle T^t(x_w)\rangle_b = P_wd^{a+e}$.
The $x_w$ for different $k$ are distinct, and $x_w \ge d\,b^{w-1}$."
All assumptions: `b ≥ 2`, `1 ≤ d < b`, `a ≥ 1`, `e ≥ 1`, `t = v.length ≥ 1`, (c1) to (c4) (`FamCert`). "$w \ge w_{\min}$" is
`WminCond` (equivalent). Distinctness follows from the length of `Nat.digits b x_w` being `w` (included in the conclusion). -/
def famThm_stmt : Prop :=
  ∀ (b d a e : ℕ) (v : List Bool) (w0 M : ℕ), 2 ≤ b → 1 ≤ d → d < b → 1 ≤ a → 1 ≤ e →
    1 ≤ v.length → FamCert b d a e v w0 M →
    ∀ k : ℕ, WminCond b d a e v (w0 + k * M) →
      ∃ x : ℕ, 0 < x ∧
        famK v * ((x : ℤ) + 1) =
          2 ^ v.length * (deltaE b d e : ℤ) * (b : ℤ) ^ (w0 + k * M) - (parC v : ℤ) ∧
        ParWord x v ∧ T^[v.length] x = x + deltaE b d e * b ^ (w0 + k * M) ∧
        d * b ^ (w0 + k * M - 1) ≤ x ∧
        ∃ P : List ℕ, P.length = w0 + k * M - a ∧ (∀ c ∈ P, c < b) ∧
          Nat.digits b x = P ++ List.replicate a d ∧
          Nat.digits b (T^[v.length] x) = P ++ List.replicate (a + e) d

/-- The parity word of the family F3a (the table in the written proof: `1110100`$1^{12}$, length 19, 16 ones). -/
def vF3a : List Bool := bitsOf [1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The parity word of the family F3b (`11110100`$1^{11}$, length 19, 16 ones). -/
def vF3b : List Bool := bitsOf [1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The parity word of the family F4 (length 65, 49 ones). -/
def vF4 : List Bool := bitsOf
  [1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1,
   0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1]

/-- The parity word of the family F5 (length 84, 57 ones). -/
def vF5 : List Bool := bitsOf
  [1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1,
   0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1,
   1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1]

/-- The parity word of the family F6 (`0111111`, length 7, 6 ones). -/
def vF6 : List Bool := bitsOf [0, 1, 1, 1, 1, 1, 1]

/-- **The lemma on family certificates (explicit families, computer-assisted)**. Statement in the written proof: "these five tuples satisfy (c1) to (c4)."
The five tuples `(b, d, a, e, v, w₀, M)`: F3a `(3, 1, 3, 4, vF3a, 372687, 372690)`, F3b `(3, 2, 3, 4, vF3b, 372686, 372690)`,
F4 `(3, 1, 4, 8, vF4, 39051710781796416522, 2814852185205530711610)`,
F5 `(3, 1, 5, 4, vF5, 159802804242097314258514, 620811730690514722953165)`, F6 `(6, 1, 2, 1, vF6, 75, 75)`.
The $w_{\min}$ of the table (5, 5, 6, 9, 3) are not needed for the conclusion and are not put into the statement (that `WminCond` holds from `w_min` on was
checked numerically). $\mathrm{ord}_K(b) = M$ is not claimed. -/
def famCerts_stmt : Prop :=
  FamCert 3 1 3 4 vF3a 372687 372690 ∧
  FamCert 3 2 3 4 vF3b 372686 372690 ∧
  FamCert 3 1 4 8 vF4 39051710781796416522 2814852185205530711610 ∧
  FamCert 3 1 5 4 vF5 159802804242097314258514 620811730690514722953165 ∧
  FamCert 6 1 2 1 vF6 75 75

/-- **The combination (families and the theorem on rational readers)** (the form of the proof of the one-state corollary, for the whole family). For a family
satisfying (c1) to (c4) with `2q^2 ≤ a` and `L_q ∣ e`, every reader with `q` states (wide form) whose relation is transitive and forward well-founded satisfies
`¬ R(x, T^t x)` for arbitrarily large elements `x` of the family. The assumptions are those of `famThm_stmt` and `lemma3bGen_stmt` combined. -/
def orbitFam_stmt.{u} : Prop :=
  ∀ (b d a e : ℕ) (v : List Bool) (w0 M : ℕ), 2 ≤ b → 1 ≤ d → d < b → 1 ≤ a → 1 ≤ e →
    1 ≤ v.length → FamCert b d a e v w0 M →
    ∀ (Q : Type u) [Fintype Q] (D : RatReader ℕ Q),
      2 * Fintype.card Q ^ 2 ≤ a → lcmUpTo (Fintype.card Q) ∣ e →
      PosTrans (ratRel b D) → PosFwdWF (ratRel b D) →
      ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧ ¬ ratRel b D x (T^[v.length] x)

/-- **The corollary on one-state readers ($Q = 1$, base 3)**. Statement in the written proof: "every reader with one state in base $b$
whose relation $R$ is transitive and well-founded satisfies $\neg R(x, T^tx)$ for infinitely many (arbitrarily large) $x$ (in base 3, $t = 19$)." Uses the
family F3a. The reader is the one-state wide form (including standard one-state readers), reading from the low digits, transitive and forward well-founded. -/
def orbitQ1b3_stmt.{u} : Prop :=
  ∀ (Q : Type u) [Fintype Q], Fintype.card Q = 1 → ∀ D : RatReader ℕ Q,
    PosTrans (ratRel 3 D) → PosFwdWF (ratRel 3 D) →
    ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧ ¬ ratRel 3 D x (T^[19] x)

/-- **The corollary on one-state readers ($Q = 1$, base 6)** (as `orbitQ1b3_stmt`, with $t = 7$ in base 6 and the family F6). -/
def orbitQ1b6_stmt.{u} : Prop :=
  ∀ (Q : Type u) [Fintype Q], Fintype.card Q = 1 → ∀ D : RatReader ℕ Q,
    PosTrans (ratRel 6 D) → PosFwdWF (ratRel 6 D) →
    ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧ ¬ ratRel 6 D x (T^[7] x)

end Collatz.Buchi.R3.RatRd
