/-
Statements of theorem `Z03.z03skPrime_stmt`, lemma `Z03.z03p_stmt`, the corollary, and the remark, and the transcription `MaynardThm34Hyp` of
Theorem 3.4 of Maynard (arXiv:1405.2593v2, version of 2014-12-16, p. 3).
No proofs are given here (statements only).

Source: theorem `Z03.z03skPrime_stmt` and lemma `Z03.z03p_stmt` with their proofs in the written proof.

It is included as a conditional theorem with Theorem 3.4 of Maynard as a hypothesis (it is not counted among the main results).
**Remark on its standing**: theorem `Z03.z03skPrime_stmt` and the corollary hold also when the map is replaced by $\lfloor n/2\rfloor$ (they are false for the constant 0 and for $2n$).
So what this barrier shows is that "the class of multiplicatively invariant relations cannot express even a trivial descent"; it is not a difficulty specific to Collatz.
The corollary is expected to follow without Maynard as well (build a 2-cycle by an argument of Feferman–Vaught type and the Chinese remainder theorem) [proof sketch; the theorem of that type is
recalled from memory and not checked against a primary source; not to be used as a basis downstream].
The model is the form that derives a fixed hypothesis from a transcription of an original text. Here the direction is
reversed: **the hypothesis `MaynardThm34Hyp` is written in a form close to the original statement**, and it is brought down to the weak form `MaynardFixedTwo` used in the written proof
by bridge lemmas in Lean.

Reuse of existing definitions: `T` (`LemmaB.lean`, `Collatz.Buchi.T`). Since `R3/` has no definitions
of finite cycles, permutations of primes, or the multiplicative language, they are defined here.
-/
import CollatzProof.Buchi.LemmaB
import Mathlib.ModelTheory.Semantics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z03

open Collatz.Buchi

/-! ## 1. Transcription of Theorem 3.4 of Maynard (arXiv:1405.2593v2)

Definitions in §1 (p. 1) of the original: `L = {L₁, …, L_k}` is a set of **distinct** linear forms `L_i(n) = a_i n + b_i`.
**Admissible** means that `∏ L_i(n)` has no fixed prime divisor, i.e. for every prime `p` there is an integer `n_p` such that
`∏_i L_i(n_p)` is coprime to `p`.

Theorem 3.4 of the original (p. 3): fix `m ∈ ℕ` and `ε > 0`. There is `k = exp(O(m))` such that for `x > x₀(ε, m)`,
`x^{7/12+ε} ≤ y ≤ x`, and any admissible `L = {L₁, …, L_k}` with `L_i(n) = a_i n + b_i` (`1 ≤ a_i ≪ (log x)^{1/ε}`, `0 ≤ b_i ≪ x`),
`#{n ∈ [x, x+y] : at least m of the L_i(n) are prime} ≫ y/(log x)^k`.

How it is read:
* A tuple of linear forms is a pair of coefficient lists `a b : Fin k → ℕ` indexed by `Fin k`. "Distinct" is injectivity of the coefficient pairs `(a i, b i)`.
  Since it is "a set `{L₁, …, L_k}`", its size is exactly `k`.
* The implicit constants of `≪` (`A₁`, `A₂`) are quantified universally **after `k` and before `x₀`, `c`**. `x₀` and the constant `c > 0` of `≫`
  may depend on `(m, ε, A₁, A₂)` (the standard reading of asymptotic notation), but **`k` does not depend on `A₁`, `A₂`**. This is the literal order of the original
  (There exists a $k$ … for any admissible set … with … $\ll$ …). There is also a weaker reading that fixes `A` before `k`, but under that reading
  `weak_of_hyp` in `U_BRIDGE.lean` (which builds `A` from the tuple) does not go through. The strong reading is supported by the original proof: $C$ in Theorem 3.1 depends only on $\alpha$ and $\theta$,
  in the proof of Theorem 3.4 one can fix $\alpha$ (e.g. $\alpha = 2$), and $\theta = 1/30 - \epsilon$, so $k = \exp(Cm)$
  does not depend on `A`.
  `c` does not depend on `L` (the original: "for any admissible set"). The original proof does not state that the constants of Hypothesis 1 are uniform in `L`
  ("automatically"). Applying Timofeev's estimate to the moduli $a_iq$ would make them uniform [heuristic assessment].
* The constant `C₀` in `exp(O(m))` may depend on `ε` (after `∀ ε`). `m ∈ ℕ` means `1 ≤ m`, following the convention `ℕ = {1, 2, …}` of §4 of the original.
* `ε` ranges over all `0 < ε`. $\theta = 1/30 - \epsilon$ in the original proof works only for $\epsilon < 1/30$, but the statement is
  monotone in $\epsilon$, so it is equivalent to the form restricted to `ε ≤ 1/60` (this settles in advance the doubt whether the transcription is too strong for large $\epsilon$).
* `n` is an integer in the interval `[x, x+y]` (since `x > x₀` can be taken positive, it is written with natural numbers). "At least `m`" counts
  indices `i`.
* `b_i` satisfies `0 ≤ b_i` as in Theorem 3.4 of the original (wider than "the coefficients are positive integers" in §1; see the remark in
  the docstring of `MaynardThm34Weak`). If admissible, a form with `b_i = 0` must be `L_i(n) = n`. The shift $n \mapsto n+1$
  ($b_i' = a_i + b_i \ge 1$) moves to the range $1 \le b_i$ of Theorem 3.1 (admissibility, distinctness, and `primeCount` are preserved), so
  the difference from the hypotheses of Theorem 3.1 is only apparent.
-/

/-- **Admissible** as in §1 of the original: for every prime `p` there is an integer `n_p` such that `∏_i (a_i n_p + b_i)` is coprime to `p`. -/
def Admissible {k : ℕ} (a b : Fin k → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n : ℤ, IsCoprime (∏ i, ((a i : ℤ) * n + (b i : ℤ))) (p : ℤ)

/-- The number of prime values at `n`: `#{i : L_i(n) is prime}`. -/
def primeCount {k : ℕ} (a b : Fin k → ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => (a i * n + b i).Prime)).card

/-- The left-hand side of Theorem 3.4 of the original: `#{n ∈ [x, x+y] : at least m of the L_i(n) are prime}` (`n` an integer, `x ≥ 0`). -/
noncomputable def clusterCount {k : ℕ} (m : ℕ) (a b : Fin k → ℕ) (x y : ℝ) : ℕ :=
  ((Finset.Icc ⌈x⌉₊ ⌊x + y⌋₊).filter (fun n => m ≤ primeCount a b n)).card

/-- **Transcription of Theorem 3.4 of Maynard** (arXiv:1405.2593v2, p. 3, Theorem 3.4; definitions in §1 on p. 1).
Placed as a hypothesis (not proved). Order of quantifiers: `ε` → `C₀` → `m` → `k` → constants of `≪`
`A₁`, `A₂` → `x₀`, `c` → `x`, `y` → `L` → lower bound.
**Adjustment**: an earlier form was `∃ C₀, ∀ m, ∀ ε` (`C₀` absolute). Under the convention of §4 of the original, implicit
constants may depend on `θ = 1/30 - ε`, and the proof only says "for some suitable constant $C$", so `C₀` is placed after `ε`
(weaker as a hypothesis, i.e. it follows from the earlier form). The order placing the constants of `≪` before `x₀` and `c` matters: reversing it makes the statement false
(if `x₀` did not depend on `A₂`, one could take `b_i` large by the Chinese remainder theorem and make the values composite for every `n` in the interval).
"At least `m`" is counted by the number of indices (Theorem 3.1 of the original uses the set of values; counting indices gives a larger number, so this is the weaker side). -/
def MaynardThm34Hyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℝ, ∀ m : ℕ, 1 ≤ m →
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (C₀ * m) ∧
      ∀ A₁ A₂ : ℝ, 0 < A₁ → 0 < A₂ →
        ∃ x₀ c : ℝ, 0 < c ∧
          ∀ x y : ℝ, x₀ < x → x ^ ((7 : ℝ) / 12 + ε) ≤ y → y ≤ x →
            ∀ a b : Fin k → ℕ,
              (∀ i, 1 ≤ a i ∧ (a i : ℝ) ≤ A₁ * Real.log x ^ (1 / ε)) →
              (∀ i, (b i : ℝ) ≤ A₂ * x) →
              Function.Injective (fun i => (a i, b i)) →
              Admissible a b →
                c * y / Real.log x ^ k ≤ (clusterCount m a b x y : ℝ)

/-- **Weak form** (intermediate in the bridge): `L` is fixed first, and `x₀` and `c` may depend on `L`. The coefficients do not depend on `x`
(the conditions of `≪` are automatic for large `x`). Restricted to `b_i ≥ 1` (matching "the coefficients are positive integers" in §1 of the original and
`1 ≤ a_i, b_i` in Theorem 3.1; narrower than `0 ≤ b_i` in Theorem 3.4 of the original). `y = x`.
`MaynardThm34Hyp → MaynardThm34Weak` is proved in `U_BRIDGE.lean`. -/
def MaynardThm34Weak : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → ε < 5 / 12 →
    ∃ k : ℕ, ∀ a b : Fin k → ℕ, (∀ i, 1 ≤ a i) → (∀ i, 1 ≤ b i) →
      Function.Injective (fun i => (a i, b i)) → Admissible a b →
        ∃ x₀ c : ℝ, 0 < c ∧ ∀ x : ℝ, x₀ < x → c * x / Real.log x ^ k ≤ (clusterCount m a b x x : ℝ)

/-- **The form used in the written proof** (step (4) of the proof of lemma `Z03.z03p_stmt`): for fixed `m` there is `k` such that for every fixed distinct admissible tuple `L` with `b_i ≥ 1`
and every `B`, there is `n > B` at which at least `m` of the `L_i(n)` are prime.
`MaynardThm34Weak → MaynardFixedTwo m` is proved in `U_BRIDGE.lean` (`ε = 1/10`). -/
def MaynardFixedTwo (m : ℕ) : Prop :=
  ∃ k : ℕ, ∀ a b : Fin k → ℕ, (∀ i, 1 ≤ a i) → (∀ i, 1 ≤ b i) →
    Function.Injective (fun i => (a i, b i)) → Admissible a b →
      ∀ B : ℕ, ∃ n : ℕ, B < n ∧ m ≤ primeCount a b n

/-- For checking (`U_CHK.lean`): the form with the admissibility condition **dropped** from the original. This should be false (tuples with `b_i = 0` and even `a_i`
have almost no prime values). Showing that it is false confirms that the condition `Admissible` has an effect. -/
def MaynardThm34NoAdm : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℝ, ∀ m : ℕ, 1 ≤ m →
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (C₀ * m) ∧
      ∀ A₁ A₂ : ℝ, 0 < A₁ → 0 < A₂ →
        ∃ x₀ c : ℝ, 0 < c ∧
          ∀ x y : ℝ, x₀ < x → x ^ ((7 : ℝ) / 12 + ε) ≤ y → y ≤ x →
            ∀ a b : Fin k → ℕ,
              (∀ i, 1 ≤ a i ∧ (a i : ℝ) ≤ A₁ * Real.log x ^ (1 / ε)) →
              (∀ i, (b i : ℝ) ≤ A₂ * x) →
              Function.Injective (fun i => (a i, b i)) →
                c * y / Real.log x ^ k ≤ (clusterCount m a b x y : ℝ)

/-! ## 2. Permutations of primes and finite cycles -/

/-- Extend a permutation `π` of primes to `ℕ` (numbers that are not prime are fixed). -/
def primeExt (π : Equiv.Perm {p : ℕ // p.Prime}) (n : ℕ) : ℕ :=
  if h : n.Prime then (π ⟨n, h⟩ : ℕ) else n

/-- `σ_π` of the written proof: `σ_π(0) = 0`, `σ_π(∏_p p^{e_p}) = ∏_p π(p)^{e_p}` (`σ_π(1) = 1`). -/
noncomputable def sigmaPerm (π : Equiv.Perm {p : ℕ // p.Prime}) (n : ℕ) : ℕ :=
  if n = 0 then 0 else n.factorization.prod (fun p e => primeExt π p ^ e)

/-- "Has no finite cycles" in the written proof: there is no sequence `y₀ ≻ y₁ ≻ ⋯ ≻ y_r = y₀` (`r ≥ 1`).
`y ≺ x` is written `R y x` (`R (T n) n` is "`T(n) ≺ n`"; the same direction as in `R3/F56`). -/
def NoFiniteCycle (R : ℕ → ℕ → Prop) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ y : ℕ → ℕ, (∀ i, i < r → R (y (i + 1)) (y i)) → y r ≠ y 0

/-- The invariance in the hypothesis of the theorem of the written proof: `y ≺ x ↔ σ_π(y) ≺ σ_π(x)` for every permutation `π` of primes fixing each element of `S`. -/
def PermInvariant (S : Finset ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ π : Equiv.Perm {p : ℕ // p.Prime}, (∀ p : {p : ℕ // p.Prime}, (p : ℕ) ∈ S → π p = p) →
    ∀ x y : ℕ, R y x ↔ R (sigmaPerm π y) (sigmaPerm π x)

/-! ## 3. The multiplicative structure `(ℕ, ×)` and definability with parameters (for the corollary) -/

/-- Function symbols of the purely multiplicative language (one binary `×`; no relation symbols; equality belongs to first-order logic). -/
inductive MulFunc : ℕ → Type
  | mul : MulFunc 2

/-- The purely multiplicative language. -/
def Lmul : FirstOrder.Language :=
  { Functions := MulFunc
    Relations := fun _ => Empty }

/-- `(ℕ, ×)`. -/
instance lmulStructure : Lmul.Structure ℕ where
  funMap := fun {n} f v => match n, f with
    | 2, MulFunc.mul => v 0 * v 1
  RelMap := fun {_} r _ => Empty.elim r

/-- "**Definable with parameters**" in the written proof: there are a first-order formula `φ(y, x, c̄)` of the purely multiplicative language and `c̄ ∈ ℕ^r` such that
`y ≺ x ↔ (ℕ, ×) ⊨ φ(y, x, c̄)`. The free variables are `Fin 2 ⊕ Fin r` (`Sum.inl 0` is `y`, `Sum.inl 1` is `x`). -/
def MulDefinableParam (R : ℕ → ℕ → Prop) : Prop :=
  ∃ (r : ℕ) (φ : Lmul.Formula (Fin 2 ⊕ Fin r)) (c : Fin r → ℕ),
    ∀ x y : ℕ, R y x ↔ φ.Realize (Sum.elim ![y, x] c)

/-! ## 4. Statements of the claims of the written proof -/

/-- **Lemma `Z03.z03p_stmt`** (proved in the written proof, with Theorem 3.4 of Maynard as an external dependency):
for every `B ∈ ℕ` there are primes `p < q` (both larger than `B`) and `j ≥ 1` such that `q = T^j(p)` and
`T^i(p)` is odd and `T^i(p) ≥ p` for all `0 ≤ i < j`. (The statement is unconditional; in Lean it is proved under `MaynardThm34Hyp`.) -/
def z03p_stmt : Prop :=
  ∀ B : ℕ, ∃ p q j : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ p < q ∧ 1 ≤ j ∧ q = T^[j] p ∧
    ∀ i, i < j → T^[i] p % 2 = 1 ∧ p ≤ T^[i] p

/-- **Theorem `Z03.z03skPrime_stmt`** (proved, with Theorem 3.4 of Maynard as an external dependency):
let `S` be a finite set of primes and `≺` a relation invariant under every permutation of primes fixing each element of `S`. If `≺` has no
finite cycles, then for every `N₀` there is an odd `n` larger than `N₀` with `T(n) ⊀ n`.
Transitivity, irreflexivity, well-foundedness, and automaticity are not assumed. The conclusion is the negation of descent "at every odd step above `N₀`". -/
def z03skPrime_stmt : Prop :=
  ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ (R : ℕ → ℕ → Prop), PermInvariant S R → NoFiniteCycle R →
    ∀ N₀ : ℕ, ∃ n : ℕ, N₀ < n ∧ n % 2 = 1 ∧ ¬ R (T n) n

/-- **Corollary** (the corollary attached to the theorem in the paper): there is no relation definable with parameters in `(ℕ, ×)` that has no finite cycles
and satisfies `T(n) ≺ n` for all `n > 2`. -/
def z03skCor_stmt : Prop :=
  ∀ R : ℕ → ℕ → Prop, MulDefinableParam R → NoFiniteCycle R → ¬ ∀ n, 2 < n → R (T n) n

/-- **Remark** (at the end of the corresponding part of the written proof, an unlabeled remark in prose): irreflexivity alone is not enough. `y ≺ x :↔ y ≠ x` is invariant
(definable without parameters), irreflexive, satisfies `T(n) ≺ n` for all `n > 2`, and has cycles.
This statement allows definability with parameters, so it is weaker than the remark in the written proof. Strengthened to the parameter-free form it is still true. -/
def z03note_stmt : Prop :=
  let R : ℕ → ℕ → Prop := fun y x => y ≠ x
  PermInvariant ∅ R ∧ MulDefinableParam R ∧ (∀ x, ¬ R x x) ∧ (∀ n, 2 < n → R (T n) n) ∧ ¬ NoFiniteCycle R

/-! ## 5. The conditional main theorems (targets of the implementation) -/

/-- A Lean target (not counted among the main results): lemma `Z03.z03p_stmt` under Theorem 3.4 of Maynard. -/
def z03pCond_stmt : Prop := MaynardThm34Hyp → z03p_stmt

/-- A Lean target (not counted among the main results): theorem `Z03.z03skPrime_stmt` under Theorem 3.4 of Maynard. -/
def z03skPrimeCond_stmt : Prop := MaynardThm34Hyp → z03skPrime_stmt

/-- A Lean target (not counted among the main results): the corollary under Theorem 3.4 of Maynard. -/
def z03skCorCond_stmt : Prop := MaynardThm34Hyp → z03skCor_stmt

end Collatz.Buchi.R3.Z03
