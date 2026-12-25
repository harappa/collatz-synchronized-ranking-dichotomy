/-
Foundations for the theorem on rational readers (transitive, forward well-founded relations of rational readers)
in the accompanying paper. The statements are in `Statements.lean`.
No proofs are placed here (definitions only).

Source: the definitions and the proof of the theorem on rational readers
in the accompanying paper.


**Reading conventions (the definitions of the paper)**
* Base `b ≥ 2`, letters are natural numbers (the digits of `Nat.digits b`, all `< b`). The canonical word of a positive integer `x` is `Nat.digits b x`
  (arranged **from the low digit**, the last letter nonzero). The value is `Nat.ofDigits b`. The definition is the same for bases that are not powers of 2 and
  for bases `2^e` (one digit of base `2^e` is one letter; readers that read numbers of base `2^e` as binary words are not treated).
* Readers are one-way and non-deterministic, with two independent heads. One transition reads **at most one letter on each tape** (`Option σ`).
  There is no end marker (acceptance means having read both words exactly to the end and being in an accepting state).
* The paper's standard readers have "exactly one initial state" and "no `(ε,ε)` transitions". `RatReader` here allows a **set** of initial states
  (`init`) and `(ε,ε)` transitions, a **wider** definition. Standard readers are the special case satisfying `SingleStart` and `NoEps`.
  Claims for the wider definition include the content of the remarks on sets of initial states and on removing `(ε,ε)` transitions (with the same `q`).
* The number of states `q` is `Fintype.card Q` (including the initial states).
* Well-foundedness is **forward**: there is no infinite sequence `z` of positive integers with `R (z i) (z (i+1))` for all `i`
  (`PosFwdWF`; the definition of the paper). Read in the usual set-theoretic direction (no sequence with
  `R (z (i+1)) (z i)`), the theorem on rational readers is false (`stdDirCounter_stmt` of `Statements.lean`).
-/
import Mathlib
import CollatzProof.Buchi.LemmaB

set_option autoImplicit false

namespace Collatz.Buchi.R3.RatRd

universe u v

/-- **A rational reader** (a widened form of the written proof's standard readers). `σ` is the type of letters and `Q` the type of states (finiteness is assumed where
it is used, as `[Fintype Q]`).
* `init p`: `p` is an initial state (for a standard reader with initial state `s₀`, `init = (· = s₀)`).
* `accept q`: `q` is an accepting state (`F` of the written proof).
* `step p α β p'`: a transition from `p` to `p'` reading `α` on the first tape (`none` means nothing is read) and `β` on the second
  (`Δ ⊆ Q × (Σ ∪ {ε}) × (Σ ∪ {ε}) × Q` of the written proof). `(none, none)` is also allowed (standard readers do not allow it: `NoEps`). -/
structure RatReader (σ : Type v) (Q : Type u) where
  init : Q → Prop
  accept : Q → Prop
  step : Q → Option σ → Option σ → Q → Prop

namespace RatReader

variable {σ : Type v} {Q : Type u}

/-- `D.Run p u w q`: there is a path from state `p` to `q` whose label is exactly `(u, w)` (the "paths" and "labels" of the written proof).
The first transition of the path reads the first letters (the low digits) of the two words. -/
inductive Run (D : RatReader σ Q) : Q → List σ → List σ → Q → Prop
  | refl (p : Q) : Run D p [] [] p
  | cons {p p' q : Q} {α β : Option σ} {u w : List σ} :
      D.step p α β p' → Run D p' u w q → Run D p (α.toList ++ u) (β.toList ++ w) q

/-- `D` accepts the pair of words `(u, w)`: there is a path from an initial state to an accepting state whose label is exactly `(u, w)`. -/
def Accepts (D : RatReader σ Q) (u w : List σ) : Prop :=
  ∃ p q, D.init p ∧ D.accept q ∧ D.Run p u w q

/-- There are no `(ε, ε)` transitions (as for the written proof's standard readers). -/
def NoEps (D : RatReader σ Q) : Prop :=
  ∀ p q, ¬ D.step p none none q

/-- There is exactly one initial state (as for the written proof's standard readers). -/
def SingleStart (D : RatReader σ Q) : Prop :=
  ∃ s₀ : Q, ∀ p, D.init p ↔ p = s₀

end RatReader

/-- The relation expressed by the reader `D` in base `b` (as in the written proof): `R_D(x, y) :⟺ D` accepts `(⟨x⟩_b, ⟨y⟩_b)` (from the low digits).
For `x = 0` it reads `Nat.digits b 0 = []`, but the claims use only properties on the positive integers (`PosTrans`, `PosFwdWF`). -/
def ratRel {Q : Type u} (b : ℕ) (D : RatReader ℕ Q) (x y : ℕ) : Prop :=
  D.Accepts (Nat.digits b x) (Nat.digits b y)

/-- The relation expressed by a reader reading from the leading digit (the corollary for such readers in the written proof): the canonical words are read reversed. -/
def ratRelMSB {Q : Type u} (b : ℕ) (D : RatReader ℕ Q) (x y : ℕ) : Prop :=
  D.Accepts (Nat.digits b x).reverse (Nat.digits b y).reverse

/-- The relation of the core lemma, `S(k, l) :⟺ D` accepts `(P d^k, P d^l)` (as in the written proof). -/
def kRel {σ : Type v} {Q : Type u} (D : RatReader σ Q) (P : List σ) (d : σ) (k l : ℕ) : Prop :=
  D.Accepts (P ++ List.replicate k d) (P ++ List.replicate l d)

/-- `x_k := val_b(P d^k)` (as in the written proof). -/
def xk (b : ℕ) (P : List ℕ) (d k : ℕ) : ℕ :=
  Nat.ofDigits b (P ++ List.replicate k d)

/-- Transitive on the positive integers (as in the written proof). -/
def PosTrans (R : ℕ → ℕ → Prop) : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → R x y → R y z → R x z

/-- **Forward** well-founded on the positive integers (as in the written proof): there is no infinite sequence `z` of positive integers with `R (z i) (z (i+1))` for all
`i`. Irreflexivity follows from well-foundedness (`z i := x`). Neither irreflexivity nor automaticity is assumed separately. -/
def PosFwdWF (R : ℕ → ℕ → Prop) : Prop :=
  ¬ ∃ z : ℕ → ℕ, (∀ i, 0 < z i) ∧ ∀ i, R (z i) (z (i + 1))

/-- Well-foundedness in the usual set-theoretic direction (for comparison only): no infinite sequence of positive integers has `R (z (i+1)) (z i)` for all `i`.
 -/
def PosStdWF (R : ℕ → ℕ → Prop) : Prop :=
  ¬ ∃ z : ℕ → ℕ, (∀ i, 0 < z i) ∧ ∀ i, R (z (i + 1)) (z i)

/-- `L_q := lcm(1, 2, …, q)` (as in the written proof). `lcmUpTo 0 = 1`. -/
def lcmUpTo (q : ℕ) : ℕ :=
  (Finset.Icc 1 q).lcm id

/-! ## The side of orbits (as in the written proof) -/

open Collatz.Buchi (T)

/-- `C(v)` of a parity word `v ∈ {0,1}^t` (the recursion of the written proof): 0 for the empty word; after a word of length `L`, an odd step
(`v_L = 1`) gives `C ↦ 3C` and an even step (`v_L = 0`) gives `C ↦ C + 2^L`. The state is `(C, L)`. -/
def parC (v : List Bool) : ℕ :=
  (v.foldl (fun s c => (if c then 3 * s.1 else s.1 + 2 ^ s.2, s.2 + 1)) (0, 0)).1

/-- The parity word of the first `t = v.length` steps of `x` is `v` (as in the written proof: `v_L = 1 ⟺ T^L(x)` is odd). -/
def ParWord (x : ℕ) (v : List Bool) : Prop :=
  ∀ (L : ℕ) (h : L < v.length), (T^[L] x % 2 = 1 ↔ v[L] = true)

/-- `K := 3^p - 2^t` (`p` the number of 1s of `v`, `t = v.length`; as in the written proof). -/
def famK (v : List Bool) : ℤ :=
  3 ^ v.count true - 2 ^ v.length

/-- `δ := d(b^e - 1)/(b - 1) = ∑_{i<e} d b^i` (as in the written proof). -/
def deltaE (b d e : ℕ) : ℕ :=
  Nat.ofDigits b (List.replicate e d)

/-- `ℓ_a := d(1 - b^{-a})/(b - 1)` (as in the written proof, a rational). -/
def ellA (b d a : ℕ) : ℚ :=
  (d : ℚ) * (1 - 1 / (b : ℚ) ^ a) / ((b : ℚ) - 1)

/-- `λ := 2^t δ / K` (as in the written proof, a rational). -/
def famLam (b d e : ℕ) (v : List Bool) : ℚ :=
  2 ^ v.length * (deltaE b d e : ℚ) / (famK v : ℚ)

/-- The hypotheses (c1) to (c4) of the orbit-family theorem (as in the written proof). The certificate is `(w₀, M)`. No factorization or primality is involved. -/
structure FamCert (b d a e : ℕ) (v : List Bool) (w0 M : ℕ) : Prop where
  /-- (c1) `K > 0`. -/
  c1 : 0 < famK v
  /-- (c2) `K ∣ 2^t δ b^{w₀} - C(v)`. -/
  c2 : famK v ∣ 2 ^ v.length * (deltaE b d e : ℤ) * (b : ℤ) ^ w0 - (parC v : ℤ)
  /-- `M ≥ 1` of (c3). -/
  c3pos : 1 ≤ M
  /-- (c3) `b^M ≡ 1 (mod K)`. -/
  c3 : (b : ℤ) ^ M ≡ 1 [ZMOD famK v]
  /-- The left part of (c4): `ℓ_a < λ`. -/
  c4lo : ellA b d a < famLam b d e v
  /-- The right part of (c4): `λ < ℓ_a + b^{-a}`. -/
  c4hi : famLam b d e v < ellA b d a + 1 / (b : ℚ) ^ a

/-- "`w ≥ w_min`" (as in the written proof). `w_min` is the least `w` with "`w ≥ a` and `b^w (2^t δ - K ℓ_a) ≥ C + K`";
under (c4) the left-hand side is monotone in `w`, so `w ≥ w_min ⟺ WminCond … w`. -/
def WminCond (b d a e : ℕ) (v : List Bool) (w : ℕ) : Prop :=
  a ≤ w ∧ (parC v : ℚ) + (famK v : ℚ) ≤
    (b : ℚ) ^ w * (2 ^ v.length * (deltaE b d e : ℚ) - (famK v : ℚ) * ellA b d a)

/-- Builds a parity word from a sequence of natural numbers 0 and 1 (`1` is an odd step). -/
def bitsOf (l : List ℕ) : List Bool :=
  l.map (fun c => decide (c = 1))

/-! ## Definitions shared by the proof modules (not in the statements; they appear in the types of the lemmas shared between the modules) -/

/-- A path reading only runs of a single letter `d`: `D.DRun d s x y f :⟺ D.Run s (d^x) (d^y) f` (the stretch `σ` after the cut in the written proof;
both tapes read only the letter `d`, so only the numbers of letters read on the two tapes count). -/
def RatReader.DRun {σ : Type v} {Q : Type u} (D : RatReader σ Q) (d : σ) (s : Q) (x y : ℕ) (f : Q) :
    Prop :=
  D.Run s (List.replicate x d) (List.replicate y d) f

/-- The transposed reader (the corollary for readers reading from the leading digit in the written proof): the same states, transitions reversed, initial set the
accepting set of `D`, and accepting set the initial set of `D`. -/
def RatReader.transpose {σ : Type v} {Q : Type u} (D : RatReader σ Q) : RatReader σ Q where
  init := D.accept
  accept := D.init
  step p α β p' := D.step p' α β p

/-- The sequence of the congruence argument (case B of the core lemma): `x_0 = x₀`, `x_{i+1} = 1 + n' (x_i / m)` (`1 + n' x_i / m` in the written proof if `m ∣ x_i`). -/
def k4seq (m n' x0 : ℕ) : ℕ → ℕ
  | 0 => x0
  | i + 1 => 1 + n' * (k4seq m n' x0 i / m)

/-- Reader of the counterexample on the direction of well-foundedness (`stdDirCounter_stmt`): state 0 reads both tapes letter by letter; a transition reading
only the second tape leads to state 1, where only the second tape is read. State 1 is accepting. Accepted: pairs where "the first word is strictly shorter". -/
def lenLtReader : RatReader ℕ (Fin 2) where
  init p := p = 0
  accept p := p = 1
  step p α β p' := (p = 0 ∧ p' = 0 ∧ α.isSome ∧ β.isSome) ∨ (p' = 1 ∧ α = none ∧ β.isSome)

/-- Binary modular exponentiation with fuel (structural recursion; used to check (c2) and (c3) of the family certificates with `decide +kernel`).
If `2 ^ fuel > n`, then `powModF fuel a n m = a ^ n % m` (`powModF_eq` of module `U_ORB1`). -/
def powModF : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, n, m =>
    if n = 0 then 1 % m
    else
      let h := powModF fuel a (n / 2) m
      if n % 2 = 0 then (h * h) % m else (h * h % m) * (a % m) % m

end Collatz.Buchi.R3.RatRd
