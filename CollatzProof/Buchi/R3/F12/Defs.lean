import CollatzProof.Buchi.R3.F12.Statements
import CollatzProof.Buchi.TopShort
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Real.Irrational

/-!
# Definitions for the modules of `R3/F12` (definitions for the F0 files and predicates for the F1 files)

Definitions only (no proofs).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F12

open Collatz.Buchi Collatz.Buchi.TopShort

/-- The written proof's $\omega(u) := k^{\lvert\omega\rvert}u + [\omega]$ (`w` is the digit list starting from the least significant digit). -/
def wv (k : ℕ) (w : List ℕ) (u : ℕ) : ℕ := k ^ w.length * u + Nat.ofDigits k w

/-- The written proof's "$Y$ begins with $p$": $Y = \omega(p)$ for some word $\omega$ (leading zeros allowed). -/
def StartsWith (k p Y : ℕ) : Prop := ∃ w, Dig k w ∧ Y = wv k w p

/-- The written proof's $\lvert u\rvert$ (the number of base-$k$ digits). -/
def nd (k u : ℕ) : ℕ := (Nat.digits k u).length

/-- Determinization of the reversed language: `revDFA N` accepts `w.reverse` if and only if `N` accepts the word `w` read from the least significant end
(`rev_accepts`). A state `S` records where the state of `N` must lie, after reading the remaining (lower) part, for acceptance. -/
def revDFA {τ : Type*} (N : DFA (ℕ × ℕ) τ) : DFA (ℕ × ℕ) (Set τ) where
  step S a := {q | N.step q a ∈ S}
  start := N.accept
  accept := {S | N.start ∈ S}

/-- The written proof's $\delta_0(\sigma, d)$: digit `d` on the lower track and 0 on the upper track. -/
def dstep {τ : Type*} (N : DFA (ℕ × ℕ) τ) (S : Set τ) (d : ℕ) : Set τ := (revDFA N).step S (d, 0)

/-- Advance by a digit list `w` read from the top (most significant digit first). -/
def dsteps {τ : Type*} (N : DFA (ℕ × ℕ) τ) (S : Set τ) (w : List ℕ) : Set τ := w.foldl (dstep N) S

/-- The written proof's $s(u) := \delta_0^*(q_0, \text{digits of } u)$. -/
def topSt {τ : Type*} (N : DFA (ℕ × ℕ) τ) (k u : ℕ) : Set τ :=
  dsteps N (revDFA N).start (Nat.digits k u).reverse

/-- From `s`, the state `s'` is reachable by a word of length `n` whose letters satisfy `A`. -/
def ReachIn {σ α : Type*} (δ : σ → α → σ) (A : α → Prop) (s : σ) (n : ℕ) (s' : σ) : Prop :=
  ∃ w : List α, (∀ a ∈ w, A a) ∧ w.length = n ∧ w.foldl δ s = s'

def Reach {σ α : Type*} (δ : σ → α → σ) (A : α → Prop) (s s' : σ) : Prop := ∃ n, ReachIn δ A s n s'

/-- The written proof's "recurrent" (belonging to a closed strongly connected component): every state reachable from `s` can return to `s`. -/
def Recurrent {σ α : Type*} (δ : σ → α → σ) (A : α → Prop) (s : σ) : Prop :=
  ∀ s', Reach δ A s s' → Reach δ A s' s

/-- The conclusion of `F12.common_length`, written with the generator `g` fixed (`F12.f1_land` and `F12.f1_ycons` of F1 share the same `g`):
(a) every loop length at `s0` is a multiple of `g`. (b) From every state reachable from `s0` by a length that is a multiple of `g`,
to any target `t` reachable from `s0`, there is a word of a **common length** `Λ` (which can be taken arbitrarily large). -/
def LoopGen {σ α : Type*} (δ : σ → α → σ) (A : α → Prop) (s0 : σ) (g : ℕ) : Prop :=
  1 ≤ g ∧ (∀ n, ReachIn δ A s0 n s0 → g ∣ n) ∧
    ∀ t, Reach δ A s0 t → ∀ B0, ∃ Λ, B0 ≤ Λ ∧
      ∀ s', (∃ n, g ∣ n ∧ ReachIn δ A s0 n s') → ReachIn δ A s' Λ t

/-- The conclusion of `F12.f1_pin3` in F1 (in a form that does not expose $D_0$ of the product machine $\mathcal C \times \mathbb Z/3^{R'}$): for some $c_0 \ge 1$
independent of `R'`, for every $V^*$ with $V^* \equiv p \pmod{3^{c_0}}$, every `τ0` reachable from $q = s(p)$, and every word `ζ` (a digit list from the least
significant digit; reading `ζ` from the top starting at `τ0` gives `q`), one can append a word `α` below `p` so as to reach the state `τ0`, and the number obtained by further
appending `ζ` is $V^*$ modulo $3^{R'}$. -/
def Pin3Prop {τ : Type*} (N : DFA (ℕ × ℕ) τ) (k p c0 : ℕ) : Prop :=
  1 ≤ c0 ∧ ∀ (R' V : ℕ) (τ0 : Set τ) (ζ : List ℕ), Dig k ζ →
    Reach (dstep N) (fun d => d < k) (topSt N k p) τ0 → dsteps N τ0 ζ.reverse = topSt N k p →
    V ≡ p [MOD 3 ^ c0] →
    ∃ α, Dig k α ∧ topSt N k (wv k α p) = τ0 ∧ wv k (ζ ++ α) p ≡ V [MOD 3 ^ R']

/-- The conclusion of (MR) and (MR′), written in terms of the machine reading from the top: `κ` is a digit list from the least significant digit such that, whatever word `β`
(a list in top-down reading order) is put in front, reading `β` and then `κ` from the top, starting at some state of the component of `q = s(p)`, ends at `q`. -/
def MRProp {τ : Type*} (N : DFA (ℕ × ℕ) τ) (k p : ℕ) (κ : List ℕ) : Prop :=
  Dig k κ ∧ ∀ β : List ℕ, Dig k β → ∃ τ0, Reach (dstep N) (fun d => d < k) (topSt N k p) τ0 ∧
    dsteps N τ0 (β ++ κ.reverse) = topSt N k p

/-- The "well-formed triple" of the one-step lemma of F1: `F` is a finite set of good numbers, `w` is a word, and `dstar` is a digit with $\gcd(d_\star, k) = 1$.
(I1) $a < k^{\lvert w\rvert}$ and $R(a, w(p))$; (I2) the least significant digit of $w$ is $d_\star$; (I3) if $3 \nmid k$, then
$3 \nmid w(p)$. -/
def WellFormed (k B p dstar : ℕ) (R : ℕ → ℕ → Prop) (F : Finset ℕ) (w : List ℕ) : Prop :=
  Dig k w ∧ (∀ a ∈ F, Good B a ∧ a < k ^ w.length ∧ R (wv k w p) a) ∧ w.head? = some dstar ∧
    (¬ 3 ∣ k → ¬ 3 ∣ wv k w p)

end Collatz.Buchi.R3.F12
