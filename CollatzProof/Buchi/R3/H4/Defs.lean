import CollatzProof.Buchi.R3.H4.Statements

/-!
# Shared definitions of `R3/H4` (no `sorry`)

All implementation modules `U_*.lean` import this file.
The density definitions (`cnt`, `UDZero`, `LDGe`, `EPrec`, `DescOff`, `DescWaitOff`, `RegRecognized`, `fLow`, `fUp`) and
the statements of the main theorems (`…_stmt`) are in `Statements.lean` and are not added here.
The existing components (`Collatz.Buchi.T`, `encPair`, `RelRecognizedBy`; `Dig`, `GoodPt`, `KillAll`, `lw`,
`encTop`, `RelRecognizedTop` of `TopShort`; `T_iter_add` of `AutoWF`, and others) are visible through the imports of `Statements.lean`.

Written proof: `H4.densS`, `H4.densSUp`,
and the pumping that widens the window (proof sketch).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

/-! ## Tail machines in least-significant-digit alignment (modules `U_U3`, `U_U6`, `U_U14`; `Rich` of the window-widening pumping, read from the least significant digit) -/

section Low

variable {τ : Type u} (k : ℕ) (N : DFA (ℕ × ℕ) τ)

/-- Tail acceptance: from state `q`, read the letters `(d, 0)` (0 on the `x` side) from the least significant digit. -/
def accL (q : τ) (w : List ℕ) : Prop := N.evalFrom q (w.map (fun d => (d, 0))) ∈ N.accept

/-- A word whose most significant digit is nonzero. -/
def NzLast (w : List ℕ) : Prop := ∃ h : w ≠ [], w.getLast h ≠ 0

/-- Good state: once the upper word `v` (most significant digit nonzero) is fixed, every middle word `z` has a lower complement `φ`. -/
def goodL (q : τ) : Prop :=
  ∃ v, Dig k v ∧ NzLast v ∧ ∀ z, Dig k z → ∃ φ, Dig k φ ∧ accL N q (φ ++ z ++ v)

/-- `w` kills `q`: whatever is added below `w`, the result is not accepted. -/
def killsL (q : τ) (w : List ℕ) : Prop := ∀ φ, Dig k φ → ¬ accL N q (φ ++ w)

/-- A word that kills every state that is not good. -/
def KillAllL (w : List ℕ) : Prop := ∀ q, ¬ goodL k N q → killsL k N q w

/-- Good point (least-significant-digit alignment): there is a lower word `u` aligned with the digits of `x` such that the state after reading is good. -/
def GoodPtL (x : ℕ) : Prop :=
  ∃ u, Dig k u ∧ u.length = (Nat.digits k x).length ∧
    goodL k N (N.evalFrom N.start (List.zip u (Nat.digits k x)))

/-- Rich set (`Rich` of the pumping, read from the least significant digit): upper part `v` fixed, middle part `z` free, lower complement `c z` bounded. -/
def LRich (D : Set ℕ) : Prop :=
  ∃ (c : List ℕ → List ℕ) (v : List ℕ) (B : ℕ), Dig k v ∧ NzLast v ∧
    (∀ z, Dig k z → Dig k (c z) ∧ (c z).length ≤ B) ∧
    ∀ z, Dig k z → Nat.ofDigits k (c z ++ z ++ v) ∈ D

end Low

/-! ## Bounded families in leading-digit alignment (modules `U_U7`–`U_U9` and `U_U15*`) -/

/-- A family whose complements have bounded length (`TopShort.Fam` with `(c z).length ≤ Bc` and the digit condition on the words of `Lp` added). -/
def FamB (k : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ (Bc : ℕ) (w0 : List ℕ) (c : List ℕ → List ℕ) (Lp : List ℕ → Prop) (β₁ β₂ : List ℕ) (top : ℕ),
    Dig k w0 ∧ (∀ z, Dig k z → Dig k (c z) ∧ (c z).length ≤ Bc) ∧ Lp [] ∧
    (∀ β β', Lp β → Lp β' → Lp (β ++ β')) ∧ Lp β₁ ∧ Lp β₂ ∧
    β₁.length = β₂.length ∧ Nat.ofDigits k β₁ < Nat.ofDigits k β₂ ∧ 1 ≤ top ∧
    (∀ β, Lp β → Dig k β) ∧
    ∀ z, Dig k z → ∀ β, Lp β →
      P (Nat.ofDigits k (w0 ++ z ++ c z ++ β) + k ^ (w0 ++ z ++ c z ++ β).length * top)

/-! ## Machines for $E_\prec$ (modules `U_U11s`, `U_U11a`, `U_U12`) -/

open Classical in
/-- A machine that reads while dropping trailing `(0,0)` (`σ × Bool`: the current state and "accepted up to the last nonzero letter"). -/
noncomputable def padClose {τ : Type u} (N : DFA (ℕ × ℕ) τ) : DFA (ℕ × ℕ) (τ × Bool) where
  step qb p := if p = (0, 0) then (N.step qb.1 p, qb.2)
    else (N.step qb.1 p, decide (N.step qb.1 p ∈ N.accept))
  start := (N.start, decide (N.start ∈ N.accept))
  accept := {qb | qb.2 = true}

/-- A machine that reads from the least significant digit and emits pairs (Mealy type, the output is a word). It reads an input digit `d` and emits a
word of pairs `(digit of T n, digit of n)` (it may lag). At the end of the input, `fin` emits the remaining pairs (`none` means that the branch fails). -/
structure PairTrans (ρ : Type) where
  start : ρ
  step : ρ → ℕ → ρ × List (ℕ × ℕ)
  fin : ρ → Option (List (ℕ × ℕ))

/-- The state after reading the word `w` from state `q`, and the word of pairs emitted. -/
def PairTrans.run {ρ : Type} (M : PairTrans ρ) : ρ → List ℕ → ρ × List (ℕ × ℕ)
  | q, [] => (q, [])
  | q, d :: w =>
    let r := M.step q d
    let s := M.run r.1 w
    (s.1, r.2 ++ s.2)

/-- The output when the word `w` has been read completely (`none` if the branch fails). -/
def PairTrans.out {ρ : Type} (M : PairTrans ρ) (w : List ℕ) : Option (List (ℕ × ℕ)) :=
  (M.fin (M.run M.start w).1).map (fun t => (M.run M.start w).2 ++ t)

/-- Specification of a family of branches of a digit transducer for `T`: on every input some branch succeeds, and the output of a succeeding branch is
the pair word of `T n` and `n` (`encPair`, minimally padded) followed by `(0,0)` letters (one for each trailing 0 of the input). -/
def TransSpec (k : ℕ) {ρ : Type} {b : ℕ} (tr : Fin b → PairTrans ρ) : Prop :=
  (∀ w, Dig k w → ∃ i, (tr i).out w ≠ none) ∧
  ∀ w, Dig k w → ∀ i o, (tr i).out w = some o →
    ∃ p, o = encPair k (T (Nat.ofDigits k w)) (Nat.ofDigits k w) ++ List.replicate p (0, 0)

end Collatz.Buchi.R3.H4
