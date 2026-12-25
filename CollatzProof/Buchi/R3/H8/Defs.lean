import CollatzProof.Buchi.R3.H8.Statements
import CollatzProof.Buchi.AutoWFOdd
import CollatzProof.Buchi.AutoWFAcc
import CollatzProof.Buchi.R3.H5.U_U5c
import CollatzProof.Buchi.R3.H5.U_U3

/-!
# Shared definitions of `R3/H8` (no `sorry`)

All the implementation files `U_*.lean` import this file.
The statements are in `Statements.lean` (the guard hit `guardHit_stmt` and the barrier for even bases `evenGuard_stmt`).

**Reuse of `R3/H5`** (no `sorry`, the three standard axioms): the first two lemmas of the written proof, two auxiliary facts and the window lemma are already
implemented in `R3/H5` from the same informal argument. This file imports the implementation modules of `R3/H5`, and each module uses them: `H5.exclFamily`
(the exclusion family for items (a), (b), (e) of the proof of `guardHit_stmt`: minimality of `x*`, preservation of the type, and transfer of exclusion,
`U_U1b`), `H5.factor_of_window` (decomposition of the digit sequence from an occurrence of `u` in a window, `U_U1b`), `H5.badWindow_count`, `H5.winCount`,
`H5.decay_exists`, `H5.avoid_card` (the window lemma and the counting of blocks, `U_U3`), `H5.iter_add` (Terras, with the exponent explicit via `sig`, `U_U0`),
`H5.U5c.seed_eq`, `H5.U5c.wd_length`, `H5.U5c.ofDigits_wd`, `H5.U5c.dig_wd`, `H5.U5c.digits_of_canon`, `H5.U5c.canon_append` (the value and digits of `x(s)`,
`U_U5c`), `H5.U1b.digits_ofDigits_of_canon`. The `typ` of `R3/H5` has the same definition as the $\mu$ of the written proof (`Dig k α` is `∀ d ∈ α, d < k`).

Existing components used (read only, unchanged): `Collatz.Buchi.T`, `padTo`, `encPair`, `map_fst_encPair`, `map_snd_encPair`,
`exists_three_pow_gt` (`LemmaB.lean`), `Collatz.Buchi.AutoWF.T_iter_add`, `T_iter_mersenne_mul`,
`le_two_pow_T_iter` (`AutoWFOdd.lean`), `Collatz.Buchi.AutoWFAccAux.mk3`, `dDFA`, `dDFA_evalFrom`, `interH`,
`interH_evalFrom` (`AutoWFAcc.lean`), `Collatz.Buchi.R3.F56.lift_target` (`F56/UA.lean`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H8

open Collatz.Buchi

universe u

/-! ## The split relation and its machine -/

/-- `≺'' := ≺_{D'} ∪ (D' × D'^c)` (`D' = d0 + 2^c ℕ`, `d0 < 2^c`). `splitRel R c d0 y x` means "`y ≺'' x`". -/
def splitRel (R : ℕ → ℕ → Prop) (c d0 : ℕ) : ℕ → ℕ → Prop := fun y x =>
  (R y x ∧ y % 2 ^ c = d0 ∧ x % 2 ^ c = d0) ∨ (y % 2 ^ c = d0 ∧ x % 2 ^ c ≠ d0)

/-- The machine recognizing `≺''`: the product of `N` and the machine `dDFA k c ∅` that tracks `k^i`, `y`, `x` modulo `2^c` (the transitions are
those of `interH`). Only the set of accepting states is made into the formula of `splitRel`. The state type is `τ × (Fin _ × Fin _ × Fin _)`,
its universe is that of `τ` (`Type (max u 0) = Type u`), and `Fintype` is inferred automatically. -/
def splitDFA {τ : Type u} (k : ℕ) (N : DFA (ℕ × ℕ) τ) (c d0 : ℕ) :
    DFA (ℕ × ℕ) (τ × (Fin (2 ^ c) × Fin (2 ^ c) × Fin (2 ^ c))) where
  step s a := (AutoWFAccAux.interH N (AutoWFAccAux.dDFA k c ∅)).step s a
  start := (N.start, AutoWFAccAux.mk3 c 1 0 0)
  accept := {s | (s.1 ∈ N.accept ∧ s.2.2.1.val = d0 ∧ s.2.2.2.val = d0) ∨
    (s.2.2.1.val = d0 ∧ s.2.2.2.val ≠ d0)}

example {τ : Type u} [Fintype τ] (c : ℕ) :
    Fintype (τ × (Fin (2 ^ c) × Fin (2 ^ c) × Fin (2 ^ c))) := inferInstance

end Collatz.Buchi.R3.H8
