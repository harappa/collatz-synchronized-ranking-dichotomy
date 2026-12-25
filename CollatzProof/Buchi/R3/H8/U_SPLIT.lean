import CollatzProof.Buchi.R3.H8.Defs

/-!
# `R3/H8`, implementation `U_SPLIT`: automaticity and well-foundedness of the split relation

`splitRel_recognized` is a copy of the proof of `AutoWFAccAux.dDFA_accepts`
(the transitions of the product machine are the same as those of `interH N (dDFA k c ∅)`, so `evalFrom` is opened with `interH_evalFrom` and `dDFA_evalFrom`).
The proof of `splitRel_wf` is taken over unchanged.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H8

open Collatz.Buchi

universe u

namespace USPLIT

/-- `evalFrom` of the product machine is that of `interH N (dDFA k c ∅)` (the transitions are the same by definition). -/
lemma splitDFA_evalFrom {τ : Type u} (k : ℕ) (N : DFA (ℕ × ℕ) τ) (c d0 : ℕ) :
    ∀ (w : List (ℕ × ℕ)) (s : τ × (Fin (2 ^ c) × Fin (2 ^ c) × Fin (2 ^ c))),
      (splitDFA k N c d0).evalFrom s w =
        (AutoWFAccAux.interH N (AutoWFAccAux.dDFA k c ∅)).evalFrom s w := by
  intro w
  induction w with
  | nil => intro s; rfl
  | cons a w ih => intro s; rw [DFA.evalFrom_cons, DFA.evalFrom_cons]; exact ih _

end USPLIT

/-- `≺''` is recognized by `splitDFA` (a copy of `AutoWFAccAux.dDFA_accepts`, with `interH_evalFrom`, `dDFA_evalFrom`, `map_fst_encPair`,
`Nat.ofDigits_append_replicate_zero`). -/
theorem splitRel_recognized {τ : Type u} {k : ℕ} {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}
    (hN : RelRecognizedBy k R N) (c d0 : ℕ) :
    RelRecognizedBy k (splitRel R c d0) (splitDFA k N c d0) := by
  intro y x
  have hNyx := hN y x
  rw [DFA.mem_accepts] at hNyx ⊢
  unfold DFA.eval at hNyx ⊢
  rw [show (splitDFA k N c d0).start = (N.start, AutoWFAccAux.mk3 c 1 0 0) from rfl,
    USPLIT.splitDFA_evalFrom, AutoWFAccAux.interH_evalFrom, AutoWFAccAux.dDFA_evalFrom,
    map_fst_encPair, map_snd_encPair, Nat.ofDigits_append_replicate_zero,
    Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits, Nat.ofDigits_digits]
  show (N.evalFrom N.start (encPair k y x) ∈ N.accept ∧ (0 + 1 * y) % 2 ^ c = d0 ∧
      (0 + 1 * x) % 2 ^ c = d0) ∨ ((0 + 1 * y) % 2 ^ c = d0 ∧ (0 + 1 * x) % 2 ^ c ≠ d0) ↔
    splitRel R c d0 y x
  rw [zero_add, one_mul, zero_add, one_mul, hNyx]
  rfl

/-- `≺''` is well-founded (without transitivity). -/
theorem splitRel_wf {R : ℕ → ℕ → Prop} (hwf : WellFounded R) (c d0 : ℕ) :
    WellFounded (splitRel R c d0) := by
  have hin : ∀ y, y % 2 ^ c = d0 → Acc (splitRel R c d0) y := by
    intro y
    induction (hwf.apply y) with
    | intro y _ ih =>
      intro hy
      refine Acc.intro y fun z hz => ?_
      rcases hz with ⟨hR, hz', _⟩ | ⟨_, hy'⟩
      · exact ih z hR hz'
      · exact absurd hy hy'
  refine ⟨fun x => ?_⟩
  by_cases hx : x % 2 ^ c = d0
  · exact hin x hx
  · refine Acc.intro x fun z hz => ?_
    rcases hz with ⟨_, _, hx'⟩ | ⟨hz', _⟩
    · exact absurd hx' hx
    · exact hin z hz'

end Collatz.Buchi.R3.H8
