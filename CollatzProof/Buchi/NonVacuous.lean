/-
The hypothesis `GraphRecognizedBy` of Corollary 3.5 is not vacuous.
The graph of the identity map is recognized by a two-state automaton that checks whether the digits on the two tracks agree.
This file checks that the hypothesis of Corollary 3.5 is not stated in a form that cannot be satisfied (part of checking the statements).
-/
import CollatzProof.Buchi.LemmaB

namespace Collatz.Buchi

open List

/-- An automaton that checks whether all digits on the two tracks agree. -/
def eqDFA : DFA (ℕ × ℕ) Bool where
  step b p := b && (p.1 == p.2)
  start := true
  accept := {true}

lemma eqDFA_evalFrom_false (w : List (ℕ × ℕ)) : eqDFA.evalFrom false w = false := by
  induction w with
  | nil => rfl
  | cons p w ih => simpa [DFA.evalFrom_cons, eqDFA] using ih

lemma eqDFA_evalFrom_true (w : List (ℕ × ℕ)) :
    eqDFA.evalFrom true w = true ↔ ∀ p ∈ w, p.1 = p.2 := by
  induction w with
  | nil => simp [DFA.evalFrom_nil]
  | cons p w ih =>
    rw [DFA.evalFrom_cons]
    by_cases h : p.1 = p.2
    · have : eqDFA.step true p = true := by simp [eqDFA, h]
      rw [this, ih]; simp [h]
    · have : eqDFA.step true p = false := by simp [eqDFA, h]
      rw [this, eqDFA_evalFrom_false]; simp [h]

lemma map_fst_eq_map_snd_of_forall {w : List (ℕ × ℕ)} (h : ∀ p ∈ w, p.1 = p.2) :
    w.map Prod.fst = w.map Prod.snd := List.map_congr_left h

/-- The graph of the identity map is recognized by `eqDFA` (`2 ≤ k`). -/
theorem id_graphRecognized {k : ℕ} (_hk : 2 ≤ k) : GraphRecognizedBy k id eqDFA := by
  intro n m
  rw [DFA.mem_accepts]
  unfold DFA.eval
  change eqDFA.evalFrom true (encPair k n m) ∈ ({true} : Set Bool) ↔ m = n
  rw [Set.mem_singleton_iff, eqDFA_evalFrom_true]
  constructor
  · intro h
    have hm := map_fst_eq_map_snd_of_forall h
    rw [map_fst_encPair, map_snd_encPair] at hm
    have := congrArg (Nat.ofDigits k) hm
    rw [Nat.ofDigits_append_replicate_zero, Nat.ofDigits_append_replicate_zero,
      Nat.ofDigits_digits, Nat.ofDigits_digits] at this
    exact this.symm
  · rintro rfl p hp
    unfold encPair at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    simp [List.getElem_zip]

/-- An example of the non-strict form `lemmaB'`: it is not the case that the identity map is non-increasing along `T` for all `n > 2` (`T` increases some points). -/
example : ¬ ∀ n, 2 < n → id (T n) ≤ id n :=
  lemmaB' (k := 2) (by norm_num) (id_graphRecognized (k := 2) (by norm_num))
    (fun B => ⟨B + 1, fun n hn => by simp; omega⟩)

end Collatz.Buchi
