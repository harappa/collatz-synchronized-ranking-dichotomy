/-
A check that the hypotheses of `prop_top` are not written in a form that cannot be satisfied.
The comparison of digit lengths `len y < len x` is recognized with leading-digit alignment by a two-state automaton, and is transitive and well-founded.
-/
import CollatzProof.Buchi.TopShort

namespace Collatz.Buchi
namespace TopShort

/-- An automaton that reads whether a blank has appeared on the left track. -/
def lenDFA : DFA (Option ℕ × Option ℕ) Bool where
  step b p := b || p.1.isNone
  start := false
  accept := {true}

lemma lenDFA_evalFrom_true (w : List (Option ℕ × Option ℕ)) : lenDFA.evalFrom true w = true := by
  induction w with
  | nil => rfl
  | cons p w ih => simpa [DFA.evalFrom_cons, lenDFA] using ih

lemma lenDFA_evalFrom_false (w : List (Option ℕ × Option ℕ)) :
    lenDFA.evalFrom false w = true ↔ ∃ p ∈ w, p.1 = none := by
  induction w with
  | nil => simp [DFA.evalFrom_nil]
  | cons p w ih =>
    rw [DFA.evalFrom_cons]
    rcases hp : p.1 with _ | a
    · have : lenDFA.step false p = true := by simp [lenDFA, hp]
      rw [this, lenDFA_evalFrom_true]
      exact ⟨fun _ => ⟨p, List.mem_cons_self, hp⟩, fun _ => rfl⟩
    · have : lenDFA.step false p = false := by simp [lenDFA, hp]
      rw [this, ih]
      constructor
      · rintro ⟨q, hq, hq1⟩; exact ⟨q, List.mem_cons_of_mem _ hq, hq1⟩
      · rintro ⟨q, hq, hq1⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [hp] at hq1; exact absurd hq1 (by simp)
        · exact ⟨q, hq, hq1⟩

lemma encTop_fst (k y x : ℕ) :
    (encTop k y x).map Prod.fst =
      (digUp k y).map some ++
        List.replicate (max (digUp k y).length (digUp k x).length - (digUp k y).length) none := by
  unfold encTop
  apply List.map_fst_zip
  simp

/-- The comparison of digit lengths is recognized by `lenDFA` with leading-digit alignment. -/
theorem len_recognized (k : ℕ) :
    RelRecognizedTop k (fun y x => (Nat.digits k y).length < (Nat.digits k x).length) lenDFA := by
  intro y x
  rw [DFA.mem_accepts]
  show lenDFA.evalFrom false (encTop k y x) ∈ ({true} : Set Bool) ↔ _
  rw [Set.mem_singleton_iff, lenDFA_evalFrom_false]
  have h : (∃ p ∈ encTop k y x, p.1 = none) ↔ none ∈ (encTop k y x).map Prod.fst := by
    simp [List.mem_map]
  rw [h, encTop_fst, List.mem_append]
  simp only [List.mem_map, reduceCtorEq, and_false, exists_false, false_or, List.mem_replicate,
    and_true]
  simp only [digUp, List.length_reverse]
  omega

/-- An example satisfying all the hypotheses: by `prop_top`, it is not the case that `len (T n) < len n` for all `n > 2`. -/
example (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∀ n, 2 < n → (Nat.digits k (T n)).length < (Nat.digits k n).length :=
  prop_top hk (len_recognized k) (fun _ _ _ h1 h2 => lt_trans h1 h2)
    (InvImage.wf (fun n => (Nat.digits k n).length) Nat.lt_wfRel.wf)

end TopShort
end Collatz.Buchi
