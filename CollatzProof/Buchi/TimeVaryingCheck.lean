/-
A check that the hypotheses of `z16_tv` are not written in a form that cannot be satisfied.
An example of a relation satisfying the three hypotheses other than descent (recognized on 4 tracks, transitive, well-founded): `(τ, y) ≺ (t, x) :⟺ y < x`.
It is recognized by the two-state machine that reads only the `y` and `x` tracks and compares them (`ltDFA` of `Order.lean`).
In addition, a few values of the 4-track word `encQuad` are checked with `decide`.
-/
import CollatzProof.Buchi.TimeVarying

namespace Collatz.Buchi
namespace TimeVarying

/-! ### Values of the encoding (the 2-track definition of `def:automatic` extended to 4 tracks) -/

-- `⟨5, 123, 0, 7⟩_10`: length 3, from the lowest digit. Shorter tracks have 0s at the top.
example : encQuad 10 5 123 0 7 = [(5, 3, 0, 7), (0, 2, 0, 0), (0, 1, 0, 0)] := by decide
-- if all are 0, the word is empty (letters that are all 0 are not added).
example : encQuad 10 0 0 0 0 = [] := by decide
-- when the longest track is `τ`, letters that are all 0 can occur in the middle (allowed, since they lie within the longest length).
example : encQuad 3 9 1 0 2 = [(0, 1, 0, 2), (0, 0, 0, 0), (1, 0, 0, 0)] := by decide
example : encQuad 2 1 0 3 0 = [(1, 0, 1, 0), (0, 0, 1, 0)] := by decide

/-! ### An example in which the hypotheses are compatible -/

/-- The machine that reads only the `y` and `x` tracks of a 4-track word and compares them. -/
def lt4DFA : DFA (ℕ × ℕ × ℕ × ℕ) (Fin 2) where
  step q p := ltDFA.step q (p.2.1, p.2.2.2)
  start := 0
  accept := {1}

lemma lt4DFA_evalFrom : ∀ (w : List (ℕ × ℕ × ℕ × ℕ)) (q : Fin 2),
    lt4DFA.evalFrom q w = ltDFA.evalFrom q (w.map (fun p => (p.2.1, p.2.2.2))) := by
  intro w
  induction w with
  | nil => intro q; rfl
  | cons p w ih =>
    intro q
    rw [DFA.evalFrom_cons, List.map_cons, DFA.evalFrom_cons, ih]
    rfl

lemma encQuad_track_y (k τ y t x : ℕ) :
    (encQuad k τ y t x).map (fun p => p.2.1) = padTo (len4 k τ y t x) (Nat.digits k y) := by
  have hl : ∀ n, (Nat.digits k n).length ≤ len4 k τ y t x → (padTo (len4 k τ y t x) (Nat.digits k n)).length = len4 k τ y t x :=
    fun n hn => length_padTo_le _ _ hn
  have h1 := hl τ (by unfold len4; omega)
  have h2 := hl y (by unfold len4; omega)
  have h3 := hl t (by unfold len4; omega)
  have h4 := hl x (by unfold len4; omega)
  have e : (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) = Prod.fst ∘ Prod.snd := rfl
  unfold encQuad
  rw [e, ← List.map_map, List.map_snd_zip (by simp [List.length_zip, h1, h2, h3, h4]),
    List.map_fst_zip (by simp [List.length_zip, h2, h3, h4])]

lemma encQuad_track_x (k τ y t x : ℕ) :
    (encQuad k τ y t x).map (fun p => p.2.2.2) = padTo (len4 k τ y t x) (Nat.digits k x) := by
  have hl : ∀ n, (Nat.digits k n).length ≤ len4 k τ y t x → (padTo (len4 k τ y t x) (Nat.digits k n)).length = len4 k τ y t x :=
    fun n hn => length_padTo_le _ _ hn
  have h1 := hl τ (by unfold len4; omega)
  have h2 := hl y (by unfold len4; omega)
  have h3 := hl t (by unfold len4; omega)
  have h4 := hl x (by unfold len4; omega)
  have e : (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2) = Prod.snd ∘ Prod.snd ∘ Prod.snd := rfl
  unfold encQuad
  rw [e, ← List.map_map, ← List.map_map, List.map_snd_zip (by simp [List.length_zip, h1, h2, h3, h4]),
    List.map_snd_zip (by simp [List.length_zip, h2, h3, h4]),
    List.map_snd_zip (by simp [h3, h4])]

lemma mem_padTo_lt {k : ℕ} (hk : 2 ≤ k) (L n d : ℕ) (hd : d ∈ padTo L (Nat.digits k n)) : d < k := by
  simp only [padTo, List.mem_append, List.mem_replicate] at hd
  rcases hd with hd | ⟨-, rfl⟩
  · exact Nat.digits_lt_base (by omega) hd
  · omega

/-- The relation `(τ, y) ≺ (t, x) :⟺ y < x` is recognized by `lt4DFA` on 4 tracks. -/
theorem lt4_recognized {k : ℕ} (hk : 2 ≤ k) : RelRecognized4 k (fun a b => a.2 < b.2) lt4DFA := by
  intro τ y t x
  rw [DFA.mem_accepts]
  unfold DFA.eval
  change lt4DFA.evalFrom 0 (encQuad k τ y t x) ∈ ({1} : Set (Fin 2)) ↔ y < x
  have hw : ∀ p ∈ (encQuad k τ y t x).map (fun p => (p.2.1, p.2.2.2)), p.1 < k ∧ p.2 < k := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    refine ⟨mem_padTo_lt hk (len4 k τ y t x) y _ ?_, mem_padTo_lt hk (len4 k τ y t x) x _ ?_⟩
    · rw [← encQuad_track_y k τ y t x]; exact List.mem_map_of_mem hq
    · rw [← encQuad_track_x k τ y t x]; exact List.mem_map_of_mem hq
  rw [lt4DFA_evalFrom, Set.mem_singleton_iff, ltDFA_evalFrom _ hw, List.map_map, List.map_map]
  have ey : (Prod.fst ∘ fun p : ℕ × ℕ × ℕ × ℕ => (p.2.1, p.2.2.2)) = fun p => p.2.1 := rfl
  have ex : (Prod.snd ∘ fun p : ℕ × ℕ × ℕ × ℕ => (p.2.1, p.2.2.2)) = fun p => p.2.2.2 := rfl
  rw [ey, ex, encQuad_track_y, encQuad_track_x]
  unfold padTo
  rw [Nat.ofDigits_append_replicate_zero, Nat.ofDigits_append_replicate_zero,
    Nat.ofDigits_digits, Nat.ofDigits_digits]
  simp

/-- An example of a relation satisfying the three hypotheses other than descent (recognized on 4 tracks, transitive, well-founded). -/
example (k : ℕ) (hk : 2 ≤ k) :
    RelRecognized4 k (fun a b => a.2 < b.2) lt4DFA ∧
      (∀ a b c : ℕ × ℕ, a.2 < b.2 → b.2 < c.2 → a.2 < c.2) ∧
      WellFounded (fun a b : ℕ × ℕ => a.2 < b.2) :=
  ⟨lt4_recognized hk, fun _ _ _ h1 h2 => lt_trans h1 h2,
    InvImage.wf (fun p : ℕ × ℕ => p.2) Nat.lt_wfRel.wf⟩

/-- The example satisfying all the hypotheses, put into `z16_tv` (the conclusion: it is not the case that `T x < x` for all `x > 2`). -/
example (k : ℕ) (hk : 2 ≤ k) : ¬ ∀ _t x : ℕ, 2 < x → T x < x :=
  z16_tv (R := fun a b => a.2 < b.2) hk (lt4_recognized hk) (fun (a b c : ℕ × ℕ) (h1 : a.2 < b.2) (h2 : b.2 < c.2) => lt_trans h1 h2)
    (InvImage.wf (fun p : ℕ × ℕ => p.2) Nat.lt_wfRel.wf)

end TimeVarying
end Collatz.Buchi
