/-
Module `U_TPOS` of `R3/F8a` (the first step: theorem `F56.wtop` `R3.F56.wtop`, transferred to relations on the positive integers and applied).
-/
import CollatzProof.Buchi.R3.F8a.Defs
import CollatzProof.Buchi.R3.F56.Main

set_option autoImplicit false

namespace Collatz.Buchi.R3.F8a

open Collatz.Buchi Collatz.Buchi.R3.F22a Collatz.Buchi.R3.F3

universe u

/-- The product DFA that remembers by flags whether a digit (`some`) has appeared on each track. It accepts iff "`A` accepts and both flags are set". -/
def posDFA {σ : Type*} (A : DFA (Option ℕ × Option ℕ) σ) : DFA (Option ℕ × Option ℕ) (σ × Bool × Bool) where
  step s p := (A.step s.1 p, s.2.1 || p.1.isSome, s.2.2 || p.2.isSome)
  start := (A.start, false, false)
  accept := {s | s.1 ∈ A.accept ∧ s.2.1 = true ∧ s.2.2 = true}

lemma evalFrom_posDFA {σ : Type*} (A : DFA (Option ℕ × Option ℕ) σ) :
    ∀ (w : List (Option ℕ × Option ℕ)) (s : σ) (f g : Bool), (posDFA A).evalFrom (s, f, g) w =
      (A.evalFrom s w, f || w.any (fun p => p.1.isSome), g || w.any (fun p => p.2.isSome)) := by
  intro w
  induction w with
  | nil => intro s f g; simp
  | cons p w ih =>
    intro s f g
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
    show (posDFA A).evalFrom (A.step s p, f || p.1.isSome, g || p.2.isSome) w = _
    rw [ih]
    simp [Bool.or_assoc]

lemma any_track_some (l : List ℕ) (n : ℕ) :
    (l.map some ++ List.replicate n (none : Option ℕ)).any Option.isSome = decide (l ≠ []) := by
  cases l with
  | nil => simp [List.any_replicate]
  | cons a l => simp

lemma digUp_ne_nil_iff (k y : ℕ) : TopShort.digUp k y ≠ [] ↔ 0 < y := by
  unfold TopShort.digUp
  rw [ne_eq, List.reverse_eq_nil_iff, Nat.digits_eq_nil_iff_eq_zero]
  omega

lemma any_fst_encTop (k y x : ℕ) : (TopShort.encTop k y x).any (fun p => p.1.isSome) = decide (0 < y) := by
  rw [encTop_eq_encG]
  unfold encG
  have h : ((TopShort.digUp k y).map some ++ List.replicate (max (TopShort.digUp k y).length
      (TopShort.digUp k x).length - (TopShort.digUp k y).length) none).length ≤
      ((TopShort.digUp k x).map some ++ List.replicate (max (TopShort.digUp k y).length
      (TopShort.digUp k x).length - (TopShort.digUp k x).length) none).length := by
    simp
  rw [show (fun p : Option ℕ × Option ℕ => p.1.isSome) = Option.isSome ∘ Prod.fst from rfl, ← List.any_map,
    List.map_fst_zip h, any_track_some]
  simp only [decide_eq_decide]
  exact digUp_ne_nil_iff k y

lemma any_snd_encTop (k y x : ℕ) : (TopShort.encTop k y x).any (fun p => p.2.isSome) = decide (0 < x) := by
  rw [encTop_eq_encG]
  unfold encG
  have h : ((TopShort.digUp k x).map some ++ List.replicate (max (TopShort.digUp k y).length
      (TopShort.digUp k x).length - (TopShort.digUp k x).length) none).length ≤
      ((TopShort.digUp k y).map some ++ List.replicate (max (TopShort.digUp k y).length
      (TopShort.digUp k x).length - (TopShort.digUp k y).length) none).length := by
    simp
  rw [show (fun p : Option ℕ × Option ℕ => p.2.isSome) = Option.isSome ∘ Prod.snd from rfl, ← List.any_map,
    List.map_snd_zip h, any_track_some]
  simp only [decide_eq_decide]
  exact digUp_ne_nil_iff k x

/-- A relation represented with leading-digit alignment on pairs of positive integers, extended to `ℕ` as false on the pairs containing 0 (`PosRel R`),
is represented with leading-digit alignment (on all pairs including 0) (states `σ × Bool × Bool`). -/
theorem topPos {σ : Type u} {k : ℕ} {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}
    (hA : AutoOn (TopShort.encTop k) R A) : TopShort.RelRecognizedTop k (PosRel R) (posDFA A) := by
  intro y x
  rw [DFA.mem_accepts]
  unfold DFA.eval
  rw [show (posDFA A).start = (A.start, false, false) from rfl, evalFrom_posDFA]
  simp only [Bool.false_or, any_fst_encTop, any_snd_encTop]
  show (A.evalFrom A.start (TopShort.encTop k y x) ∈ A.accept ∧ decide (0 < y) = true ∧
    decide (0 < x) = true) ↔ PosRel R y x
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hacc, hy, hx⟩
    exact ⟨hy, hx, (hA y x hy hx).mp hacc⟩
  · rintro ⟨hy, hx, hR⟩
    exact ⟨(hA y x hy hx).mpr hR, hy, hx⟩

/-- Written proof, first step: theorem `F56.wtop` (`R3.F56.wtop`, every base $k \ge 2$) for relations on the positive integers. -/
theorem stage0T {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : AutoOn (TopShort.encTop k) R A) (ht : TransPos R)
    (hw : WFPos R) (B r : ℕ) (hr : 1 ≤ r) :
    ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x := by
  obtain ⟨x, hx, hd⟩ := F56.wtop hk (topPos hA) (trans_posRel ht) hw B r hr
  refine ⟨x, hx, fun d hd1 hd2 hR => hd d hd1 hd2 ⟨?_, ?_, hR⟩⟩
  · exact lt_of_le_of_lt (Nat.zero_le B) (hx d hd2)
  · exact lt_of_le_of_lt (Nat.zero_le B) (by simpa using hx 0 (Nat.zero_le _))

end Collatz.Buchi.R3.F8a
