/-
Module `U_CONV` of `R3/F22a` (`zeroOfBox`): the proof (by reading in reverse).
-/
import CollatzProof.Buchi.R3.F22a.Defs
import Mathlib.Computability.NFA

set_option autoImplicit false

namespace Collatz.Buchi.R3.F22a

open Collatz.Buchi

universe u

namespace UCONV

/-- Conversion of one track: while no nonzero digit has been read yet (the flag `f` is false and the current digit is also 0), output □. -/
def blankLead : Bool → List ℕ → List (Option ℕ)
  | _, [] => []
  | f, a :: as => (if (f || a != 0) then some a else none) :: blankLead (f || a != 0) as

lemma length_blankLead (f : Bool) (l : List ℕ) : (blankLead f l).length = l.length := by
  induction l generalizing f with
  | nil => rfl
  | cons a as ih => simp [blankLead, ih]

lemma blankLead_true (l : List ℕ) : blankLead true l = l.map some := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [blankLead, ih]

lemma blankLead_zeros (n : ℕ) (l : List ℕ) :
    blankLead false (List.replicate n 0 ++ l) = List.replicate n none ++ blankLead false l := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, blankLead, ih]

lemma flag_zeros (n : ℕ) (l : List ℕ) :
    (List.replicate n 0 ++ l).any (fun a => a != 0) = l.any (fun a => a != 0) := by
  simp

/-- The reverse-reading DFA: a letter-by-letter conversion placed in front of the DFA `B` of the reversed language. -/
def convDFA {β : Type} (B : DFA (Option ℕ × Option ℕ) β) : DFA (ℕ × ℕ) (β × Bool × Bool) where
  step p ab :=
    (B.step p.1 (if (p.2.1 || ab.1 != 0) then some ab.1 else none,
                 if (p.2.2 || ab.2 != 0) then some ab.2 else none),
     p.2.1 || ab.1 != 0, p.2.2 || ab.2 != 0)
  start := (B.start, false, false)
  accept := {p | p.1 ∈ B.accept ∧ p.2.1 = true ∧ p.2.2 = true}

lemma evalFrom_convDFA {β : Type} (B : DFA (Option ℕ × Option ℕ) β) :
    ∀ (u v : List ℕ), u.length = v.length → ∀ (s : β) (fy fx : Bool),
      (convDFA B).evalFrom (s, fy, fx) (List.zip u v) =
        (B.evalFrom s (List.zip (blankLead fy u) (blankLead fx v)),
          fy || u.any (fun a => a != 0), fx || v.any (fun a => a != 0)) := by
  intro u
  induction u with
  | nil =>
    intro v hv s fy fx
    have : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv.symm)
    subst this
    simp [blankLead, DFA.evalFrom]
  | cons a as ih =>
    intro v hv s fy fx
    cases v with
    | nil => simp at hv
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hv
      simp only [List.zip_cons_cons, DFA.evalFrom_cons, blankLead]
      rw [show (convDFA B).step (s, fy, fx) (a, b) =
        (B.step s (if (fy || a != 0) then some a else none, if (fx || b != 0) then some b else none),
          fy || a != 0, fx || b != 0) from rfl]
      rw [ih bs hv]
      simp only [List.any_cons, Bool.or_assoc]

lemma reverse_zip_eq {α γ : Type*} : ∀ (u : List α) (v : List γ), u.length = v.length →
    (List.zip u v).reverse = List.zip u.reverse v.reverse := by
  intro u v h
  simpa [List.zip] using (List.reverse_zipWith (f := Prod.mk) (l := u) (l' := v) h)

/-- One track: converting the reverse of the zero-padded digit list gives the reverse of the □-padded list (`y > 0`). -/
lemma blankLead_track (k : ℕ) {y : ℕ} (hy : 0 < y) (n : ℕ) :
    blankLead false (Nat.digits k y ++ List.replicate n 0).reverse =
      ((Nat.digits k y).map some ++ List.replicate n none).reverse := by
  have hne : Nat.digits k y ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hl := Nat.getLast_digit_ne_zero k (m := y) (by omega)
  obtain ⟨ds, d, hds⟩ : ∃ ds d, Nat.digits k y = ds ++ [d] :=
    ⟨(Nat.digits k y).dropLast, (Nat.digits k y).getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hd : d ≠ 0 := by
    have : (Nat.digits k y).getLast hne = d := by simp [hds]
    rw [← this]; exact hl
  rw [hds]
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.map_append,
    List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
  rw [blankLead_zeros]
  have h1 : (false || d != 0) = true := by simpa using hd
  simp only [blankLead, h1, ite_true, blankLead_true, List.map_reverse]

/-- The flag: the reverse of the zero-padded digit list contains a nonzero digit only when `y > 0`. -/
lemma any_track (k y n : ℕ) :
    (false || (Nat.digits k y ++ List.replicate n 0).reverse.any (fun a => a != 0)) = true ↔ 0 < y := by
  rw [List.reverse_append, List.reverse_replicate, flag_zeros]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0; simp at h
    · exact h0
  · intro hy
    have hne : Nat.digits k y ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hl := Nat.getLast_digit_ne_zero k (m := y) (by omega)
    simp only [Bool.false_or, List.any_reverse, List.any_eq_true, bne_iff_ne, ne_eq]
    exact ⟨_, List.getLast_mem hne, hl⟩

end UCONV

open UCONV in
theorem zeroOfBox : zeroOfBox_stmt.{u} := by
  intro σ _ k hk R A hA
  -- the DFA of the reversed language
  have hreg : (A.accepts).IsRegular := Language.isRegular_iff.mpr ⟨σ, inferInstance, A, rfl⟩
  obtain ⟨β, _, B, hB⟩ := hreg.reverse
  have hregC : ((convDFA B).accepts).reverse.IsRegular :=
    (show ((convDFA B).accepts).IsRegular from ⟨_, inferInstance, convDFA B, rfl⟩).reverse
  obtain ⟨τ, hτ, N, hN⟩ := Language.isRegular_iff.{0, u}.mp hregC
  refine ⟨τ, hτ, N, ?_⟩
  intro y x
  rw [hN, Language.mem_reverse, DFA.mem_accepts]
  have hu : (padTo (max (Nat.digits k y).length (Nat.digits k x).length) (Nat.digits k y)).length =
      max (Nat.digits k y).length (Nat.digits k x).length := by
    rw [length_padTo]; omega
  have hv : (padTo (max (Nat.digits k y).length (Nat.digits k x).length) (Nat.digits k x)).length =
      max (Nat.digits k y).length (Nat.digits k x).length := by
    rw [length_padTo]; omega
  have henc : (encPair k y x).reverse =
      List.zip (padTo (max (Nat.digits k y).length (Nat.digits k x).length) (Nat.digits k y)).reverse
        (padTo (max (Nat.digits k y).length (Nat.digits k x).length) (Nat.digits k x)).reverse := by
    unfold encPair; rw [reverse_zip_eq _ _ (by rw [hu, hv])]
  rw [henc, DFA.eval, show (convDFA B).start = (B.start, false, false) from rfl,
    evalFrom_convDFA B _ _ (by simp only [List.length_reverse, hu, hv])]
  show (B.evalFrom B.start _ ∈ B.accept ∧ _ = true ∧ _ = true) ↔ _
  unfold padTo
  rw [any_track, any_track]
  constructor
  · rintro ⟨hacc, hy, hx⟩
    refine ⟨hy, hx, (hA y x hy hx).mp ?_⟩
    rw [blankLead_track k hy, blankLead_track k hx, ← reverse_zip_eq _ _ (by simp)] at hacc
    have : (encLowB k y x).reverse ∈ B.accepts := hacc
    rw [hB, Language.mem_reverse, List.reverse_reverse] at this
    exact this
  · rintro ⟨hy, hx, hR⟩
    refine ⟨?_, hy, hx⟩
    rw [blankLead_track k hy, blankLead_track k hx, ← reverse_zip_eq _ _ (by simp)]
    have : (encLowB k y x).reverse ∈ B.accepts := by
      rw [hB, Language.mem_reverse, List.reverse_reverse]; exact (hA y x hy hx).mpr hR
    exact this

end Collatz.Buchi.R3.F22a
