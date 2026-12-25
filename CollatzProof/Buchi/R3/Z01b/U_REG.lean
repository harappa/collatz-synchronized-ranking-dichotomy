/-
An implementation of module `U_REG`.
-/
import CollatzProof.Buchi.R3.Z01b.Statements
import CollatzProof.Buchi.R3.F34.Order
import CollatzProof.Buchi.R3.H3.U_AUT

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

namespace UREG

variable {σ : Type} (D : DFA Bool σ)

/-- One step on the second track: the current state, and the state after the last 1 read. -/
def stepS (p : σ × σ) (d : ℕ) : σ × σ :=
  if d = 1 then (D.step p.1 true, D.step p.1 true) else (D.step p.1 false, p.2)

/-- The machine on pair words. -/
def pairDFA : DFA (ℕ × ℕ) (σ × σ) where
  step p a := stepS D p a.2
  start := (D.start, D.start)
  accept := {p | p.2 ∈ D.accept}

lemma fst_foldl (l : List ℕ) (p : σ × σ) :
    (l.foldl (stepS D) p).1 = D.evalFrom p.1 (l.map (fun d => decide (d = 1))) := by
  induction l generalizing p with
  | nil => rfl
  | cons d l ih =>
    rw [List.foldl_cons, ih, List.map_cons, DFA.evalFrom_cons]
    congr 1
    unfold stepS
    by_cases h : d = 1 <;> simp [h]

lemma snd_foldl_last (l : List ℕ) (p : σ × σ) (hl : l ≠ []) (h1 : l.getLast hl = 1) :
    (l.foldl (stepS D) p).2 = (l.foldl (stepS D) p).1 := by
  rw [← List.dropLast_append_getLast hl, h1, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [stepS]

lemma snd_foldl_zeros (z : ℕ) (p : σ × σ) : ((List.replicate z 0).foldl (stepS D) p).2 = p.2 := by
  induction z generalizing p with
  | zero => rfl
  | succ z ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp [stepS]

lemma map_bits (x : ℕ) : (Nat.digits 2 x).map (fun d => decide (d = 1)) = Nat.bits x := by
  rw [Nat.digits_two_eq_bits, List.map_map]
  conv_rhs => rw [← List.map_id (Nat.bits x)]
  apply List.map_congr_left
  intro b _
  cases b <;> rfl

lemma eval_pair (y x : ℕ) :
    ((pairDFA D).eval (encPair 2 y x)).2 = D.eval (Nat.bits x) := by
  have hmap : (pairDFA D).eval (encPair 2 y x) =
      ((encPair 2 y x).map Prod.snd).foldl (stepS D) (D.start, D.start) := by
    unfold DFA.eval DFA.evalFrom
    rw [List.foldl_map]
    rfl
  rw [hmap, map_snd_encPair, List.foldl_append, snd_foldl_zeros]
  by_cases hx : x = 0
  · subst hx
    simp [DFA.eval, DFA.evalFrom]
  · have hne : Nat.digits 2 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx
    have hlast : (Nat.digits 2 x).getLast hne = 1 := by
      have h0 := Nat.getLast_digit_ne_zero 2 hx
      have hlt : (Nat.digits 2 x).getLast hne < 2 :=
        Nat.digits_lt_base (by norm_num) (List.getLast_mem hne)
      omega
    rw [snd_foldl_last D _ _ hne hlast, fst_foldl, map_bits]
    rfl

end UREG

open UREG in
theorem rec_bits_right {σ : Type} [Fintype σ] (D : DFA Bool σ) (P : ℕ → Prop)
    (hP : ∀ x, P x ↔ Nat.bits x ∈ D.accepts) : R3.F34.l4_Rec 2 (fun _ x => P x) := by
  refine R3.H3.UAUT.rec_of_dfa (N := pairDFA D) (fun y x => ?_)
  rw [DFA.mem_accepts, hP x, DFA.mem_accepts]
  show ((pairDFA D).eval (encPair 2 y x)).2 ∈ D.accept ↔ _
  rw [eval_pair]

theorem rec_bits_left {σ : Type} [Fintype σ] (D : DFA Bool σ) (P : ℕ → Prop)
    (hP : ∀ x, P x ↔ Nat.bits x ∈ D.accepts) : R3.F34.l4_Rec 2 (fun y _ => P y) :=
  R3.H3.UAUT.rec_swap (rec_bits_right D P hP)

end Collatz.Buchi.R3.Z01b
