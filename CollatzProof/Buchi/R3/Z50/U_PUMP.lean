/-
The module `U_PUMP` of `R3/Z50` (part of the proof of `Z50.claimA_stmt` and `Z50.claimB_stmt`).
It builds on the modules imported below.
-/
import CollatzProof.Buchi.R3.Z50.Statements
import CollatzProof.Buchi.R3.Z50.Defs
import CollatzProof.Buchi.R3.Z50.U_BASEW

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z50

open Collatz.Buchi
open Filter Topology

/-- **Pumping**: if $m \ge b - 1$, lengthening the run $c^m$ by 1 adds one $c^b$ to the list of windows (up to permutation).
By induction on `u` following the recursion of `wins`: for `u = []` the first window is $c^b$ ($m + 1 \ge b$); for `u = a :: u'` the first window is
the same on both sides ($\lvert a :: u'\rvert + m \ge b$). -/
theorem wins_pump (b : ℕ) (hb : 1 ≤ b) (u v : List Bool) (c : Bool) (m : ℕ) (hm : b - 1 ≤ m) :
    (wins b (u ++ List.replicate (m + 1) c ++ v)).Perm
      (List.replicate b c :: wins b (u ++ List.replicate m c ++ v)) := by
  have take_run : ∀ (k : ℕ), k ≤ m → ∀ (w : List Bool),
      (w ++ List.replicate (m + 1) c ++ v).take k = (w ++ List.replicate m c ++ v).take k := by
    intro k hk w
    simp only [List.append_assoc, List.take_append, List.take_replicate, List.length_replicate]
    have h1 : min (k - w.length) (m + 1) = min (k - w.length) m := by omega
    have h2 : k - w.length - (m + 1) = k - w.length - m := by omega
    rw [h1, h2]
  induction u with
  | nil =>
    simp only [List.nil_append, List.replicate_succ, List.cons_append]
    rw [wins_cons b c _ (by simp; omega)]
    have : (c :: (List.replicate m c ++ v)).take b = List.replicate b c := by
      rw [← List.cons_append, ← List.replicate_succ, List.take_append_of_le_length (by simp; omega),
        List.take_replicate]
      congr 1; omega
    rw [this]
  | cons a u' ih =>
    simp only [List.cons_append]
    rw [wins_cons b a _ (by simp; omega), wins_cons b a _ (by simp; omega)]
    have hh : (a :: (u' ++ List.replicate (m + 1) c ++ v)).take b =
        (a :: (u' ++ List.replicate m c ++ v)).take b := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [List.take_succ_cons, List.take_succ_cons, take_run b' (by omega)]
    rw [hh]
    exact (List.Perm.cons _ ih).trans (List.Perm.swap _ _ _)

/-- $j$ repetitions of pumping. -/
theorem wins_pump_iter (b : ℕ) (hb : 1 ≤ b) (u v : List Bool) (c : Bool) (m : ℕ) (hm : b - 1 ≤ m) (j : ℕ) :
    (wins b (u ++ List.replicate (m + j) c ++ v)).Perm
      (List.replicate j (List.replicate b c) ++ wins b (u ++ List.replicate m c ++ v)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := wins_pump b hb u v c (m + j) (by omega)
    rw [show m + (j + 1) = m + j + 1 by omega]
    refine h.trans ?_
    rw [List.replicate_succ, List.cons_append]
    exact List.Perm.cons _ ih

/-- Lengthen the runs on both sides by the same amount (the runs must have length $\ge b - 1$; see the first correction in the head note of `Statements.lean`). -/
theorem perm_pump_both (b : ℕ) (hb : 1 ≤ b) (u v u' v' : List Bool) (c : Bool) (m m' : ℕ)
    (hm : b - 1 ≤ m) (hm' : b - 1 ≤ m')
    (h : (wins b (u ++ List.replicate m c ++ v)).Perm (wins b (u' ++ List.replicate m' c ++ v'))) (j : ℕ) :
    (wins b (u ++ List.replicate (m + j) c ++ v)).Perm (wins b (u' ++ List.replicate (m' + j) c ++ v')) := by
  exact ((wins_pump_iter b hb u v c m hm j).trans (List.Perm.append_left _ h)).trans
    (wins_pump_iter b hb u' v' c m' hm' j).symm

/-- `List.ofFn u` is a constant word if and only if `u` is constant. -/
theorem ofFn_eq_replicate_iff (b : ℕ) (u : Fin b → Bool) (c : Bool) :
    List.ofFn u = List.replicate b c ↔ u = fun _ => c := by
  constructor
  · intro h
    rw [← List.ofFn_const] at h
    exact List.ofFn_injective h
  · rintro rfl
    exact List.ofFn_const b c

/-- The contribution of the final $1^{b-1+j}$: at least $j$ windows $1^b$, and at most $\ell(a)$ other windows in total. -/
theorem cnt_tail_ones (b : ℕ) (hb : 1 ≤ b) (a j : ℕ) (u : Fin b → Bool) :
    j * onesI b u ≤ cnt b (a * 2 ^ (b - 1 + j) + (2 ^ (b - 1 + j) - 1)) u ∧
      cnt b (a * 2 ^ (b - 1 + j) + (2 ^ (b - 1 + j) - 1)) u ≤ j * onesI b u + (wd a).length := by
  have hp := wins_pump_iter b hb (wd a) [] true (b - 1) le_rfl j
  rw [List.append_nil, List.append_nil] at hp
  have hcount : cnt b (a * 2 ^ (b - 1 + j) + (2 ^ (b - 1 + j) - 1)) u =
      (List.replicate j (List.replicate b true)).count (List.ofFn u) +
        (wins b (wd a ++ List.replicate (b - 1) true)).count (List.ofFn u) := by
    unfold cnt
    rw [wd_shift_ones, ← List.count_append]
    exact hp.count_eq _
  have hrep : (List.replicate j (List.replicate b true)).count (List.ofFn u) = j * onesI b u := by
    rw [List.count_replicate]
    unfold onesI
    by_cases hu : u = fun _ => true
    · subst hu
      simp [List.ofFn_const]
    · have : ¬ (List.replicate b true == List.ofFn u) = true := by
        intro h
        apply hu
        exact (ofFn_eq_replicate_iff b u true).1 (by simpa using (beq_iff_eq.1 h).symm)
      simp [this, hu]
  have hlen : (wins b (wd a ++ List.replicate (b - 1) true)).count (List.ofFn u) ≤ (wd a).length := by
    refine (List.count_le_length).trans ?_
    rw [length_wins b hb]
    simp
    omega
  constructor <;> omega

end Collatz.Buchi.R3.Z50
