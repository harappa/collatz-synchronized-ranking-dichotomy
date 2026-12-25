/-
The module `U_BASEW` of `R3/Z50` (part of the proof of `Z50.claimA_stmt` and `Z50.claimB_stmt`).
It builds on the modules imported below.
-/
import CollatzProof.Buchi.R3.Z50.Statements
import CollatzProof.Buchi.R3.Z50.Defs
import CollatzProof.Buchi.R3.Z01.U_MNon
import Mathlib.Data.Nat.Size

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z50

open Collatz.Buchi
open Filter Topology

/-- $\mathrm{bin}(1) = 1$. -/
theorem wd_one : wd 1 = [true] := by
  decide

/-- $\mathrm{bin}(2c) = \mathrm{bin}(c)\,0$ ($c \ne 0$; the same expression as `UMNon.wd_two_mul`). -/
theorem wd_two_mul (c : ℕ) (hc : c ≠ 0) : wd (2 * c) = wd c ++ [false] := by
  exact Collatz.Buchi.R3.Z01.UMNon.wd_two_mul hc

/-- $\mathrm{bin}(2c+1) = \mathrm{bin}(c)\,1$ (the same expression as `UMNon.wd_two_mul_add_one`). -/
theorem wd_two_mul_add_one (c : ℕ) : wd (2 * c + 1) = wd c ++ [true] := by
  exact Collatz.Buchi.R3.Z01.UMNon.wd_two_mul_add_one c

/-- The word of $a 2^s$ is the word of $a$ followed by $0^s$ ($a \ne 0$). -/
theorem wd_shift_zero (a : ℕ) (ha : a ≠ 0) (s : ℕ) : wd (a * 2 ^ s) = wd a ++ List.replicate s false := by
  exact Collatz.Buchi.R3.Z01.UMNon.wd_shift_zero a ha s

/-- The word of $a 2^s + (2^s - 1)$ is the word of $a$ followed by $1^s$ ($a = 0$ is allowed: `wd 0 = []`). -/
theorem wd_shift_ones (a s : ℕ) : wd (a * 2 ^ s + (2 ^ s - 1)) = wd a ++ List.replicate s true := by
  exact Collatz.Buchi.R3.Z01.UMNon.wd_shift_ones a s

/-- The word of a positive number starts with 1 (`UMNon.wd_head`). -/
theorem wd_head (n : ℕ) (hn : n ≠ 0) : (wd n).head? = some true := by
  exact Collatz.Buchi.R3.Z01.UMNon.wd_head n hn

/-- The word of an odd number ends with 1. -/
theorem wd_getLast_odd (n : ℕ) (hn : n % 2 = 1) : (wd n).getLast? = some true := by
  rw [show n = 2 * (n / 2) + 1 by omega, wd_two_mul_add_one]
  simp

/-- $n < 2^{\ell(n)}$. -/
theorem lt_two_pow_length (n : ℕ) : n < 2 ^ (wd n).length := by
  unfold wd
  rw [List.length_reverse, Nat.size_eq_bits_len]
  exact Nat.lt_size_self n

/-- $2^{\ell(n) - 1} \le n$ ($n \ne 0$). -/
theorem two_pow_length_le (n : ℕ) (hn : n ≠ 0) : 2 ^ ((wd n).length - 1) ≤ n := by
  unfold wd
  rw [List.length_reverse, Nat.size_eq_bits_len]
  have := Nat.size_pos.2 (Nat.pos_of_ne_zero hn)
  exact Nat.lt_size.1 (by omega)

/-- If $n < 2^m$, then $\ell(n) \le m$. -/
theorem length_wd_le (n m : ℕ) (h : n < 2 ^ m) : (wd n).length ≤ m := by
  unfold wd
  rw [List.length_reverse, Nat.size_eq_bits_len]
  exact Nat.size_le.2 h

/-- One step of unfolding `wins` (when a window can be taken). -/
theorem wins_cons (b : ℕ) (a : Bool) (w : List Bool) (h : b ≤ w.length + 1) :
    wins b (a :: w) = (a :: w).take b :: wins b w := by
  simp [wins, h]

/-- If the word is shorter than $b$, there are no windows. -/
theorem wins_eq_nil (b : ℕ) (w : List Bool) (h : w.length < b) : wins b w = [] := by
  cases w with
  | nil => rfl
  | cons a w' =>
    simp only [List.length_cons] at h
    simp only [wins]
    rw [if_neg (by omega)]

/-- The total number of windows is $\ell - b + 1$ (0 if $\ell < b$). It is false for $b = 0$ (there are $\ell$ windows), so `1 ≤ b` is assumed. -/
theorem length_wins (b : ℕ) (hb : 1 ≤ b) (w : List Bool) : (wins b w).length = w.length + 1 - b := by
  induction w with
  | nil => simp [wins]; omega
  | cons a w ih =>
    simp only [wins, List.length_cons]
    split_ifs with h
    · simp only [List.length_cons, ih]; omega
    · simp; omega

/-- A window has length $b$. -/
theorem length_of_mem_wins (b : ℕ) (w x : List Bool) (hx : x ∈ wins b w) : x.length = b := by
  induction w with
  | nil => simp [wins] at hx
  | cons a w ih =>
    simp only [wins] at hx
    split_ifs at hx with h
    · rcases List.mem_cons.1 hx with rfl | hx'
      · simp only [List.length_take, List.length_cons]; omega
      · exact ih hx'
    · simp at hx

/-- If the lists of windows agree up to permutation, the tuples of counts are equal. -/
theorem cnt_eq_of_perm (b n m : ℕ) (h : (wins b (wd n)).Perm (wins b (wd m))) : cnt b n = cnt b m := by
  funext u
  exact h.count_eq _

/-- For a list of words of length `b`, the sum over `u` of the counts of `List.ofFn u` is the length of the list. -/
theorem sum_count_ofFn (b : ℕ) (l : List (List Bool)) (hl : ∀ x ∈ l, x.length = b) :
    ∑ u : Fin b → Bool, l.count (List.ofFn u) = l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : x.length = b := hl x (List.mem_cons_self)
    have ih' := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    let u0 : Fin b → Bool := fun i => x[i.1]'(by rw [hx]; exact i.2)
    have hu0 : List.ofFn u0 = x := by
      apply List.ext_getElem
      · simp [hx]
      · intro i h1 h2; simp [u0]
    have hiff : ∀ u : Fin b → Bool, (x == List.ofFn u) = true ↔ u = u0 := by
      intro u
      rw [beq_iff_eq]
      constructor
      · intro h; rw [← hu0] at h; exact (List.ofFn_injective h).symm
      · rintro rfl; exact hu0.symm
    simp only [List.count_cons, Finset.sum_add_distrib, ih', List.length_cons]
    congr 1
    rw [Finset.sum_congr rfl (fun u _ => if_congr (hiff u) rfl rfl)]
    simp

/-- The total of the tuple of counts is $\ell(n) - b + 1$ (0 if $\ell(n) < b$). -/
theorem sum_cnt (b n : ℕ) (hb : 1 ≤ b) : ∑ u, cnt b n u = (wd n).length + 1 - b := by
  unfold cnt
  rw [sum_count_ofFn b _ (fun x hx => length_of_mem_wins b _ x hx), length_wins b hb]

/-- $c_b(2^a - 1) = (a - b + 1)\,e_{1^b}$ (the zero tuple if $a < b$). -/
theorem cnt_mersenne (b a : ℕ) (hb : 1 ≤ b) : cnt b (2 ^ a - 1) = fun u => (a + 1 - b) * onesI b u := by
  have hw : wd (2 ^ a - 1) = List.replicate a true := by
    have := wd_shift_ones 0 a
    simp only [zero_mul, zero_add] at this
    rw [this]
    simp [wd]
  have hwins : ∀ a, wins b (List.replicate a true) = List.replicate (a + 1 - b) (List.replicate b true) := by
    intro a
    induction a with
    | zero => simp [wins]; omega
    | succ a ih =>
      rw [List.replicate_succ, wins]
      split_ifs with h
      · have h' : b ≤ a + 1 := by simpa using h
        rw [← List.replicate_succ, List.take_replicate, ih, show min b (a + 1) = b by omega,
          show a + 1 + 1 - b = (a + 1 - b) + 1 by omega, List.replicate_succ]
      · simp at h
        rw [show a + 1 + 1 - b = 0 by omega]
        rfl
  funext u
  unfold cnt
  rw [hw, hwins, List.count_replicate]
  unfold onesI
  by_cases hu : u = fun _ => true
  · subst hu
    simp [List.ofFn_const]
  · have : ¬ (List.replicate b true == List.ofFn u) = true := by
      intro h
      apply hu
      rw [beq_iff_eq, ← List.ofFn_const] at h
      exact (List.ofFn_injective h).symm
    simp [this, hu]

end Collatz.Buchi.R3.Z50
