/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_B1a` (the Terras arithmetic).

There are no auxiliary lemmas.
-/
import CollatzProof.Buchi.R3.LexMax.Defs
import CollatzProof.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-- The bridge between the maps: `Collatz.Buchi.T` (`LemmaB.lean`) and `Collatz.T` (`Core/Defs.lean`) are the same expression. -/
theorem buchiT_eq : Collatz.Buchi.T = Collatz.T := by funext n; rfl

/-- `oddCnt` is the same quantity as `Collatz.o` (`CollatzProof/Defs.lean`). Induction on `j`. -/
theorem oddCnt_eq_o (x j : ℕ) : oddCnt x j = Collatz.o x j := by
  induction j with
  | zero => simp [oddCnt, Collatz.o]
  | succ j ih =>
    simp only [oddCnt, Finset.card_filter, Finset.sum_range_succ] at ih ⊢
    rw [ih]
    simp only [Collatz.o, buchiT_eq]

theorem oddCnt_le (x j : ℕ) : oddCnt x j ≤ j := by
  unfold oddCnt
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Shifting by one step: $a_j(Tx) + [x \text{ odd}] = a_{j+1}(x)$. -/
theorem oddCnt_T (x j : ℕ) : oddCnt (Collatz.Buchi.T x) j + x % 2 = oddCnt x (j + 1) := by
  simp only [oddCnt, Finset.card_filter]
  rw [Finset.sum_range_succ']
  -- The sum part is closed by `congr 1` via `T^[i+1] x = T^[i] (T x)` (by definition). What remains is the term `i = 0`.
  congr 1
  simp only [Function.iterate_zero, id_eq]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

/-- $T^i x \bmod 2^L$ is determined by $x \bmod 2^{L+i}$. Induction on `i` (generalizing `x`), using `F34.l4_T_mod` with `L + i`. -/
theorem T_iter_mod (i L x : ℕ) :
    Collatz.Buchi.T^[i] x % 2 ^ L = Collatz.Buchi.T^[i] (x % 2 ^ (L + i)) % 2 ^ L := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (Collatz.Buchi.T x),
      Collatz.Buchi.R3.F34.l4_T_mod (L + i) x, ← ih, show L + (i + 1) = L + i + 1 by omega]

/-- The number of odd steps among the first `j` steps is determined by `x mod 2^L` (`j ≤ L`). -/
theorem oddCnt_mod (x j L : ℕ) (h : j ≤ L) : oddCnt x j = oddCnt (x % 2 ^ L) j := by
  unfold oddCnt
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  have h1 := T_iter_mod i 1 x
  have h2 := T_iter_mod i 1 (x % 2 ^ L)
  rw [Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (by omega : 1 + i ≤ L))] at h2
  simp only [pow_one] at h1 h2
  rw [h1, h2]

/-- The number of 1s among the first `i` letters of the word `parW r n` is $a_i(r)$ (`i ≤ n`). -/
theorem pre1_parW (r n i : ℕ) (hi : i ≤ n) : pre1 (parW r n) i = oddCnt r i := by
  unfold pre1 oddCnt
  refine Finset.card_bij (fun (a : Fin n) _ => (a : ℕ)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, parW, decide_eq_true_eq] at ha
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ha
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨⟨b, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, parW, decide_eq_true_eq]
    exact hb

end Collatz.Buchi.R3.LexMax
