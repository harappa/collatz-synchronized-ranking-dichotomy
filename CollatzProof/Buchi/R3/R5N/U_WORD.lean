/-
Implementation of module `U_WORD` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (group (ii)). Proves its declarations
without holes. Auxiliary lemmas are in `Collatz.Buchi.R3.R5N.UWORD`. Arithmetic of words not involving `G`: length, counts and frequency
of $W^n$, sums of frequencies, linear functionals, the frequency of a concatenation as a convex combination, prefixes of periodic sequences.
-/
import CollatzProof.Buchi.R3.R5N.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UWORD

theorem sum_count_eq_length {m : ℕ} (W : List (Fin m)) : ∑ s, W.count s = W.length := by
  have := Multiset.sum_count_eq_card (s := (Finset.univ : Finset (Fin m))) (m := (W : Multiset (Fin m)))
    (fun a _ => Finset.mem_univ a)
  simpa using this

theorem sum_map_eq_sum_count {m : ℕ} (h : Fin m → ℝ) (W : List (Fin m)) :
    (W.map h).sum = ∑ s, (W.count s : ℝ) * h s := by
  induction W with
  | nil => simp
  | cons a W ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
    push_cast
    simp [add_mul, Finset.sum_add_distrib, add_comm]

theorem getElem_wpow {α : Type*} (W : List α) (hW : W ≠ []) (n i : ℕ)
    (hi : i < ((List.replicate n W).flatten).length) :
    ((List.replicate n W).flatten)[i] = W[i % W.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hW)) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    have hL : 0 < W.length := List.length_pos_of_ne_nil hW
    simp only [List.replicate_succ, List.flatten_cons] at hi ⊢
    by_cases h : i < W.length
    · rw [List.getElem_append_left h]
      simp [Nat.mod_eq_of_lt h]
    · replace h := Nat.le_of_not_lt h
      rw [List.getElem_append_right h]
      rw [ih]
      congr 1
      rw [← Nat.mod_eq_sub_mod h]

end UWORD

open UWORD

theorem wpow_zero {α : Type*} (W : List α) : wpow W 0 = [] := by
  simp [wpow]

theorem wpow_succ {α : Type*} (W : List α) (n : ℕ) : wpow W (n + 1) = W ++ wpow W n := by
  simp [wpow, List.replicate_succ]

theorem length_wpow {α : Type*} (W : List α) (n : ℕ) : (wpow W n).length = n * W.length := by
  induction n with
  | zero => simp [wpow_zero]
  | succ n ih => rw [wpow_succ, List.length_append, ih]; ring

theorem count_wpow {m : ℕ} (W : List (Fin m)) (n : ℕ) (s : Fin m) : (wpow W n).count s = n * W.count s := by
  induction n with
  | zero => simp [wpow_zero]
  | succ n ih => rw [wpow_succ, List.count_append, ih]; ring

/-- The frequency of $W^n$ is the frequency of $W$ ($n \ge 1$). -/
theorem wfreq_wpow {m : ℕ} (W : List (Fin m)) (n : ℕ) (hn : 1 ≤ n) : wfreq (wpow W n) = wfreq W := by
  funext s
  simp only [wfreq, count_wpow, length_wpow]
  push_cast
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [mul_div_mul_left _ _ hn']

theorem wfreq_nonneg {m : ℕ} (W : List (Fin m)) (s : Fin m) : 0 ≤ wfreq W s := by
  unfold wfreq; positivity

theorem sum_wfreq {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) : ∑ s, wfreq W s = 1 := by
  have hL : (W.length : ℝ) ≠ 0 := by
    exact_mod_cast (List.length_pos_of_ne_nil hW).ne'
  simp only [wfreq]
  rw [← Finset.sum_div]
  have : (∑ s, (W.count s : ℝ)) = (W.length : ℝ) := by exact_mod_cast sum_count_eq_length W
  rw [this, div_self hL]

/-- A linear functional of the frequency is the sum of letter values divided by the length. -/
theorem length_mul_dotR_wfreq {m : ℕ} (h : Fin m → ℝ) (W : List (Fin m)) :
    (W.length : ℝ) * dotR h (wfreq W) = (W.map h).sum := by
  rw [sum_map_eq_sum_count]
  by_cases hW : W = []
  · subst hW; simp [dotR, wfreq]
  · have hL : (W.length : ℝ) ≠ 0 := by
      exact_mod_cast (List.length_pos_of_ne_nil hW).ne'
    simp only [dotR, wfreq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp

/-- The frequency of a concatenation is the convex combination with length weights. -/
theorem wfreq_append {m : ℕ} (A B : List (Fin m)) (hAB : A ++ B ≠ []) :
    wfreq (A ++ B) = ((A.length : ℝ) / ((A ++ B).length : ℝ)) • wfreq A +
      ((B.length : ℝ) / ((A ++ B).length : ℝ)) • wfreq B := by
  funext s
  have hL : ((A ++ B).length : ℝ) ≠ 0 := by
    exact_mod_cast (List.length_pos_of_ne_nil hAB).ne'
  simp only [wfreq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, List.count_append, List.length_append]
  simp only [List.length_append] at hL
  push_cast at hL ⊢
  by_cases hA : A = []
  · subst hA
    have hB : B ≠ [] := by simpa using hAB
    have hB' : (B.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_of_ne_nil hB).ne'
    simp [div_self hB']
  by_cases hB : B = []
  · subst hB
    have hA' : (A.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_of_ne_nil hA).ne'
    simp [div_self hA']
  have hA' : (A.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_of_ne_nil hA).ne'
  have hB' : (B.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_of_ne_nil hB).ne'
  field_simp

/-- The first $n|W|$ letters of the periodic sequence $W^\infty$ are $W^n$. -/
theorem perSeq_eq_wpow {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) (n i : ℕ) (hi : i < (wpow W n).length) :
    perSeq W hW i = (wpow W n)[i] := by
  unfold perSeq
  simp only [wpow] at hi ⊢
  rw [getElem_wpow W hW n i hi]

end Collatz.Buchi.R3.R5N
