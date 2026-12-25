/-
Implementation of module `U_PLISS` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (group (ii)).
Auxiliary lemmas are in the namespace `UPLISS`.

Written proof: the Pliss argument of the proof of `R5A.r5I`, rewritten for a general locally constant weight $h$ (`pliss` of `R5A` is specific to $\lambda$), and König.
Route: take a word of the language of length $N$ with sum $\mathrm{hmax}_N \ge Nr$,
$S_k := \sum_{l<k}(h_l - r')$, and let $j$ be a minimum point of $S$ on $[0, N-n]$. If $j + i \le N - n$, minimality gives $S_{j+i} \ge S_j$;
beyond that, $S_{j+i} \ge S_N - nC \ge N(r - r') - nC > 0 \ge S_0 \ge S_j$ ($C := \max(0, \sum_t\lvert h_t\rvert - r')$,
$N > nC/(r - r')$). König is `koenig_point` of `R5A` with $P\,n\,y := \forall i \le n, \dots$ (congruence by `pathWord_congr`).
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_HMAX

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UPLISS

/-- The sum of the letter values of a path word is a sum over times. -/
lemma sum_pathWord {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) (u k : ℕ) :
    ((pathWord G u k).map h).sum = ∑ l ∈ Finset.range k, h (G.cls (G.step^[l] u)) := by
  unfold pathWord
  rw [List.map_ofFn, List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun l => h (G.cls (G.step^[l] u))) k

/-- The sum of the word of length $i$ read from time $j$ is a difference of prefix sums. -/
lemma sum_pathWord_shift {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) (u j i : ℕ) :
    ((pathWord G (G.step^[j] u) i).map h).sum =
      ∑ l ∈ Finset.range (j + i), h (G.cls (G.step^[l] u)) -
        ∑ l ∈ Finset.range j, h (G.cls (G.step^[l] u)) := by
  rw [Finset.sum_range_add (fun l => h (G.cls (G.step^[l] u))) j i, sum_pathWord]
  have hit : ∀ x, G.step^[x] (G.step^[j] u) = G.step^[j + x] u := fun x => by
    rw [add_comm, Function.iterate_add_apply]
  simp only [hit]
  ring

/-- The upper bound $\sum_t\lvert h_t\rvert$ for letter values. -/
lemma le_bound {m : ℕ} (h : Fin m → ℝ) (s : Fin m) : h s ≤ ∑ t, |h t| := by
  have h1 := Finset.single_le_sum (f := fun t => |h t|) (fun t _ => abs_nonneg (h t)) (Finset.mem_univ s)
  have h2 := le_abs_self (h s)
  linarith

end UPLISS

/-- Pliss (a general locally constant weight $h$): if $\mathrm{hmax}_L \ge Lr$ for every $L \ge 1$ and $r' < r$,
then for each $n$ there is a positive integer all of whose prefix sums for $i \le n$ are at least $ir'$. -/
theorem pliss_lang {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) (r r' : ℝ) (hrr : r' < r)
    (hL : ∀ L : ℕ, 1 ≤ L → (L : ℝ) * r ≤ hmax G h L) (n : ℕ) :
    ∃ y, 1 ≤ y ∧ ∀ i : ℕ, i ≤ n → (i : ℝ) * r' ≤ ((pathWord G y i).map h).sum := by
  have hrr' : 0 < r - r' := sub_pos.mpr hrr
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max 0 (∑ t, |h t| - r') := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hCdef ▸ le_max_left _ _
  have hCa : ∀ s, h s - r' ≤ C := fun s =>
    hCdef ▸ (sub_le_sub_right (UPLISS.le_bound h s) r').trans (le_max_right _ _)
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((n : ℝ) * C / (r - r'))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = N0 + n + 1 := ⟨_, rfl⟩
  -- The maximal word of length $N$, $W = $ `pathWord G u N`
  obtain ⟨⟨W, hW, hWe⟩, -⟩ := hmax_spec G h N
  obtain ⟨hlen, u, hu, hpw⟩ := hW
  rw [hlen] at hpw
  have hsumN : (N : ℝ) * r ≤ ∑ l ∈ Finset.range N, h (G.cls (G.step^[l] u)) := by
    rw [← UPLISS.sum_pathWord, hpw, hWe]
    exact hL N (by omega)
  -- $S_k = \sum_{l<k}h_l - kr'$
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ → ℝ,
      ∀ k, S k = ∑ l ∈ Finset.range k, h (G.cls (G.step^[l] u)) - (k : ℝ) * r' := ⟨_, fun _ => rfl⟩
  have hS0 : S 0 = 0 := by rw [hSdef]; simp
  have hSN : (N : ℝ) * (r - r') ≤ S N := by rw [hSdef]; linarith
  have hdiff : ∀ d m : ℕ, S (m + d) - S m ≤ (d : ℝ) * C := by
    intro d m
    rw [hSdef, hSdef, Finset.sum_range_add (fun l => h (G.cls (G.step^[l] u))) m d]
    have hle := Finset.sum_le_sum (s := Finset.range d) (fun x _ => hCa (G.cls (G.step^[m + x] u)))
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    push_cast
    linarith
  -- The minimum point $j$ on $[0, N - n]$
  obtain ⟨j, hj, hjmin⟩ := (Finset.range (N - n + 1)).exists_min_image S ⟨0, by simp⟩
  have hjN : j ≤ N - n := by have := Finset.mem_range.mp hj; omega
  refine ⟨G.step^[j] u, G.iterate_pos u hu j, fun i hi => ?_⟩
  rw [UPLISS.sum_pathWord_shift]
  suffices hS : S j ≤ S (j + i) by
    rw [hSdef, hSdef] at hS
    push_cast at hS
    linarith
  by_cases hji : j + i ≤ N - n
  · exact hjmin (j + i) (Finset.mem_range.mpr (by omega))
  · have hSj : S j ≤ 0 := hS0 ▸ hjmin 0 (Finset.mem_range.mpr (by omega))
    obtain ⟨d, hd⟩ : ∃ d, N = (j + i) + d := ⟨N - (j + i), by omega⟩
    have hdn : d ≤ n := by omega
    have htail : S N - S (j + i) ≤ (n : ℝ) * C := by
      have h1 := hdiff d (j + i)
      rw [← hd] at h1
      have h2 : (d : ℝ) * C ≤ n * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hdn) hC0
      linarith
    have hNC : (n : ℝ) * C < N * (r - r') := by
      rw [div_lt_iff₀ hrr'] at hN0
      have hN0N : (N0 : ℝ) ≤ N := by exact_mod_cast (show N0 ≤ N by omega)
      have := mul_le_mul_of_nonneg_right hN0N hrr'.le
      linarith
    linarith

/-- König (`koenig_point` of `R5A`): a coherent sequence of positive integers all of whose prefix sums are at least $ir'$. -/
theorem koenig_h {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) (r' : ℝ)
    (hex : ∀ n, ∃ y, 1 ≤ y ∧ ∀ i : ℕ, i ≤ n → (i : ℝ) * r' ≤ ((pathWord G y i).map h).sum) :
    ∃ ys : ℕ → ℕ, (∀ n, 1 ≤ ys n ∧ ∀ i : ℕ, i ≤ n → (i : ℝ) * r' ≤ ((pathWord G (ys n) i).map h).sum) ∧
      ∀ n, Nat.ModEq ((p ^ K * M') ^ n) (ys (n + 1)) (ys n) := by
  refine G.koenig_point (fun n y => ∀ i : ℕ, i ≤ n → (i : ℝ) * r' ≤ ((pathWord G y i).map h).sum) ?_ ?_ hex
  · intro n y y' hy hy' hc
    have hpw : ∀ i, i ≤ n → pathWord G y i = pathWord G y' i := fun i hi =>
      pathWord_congr G i y y' hy hy' (Nat.ModEq.of_dvd (pow_dvd_pow _ hi) hc)
    constructor
    · intro hP i hi
      rw [← hpw i hi]
      exact hP i hi
    · intro hP i hi
      rw [hpw i hi]
      exact hP i hi
  · intro n y hP i hi
    exact hP i (Nat.le_succ_of_le hi)

end Collatz.Buchi.R3.R5N
