/-
Implementation of module `U_PERW` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (group (ii)).

* `perWord_of_window`: for a window with end level at least $\min(0, \iota_t)$, the word closing at the same class is in $P'$
  (parts 1 and 2 of a lemma of the written proof). With `repeat_word` of `R5A` take a positive integer following the word $\lfloor n/t\rfloor + 1$
  times, and show directly that the prefix of length $n$ of $W^\infty$ is a prefix of its path (not via `perWord_iff`).
* `perSup_of_seq`: from a virtual path (a coherent sequence `ys` all of whose prefix sums are at least $ir'$), a periodic word with
  average at least $r' - \varepsilon$ (cases (α), (β) of the written proof's proof of part 1 of `R5N.r5N_*`). Define the symbols $\omega_l$ and the level
  $I(l)$ of the virtual path; if $I$ is bounded below take an infinite set $X$ of ladder times ($I(l) \ge I(k)$ for $l \ge k$), otherwise
  of record times ($I(k) \le I(l)$ for $l \le k$). In either case $\min(I(k), I(k')) \le I(l)$ for $k \le l \le k'$ ($k, k' \in X$). By
  pigeonhole some class $c$ has infinitely many times; fix the start $k$ and take the end $k'$ far away. The average of the window word
  is $(S(k') - S(k))/(k' - k) \ge (k'r' - S(k))/(k' - k)$, which is at least $r' - \varepsilon$ if $k' - k \ge (S(k) - kr')/\varepsilon$.

Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.R5N.UPERW`. The lemmas of the upstream modules (`U_WORD`, `U_LANG`) are not used; the small facts needed
(length and sums of `pathWord`, linear functionals of frequencies) are proved here (independently of the upstream modules).
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UPERW

theorem pathWord_length {p K M' : ℕ} (G : P2Map p K M') (u n : ℕ) : (pathWord G u n).length = n := by
  simp [pathWord]

theorem sum_map_pathWord {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) (u n : ℕ) :
    ((pathWord G u n).map h).sum = ∑ i ∈ Finset.range n, h (G.cls (G.step^[i] u)) := by
  simp only [pathWord, List.map_ofFn, List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun i => h (G.cls (G.step^[i] u))) n

/-- A sum over a word is the sum weighted by the number of occurrences of each letter. -/
theorem sum_map_eq_count {m : ℕ} (h : Fin m → ℝ) (W : List (Fin m)) :
    (W.map h).sum = ∑ s, (W.count s : ℝ) * h s := by
  induction W with
  | nil => simp
  | cons a W ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
    push_cast
    simp [add_mul, Finset.sum_add_distrib, add_comm]

theorem dotR_wfreq {m : ℕ} (h : Fin m → ℝ) (W : List (Fin m)) :
    dotR h (wfreq W) = (W.map h).sum / (W.length : ℝ) := by
  rw [sum_map_eq_count, Finset.sum_div]
  unfold dotR wfreq
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- In a coherent sequence, later terms are congruent to earlier ones modulo higher moduli. -/
theorem coh_le (M : ℕ) (ys : ℕ → ℕ) (hco : ∀ n, Nat.ModEq (M ^ n) (ys (n + 1)) (ys n)) (n m : ℕ)
    (hnm : n ≤ m) : Nat.ModEq (M ^ n) (ys m) (ys n) := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => exact (Nat.ModEq.of_dvd (pow_dvd_pow M hnm) (hco m)).trans ih

/-- An infinite set of ladder times or of record times of an integer sequence: values between two of its times are at least the smaller of the end values. -/
theorem exists_good_set (I : ℕ → ℤ) : ∃ X : Set ℕ, X.Infinite ∧
    ∀ k ∈ X, ∀ k' ∈ X, k ≤ k' → ∀ l, k ≤ l → l ≤ k' → min (I k) (I k') ≤ I l := by
  classical
  by_cases hb : BddBelow (Set.range I)
  · refine ⟨{k | ∀ l, k ≤ l → I k ≤ I l}, ?_, ?_⟩
    · apply Set.infinite_of_forall_exists_gt
      intro m
      obtain ⟨b, hb⟩ := hb
      obtain ⟨v, ⟨l0, hl0, hv⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun z => ∃ l, m < l ∧ I l = z)
        ⟨b, fun z ⟨l, _, hz⟩ => hz ▸ hb ⟨l, rfl⟩⟩ ⟨I (m + 1), m + 1, by omega, rfl⟩
      refine ⟨l0, fun l hl => ?_, hl0⟩
      rw [hv]
      exact hmin _ ⟨l, by omega, rfl⟩
    · intro k hk k' _ _ l hkl _
      exact (min_le_left _ _).trans (hk l hkl)
  · refine ⟨{k | ∀ l, l ≤ k → I k ≤ I l}, ?_, ?_⟩
    · apply Set.infinite_of_forall_exists_gt
      intro m
      obtain ⟨j0, _, hmin0⟩ := (Finset.range (m + 1)).exists_min_image I ⟨0, by simp⟩
      have hex : ∃ l, I l < I j0 := by
        by_contra hc
        push Not at hc
        exact hb ⟨I j0, by rintro _ ⟨l, rfl⟩; exact hc l⟩
      obtain ⟨l, hl⟩ := hex
      obtain ⟨r, hr, hrmin⟩ := (Finset.range (l + 1)).exists_min_image I ⟨l, by simp⟩
      simp only [Finset.mem_range] at hr
      refine ⟨r, fun j hj => hrmin j (by simp only [Finset.mem_range]; omega), ?_⟩
      by_contra hrm
      push Not at hrm
      have h1 := hmin0 r (by simp only [Finset.mem_range]; omega)
      have h2 := hrmin l (by simp)
      omega
    · intro k _ k' hk' _ l _ hlk'
      exact (min_le_right _ _).trans (hk' l hlk')

/-- Pigeonhole: if an infinite set is split into finitely many classes, the part of some class is infinite. -/
theorem exists_infinite_fiber {m : ℕ} (X : Set ℕ) (hX : X.Infinite) (ω : ℕ → Fin m) :
    ∃ c, (X ∩ ω ⁻¹' {c}).Infinite := by
  by_contra hc
  push Not at hc
  apply hX
  have hU : X = ⋃ c, X ∩ ω ⁻¹' {c} := by
    ext x
    simp
  rw [hU]
  exact Set.finite_iUnion hc

end UPERW

/-- For a window with end level at least $\min(0, \iota_t)$, the word closing at the same class is in $P'$ (parts 1 and 2 of a lemma of the written proof, `repeat_word` of `R5A`). -/
theorem perWord_of_window {p K M' : ℕ} (G : P2Map p K M') (z t : ℕ) (hz : 1 ≤ z) (ht : 1 ≤ t)
    (hcls : G.cls (G.step^[t] z) = G.cls z) (hmin : ∀ l, l ≤ t → min 0 (G.lev z t) ≤ G.lev z l) :
    PerWord G (pathWord G z t) := by
  have hlen : (pathWord G z t).length = t := UPERW.pathWord_length G z t
  have hne : pathWord G z t ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  refine ⟨hne, fun n => ?_⟩
  obtain ⟨z', hz', hf⟩ := G.repeat_word z t hz ht hcls hmin (n / t + 1)
  refine ⟨z', hz', fun l hl => ?_⟩
  have hj : l / t < n / t + 1 := by
    have := Nat.div_le_div_right (c := t) hl.le
    omega
  have h1 := hf (l / t) hj (l % t) (Nat.mod_lt _ (by omega))
  rw [Nat.div_add_mod'] at h1
  simp only [R5E.orb, perSeq, h1, pathWord, List.getElem_ofFn, List.length_ofFn]

/-- From a virtual path (a coherent sequence all of whose prefix sums are at least $ir'$), a periodic word with average at least $r' - \varepsilon$
(cases (α), (β) of the proof of part 1 of `R5N.r5N_*`: a pair of record times or of ladder times of the same class, fixing the start and taking the end far away). -/
theorem perSup_of_seq {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) (ys : ℕ → ℕ) (r' : ℝ)
    (hys : ∀ n, 1 ≤ ys n ∧ ∀ i : ℕ, i ≤ n → (i : ℝ) * r' ≤ ((pathWord G (ys n) i).map h).sum)
    (hco : ∀ n, Nat.ModEq ((p ^ K * M') ^ n) (ys (n + 1)) (ys n)) (ε : ℝ) (hε : 0 < ε) :
    ∃ W, PerWord G W ∧ r' - ε ≤ dotR h (wfreq W) := by
  classical
  -- The symbols ω of the virtual path, its level I and sum S
  set ω : ℕ → Fin (p ^ K * M') := fun l => G.cls (G.step^[l] (ys (l + 1))) with hωdef
  have hω : ∀ n l, l < n → G.cls (G.step^[l] (ys n)) = ω l := by
    intro n l hl
    exact G.cls_det_pow (l + 1) (ys (l + 1)) (ys n) (hys _).1 (hys _).1
      (UPERW.coh_le _ ys hco (l + 1) n (by omega)).symm l (by omega)
  set I : ℕ → ℤ := fun l => ∑ j ∈ Finset.range l, G.iota (ω j) with hIdef
  set S : ℕ → ℝ := fun l => ∑ j ∈ Finset.range l, h (ω j) with hSdef
  obtain ⟨X, hXinf, hXgood⟩ := UPERW.exists_good_set I
  obtain ⟨c, hc⟩ := UPERW.exists_infinite_fiber X hXinf ω
  obtain ⟨k, hkY⟩ := hc.nonempty
  obtain ⟨k', hk'Y, hk'gt⟩ := hc.exists_gt (k + ⌈(S k - k * r') / ε⌉₊)
  have hkk' : k < k' := by omega
  -- The window: u := ys (k' + 1), z := g^k(u), length t := k' - k
  set n := k' + 1 with hn
  set u := ys n with hudef
  have hu : 1 ≤ u := (hys n).1
  set t := k' - k with htdef
  have ht : 1 ≤ t := by omega
  set z := G.step^[k] u with hzdef
  have hz : 1 ≤ z := G.iterate_pos u hu k
  have hiter : ∀ j, G.step^[j] z = G.step^[k + j] u := fun j => by
    rw [hzdef, ← Function.iterate_add_apply, Nat.add_comm]
  have hcz : G.cls z = ω k := hω n k (by omega)
  have hcls : G.cls (G.step^[t] z) = G.cls z := by
    rw [hiter, show k + t = k' by omega, hω n k' (by omega), hcz]
    exact hk'Y.2.trans hkY.2.symm
  have hlev : ∀ l, l ≤ t → G.lev z l = I (k + l) - I k := by
    intro l hl
    simp only [P2Map.lev, hIdef]
    rw [Finset.sum_range_add, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hiter, hω n (k + j) (by simp only [Finset.mem_range] at hj; omega)]
  have hmin : ∀ l, l ≤ t → min 0 (G.lev z t) ≤ G.lev z l := by
    intro l hl
    rw [hlev t le_rfl, hlev l hl, show k + t = k' by omega]
    have := hXgood k hkY.1 k' hk'Y.1 hkk'.le (k + l) (by omega) (by omega)
    rcases le_total (I k) (I k') with h1 | h1
    · rw [min_eq_left h1] at this
      omega
    · rw [min_eq_right h1] at this
      omega
  refine ⟨pathWord G z t, perWord_of_window G z t hz ht hcls hmin, ?_⟩
  -- Estimate of the average
  have hsumW : ((pathWord G z t).map h).sum = S k' - S k := by
    rw [UPERW.sum_map_pathWord]
    have : S k' = S k + ∑ j ∈ Finset.range t, h (ω (k + j)) := by
      simp only [hSdef]
      rw [show k' = k + t by omega, Finset.sum_range_add]
    rw [this, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hiter, hω n (k + j) (by simp only [Finset.mem_range] at hj; omega)]
  have hSk' : (k' : ℝ) * r' ≤ S k' := by
    have h0 := (hys n).2 k' (by omega)
    rw [UPERW.sum_map_pathWord] at h0
    have : ∑ i ∈ Finset.range k', h (G.cls (G.step^[i] (ys n))) = S k' := by
      simp only [hSdef]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hω n j (by simp only [Finset.mem_range] at hj; omega)]
    rw [this] at h0
    exact h0
  have htR : (t : ℝ) = (k' : ℝ) - (k : ℝ) := by
    rw [htdef, Nat.cast_sub hkk'.le]
  have hceil : S k - k * r' ≤ ((k' : ℝ) - k) * ε := by
    have h1 : (S k - k * r') / ε ≤ (⌈(S k - k * r') / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(S k - k * r') / ε⌉₊ : ℕ) : ℝ) ≤ (k' : ℝ) - k := by
      have : ⌈(S k - k * r') / ε⌉₊ ≤ k' - k := by omega
      calc ((⌈(S k - k * r') / ε⌉₊ : ℕ) : ℝ) ≤ ((k' - k : ℕ) : ℝ) := by exact_mod_cast this
        _ = (k' : ℝ) - k := Nat.cast_sub hkk'.le
    rw [div_le_iff₀ hε] at h1
    nlinarith
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  rw [UPERW.dotR_wfreq, hsumW, UPERW.pathWord_length, le_div_iff₀ htpos, htR]
  nlinarith

end Collatz.Buchi.R3.R5N
