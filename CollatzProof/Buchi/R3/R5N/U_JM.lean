/-
Implementation of module `U_JM` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
Declarations: `r5J` (Lemma `R5N.r5J`), `perWord_rotate` (the rotation $j^*$ in the written proof of `R5E.witness_of_periodic`),
`wt_lt_one_of_perWord` (the written proof of `R5E.witness_of_periodic` and `R5E.notO_of_sofic` (module `U_F2` of `R3/R5E`)), `r5M` (Lemma `R5N.r5M`).

Main points of the route:
* The window lemma `UJM.lam_lt_one_of_window`: in $\mathcal O$, for a positive integer $z$, $t \ge 1$, $z_t \equiv z \pmod M$, and
  $\iota_l(z) \ge \min(0, \iota_t(z))$ for $l \le t$, we have $\lambda_t(z) < 1$. If $\iota_t \ge 0$ this is a nonnegative loop, and slope $= 1$ gives
  a neutral loop, $> 1$ an expanding loop. If $\iota_t < 0$, slope $\ge 1$ gives `ExpTrunc` by `UU11.trunc_of_word` of `R5A`. Each contradicts `InO`.
* `r5J`: the window lemma with $z' := g^n(z)$, $t := n' - n$ ($\iota_l(z') = \iota_{n+l}(z) - \iota_n(z)$,
  $\min(0, b - a) = \min(a, b) - a$). $\lambda_{n'}(z) = \lambda_n(z)\lambda_t(z')$ (`lam_add`).
* `perWord_rotate`: take a positive integer $x$ following $W^\infty$ for length $2\lvert W\rvert$, and rotate from the time $j^*$ of the minimum of the
  level on $[0, \lvert W\rvert)$. The word of length $\lvert W\rvert$ of $z := g^{j^*}(x)$ is `W.rotate j*` (products and sums are unchanged by rotation).
* `r5M`: part 1 is `perWord_iff`, part 2 is `wt_lt_one_of_perWord`, part 3 is part 2 and `wt_pos`.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_PERW

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UJM

/-- **The window lemma**: for a map in $\mathcal O$, if a word of length $t \ge 1$ followed by a positive integer $z$ closes at
the same class and the level on the window is at least $\min(0, \iota_t(z))$, then the slope satisfies $\lambda_t(z) < 1$. -/
theorem lam_lt_one_of_window {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (z t : ℕ) (hz : 1 ≤ z) (ht : 1 ≤ t)
    (hcls : G.cls (G.step^[t] z) = G.cls z) (hmin : ∀ l, l ≤ t → min 0 (G.lev z t) ≤ G.lev z l) :
    G.lam z t < 1 := by
  obtain ⟨-, -, hNL, hEL, hET⟩ := hO
  by_cases hD : 0 ≤ G.lev z t
  · have hloop : G.NonnegLoopAt z t := by
      refine ⟨ht, fun l _ hl => ?_, hcls⟩
      have h1 := hmin l hl
      rwa [min_eq_left hD] at h1
    rcases lt_trichotomy (G.lam z t) 1 with h | h | h
    · exact h
    · exact absurd ⟨z, t, hz, hloop, h⟩ hNL
    · exact absurd ⟨z, t, hz, hloop, h⟩ hEL
  · replace hD : G.lev z t < 0 := not_le.mp hD
    by_contra h
    replace h : 1 ≤ G.lam z t := not_lt.mp h
    refine hET (UU11.trunc_of_word G z t hz ht hcls hD (fun l hl => ?_) h)
    have h1 := hmin l hl
    rwa [min_eq_right hD.le] at h1

/-- The level is the sum of $\iota$ over the word of the path (integer form). -/
theorem lev_eq_sum_int {p K M' : ℕ} (G : P2Map p K M') (u n : ℕ) :
    G.lev u n = ((pathWord G u n).map G.iota).sum := by
  unfold P2Map.lev pathWord
  rw [List.map_ofFn, List.sum_ofFn]
  exact (Fin.sum_univ_eq_sum_range (fun l => G.iota (G.cls (G.step^[l] u))) n).symm

/-- A periodic sequence has period $\lvert W\rvert$. -/
theorem perSeq_add_length {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) (l : ℕ) :
    perSeq W hW (l + W.length) = perSeq W hW l := by
  unfold perSeq
  congr 1
  exact Nat.add_mod_right l W.length

end UJM

theorem r5J : r5J_stmt := by
  intro p K M' G z n n' hO hz hnn' hcls hwin
  obtain ⟨t, rfl⟩ : ∃ t, n' = n + t := ⟨n' - n, by omega⟩
  have ht : 1 ≤ t := by omega
  have hz' : 1 ≤ G.step^[n] z := G.iterate_pos z hz n
  have hlev : ∀ l, G.lev z (n + l) = G.lev z n + G.lev (G.step^[n] z) l := fun l => G.lev_add z n l
  have hcls' : G.cls (G.step^[t] (G.step^[n] z)) = G.cls (G.step^[n] z) := by
    rw [← Function.iterate_add_apply, Nat.add_comm t n]
    exact hcls
  have hmin : ∀ l, l ≤ t → min 0 (G.lev (G.step^[n] z) t) ≤ G.lev (G.step^[n] z) l := by
    intro l hl
    have h1 := hwin (n + l) (by omega) (by omega)
    rw [hlev l, hlev t] at h1
    rcases le_total 0 (G.lev (G.step^[n] z) t) with h | h
    · rw [min_eq_left h]
      rw [min_eq_left (by linarith)] at h1
      linarith
    · rw [min_eq_right h]
      rw [min_eq_right (by linarith)] at h1
      linarith
  have hlt := UJM.lam_lt_one_of_window G hO (G.step^[n] z) t hz' ht hcls' hmin
  rw [G.lam_add z n t]
  have hpos := G.lam_pos z n
  calc G.lam z n * G.lam (G.step^[n] z) t < G.lam z n * 1 := mul_lt_mul_of_pos_left hlt hpos
    _ = G.lam z n := mul_one _

/-- Rotation of a periodic word: if $W \in P'$, there are a positive integer $z$ and a rotation $W'$ ($\lambda(W') = \lambda(W)$) such that $W'$ is the word followed
by $z$, $z$ and $g^{|W|}(z)$ are in the same class, and the level on the window is at least $\min(0, \iota(W))$ (the $j^*$ in the written proof of `R5E.witness_of_periodic`). -/
theorem perWord_rotate {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : PerWord G W) :
    ∃ z, 1 ≤ z ∧ G.cls (G.step^[W.length] z) = G.cls z ∧
      (∀ l, l ≤ W.length → min 0 (G.lev z W.length) ≤ G.lev z l) ∧
      G.lam z W.length = wt G W ∧ G.lev z W.length = (W.map G.iota).sum := by
  obtain ⟨hne, hS⟩ := hW
  have ht : 0 < W.length := List.length_pos_of_ne_nil hne
  obtain ⟨x, hx, hfol⟩ := hS (2 * W.length)
  -- $x$ follows the periodic sequence for $2\lvert W\rvert$ steps
  have hclsx : ∀ l, l < 2 * W.length → G.cls (G.step^[l] x) = perSeq W hne l := fun l hl => hfol l hl
  -- The classes shifted by one period are the same
  have hshift : ∀ l, l < W.length → G.cls (G.step^[l] (G.step^[W.length] x)) = G.cls (G.step^[l] x) := by
    intro l hl
    rw [← Function.iterate_add_apply, hclsx (l + W.length) (by omega), hclsx l (by omega),
      UJM.perSeq_add_length]
  -- Periodicity of the level: $\iota_{\lvert W\rvert + j} = \iota_{\lvert W\rvert} + \iota_j$ for $j \le \lvert W\rvert$
  have hlevper : ∀ j, j ≤ W.length → G.lev x (W.length + j) = G.lev x W.length + G.lev x j := by
    intro j hj
    rw [G.lev_add x W.length j]
    congr 1
    unfold P2Map.lev
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [hshift l (by simp at hl; omega)]
  -- The time $j^*$ of the minimum
  obtain ⟨j, hjmem, hjmin⟩ := Finset.exists_min_image (Finset.range W.length) (fun j => G.lev x j)
    ⟨0, Finset.mem_range.2 ht⟩
  have hj : j < W.length := Finset.mem_range.1 hjmem
  have hjmin' : ∀ i, i < W.length → G.lev x j ≤ G.lev x i := fun i hi => hjmin i (Finset.mem_range.2 hi)
  refine ⟨G.step^[j] x, G.iterate_pos x hx j, ?_, ?_, ?_⟩
  · -- It closes at the same class
    rw [← Function.iterate_add_apply, hclsx (W.length + j) (by omega), hclsx j (by omega),
      Nat.add_comm W.length j, UJM.perSeq_add_length]
  · -- The level on the window
    intro l hl
    have hzl : G.lev (G.step^[j] x) l = G.lev x (j + l) - G.lev x j := by
      rw [G.lev_add x j l]; ring
    have hzt : G.lev (G.step^[j] x) W.length = G.lev x W.length := by
      have h1 := G.lev_add x j W.length
      have h2 := hlevper j hj.le
      rw [Nat.add_comm W.length j] at h2
      linarith
    rw [hzl, hzt]
    by_cases hjl : j + l < W.length
    · have := hjmin' (j + l) hjl
      have : min 0 (G.lev x W.length) ≤ 0 := min_le_left _ _
      linarith
    · obtain ⟨i, hi⟩ : ∃ i, j + l = W.length + i := ⟨j + l - W.length, by omega⟩
      have hij : i ≤ j := by omega
      rw [hi, hlevper i (by omega)]
      have h3 := hjmin' i (by omega)
      have : min 0 (G.lev x W.length) ≤ G.lev x W.length := min_le_right _ _
      linarith
  · -- The word of the path is the rotation `W.rotate j`
    have hpw : pathWord G (G.step^[j] x) W.length = W.rotate j := by
      apply List.ext_getElem
      · rw [pathWord_length, List.length_rotate]
      · intro i h1 h2
        rw [pathWord_getElem, List.getElem_rotate, ← Function.iterate_add_apply,
          hclsx (i + j) (by rw [pathWord_length] at h1; omega)]
        rfl
    refine ⟨?_, ?_⟩
    · rw [← wt_pathWord, hpw]
      exact ((List.rotate_perm W j).map G.slope).prod_eq
    · rw [UJM.lev_eq_sum_int, hpw]
      exact ((List.rotate_perm W j).map G.iota).sum_eq

theorem wt_lt_one_of_perWord {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (W : List (Fin (p ^ K * M')))
    (hW : PerWord G W) : wt G W < 1 := by
  obtain ⟨z, hz, hcls, hmin, hlam, -⟩ := perWord_rotate G W hW
  have ht : 1 ≤ W.length := List.length_pos_of_ne_nil hW.1
  rw [← hlam]
  exact UJM.lam_lt_one_of_window G hO z W.length hz ht hcls hmin

theorem r5M : r5M_stmt := by
  intro p K M' G
  refine ⟨fun W hW => perWord_iff G W hW, fun hO W hW => wt_lt_one_of_perWord G hO W hW, ?_⟩
  intro v y a b hv hy ha hb h1 hO
  have hv1 := wt_lt_one_of_perWord G hO v hv
  have hy1 := wt_lt_one_of_perWord G hO y hy
  have hv0 := wt_pos G v
  have hy0 := wt_pos G y
  have hva : wt G v ^ a < 1 := pow_lt_one₀ hv0.le hv1 (by omega)
  have hyb : wt G y ^ b < 1 := pow_lt_one₀ hy0.le hy1 (by omega)
  have hyb0 : 0 ≤ wt G y ^ b := pow_nonneg hy0.le b
  have : wt G v ^ a * wt G y ^ b < 1 := by
    calc wt G v ^ a * wt G y ^ b ≤ 1 * wt G y ^ b := by
          exact mul_le_mul_of_nonneg_right hva.le hyb0
      _ < 1 := by rw [one_mul]; exact hyb
  linarith

end Collatz.Buchi.R3.R5N
