/-
Implementation of module `U_LANG` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (group (ii)).
Proves the declarations without holes. Auxiliary lemmas are in `Collatz.Buchi.R3.R5N.ULANG`.
Words of paths `pathWord`, languages `InLang` and `LangLen`, part 1 of Lemma `R5N.r5M` (`perWord_iff`: since `InSigma` is of the form "every prefix length",
both directions by `perSeq_eq_wpow` without compactness), word weights `wt` and $\Lambda_L$. Upstream: `R5A` (`R5A.Main`) and module `U_WORD`.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_WORD

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

theorem pathWord_length {p K M' : ℕ} (G : P2Map p K M') (u n : ℕ) : (pathWord G u n).length = n := by
  simp [pathWord]

theorem pathWord_getElem {p K M' : ℕ} (G : P2Map p K M') (u n i : ℕ) (hi : i < (pathWord G u n).length) :
    (pathWord G u n)[i] = G.cls (G.step^[i] u) := by
  simp [pathWord, R5E.orb]

theorem pathWord_add {p K M' : ℕ} (G : P2Map p K M') (u m n : ℕ) :
    pathWord G u (m + n) = pathWord G u m ++ pathWord G (G.step^[m] u) n := by
  apply List.ext_getElem
  · simp [pathWord_length]
  · intro i h1 h2
    rw [pathWord_getElem]
    by_cases him : i < m
    · have h3 : i < (pathWord G u m).length := by rw [pathWord_length]; exact him
      rw [List.getElem_append_left h3, pathWord_getElem]
    · have h3 : (pathWord G u m).length ≤ i := by rw [pathWord_length]; omega
      rw [List.getElem_append_right h3, pathWord_getElem, pathWord_length, ← Function.iterate_add_apply]
      congr 2
      omega

theorem inLang_pathWord {p K M' : ℕ} (G : P2Map p K M') (u n : ℕ) (hu : 1 ≤ u) : InLang G (pathWord G u n) :=
  ⟨u, hu, by rw [pathWord_length]⟩

/-- The language is closed under taking factors ($\Sigma_g$ is invariant under $S$). -/
theorem inLang_infix {p K M' : ℕ} (G : P2Map p K M') (A B C : List (Fin (p ^ K * M')))
    (h : InLang G (A ++ B ++ C)) : InLang G B := by
  obtain ⟨u, hu, hw⟩ := h
  have e1 := pathWord_add G u (A.length + B.length) C.length
  have e2 := pathWord_add G u A.length B.length
  rw [List.length_append, List.length_append, e1, e2] at hw
  have hAB := (List.append_inj hw (by simp [pathWord_length])).1
  have hB := (List.append_inj hAB (by simp [pathWord_length])).2
  exact ⟨G.step^[A.length] u, G.iterate_pos u hu _, hB⟩

theorem langLen_finite {p K M' : ℕ} (G : P2Map p K M') (L : ℕ) : (LangLen G L).Finite := by
  refine (Set.finite_range (fun f : Fin L → Fin (p ^ K * M') => List.ofFn f)).subset ?_
  intro W hW
  refine ⟨fun i => W[i.1]'(by rw [hW.1]; exact i.2), ?_⟩
  apply List.ext_getElem
  · simp [hW.1]
  · intro i h1 h2
    simp

theorem langLen_nonempty {p K M' : ℕ} (G : P2Map p K M') (L : ℕ) : (LangLen G L).Nonempty :=
  ⟨pathWord G 1 L, pathWord_length G 1 L, inLang_pathWord G 1 L le_rfl⟩

/-- Part 1 of Lemma `R5N.r5M` (the power lemma, the compactness step): $W^\infty \in \Sigma_g$ ⇔ $W^n$ is in the language for every $n$. -/
theorem perWord_iff {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ []) :
    PerWord G W ↔ ∀ n, InLang G (wpow W n) := by
  constructor
  · rintro ⟨hW', hS⟩ n
    obtain ⟨x, hx, hxl⟩ := hS (wpow W n).length
    refine ⟨x, hx, ?_⟩
    apply List.ext_getElem
    · simp [pathWord_length]
    · intro i h1 h2
      rw [pathWord_getElem, ← perSeq_eq_wpow W hW' n i h2]
      exact hxl i h2
  · intro h
    refine ⟨hW, fun N => ?_⟩
    obtain ⟨x, hx, hxw⟩ := h N
    refine ⟨x, hx, fun l hl => ?_⟩
    have hlen : l < (wpow W N).length := by
      rw [length_wpow]
      have := List.length_pos_of_ne_nil hW
      nlinarith
    have e1 := pathWord_getElem G x (wpow W N).length l (by rw [pathWord_length]; exact hlen)
    show G.cls (G.step^[l] x) = perSeq W hW l
    rw [← e1, perSeq_eq_wpow W hW N l hlen]
    exact List.getElem_of_eq hxw _

/-- The prefix of length $L$ is determined by $u \bmod M^L$ (`cls_det_pow` of `R5A`). -/
theorem pathWord_congr {p K M' : ℕ} (G : P2Map p K M') (L u u' : ℕ) (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (hc : Nat.ModEq ((p ^ K * M') ^ L) u u') : pathWord G u L = pathWord G u' L := by
  apply List.ext_getElem
  · simp [pathWord_length]
  · intro i h1 h2
    rw [pathWord_getElem, pathWord_getElem]
    rw [pathWord_length] at h1
    exact (G.cls_det_pow L u u' hu hu' hc i h1).symm

theorem wt_pathWord {p K M' : ℕ} (G : P2Map p K M') (u n : ℕ) : wt G (pathWord G u n) = G.lam u n := by
  simp only [wt, pathWord, List.map_ofFn, List.prod_ofFn, Function.comp_def, R5E.orb, P2Map.lam]
  exact Fin.prod_univ_eq_prod_range (fun l => G.slope (G.cls (G.step^[l] u))) n

namespace ULANG

theorem slope_pos {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) : 0 < G.slope s := by
  unfold P2Map.slope
  have hA := (G.G1 s).1
  have hd := (G.F2 s).1
  apply div_pos
  · exact_mod_cast hA
  · exact_mod_cast hd

end ULANG

open ULANG

theorem wt_pos {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) : 0 < wt G W := by
  unfold wt
  apply List.prod_pos
  intro a ha
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
  exact slope_pos G s

theorem wt_append {p K M' : ℕ} (G : P2Map p K M') (A B : List (Fin (p ^ K * M'))) :
    wt G (A ++ B) = wt G A * wt G B := by
  simp [wt, List.map_append, List.prod_append]

theorem wt_wpow {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (n : ℕ) :
    wt G (wpow W n) = wt G W ^ n := by
  induction n with
  | zero => simp [wpow_zero, wt]
  | succ n ih => rw [wpow_succ, wt_append, ih, pow_succ']

theorem log_wt {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) :
    Real.log ((wt G W : ℚ) : ℝ) = (W.map (fvec G)).sum := by
  induction W with
  | nil => simp [wt]
  | cons a W ih =>
    have e : wt G (a :: W) = G.slope a * wt G W := by simp [wt]
    have h1 : (0 : ℝ) < ((G.slope a : ℚ) : ℝ) := by exact_mod_cast slope_pos G a
    have h2 : (0 : ℝ) < ((wt G W : ℚ) : ℝ) := by exact_mod_cast wt_pos G W
    rw [e, Rat.cast_mul, Real.log_mul h1.ne' h2.ne', ih]
    simp [fvec]

theorem lev_eq_sum {p K M' : ℕ} (G : P2Map p K M') (u n : ℕ) :
    ((G.lev u n : ℤ) : ℝ) = ((pathWord G u n).map (iotaVec G)).sum := by
  simp only [P2Map.lev, pathWord, List.map_ofFn, List.sum_ofFn, Function.comp_def, iotaVec, R5E.orb,
    Int.cast_sum]
  exact (Fin.sum_univ_eq_sum_range (fun l => ((G.iota (G.cls (G.step^[l] u)) : ℤ) : ℝ)) n).symm

/-- $\Lambda_L$ is the maximum of the weights of the words of the language of length $L$ (`lamMax_spec` of `R5A`). -/
theorem lamMax_eq_max_wt {p K M' : ℕ} (G : P2Map p K M') (L : ℕ) :
    (∃ W ∈ LangLen G L, wt G W = G.LamMax L) ∧ ∀ W ∈ LangLen G L, wt G W ≤ G.LamMax L := by
  obtain ⟨hle, x, hx, -, hxeq⟩ := G.lamMax_spec L
  refine ⟨⟨pathWord G x L, ⟨pathWord_length G x L, inLang_pathWord G x L hx⟩, ?_⟩, ?_⟩
  · rw [wt_pathWord, hxeq]
  · rintro W ⟨hlen, u, hu, hw⟩
    rw [← hw, hlen, wt_pathWord]
    exact hle u hu

end Collatz.Buchi.R3.R5N
