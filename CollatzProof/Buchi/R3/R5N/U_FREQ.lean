/-
Implementation of module `U_FREQ` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms). Proves its declarations,
leaving no provisional proofs. Auxiliary lemmas are in the namespace `UFREQ`. `FreqSetC`
is compact and convex. The frequency of a periodic word is the average of the frequencies of its cyclic windows of length $L$
(the converse direction of part 1 of `R5N.r5N_*`, without measures), so $\overline{\mathrm{conv}}\,\varphi(P') \subseteq$ `FreqSetC`.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_CVX

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UFREQ

/-- A word of length $n$ lies in the image of `List.ofFn`. -/
theorem length_eq_subset_range_ofFn {α : Type*} (n : ℕ) :
    {l : List α | l.length = n} ⊆ Set.range (List.ofFn : (Fin n → α) → List α) := by
  intro l hl
  have hl' : l.length = n := hl
  subst hl'
  exact ⟨_, List.ofFn_getElem⟩

/-- The language has finitely many words of length $L$ (there are finitely many words of length $L$ over `Fin m`; the same content as `langLen_finite`). -/
theorem langLen_finite' {p K M' : ℕ} (G : P2Map p K M') (L : ℕ) : (LangLen G L).Finite :=
  ((Set.finite_range (List.ofFn : (Fin L → Fin (p ^ K * M')) → List (Fin (p ^ K * M')))).subset
    (length_eq_subset_range_ofFn L)).subset fun _ hW => hW.1

/-- Counting in words with finite indices. -/
theorem count_ofFn {α : Type*} [DecidableEq α] {n : ℕ} (g : Fin n → α) (a : α) :
    (List.ofFn g).count a = ∑ i, if g i = a then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i => g i.succ), Fin.sum_univ_succ]
    by_cases hg : g 0 = a
    · simp [hg, add_comm]
    · simp [hg]

/-- The window of length $L$ of $W^\infty$ starting at position $j$. -/
def win {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) (L j : ℕ) : List (Fin m) :=
  List.ofFn fun i : Fin L => perSeq W hW (j + i)

theorem length_win {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) (L j : ℕ) : (win W hW L j).length = L :=
  List.length_ofFn

/-- The sum of the letter counts of the windows over one period: $\sum_{j<\lvert W\rvert}\#_s(\mathrm{win}_j) = L\cdot\#_s(W)$ (each position lies in $L$ windows). -/
theorem sum_count_win {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) (L : ℕ) (s : Fin m) :
    ∑ j : Fin W.length, (win W hW L j).count s = L * W.count s := by
  classical
  have hn : 0 < W.length := List.length_pos_of_ne_nil hW
  have : NeZero W.length := ⟨hn.ne'⟩
  have hW' : W.count s = ∑ j : Fin W.length, if W[(j : ℕ)] = s then 1 else 0 := by
    have h := count_ofFn (fun j : Fin W.length => W[(j : ℕ)]) s
    rw [List.ofFn_getElem] at h
    exact h
  have inner : ∀ i : ℕ,
      ∑ j : Fin W.length, (if perSeq W hW (j + i) = s then 1 else 0) = W.count s := by
    intro i
    let c : Fin W.length := ⟨i % W.length, Nat.mod_lt _ hn⟩
    have hj : ∀ j : Fin W.length, perSeq W hW (j + i) = W[((j + c : Fin W.length) : ℕ)] := by
      intro j
      have hidx : ((j + c : Fin W.length) : ℕ) = ((j : ℕ) + i) % W.length := by
        rw [Fin.val_add]
        exact Nat.add_mod_mod _ _ _
      simp only [perSeq]
      congr 1
      exact hidx.symm
    simp_rw [hj]
    rw [hW']
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun j => rfl)
  simp only [win, count_ofFn]
  rw [Finset.sum_comm]
  simp only [inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- A window is a word of the language (read the prefix of $W^\infty \in \Sigma_g$ from $j$ steps ahead along the path of a positive integer). -/
theorem win_mem_langLen {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ [])
    (hsig : R5E.InSigma G (perSeq W hW)) (L j : ℕ) : win W hW L j ∈ LangLen G L := by
  refine ⟨length_win W hW L j, ?_⟩
  obtain ⟨x, hx, hxs⟩ := hsig (j + L)
  refine ⟨G.step^[j] x, G.iterate_pos x hx j, ?_⟩
  rw [length_win]
  unfold pathWord win
  congr 1
  funext i
  rw [← hxs (j + i) (by omega)]
  simp only [R5E.orb]
  rw [← Function.iterate_add_apply, Nat.add_comm (i : ℕ) j]

/-- `FreqSetC` is closed. -/
theorem isClosed_freqSetC' {p K M' : ℕ} (G : P2Map p K M') : IsClosed (FreqSetC G) := by
  unfold FreqSetC
  refine isClosed_iInter fun L => isClosed_iInter fun _ => ?_
  exact (Set.Finite.isCompact_convexHull ℝ ((langLen_finite' G L).image wfreq)).isClosed

end UFREQ

open UFREQ

theorem isCompact_convL {p K M' : ℕ} (G : P2Map p K M') (L : ℕ) :
    IsCompact (convexHull ℝ (wfreq '' LangLen G L)) :=
  Set.Finite.isCompact_convexHull ℝ ((langLen_finite' G L).image wfreq)

theorem freqSetC_subset {p K M' : ℕ} (G : P2Map p K M') (L : ℕ) (hL : 1 ≤ L) :
    FreqSetC G ⊆ convexHull ℝ (wfreq '' LangLen G L) := by
  intro x hx
  exact Set.mem_iInter₂.mp hx L hL

theorem isCompact_freqSetC {p K M' : ℕ} (G : P2Map p K M') : IsCompact (FreqSetC G) :=
  (isCompact_convL G 1).of_isClosed_subset (isClosed_freqSetC' G) (freqSetC_subset G 1 le_rfl)

theorem convex_freqSetC {p K M' : ℕ} (G : P2Map p K M') : Convex ℝ (FreqSetC G) := by
  unfold FreqSetC
  exact convex_iInter fun L => convex_iInter fun _ => convex_convexHull ℝ _

/-- The frequency of a periodic word is the average of the frequencies of its cyclic windows of length $L$ (in $W^\infty$) (the converse direction of part 1 of `R5N.r5N_*`). -/
theorem perFreq_mem_convL {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : PerWord G W)
    (L : ℕ) (hL : 1 ≤ L) : wfreq W ∈ convexHull ℝ (wfreq '' LangLen G L) := by
  classical
  obtain ⟨hW0, hsig⟩ := hW
  have hn : 0 < W.length := List.length_pos_of_ne_nil hW0
  have hn' : (W.length : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hsum : wfreq W = ∑ j : Fin W.length, (1 / (W.length : ℝ)) • wfreq (win W hW0 L j) := by
    funext s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wfreq, length_win]
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum, sum_count_win W hW0 L s]
    push_cast
    field_simp
  rw [hsum]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ => by positivity) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro j _
    exact subset_convexHull ℝ _ ⟨_, win_mem_langLen G W hW0 hsig L j, rfl⟩

theorem closure_convexHull_perFreq_subset {p K M' : ℕ} (G : P2Map p K M') :
    closure (convexHull ℝ (PerFreq G)) ⊆ FreqSetC G := by
  refine closure_minimal (convexHull_min ?_ (convex_freqSetC G)) (isClosed_freqSetC' G)
  rintro _ ⟨W, hW, rfl⟩
  exact Set.mem_iInter₂.mpr fun L hL => perFreq_mem_convL G W hW L hL

end Collatz.Buchi.R3.R5N
