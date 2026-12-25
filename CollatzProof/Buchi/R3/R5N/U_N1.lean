/-
Implementation of module `U_N1` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
The source in the written proof is part 1 of Lemma `R5N.r5N_*`.

Route:
* `perSup`: Pliss for a general weight $h$ (`pliss_lang`, $r := v^*(h)$, $r' := v^*(h) - \varepsilon/2$) → König (`koenig_h`) →
  a pair of ladder and record times of the same class (`perSup_of_seq`, $\varepsilon/2$). The hypothesis $\mathrm{hmax}_L \ge Lv^*(h)$ is `vstar_le`.
* `perWord_nonempty`: `perSup` with $h := 0$.
* `freqSetC_subset_closure`: separate a point $x$ outside the closed convex hull $C := \overline{\mathrm{conv}}\,\varphi(P')$ by `sep_dotR`.
  $C \subseteq$ `FreqSetC` (`closure_convexHull_perFreq_subset`) is compact (`isCompact_freqSetC`) and nonempty (`perWord_nonempty`),
  so there is a maximal point $y^*$ of $h\cdot$, and $h\cdot y^* < h\cdot x \le v^*(h)$ (`dotR_le_vstar`). Applying `perSup` with
  $\varepsilon := (v^*(h) - h\cdot y^*)/2$ gives $W \in P'$ with $h\cdot\varphi(W) > h\cdot y^*$, contradicting the maximality of $y^*$.
* `r5N_1C`: the two inclusions (the converse is `closure_convexHull_perFreq_subset`) and the definition of `USetC`.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_CVX
import CollatzProof.Buchi.R3.R5N.U_FREQ
import CollatzProof.Buchi.R3.R5N.U_HMAX
import CollatzProof.Buchi.R3.R5N.U_PLISS
import CollatzProof.Buchi.R3.R5N.U_PERW

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UN1

/-- For $L \ge 1$, $L\,v^*(h) \le \mathrm{hmax}_L$ (`vstar_le` with the denominator cleared). -/
theorem mul_vstar_le_hmax {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) (L : ℕ) (hL : 1 ≤ L) :
    (L : ℝ) * vstar G h ≤ hmax G h L := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 := vstar_le G h L hL
  rw [le_div_iff₀ hLpos] at h1
  rw [mul_comm]
  exact h1

/-- The frequency of a periodic word lies in the closed convex hull $\overline{\mathrm{conv}}\,\varphi(P')$. -/
theorem wfreq_mem_closure {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : PerWord G W) :
    wfreq W ∈ closure (convexHull ℝ (PerFreq G)) :=
  subset_closure (subset_convexHull ℝ _ ⟨W, hW, rfl⟩)

end UN1

theorem perSup {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ W, PerWord G W ∧ vstar G h - ε ≤ dotR h (wfreq W) := by
  have hrr : vstar G h - ε / 2 < vstar G h := by linarith
  have hex := fun n => pliss_lang G h (vstar G h) (vstar G h - ε / 2) hrr (UN1.mul_vstar_le_hmax G h) n
  obtain ⟨ys, hys, hco⟩ := koenig_h G h (vstar G h - ε / 2) hex
  obtain ⟨W, hW, hle⟩ := perSup_of_seq G h ys (vstar G h - ε / 2) hys hco (ε / 2) (by linarith)
  exact ⟨W, hW, by linarith⟩

theorem perWord_nonempty {p K M' : ℕ} (G : P2Map p K M') : ∃ W, PerWord G W := by
  obtain ⟨W, hW, -⟩ := perSup G (fun _ => 0) 1 one_pos
  exact ⟨W, hW⟩

theorem freqSetC_subset_closure {p K M' : ℕ} (G : P2Map p K M') :
    FreqSetC G ⊆ closure (convexHull ℝ (PerFreq G)) := by
  intro x hx
  by_contra hxC
  have hCconv : Convex ℝ (closure (convexHull ℝ (PerFreq G))) := (convex_convexHull ℝ _).closure
  obtain ⟨h, hh⟩ := sep_dotR _ hCconv isClosed_closure x hxC
  have hCcpt : IsCompact (closure (convexHull ℝ (PerFreq G))) :=
    (isCompact_freqSetC G).of_isClosed_subset isClosed_closure (closure_convexHull_perFreq_subset G)
  obtain ⟨W0, hW0⟩ := perWord_nonempty G
  have hCne : (closure (convexHull ℝ (PerFreq G))).Nonempty := ⟨_, UN1.wfreq_mem_closure G W0 hW0⟩
  obtain ⟨y, hyC, hymax⟩ := hCcpt.exists_isMaxOn hCne (continuous_dotR h).continuousOn
  have hxy : dotR h y < dotR h x := hh y hyC
  have hxv : dotR h x ≤ vstar G h := dotR_le_vstar G h x hx
  obtain ⟨W, hW, hle⟩ := perSup G h ((vstar G h - dotR h y) / 2) (by linarith)
  have hWy : dotR h (wfreq W) ≤ dotR h y := isMaxOn_iff.mp hymax _ (UN1.wfreq_mem_closure G W hW)
  linarith

theorem r5N_1C : r5N_1C_stmt := by
  intro p K M' G
  have h1 : FreqSetC G = closure (convexHull ℝ (PerFreq G)) :=
    Set.Subset.antisymm (freqSetC_subset_closure G) (closure_convexHull_perFreq_subset G)
  refine ⟨h1, ?_⟩
  unfold USetC
  rw [h1]

end Collatz.Buchi.R3.R5N
