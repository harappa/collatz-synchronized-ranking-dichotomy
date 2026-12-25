/-
Implementation of module `U_HMAX` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (group (ii)). Definitions
`hmax`, `vstar` (as in the statements). Auxiliary lemmas are in the namespace `UHMAX`.

Written proof: part 2 of `R5N.r5N_*` and `R5N.r5F1*` (the support function $v^*(h) = \inf_{L \ge 1}\mathrm{hmax}_L/L$ is a limit by Fekete, and
$\log\gamma = v^*(f)$). Route: the language is finite and nonempty (`langLen_finite`, `langLen_nonempty`), so `hmax` is a maximum. Subadditivity comes from
cutting words of the language into a front and a back part (`pathWord_add`). The lower bound is $-\sum_t\lvert h_t\rvert$ for letter values. For $\log\gamma$,
$\exp(\inf T) = \inf\exp(T)$ since $\exp$ is monotone and continuous (transfer by $\exp$, not by $\log$: $\log$ is not monotone on all of $\mathbb R$).
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import Mathlib.Analysis.Subadditive
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_CVX
import CollatzProof.Buchi.R3.R5N.U_FREQ

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

/-- $\max\{\sum_{l<L}h(W_l) \mid W \in \mathcal L_L\}$. -/
noncomputable def hmax {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) (L : ℕ) : ℝ :=
  sSup ((fun W : List (Fin (p ^ K * M')) => (W.map h).sum) '' LangLen G L)

/-- $v^*(h) := \inf_{L \ge 1}\mathrm{hmax}_L/L$ (a limit by Fekete). -/
noncomputable def vstar {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) : ℝ :=
  sInf ((fun n : ℕ => hmax G h n / n) '' Set.Ici 1)

namespace UHMAX

/-- The lower bound $-\sum_t\lvert h_t\rvert$ for letter values. -/
lemma neg_bound_le {m : ℕ} (h : Fin m → ℝ) (s : Fin m) : -(∑ t, |h t|) ≤ h s := by
  have h1 := Finset.single_le_sum (f := fun t => |h t|) (fun t _ => abs_nonneg (h t)) (Finset.mem_univ s)
  have h2 := neg_abs_le (h s)
  linarith

/-- The sum over a word is at least the length times the lower bound. -/
lemma sum_map_ge {m : ℕ} (h : Fin m → ℝ) (W : List (Fin m)) :
    (W.length : ℝ) * (-(∑ t, |h t|)) ≤ (W.map h).sum := by
  induction W with
  | nil => simp
  | cons a W ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_succ]
    have := neg_bound_le h a
    linarith

end UHMAX

theorem hmax_spec {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) (L : ℕ) :
    (∃ W ∈ LangLen G L, (W.map h).sum = hmax G h L) ∧ ∀ W ∈ LangLen G L, (W.map h).sum ≤ hmax G h L := by
  have hfin : ((fun W : List (Fin (p ^ K * M')) => (W.map h).sum) '' LangLen G L).Finite :=
    (langLen_finite G L).image _
  have hne : ((fun W : List (Fin (p ^ K * M')) => (W.map h).sum) '' LangLen G L).Nonempty :=
    (langLen_nonempty G L).image _
  refine ⟨?_, fun W hW => le_csSup hfin.bddAbove ⟨W, hW, rfl⟩⟩
  obtain ⟨W, hW, hWe⟩ := hne.csSup_mem hfin
  exact ⟨W, hW, hWe⟩

theorem hmax_subadd {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) : Subadditive (hmax G h) := by
  intro m n
  obtain ⟨⟨W, hW, hWe⟩, -⟩ := hmax_spec G h (m + n)
  obtain ⟨hlen, u, hu, hpw⟩ := hW
  rw [hlen] at hpw
  subst hpw
  rw [← hWe, pathWord_add, List.map_append, List.sum_append]
  have h1 : pathWord G u m ∈ LangLen G m := ⟨pathWord_length G u m, inLang_pathWord G u m hu⟩
  have h2 : pathWord G (G.step^[m] u) n ∈ LangLen G n :=
    ⟨pathWord_length G _ n, inLang_pathWord G _ n (G.iterate_pos u hu m)⟩
  exact add_le_add ((hmax_spec G h m).2 _ h1) ((hmax_spec G h n).2 _ h2)

namespace UHMAX

/-- $\mathrm{hmax}_L \ge L \cdot (-\sum_t\lvert h_t\rvert)$. -/
lemma hmax_ge {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) (L : ℕ) :
    (L : ℝ) * (-(∑ t, |h t|)) ≤ hmax G h L := by
  obtain ⟨⟨W, hW, hWe⟩, -⟩ := hmax_spec G h L
  rw [← hWe, ← hW.1]
  exact sum_map_ge h W

/-- $\mathrm{hmax}_n/n$ is bounded below (value 0 at $n = 0$). -/
lemma bdd {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) :
    BddBelow (Set.range fun n : ℕ => hmax G h n / n) := by
  refine ⟨-(∑ t, |h t|), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (0 : ℝ) ≤ ∑ t, |h t| := Finset.sum_nonneg fun t _ => abs_nonneg (h t)
    simp only [Nat.cast_zero, div_zero]
    linarith
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn']
    have := hmax_ge G h n
    linarith

end UHMAX

theorem vstar_le {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) (L : ℕ) (hL : 1 ≤ L) :
    vstar G h ≤ hmax G h L / L := by
  unfold vstar
  exact csInf_le ((UHMAX.bdd G h).mono (Set.image_subset_range _ _)) ⟨L, hL, rfl⟩

theorem tendsto_vstar {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) :
    Tendsto (fun n : ℕ => hmax G h n / n) atTop (𝓝 (vstar G h)) := by
  have hs := hmax_subadd G h
  have ht := hs.tendsto_lim (UHMAX.bdd G h)
  have hlim : hs.lim = vstar G h := by
    rw [Subadditive.lim]
    rfl
  rwa [hlim] at ht

theorem dotR_le_vstar {p K M' : ℕ} (G : P2Map p K M') (h : Fin (p ^ K * M') → ℝ) (x : Fin (p ^ K * M') → ℝ)
    (hx : x ∈ FreqSetC G) : dotR h x ≤ vstar G h := by
  unfold vstar
  refine le_csInf ⟨_, ⟨1, le_refl 1, rfl⟩⟩ ?_
  rintro _ ⟨L, hL, rfl⟩
  have hL' : 1 ≤ L := hL
  have hxL : x ∈ convexHull ℝ (wfreq '' LangLen G L) := by
    have hx' := hx
    simp only [FreqSetC, Set.mem_iInter] at hx'
    exact hx' L hL'
  apply dotR_le_of_mem_convexHull h _ _ _ x hxL
  rintro _ ⟨W, hW, rfl⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL'
  rw [le_div_iff₀ hLpos]
  have h1 := length_mul_dotR_wfreq h W
  rw [hW.1] at h1
  have h2 := (hmax_spec G h L).2 W hW
  linarith

theorem log_lamMax {p K M' : ℕ} (G : P2Map p K M') (L : ℕ) :
    Real.log ((G.LamMax L : ℚ) : ℝ) = hmax G (fvec G) L := by
  obtain ⟨⟨W0, hW0, hW0e⟩, hle⟩ := hmax_spec G (fvec G) L
  obtain ⟨⟨W1, hW1, hW1e⟩, hle1⟩ := lamMax_eq_max_wt G L
  apply le_antisymm
  · rw [← hW1e, log_wt]
    exact hle W1 hW1
  · rw [← hW0e, ← log_wt G W0]
    apply Real.log_le_log
    · exact_mod_cast wt_pos G W0
    · exact_mod_cast hle1 W0 hW0

namespace UHMAX

/-- $\exp(v^*(f)) = \gamma$ ($\exp$ is monotone and continuous, so it commutes with the infimum). -/
lemma exp_vstar {p K M' : ℕ} (G : P2Map p K M') : Real.exp (vstar G (fvec G)) = G.gam := by
  unfold vstar
  rw [Monotone.map_csInf_of_continuousAt (A := (fun n : ℕ => hmax G (fvec G) n / n) '' Set.Ici 1)
    Real.continuous_exp.continuousAt Real.exp_monotone
    ⟨_, ⟨1, le_refl 1, rfl⟩⟩ ((bdd G (fvec G)).mono (Set.image_subset_range _ _)), Set.image_image]
  unfold P2Map.gam
  congr 1
  apply Set.image_congr
  intro n _
  rw [← log_lamMax, Real.rpow_def_of_pos (by exact_mod_cast G.lamMax_pos n), mul_one_div]

end UHMAX

theorem gam_pos {p K M' : ℕ} (G : P2Map p K M') : 0 < G.gam := by
  rw [← UHMAX.exp_vstar G]
  exact Real.exp_pos _

theorem log_gam {p K M' : ℕ} (G : P2Map p K M') : Real.log G.gam = vstar G (fvec G) := by
  rw [← UHMAX.exp_vstar G, Real.log_exp]

end Collatz.Buchi.R3.R5N
