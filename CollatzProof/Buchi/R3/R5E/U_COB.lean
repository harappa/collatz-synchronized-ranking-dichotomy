/-
The module `U_COB` of `R3/R5E`.
The written proof is the lemma of Step 1 of `e4_1_stmt` (the coboundary lemma). The proof follows it: the truncation $\phi_N(a) = \max(\min(a, N), -N)$;
$G_N := \phi_N \circ G$ is bounded, so $\int(G_N \circ T - G_N) = 0$; $\phi_N$ is monotone and 1-Lipschitz, so
$(G_N \circ T - G_N)^\pm \le (G \circ T - G)^\pm$; at each point, for large $N$, $G_N \circ T - G_N = G \circ T - G$. By Fatou,
$\int(G\circ T - G)^- \le \int(G \circ T - G)^+ < \infty$ (integrable). The dominated convergence of the last step of the informal
proof is replaced by applying the same Fatou to the positive part as well, giving $\int(G \circ T - G)^+ \le \int(G \circ T - G)^-$
(so as not to import the Mathlib file on dominated convergence; the conclusion is the same).
-/
import CollatzProof.Buchi.R3.R5E.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UCOB

/-- The truncation $\phi_N(t) = \max(\min(t, N), -N)$. -/
noncomputable def clamp (N : ℕ) (t : ℝ) : ℝ := max (min t N) (-(N : ℝ))

/-- $\lvert\phi_N(t)\rvert \le N$. -/
theorem clamp_abs_le (N : ℕ) (t : ℝ) : |clamp N t| ≤ N := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold clamp
  rw [abs_le]
  constructor
  · exact le_max_right _ _
  · exact max_le (min_le_right _ _) (by linarith)

/-- Positive part: $(\phi_N(a) - \phi_N(b))^+ \le (a - b)^+$ (monotone and 1-Lipschitz). -/
theorem clamp_pos_le (N : ℕ) (a b : ℝ) : max (clamp N a - clamp N b) 0 ≤ max (a - b) 0 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold clamp
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- Negative part: $(\phi_N(a) - \phi_N(b))^- \le (a - b)^-$. -/
theorem clamp_neg_le (N : ℕ) (a b : ℝ) : max (-(clamp N a - clamp N b)) 0 ≤ max (-(a - b)) 0 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold clamp
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- If $\lvert t\rvert \le N$, then $\phi_N(t) = t$. -/
theorem clamp_eq (N : ℕ) (t : ℝ) (h : |t| ≤ N) : clamp N t = t := by
  unfold clamp
  rcases abs_le.1 h with ⟨h1, h2⟩
  rw [min_eq_left h2, max_eq_left h1]

/-- At each point, for large $N$, $\phi_N(a) - \phi_N(b) = a - b$. -/
theorem clamp_ev (a b : ℝ) : ∀ᶠ N : ℕ in atTop, clamp N a - clamp N b = a - b := by
  filter_upwards [eventually_ge_atTop (max ⌈|a|⌉₊ ⌈|b|⌉₊)] with N hN
  have ha : |a| ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN)
  have hb : |b| ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  rw [clamp_eq N a ha, clamp_eq N b hb]

/-- A form of Fatou: if at each point the sequence eventually equals $f$ and every term has integral at most $C$, then $\int f \le C$. -/
theorem fatou_ev {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : ℕ → X → ENNReal) (f : X → ENNReal)
    (hg : ∀ N, Measurable (g N)) (hev : ∀ x, ∀ᶠ N in atTop, g N x = f x) (C : ENNReal)
    (hC : ∀ N, ∫⁻ x, g N x ∂μ ≤ C) : ∫⁻ x, f x ∂μ ≤ C := by
  have h1 : ∀ x, liminf (fun N => g N x) atTop = f x := fun x => by
    rw [liminf_congr (hev x)]
    exact liminf_const _
  calc ∫⁻ x, f x ∂μ = ∫⁻ x, liminf (fun N => g N x) atTop ∂μ := by simp_rw [h1]
    _ ≤ liminf (fun N => ∫⁻ x, g N x ∂μ) atTop := lintegral_liminf_le hg
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall hC)

end UCOB

open UCOB in
/-- The coboundary lemma (Step 1 of the written proof of `e4_1_stmt`): if $(G \circ T - G)^+$ is integrable, then $G \circ T - G$ is integrable with integral 0. -/
theorem coboundary {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (hT : MeasurePreserving T μ μ) (Gf : X → ℝ) (hG : Measurable Gf)
    (hpos : Integrable (fun x => max (Gf (T x) - Gf x) 0) μ) :
    Integrable (fun x => Gf (T x) - Gf x) μ ∧ ∫ x, (Gf (T x) - Gf x) ∂μ = 0 := by
  have hTm : Measurable T := hT.measurable
  have hDm : Measurable (fun x => Gf (T x) - Gf x) := (hG.comp hTm).sub hG
  -- The truncated functions
  have hGNm : ∀ N : ℕ, Measurable (fun x => clamp N (Gf x)) := fun N =>
    (hG.min measurable_const).max measurable_const
  have hGNi : ∀ N : ℕ, Integrable (fun x => clamp N (Gf x)) μ := fun N =>
    (integrable_const (N : ℝ)).mono' (hGNm N).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact clamp_abs_le N _)
  have hGNTi : ∀ N : ℕ, Integrable (fun x => clamp N (Gf (T x))) μ := fun N =>
    (integrable_const (N : ℝ)).mono' ((hGNm N).comp hTm).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact clamp_abs_le N _)
  have hDNi : ∀ N : ℕ, Integrable (fun x => clamp N (Gf (T x)) - clamp N (Gf x)) μ := fun N =>
    (hGNTi N).sub (hGNi N)
  have hDNm : ∀ N : ℕ, Measurable (fun x => clamp N (Gf (T x)) - clamp N (Gf x)) := fun N =>
    ((hGNm N).comp hTm).sub (hGNm N)
  -- By invariance, $\int(G_N \circ T - G_N) = 0$
  have hDN0 : ∀ N : ℕ, ∫ x, (clamp N (Gf (T x)) - clamp N (Gf x)) ∂μ = 0 := fun N => by
    rw [integral_sub (hGNTi N) (hGNi N)]
    have h := integral_map (μ := μ) hTm.aemeasurable (f := fun y => clamp N (Gf y))
      (by rw [hT.map_eq]; exact (hGNm N).aestronglyMeasurable)
    rw [hT.map_eq] at h
    rw [← h, sub_self]
  -- The integrals of the positive and negative parts are equal
  have hpp : ∀ N : ℕ, ∫ x, max (-(clamp N (Gf (T x)) - clamp N (Gf x))) 0 ∂μ =
      ∫ x, max (clamp N (Gf (T x)) - clamp N (Gf x)) 0 ∂μ := fun N => by
    have h := hDN0 N
    have hsplit : ∫ x, (clamp N (Gf (T x)) - clamp N (Gf x)) ∂μ =
        ∫ x, max (clamp N (Gf (T x)) - clamp N (Gf x)) 0 ∂μ -
          ∫ x, max (-(clamp N (Gf (T x)) - clamp N (Gf x))) 0 ∂μ := by
      rw [← integral_sub (hDNi N).pos_part (hDNi N).neg_part]
      congr 1
      funext x
      rw [max_zero_sub_max_neg_zero_eq_self]
    linarith
  -- Fatou (negative part)
  have hneg_lint : ∫⁻ x, ENNReal.ofReal (max (-(Gf (T x) - Gf x)) 0) ∂μ ≤
      ENNReal.ofReal (∫ x, max (Gf (T x) - Gf x) 0 ∂μ) := by
    refine fatou_ev μ (fun N x => ENNReal.ofReal (max (-(clamp N (Gf (T x)) - clamp N (Gf x))) 0)) _
      (fun N => ENNReal.measurable_ofReal.comp ((hDNm N).neg.max measurable_const)) (fun x => ?_) _ (fun N => ?_)
    · filter_upwards [clamp_ev (Gf (T x)) (Gf x)] with N hN
      rw [hN]
    · rw [← ofReal_integral_eq_lintegral_ofReal (hDNi N).neg_part (ae_of_all _ fun x => le_max_right _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hpp N]
      exact integral_mono (hDNi N).pos_part hpos fun x => clamp_pos_le N _ _
  have hnegm : Measurable (fun x => max (-(Gf (T x) - Gf x)) 0) := hDm.neg.max measurable_const
  have hnegi : Integrable (fun x => max (-(Gf (T x) - Gf x)) 0) μ :=
    ⟨hnegm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => le_max_right _ _)).2
        (lt_of_le_of_lt hneg_lint ENNReal.ofReal_lt_top)⟩
  have hDi : Integrable (fun x => Gf (T x) - Gf x) μ := by
    refine (hpos.sub hnegi).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    exact max_zero_sub_max_neg_zero_eq_self _
  -- Fatou (positive part)
  have hpos_lint : ∫⁻ x, ENNReal.ofReal (max (Gf (T x) - Gf x) 0) ∂μ ≤
      ENNReal.ofReal (∫ x, max (-(Gf (T x) - Gf x)) 0 ∂μ) := by
    refine fatou_ev μ (fun N x => ENNReal.ofReal (max (clamp N (Gf (T x)) - clamp N (Gf x)) 0)) _
      (fun N => ENNReal.measurable_ofReal.comp ((hDNm N).max measurable_const)) (fun x => ?_) _ (fun N => ?_)
    · filter_upwards [clamp_ev (Gf (T x)) (Gf x)] with N hN
      rw [hN]
    · rw [← ofReal_integral_eq_lintegral_ofReal (hDNi N).pos_part (ae_of_all _ fun x => le_max_right _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← hpp N]
      exact integral_mono (hDNi N).neg_part hnegi fun x => clamp_neg_le N _ _
  -- From the two inequalities, the integral is 0
  have hP0 : 0 ≤ ∫ x, max (Gf (T x) - Gf x) 0 ∂μ := integral_nonneg fun x => le_max_right _ _
  have hQ0 : 0 ≤ ∫ x, max (-(Gf (T x) - Gf x)) 0 ∂μ := integral_nonneg fun x => le_max_right _ _
  have h1 : ∫ x, max (-(Gf (T x) - Gf x)) 0 ∂μ ≤ ∫ x, max (Gf (T x) - Gf x) 0 ∂μ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hP0,
      ofReal_integral_eq_lintegral_ofReal hnegi (ae_of_all _ fun x => le_max_right _ _)]
    exact hneg_lint
  have h2 : ∫ x, max (Gf (T x) - Gf x) 0 ∂μ ≤ ∫ x, max (-(Gf (T x) - Gf x)) 0 ∂μ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hQ0,
      ofReal_integral_eq_lintegral_ofReal hpos (ae_of_all _ fun x => le_max_right _ _)]
    exact hpos_lint
  refine ⟨hDi, ?_⟩
  have hsplit : ∫ x, (Gf (T x) - Gf x) ∂μ =
      ∫ x, max (Gf (T x) - Gf x) 0 ∂μ - ∫ x, max (-(Gf (T x) - Gf x)) 0 ∂μ := by
    rw [← integral_sub hpos hnegi]
    congr 1
    funext x
    rw [max_zero_sub_max_neg_zero_eq_self]
  linarith

end Collatz.Buchi.R3.R5E
