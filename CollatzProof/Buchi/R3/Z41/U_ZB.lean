/-
Implementation of the module `U_ZB` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family).

Source: the proof of theorem `Z41.z41B` in the written proof (by cases).
* `fm_range`: $k/n \in [\delta, 0.2]$ by corollary `Z41.z41_3p` (`z41_3p`, with $\delta$ replaced by $\min(\delta, 1/5)$),
  $[0.2, 0.6]$ by the consequence of proposition `Z41.z41Phi_stmt` (`z41PhiP`). The exponent is the smaller of the two, the constant the sum of the absolute values.
* `z41B_core`: the bad event $\subseteq$ (the complement of the event of proposition `Z41.z41_2` with $\varepsilon = 1/10$) $\cup$
  $\bigcup_{\delta n < k \le 0.6 n}$ (the sink is unique and there are exactly $k$ odd pairs outside the sink).
  Its probability is at most $C_0/N + (n + 1)\lvert C\rvert e^{-cn} \to 0$. The bound from above is 1.
-/
import CollatzProof.Buchi.R3.Z41.Statements
import CollatzProof.Buchi.R3.Z41.U_PROB
import CollatzProof.Buchi.R3.Z41.U_PAIR
import CollatzProof.Buchi.R3.Z41.U_Z2
import CollatzProof.Buchi.R3.Z41.U_Z3
import CollatzProof.Buchi.R3.Z41.U_Z3P
import CollatzProof.Buchi.R3.Z41.U_CELLS

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

namespace UZB

/-- `Fin (2e)` has exactly $e$ odd elements. -/
theorem card_odd_fin (e : ℕ) :
    (Finset.univ.filter fun t : Fin (2 * e) => (t : ℕ) % 2 = 1).card = e := by
  have hset : (Finset.univ.filter fun t : Fin (2 * e) => (t : ℕ) % 2 = 1) =
      (Finset.univ : Finset (Fin e)).image
        (fun i : Fin e => (⟨2 * (i : ℕ) + 1, by have := i.isLt; omega⟩ : Fin (2 * e))) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have ht := t.isLt
      refine ⟨⟨(t : ℕ) / 2, by omega⟩, ?_⟩
      apply Fin.ext
      simp only
      omega
    · rintro ⟨i, rfl⟩
      simp only
      omega
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro i j h
    simp only [Fin.mk.injEq] at h
    apply Fin.ext
    omega

/-- The form with the size passed as an equation. -/
theorem card_odd_fin' (N e : ℕ) (h : N = 2 * e) :
    (Finset.univ.filter fun t : Fin N => (t : ℕ) % 2 = 1).card = e := by
  subst h
  exact card_odd_fin e

/-- $H$ has $n = 2^d$ odd vertices. -/
theorem oddH_card (d : ℕ) : (oddH d).card = 2 ^ d :=
  card_odd_fin' (2 ^ (d + 1)) (2 ^ d) (pow_succ' 2 d)

/-- $(2^d + 1)\lvert C\rvert e^{-c 2^d} \to 0$. -/
theorem tendsto_poly_exp (C c : ℝ) (hc : 0 < c) :
    Tendsto (fun d : ℕ => ((2 : ℝ) ^ d + 1) * (|C| * Real.exp (-(c * (2 : ℝ) ^ d)))) atTop (𝓝 0) := by
  have hy : Tendsto (fun d : ℕ => c * (2 : ℝ) ^ d) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hc
  have h1 : Tendsto (fun d : ℕ => (c * (2 : ℝ) ^ d) ^ 1 * Real.exp (-(c * (2 : ℝ) ^ d))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hy
  have h2 : Tendsto (fun d : ℕ => (2 * |C| / c) * ((c * (2 : ℝ) ^ d) ^ 1 * Real.exp (-(c * (2 : ℝ) ^ d))))
      atTop (𝓝 0) := by
    simpa using h1.const_mul (2 * |C| / c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun d => ?_) (fun d => ?_)
  · have : (0 : ℝ) ≤ ((2 : ℝ) ^ d + 1) * (|C| * Real.exp (-(c * (2 : ℝ) ^ d))) := by positivity
    exact this
  · have hp : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ one_le_two
    have he : (0 : ℝ) ≤ |C| * Real.exp (-(c * (2 : ℝ) ^ d)) := by positivity
    have heq : (2 * |C| / c) * ((c * (2 : ℝ) ^ d) ^ 1 * Real.exp (-(c * (2 : ℝ) ^ d))) =
        (2 * (2 : ℝ) ^ d) * (|C| * Real.exp (-(c * (2 : ℝ) ^ d))) := by
      field_simp
    show ((2 : ℝ) ^ d + 1) * (|C| * Real.exp (-(c * (2 : ℝ) ^ d))) ≤
      (2 * |C| / c) * ((c * (2 : ℝ) ^ d) ^ 1 * Real.exp (-(c * (2 : ℝ) ^ d)))
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith) he

/-- $C_0/2^{d+1} \to 0$. -/
theorem tendsto_div_pow (C₀ : ℝ) : Tendsto (fun d : ℕ => C₀ / (2 : ℝ) ^ (d + 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => (2 : ℝ) ^ (d + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
  exact tendsto_const_nhds.div_atTop h

end UZB

open UZB

/-- Exponentially small uniformly for $k/n \in [\delta, 0.6]$ (combining corollary `Z41.z41_3p` and the consequence of proposition `Z41.z41Phi_stmt`). -/
theorem fm_range (δ : ℝ) (hδ : 0 < δ) : ∃ (C c : ℝ), 0 < c ∧ ∀ d k : ℕ, δ * (2 : ℝ) ^ d ≤ k →
    (k : ℝ) ≤ (3 / 5 : ℝ) * (2 : ℝ) ^ d → firstMoment d k ≤ C * Real.exp (-(c * (2 : ℝ) ^ d)) := by
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := z41_3p (min δ (1 / 5)) (lt_min hδ (by norm_num)) (min_le_right _ _)
  obtain ⟨C₂, h₂⟩ := z41PhiP
  refine ⟨|C₁| + |C₂|, min c₁ 0.1632, lt_min hc₁ (by norm_num), ?_⟩
  intro d k hk1 hk2
  have hn : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
  have hEc : Real.exp (-(c₁ * (2 : ℝ) ^ d)) ≤ Real.exp (-(min c₁ 0.1632 * (2 : ℝ) ^ d)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hn))
  have hEp : Real.exp (-(0.1632 * (2 : ℝ) ^ d)) ≤ Real.exp (-(min c₁ 0.1632 * (2 : ℝ) ^ d)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hn))
  have hpos := Real.exp_pos (-(min c₁ 0.1632 * (2 : ℝ) ^ d))
  rcases le_or_gt (k : ℝ) ((1 / 5) * (2 : ℝ) ^ d) with hk | hk
  · have hk1' : min δ (1 / 5) * (2 : ℝ) ^ d ≤ k :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn) hk1
    calc firstMoment d k ≤ C₁ * Real.exp (-(c₁ * (2 : ℝ) ^ d)) := h₁ d k hk1' hk
      _ ≤ |C₁| * Real.exp (-(c₁ * (2 : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.exp_pos _).le
      _ ≤ |C₁| * Real.exp (-(min c₁ 0.1632 * (2 : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_left hEc (abs_nonneg _)
      _ ≤ (|C₁| + |C₂|) * Real.exp (-(min c₁ 0.1632 * (2 : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hpos.le
  · calc firstMoment d k ≤ C₂ * Real.exp (-(0.1632 * (2 : ℝ) ^ d)) := h₂ d k hk.le hk2
      _ ≤ |C₂| * Real.exp (-(0.1632 * (2 : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.exp_pos _).le
      _ ≤ |C₂| * Real.exp (-(min c₁ 0.1632 * (2 : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_left hEp (abs_nonneg _)
      _ ≤ (|C₁| + |C₂|) * Real.exp (-(min c₁ 0.1632 * (2 : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hpos.le

/-- **The model side of theorem `Z41.z41B`** (`z41B_core_stmt`). -/
theorem z41B_core : z41B_core_stmt := by
  intro δ hδ
  obtain ⟨C₀, hC₀⟩ := z41_2 (1 / 10) (by norm_num) le_rfl
  obtain ⟨C, c, hc, hfm⟩ := fm_range δ hδ
  -- An upper bound for the probability of the bad event
  have hbound : ∀ d : ℕ, 1 - (C₀ / (2 : ℝ) ^ (d + 1) +
      ((2 : ℝ) ^ d + 1) * (|C| * Real.exp (-(c * (2 : ℝ) ^ d)))) ≤
      prθ d (fun θ => UniqueHSinkLarge d θ δ) := by
    intro d
    set S : Finset ℕ := (Finset.range (2 ^ d + 1)).filter
      (fun k => δ * (2 : ℝ) ^ d < k ∧ (k : ℝ) ≤ (3 / 5 : ℝ) * (2 : ℝ) ^ d) with hS
    -- The inclusion of the bad event
    have hincl : ∀ θ, ¬ UniqueHSinkLarge d θ δ →
        (¬ ∃ D, IsHSink d θ D ∧ (∀ D', IsHSink d θ D' → D' = D) ∧
          (∀ T, T.Nonempty → HClosed d θ T → D ⊆ T) ∧
          (1 / 2 - 1 / 10) * (2 : ℝ) ^ d < ((D ∩ oddH d).card : ℝ)) ∨
        ∃ k ∈ S, ∃ D, IsHSink d θ D ∧ (∀ D', IsHSink d θ D' → D' = D) ∧ (oddH d \ D).card = k := by
      intro θ hθ
      by_cases hz : ∃ D, IsHSink d θ D ∧ (∀ D', IsHSink d θ D' → D' = D) ∧
          (∀ T, T.Nonempty → HClosed d θ T → D ⊆ T) ∧
          (1 / 2 - 1 / 10) * (2 : ℝ) ^ d < ((D ∩ oddH d).card : ℝ)
      · right
        obtain ⟨D, hD, hu, -, hlarge⟩ := hz
        have hsum : ((oddH d \ D).card : ℝ) + ((D ∩ oddH d).card : ℝ) = (2 : ℝ) ^ d := by
          have h1 := Finset.card_sdiff_add_card_inter (oddH d) D
          rw [Finset.inter_comm, oddH_card] at h1
          exact_mod_cast h1
        have hkle : (oddH d \ D).card ≤ 2 ^ d := by
          rw [← oddH_card d]
          exact Finset.card_le_card Finset.sdiff_subset
        refine ⟨(oddH d \ D).card, ?_, D, hD, hu, rfl⟩
        rw [hS, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.lt_succ_of_le hkle, ?_, ?_⟩
        · by_contra hle
          have hle' := not_lt.1 hle
          apply hθ
          refine ⟨D, hD, hu, ?_⟩
          linarith
        · linarith
      · left
        exact hz
    have hZ2' : prθ d (fun θ => ¬ ∃ D, IsHSink d θ D ∧ (∀ D', IsHSink d θ D' → D' = D) ∧
          (∀ T, T.Nonempty → HClosed d θ T → D ⊆ T) ∧
          (1 / 2 - 1 / 10) * (2 : ℝ) ^ d < ((D ∩ oddH d).card : ℝ)) ≤ C₀ / (2 : ℝ) ^ (d + 1) := by
      rw [prθ_not]
      exact sub_le_comm.1 (hC₀ d)
    have hsumP : prθ d (fun θ => ∃ k ∈ S, ∃ D, IsHSink d θ D ∧ (∀ D', IsHSink d θ D' → D' = D) ∧
          (oddH d \ D).card = k) ≤
        ((2 : ℝ) ^ d + 1) * (|C| * Real.exp (-(c * (2 : ℝ) ^ d))) := by
      refine le_trans (prθ_exists_le d S (fun k θ => ∃ D, IsHSink d θ D ∧
        (∀ D', IsHSink d θ D' → D' = D) ∧ (oddH d \ D).card = k)) ?_
      have hterm : ∀ k ∈ S, prθ d (fun θ => ∃ D, IsHSink d θ D ∧
          (∀ D', IsHSink d θ D' → D' = D) ∧ (oddH d \ D).card = k) ≤
          |C| * Real.exp (-(c * (2 : ℝ) ^ d)) := by
        intro k hk
        rw [hS, Finset.mem_filter] at hk
        obtain ⟨-, hk1, hk2⟩ := hk
        calc prθ d (fun θ => ∃ D, IsHSink d θ D ∧
              (∀ D', IsHSink d θ D' → D' = D) ∧ (oddH d \ D).card = k) ≤ firstMoment d k := z41_3 d k
          _ ≤ C * Real.exp (-(c * (2 : ℝ) ^ d)) := hfm d k hk1.le hk2
          _ ≤ |C| * Real.exp (-(c * (2 : ℝ) ^ d)) :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.card : ℝ) ≤ (2 : ℝ) ^ d + 1 := by
        have h1 : S.card ≤ 2 ^ d + 1 := by
          have := Finset.card_filter_le (Finset.range (2 ^ d + 1))
            (fun k => δ * (2 : ℝ) ^ d < k ∧ (k : ℝ) ≤ (3 / 5 : ℝ) * (2 : ℝ) ^ d)
          rw [Finset.card_range] at this
          exact this
        exact_mod_cast h1
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hbad : prθ d (fun θ => ¬ UniqueHSinkLarge d θ δ) ≤ C₀ / (2 : ℝ) ^ (d + 1) +
        ((2 : ℝ) ^ d + 1) * (|C| * Real.exp (-(c * (2 : ℝ) ^ d))) := by
      calc prθ d (fun θ => ¬ UniqueHSinkLarge d θ δ)
          ≤ prθ d (fun θ => (¬ ∃ D, IsHSink d θ D ∧ (∀ D', IsHSink d θ D' → D' = D) ∧
              (∀ T, T.Nonempty → HClosed d θ T → D ⊆ T) ∧
              (1 / 2 - 1 / 10) * (2 : ℝ) ^ d < ((D ∩ oddH d).card : ℝ)) ∨
            ∃ k ∈ S, ∃ D, IsHSink d θ D ∧ (∀ D', IsHSink d θ D' → D' = D) ∧ (oddH d \ D).card = k) :=
            prθ_mono d _ _ hincl
        _ ≤ _ := le_trans (prθ_or_le d _ _) (add_le_add hZ2' hsumP)
    rw [prθ_not] at hbad
    linarith
  have hBlim : Tendsto (fun d : ℕ => C₀ / (2 : ℝ) ^ (d + 1) +
      ((2 : ℝ) ^ d + 1) * (|C| * Real.exp (-(c * (2 : ℝ) ^ d)))) atTop (𝓝 0) := by
    simpa using (tendsto_div_pow C₀).add (tendsto_poly_exp C c hc)
  have hlow : Tendsto (fun d : ℕ => 1 - (C₀ / (2 : ℝ) ^ (d + 1) +
      ((2 : ℝ) ^ d + 1) * (|C| * Real.exp (-(c * (2 : ℝ) ^ d))))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hBlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hbound
    (fun d => prθ_le_one d _)

end Collatz.Buchi.R3.Z41
