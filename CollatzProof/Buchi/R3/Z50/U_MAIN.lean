/-
The module `U_MAIN` of `R3/Z50` (part of the proof of `Z50.claimA_stmt` and `Z50.claimB_stmt`).
It builds on the modules imported below.
-/
import CollatzProof.Buchi.R3.Z50.Statements
import CollatzProof.Buchi.R3.Z50.Defs
import CollatzProof.Buchi.R3.Z50.U_BASEW
import CollatzProof.Buchi.R3.Z50.U_BASES
import CollatzProof.Buchi.R3.Z50.U_PUMP
import CollatzProof.Buchi.R3.Z50.U_SELF
import CollatzProof.Buchi.R3.Z50.U_FAM
import CollatzProof.Buchi.R3.Z50.U_CNT2
import CollatzProof.Buchi.R3.Z50.U_ORB

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z50

open Collatz.Buchi
open Filter Topology

/-- Step 1 for $b = 1$: from the family $1^{\kappa Z}0^{\kappa X + r}$, $\Psi(\delta_1) \le \Psi(\mathrm{nor}(X, Z))$ ($Z \ge 1$). -/
theorem step1_b1 (Ψ : ((Fin 1 → Bool) → ℝ) → ℝ) (hΨ : ∀ p ∈ Minv 0, ContinuousWithinAt Ψ (Splx 1) p)
    (r N0 : ℕ) (hr : 1 ≤ r)
    (hdesc : ∀ n, N0 < n → ∃ s, 1 ≤ s ∧ s ≤ r ∧ Ψ (mu 1 (T^[s] n)) < Ψ (mu 1 n))
    (X Z : ℕ) (hZ : 1 ≤ Z) : Ψ (nor1 0 1) ≤ Ψ (nor1 (X : ℝ) (Z : ℝ)) := by
  have hlen1 : ∀ n, 1 ≤ n → 1 ≤ (wd n).length := by
    intro n hn
    by_contra h
    have h1 := lt_two_pow_length n
    have h2 : (wd n).length = 0 := by omega
    rw [h2] at h1
    omega
  set C : ℕ → ℕ := fun κ => κ * X + r with hC
  set z : ℕ → ℕ := fun κ => 2 ^ (C κ) * (2 ^ (κ * Z) - 1) with hz
  have hrC : ∀ κ, r ≤ C κ := fun κ => by simp only [hC]; omega
  have hbig : ∀ κ, N0 < κ → ∀ m, m ≤ C κ → N0 < T^[m] (z κ) ∧ 1 ≤ T^[m] (z κ) := by
    intro κ hκ m hm
    simp only [hz]
    rw [T_iter_two_pow_mul_le _ _ _ hm]
    have h2 : κ < 2 ^ κ := Nat.lt_two_pow_self
    have h3 : 2 ^ κ ≤ 2 ^ (κ * Z) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hZ)
    have h4 : 1 ≤ 2 ^ (C κ - m) := Nat.one_le_two_pow
    have h5 : 2 ^ (κ * Z) - 1 ≤ 2 ^ (C κ - m) * (2 ^ (κ * Z) - 1) := Nat.le_mul_of_pos_left _ h4
    omega
  have hex : ∀ κ, ∃ τ, N0 < κ → 1 ≤ τ ∧ τ ≤ C κ ∧ C κ < τ + r ∧
      Ψ (mu 1 (T^[τ] (z κ))) < Ψ (mu 1 (z κ)) := by
    intro κ
    by_cases hκ : N0 < κ
    · obtain ⟨τ, h1, h2, h3, h4⟩ := chain_hit (fun n => Ψ (mu 1 n)) r N0 hr hdesc (z κ) (C κ) (hrC κ)
        (fun m hm => (hbig κ hκ m hm).1)
      exact ⟨τ, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hκ⟩
  choose τ hτ using hex
  have hcntP : ∀ κ, N0 < κ → cnt 1 (z κ) = vec1 (C κ) (κ * Z) := by
    intro κ hκ
    exact cnt1_family _ _ (Nat.mul_pos (by omega) hZ)
  have hcntQ : ∀ κ, N0 < κ → cnt 1 (T^[τ κ] (z κ)) = vec1 (C κ - τ κ) (κ * Z) := by
    intro κ hκ
    simp only [hz]
    rw [T_iter_two_pow_mul_le _ _ _ (hτ κ hκ).2.1]
    exact cnt1_family _ _ (Nat.mul_pos (by omega) hZ)
  have hZr : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 < ∑ u, vec1 x (Z : ℝ) u := by
    intro x hx
    have h1 : ∀ u ∈ Finset.univ, 0 ≤ vec1 x (Z : ℝ) u := by
      intro u _; unfold vec1; split_ifs <;> positivity
    have h2 := Finset.single_le_sum h1 (Finset.mem_univ (fun _ => true))
    have h3 : vec1 x (Z : ℝ) (fun _ => true) = Z := by simp [vec1]
    linarith
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hPlim : Tendsto (fun κ => mu 1 (z κ)) atTop (𝓝 (nor1 (X : ℝ) (Z : ℝ))) := by
    have : (fun κ => mu 1 (z κ)) = fun κ => nrm (fun u => (cnt 1 (z κ) u : ℝ)) := by
      funext κ; exact mu_eq_nrm 1 _ le_rfl
    rw [this]
    refine tendsto_nrm (vec1 (X : ℝ) (Z : ℝ)) (hpos _ (Nat.cast_nonneg _)) _ (r : ℝ) ?_
    filter_upwards [eventually_gt_atTop N0] with κ hκ u
    rw [hcntP κ hκ]
    unfold vec1
    split_ifs
    · rw [abs_le]; constructor <;> push_cast <;> nlinarith
    · rw [abs_le]; simp only [hC]; constructor <;> push_cast <;> nlinarith
  have hQlim : Tendsto (fun κ => mu 1 (T^[τ κ] (z κ))) atTop (𝓝 (nor1 (0 : ℝ) (Z : ℝ))) := by
    have : (fun κ => mu 1 (T^[τ κ] (z κ))) = fun κ => nrm (fun u => (cnt 1 (T^[τ κ] (z κ)) u : ℝ)) := by
      funext κ; exact mu_eq_nrm 1 _ le_rfl
    rw [this]
    refine tendsto_nrm (vec1 (0 : ℝ) (Z : ℝ)) (hpos _ le_rfl) _ (r : ℝ) ?_
    filter_upwards [eventually_gt_atTop N0] with κ hκ u
    rw [hcntQ κ hκ]
    have hτr := (hτ κ hκ).2.2.1
    obtain ⟨ee, hee, hee1⟩ : ∃ ee, C κ - τ κ = ee ∧ ee ≤ r := ⟨_, rfl, by omega⟩
    rw [hee]
    have e1a : (ee : ℝ) ≤ r := by exact_mod_cast hee1
    have e1b : (0 : ℝ) ≤ (ee : ℝ) := Nat.cast_nonneg _
    unfold vec1
    split_ifs
    · rw [abs_le]; constructor <;> push_cast <;> nlinarith
    · rw [abs_le]; constructor <;> nlinarith
  have hpM : nor1 (X : ℝ) (Z : ℝ) ∈ Minv 0 := nor1_mem _ _ (Nat.cast_nonneg _) hZr
  have hqM : nor1 (0 : ℝ) (Z : ℝ) ∈ Minv 0 := nor1_mem _ _ le_rfl hZr
  rw [← nor1_zero_left (Z : ℝ) hZr.ne']
  refine le_of_tendsto_lt Ψ (Splx 1) _ _ (hΨ _ hpM) (hΨ _ hqM) _ _ hPlim hQlim ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop N0] with κ hκ
    exact mu_mem_splx 1 _ le_rfl (hlen1 _ (by simpa using (hbig κ hκ 0 (Nat.zero_le _)).2))
  · filter_upwards [eventually_gt_atTop N0] with κ hκ
    exact mu_mem_splx 1 _ le_rfl (hlen1 _ (hbig κ hκ (τ κ) (hτ κ hκ).2.1).2)
  · filter_upwards [eventually_gt_atTop N0] with κ hκ
    exact (hτ κ hκ).2.2.2

/-- Step 1 for $b = 2$: from the family $1^{\kappa Z + 1}(01)^{\kappa Y + 1}0^{\kappa X + r}$,
$\Psi(\mathrm{nor}(0, Y, Z)) \le \Psi(\mathrm{nor}(X, Y, Z))$ ($Z \ge 1$; only points with natural-number coordinates, and $\delta_{00}$ is not used). -/
theorem step1_b2 (Ψ : ((Fin 2 → Bool) → ℝ) → ℝ) (hΨ : ∀ p ∈ Minv 1, ContinuousWithinAt Ψ (Splx 2) p)
    (r N0 : ℕ) (hr : 1 ≤ r)
    (hdesc : ∀ n, N0 < n → ∃ s, 1 ≤ s ∧ s ≤ r ∧ Ψ (mu 2 (T^[s] n)) < Ψ (mu 2 n))
    (X Y Z : ℕ) (hZ : 1 ≤ Z) : Ψ (nor2 0 (Y : ℝ) (Z : ℝ)) ≤ Ψ (nor2 (X : ℝ) (Y : ℝ) (Z : ℝ)) := by
  -- Length at least 2
  have hlen2 : ∀ n, 2 ≤ n → 2 ≤ (wd n).length := by
    intro n hn
    by_contra h
    have h1 := lt_two_pow_length n
    have h2 : 2 ^ (wd n).length ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- The family
  set C : ℕ → ℕ := fun κ => κ * X + r with hC
  set z : ℕ → ℕ := fun κ => 2 ^ (C κ) * altN (κ * Z + 1) (κ * Y + 1) with hz
  have hrC : ∀ κ, r ≤ C κ := fun κ => by simp only [hC]; omega
  have hbig : ∀ κ, N0 < κ → ∀ m, m ≤ C κ → N0 < T^[m] (z κ) ∧ 2 ≤ T^[m] (z κ) := by
    intro κ hκ m hm
    simp only [hz]
    rw [T_iter_two_pow_mul_le _ _ _ hm]
    have h1 := two_pow_le_altN (κ * Z + 1) (κ * Y + 1) (by omega)
    have h2 : κ < 2 ^ κ := Nat.lt_two_pow_self
    have h3 : 2 ^ κ ≤ 2 ^ (κ * Z + 1 - 1) := Nat.pow_le_pow_right (by norm_num) (by
      have : κ ≤ κ * Z := Nat.le_mul_of_pos_right _ hZ
      omega)
    have h4 : 1 ≤ 2 ^ (C κ - m) := Nat.one_le_two_pow
    have h5 : altN (κ * Z + 1) (κ * Y + 1) ≤ 2 ^ (C κ - m) * altN (κ * Z + 1) (κ * Y + 1) :=
      Nat.le_mul_of_pos_left _ h4
    omega
  -- Choose the times of the chain
  have hex : ∀ κ, ∃ τ, N0 < κ → 1 ≤ τ ∧ τ ≤ C κ ∧ C κ < τ + r ∧
      Ψ (mu 2 (T^[τ] (z κ))) < Ψ (mu 2 (z κ)) := by
    intro κ
    by_cases hκ : N0 < κ
    · obtain ⟨τ, h1, h2, h3, h4⟩ := chain_hit (fun n => Ψ (mu 2 n)) r N0 hr hdesc (z κ) (C κ) (hrC κ)
        (fun m hm => (hbig κ hκ m hm).1)
      exact ⟨τ, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hκ⟩
  choose τ hτ using hex
  -- The tuple of counts
  have hcntP : ∀ κ, cnt 2 (z κ) = vec2 (C κ - 1) (κ * Y + 1) (κ * Y + 1 + min (C κ) 1) (κ * Z + 1 - 1) :=
    fun κ => cnt2_family _ _ _ (by omega) (by omega)
  have hcntQ : ∀ κ, N0 < κ → cnt 2 (T^[τ κ] (z κ)) =
      vec2 (C κ - τ κ - 1) (κ * Y + 1) (κ * Y + 1 + min (C κ - τ κ) 1) (κ * Z + 1 - 1) := by
    intro κ hκ
    simp only [hz]
    rw [T_iter_two_pow_mul_le _ _ _ (hτ κ hκ).2.1]
    exact cnt2_family _ _ _ (by omega) (by omega)
  -- The limit point
  set qP : (Fin 2 → Bool) → ℝ := vec2 (X : ℝ) (Y : ℝ) (Y : ℝ) (Z : ℝ) with hqP
  set qQ : (Fin 2 → Bool) → ℝ := vec2 (0 : ℝ) (Y : ℝ) (Y : ℝ) (Z : ℝ) with hqQ
  have hZr : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 < ∑ u, vec2 x (Y : ℝ) (Y : ℝ) (Z : ℝ) u := by
    intro x hx
    have h1 : ∀ u ∈ Finset.univ, 0 ≤ vec2 x (Y : ℝ) (Y : ℝ) (Z : ℝ) u := by
      intro u _; unfold vec2; split_ifs <;> positivity
    have h2 := Finset.single_le_sum h1 (Finset.mem_univ ![true, true])
    have h3 : vec2 x (Y : ℝ) (Y : ℝ) (Z : ℝ) ![true, true] = Z := by simp [vec2]
    linarith
  have hPlim : Tendsto (fun κ => mu 2 (z κ)) atTop (𝓝 (nor2 (X : ℝ) (Y : ℝ) (Z : ℝ))) := by
    have : (fun κ => mu 2 (z κ)) = fun κ => nrm (fun u => (cnt 2 (z κ) u : ℝ)) := by
      funext κ; exact mu_eq_nrm 2 _ (by norm_num)
    rw [this]
    refine tendsto_nrm qP (hpos _ (Nat.cast_nonneg _)) _ ((r : ℝ) + 2) (Eventually.of_forall fun κ u => ?_)
    rw [hcntP κ, hqP]
    have e1 : (C κ - 1 : ℕ) + 1 = κ * X + r := by simp only [hC]; omega
    obtain ⟨ee, hee, hee1⟩ : ∃ ee, C κ - 1 = ee ∧ ee + 1 = κ * X + r := ⟨_, rfl, e1⟩
    rw [hee]
    have e1' : (ee : ℝ) + 1 = κ * X + r := by exact_mod_cast hee1
    have e2 : ((κ * Z + 1 - 1 : ℕ) : ℝ) = κ * Z := by
      rw [show κ * Z + 1 - 1 = κ * Z by omega]; push_cast; ring
    obtain ⟨mm, hmm, hmm1⟩ : ∃ mm, min (C κ) 1 = mm ∧ mm ≤ 1 := ⟨_, rfl, min_le_right _ _⟩
    rw [hmm]
    have e3' : (mm : ℝ) ≤ 1 := by exact_mod_cast hmm1
    have e3'' : (0 : ℝ) ≤ (mm : ℝ) := Nat.cast_nonneg _
    have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    unfold vec2
    split_ifs
    · rw [e2, abs_le]; constructor <;> push_cast <;> nlinarith
    · rw [abs_le]; constructor <;> push_cast <;> nlinarith
    · rw [abs_le]; constructor <;> push_cast <;> nlinarith
    · rw [abs_le]; constructor <;> nlinarith
  have hQlim : Tendsto (fun κ => mu 2 (T^[τ κ] (z κ))) atTop (𝓝 (nor2 (0 : ℝ) (Y : ℝ) (Z : ℝ))) := by
    have : (fun κ => mu 2 (T^[τ κ] (z κ))) = fun κ => nrm (fun u => (cnt 2 (T^[τ κ] (z κ)) u : ℝ)) := by
      funext κ; exact mu_eq_nrm 2 _ (by norm_num)
    rw [this]
    refine tendsto_nrm qQ (hpos _ le_rfl) _ ((r : ℝ) + 2) ?_
    filter_upwards [eventually_gt_atTop N0] with κ hκ u
    rw [hcntQ κ hκ, hqQ]
    have hτr := (hτ κ hκ).2.2.1
    have e1 : (C κ - τ κ - 1 : ℕ) ≤ r := by omega
    have e1' : ((C κ - τ κ - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast e1
    have e1'' : (0 : ℝ) ≤ ((C κ - τ κ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have e2 : ((κ * Z + 1 - 1 : ℕ) : ℝ) = κ * Z := by
      rw [show κ * Z + 1 - 1 = κ * Z by omega]; push_cast; ring
    obtain ⟨mm, hmm, hmm1⟩ : ∃ mm, min (C κ - τ κ) 1 = mm ∧ mm ≤ 1 := ⟨_, rfl, min_le_right _ _⟩
    rw [hmm]
    have e3' : (mm : ℝ) ≤ 1 := by exact_mod_cast hmm1
    have e3'' : (0 : ℝ) ≤ (mm : ℝ) := Nat.cast_nonneg _
    obtain ⟨ee, hee, hee1⟩ : ∃ ee, C κ - τ κ - 1 = ee ∧ ee ≤ r := ⟨_, rfl, e1⟩
    rw [hee]
    have e1a : (ee : ℝ) ≤ r := by exact_mod_cast hee1
    have e1b : (0 : ℝ) ≤ (ee : ℝ) := Nat.cast_nonneg _
    have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    unfold vec2
    split_ifs
    · rw [e2, abs_le]; constructor <;> push_cast <;> nlinarith
    · rw [abs_le]; constructor <;> push_cast <;> nlinarith
    · rw [abs_le]; constructor <;> push_cast <;> nlinarith
    · rw [abs_le]; constructor <;> nlinarith
  have hpM : nor2 (X : ℝ) (Y : ℝ) (Z : ℝ) ∈ Minv 1 := nor2_mem _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hZr
  have hqM : nor2 (0 : ℝ) (Y : ℝ) (Z : ℝ) ∈ Minv 1 := nor2_mem _ _ _ le_rfl (Nat.cast_nonneg _) hZr
  refine le_of_tendsto_lt Ψ (Splx 2) _ _ (hΨ _ hpM) (hΨ _ hqM) _ _ hPlim hQlim ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop N0] with κ hκ
    exact mu_mem_splx 2 _ (by norm_num) (hlen2 _ (by simpa using (hbig κ hκ 0 (Nat.zero_le _)).2))
  · filter_upwards [eventually_gt_atTop N0] with κ hκ
    exact mu_mem_splx 2 _ (by norm_num) (hlen2 _ (hbig κ hκ (τ κ) (hτ κ hκ).2.1).2)
  · filter_upwards [eventually_gt_atTop N0] with κ hκ
    exact (hτ κ hκ).2.2.2

/-- From the family $1^{\kappa Z + 1}(01)^{\kappa Y}$, $\Psi(\delta_{11}) \le \Psi(\mathrm{nor}(0, Y, Z))$ ($Z \ge 1$; $\mathrm{alt}$ is not used). -/
theorem step2_b2 (Ψ : ((Fin 2 → Bool) → ℝ) → ℝ) (hΨ : ∀ p ∈ Minv 1, ContinuousWithinAt Ψ (Splx 2) p)
    (r N0 : ℕ) (hr : 1 ≤ r)
    (hdesc : ∀ n, N0 < n → ∃ s, 1 ≤ s ∧ s ≤ r ∧ Ψ (mu 2 (T^[s] n)) < Ψ (mu 2 n))
    (Y Z : ℕ) (hZ : 1 ≤ Z) : Ψ (nor2 0 0 1) ≤ Ψ (nor2 0 (Y : ℝ) (Z : ℝ)) := by
  have hlen2 : ∀ n, 2 ≤ n → 2 ≤ (wd n).length := by
    intro n hn
    by_contra h
    have h1 := lt_two_pow_length n
    have h2 : 2 ^ (wd n).length ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set J : ℕ → ℕ := fun κ => 2 * (κ * Y) + r with hJ
  set z : ℕ → ℕ := fun κ => altN (κ * Z + 1) (κ * Y) with hz
  have hrJ : ∀ κ, r ≤ J κ := fun κ => by simp only [hJ]; omega
  have hκZ : ∀ κ, κ ≤ κ * Z := fun κ => Nat.le_mul_of_pos_right _ hZ
  have hbig : ∀ κ, N0 + r < κ → ∀ m, m ≤ J κ → N0 < T^[m] (z κ) ∧ 2 ≤ T^[m] (z κ) := by
    intro κ hκ m hm
    have h1 := T_iter_altN_lb (κ * Z) (κ * Y) m (by simp only [hJ] at hm; have := hκZ κ; omega)
    have h2 : κ < 2 ^ κ := Nat.lt_two_pow_self
    have h3 : 2 ^ κ ≤ 2 ^ (κ * Z + 1) := Nat.pow_le_pow_right (by norm_num) (by have := hκZ κ; omega)
    have h4 : 2 ^ 2 ≤ 2 ^ (κ * Z + 1) := Nat.pow_le_pow_right (by norm_num) (by have := hκZ κ; omega)
    simp only [hz]
    omega
  have hex : ∀ κ, ∃ τ, N0 + r < κ → 1 ≤ τ ∧ τ ≤ J κ ∧ J κ < τ + r ∧
      Ψ (mu 2 (T^[τ] (z κ))) < Ψ (mu 2 (z κ)) := by
    intro κ
    by_cases hκ : N0 + r < κ
    · obtain ⟨τ, h1, h2, h3, h4⟩ := chain_hit (fun n => Ψ (mu 2 n)) r N0 hr hdesc (z κ) (J κ) (hrJ κ)
        (fun m hm => (hbig κ hκ m hm).1)
      exact ⟨τ, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hκ⟩
  choose τ hτ using hex
  have hZr : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  -- The limit of P (the counts are exactly κ times)
  have hPlim : Tendsto (fun κ => mu 2 (z κ)) atTop (𝓝 (nor2 (0 : ℝ) (Y : ℝ) (Z : ℝ))) := by
    have : (fun κ => mu 2 (z κ)) = fun κ => nrm (fun u => (cnt 2 (z κ) u : ℝ)) := by
      funext κ; exact mu_eq_nrm 2 _ (by norm_num)
    rw [this]
    have hpos : 0 < ∑ u, vec2 (0 : ℝ) (Y : ℝ) (Y : ℝ) (Z : ℝ) u := by
      have h1 : ∀ u ∈ Finset.univ, 0 ≤ vec2 (0 : ℝ) (Y : ℝ) (Y : ℝ) (Z : ℝ) u := by
        intro u _; unfold vec2; split_ifs <;> positivity
      have h2 := Finset.single_le_sum h1 (Finset.mem_univ ![true, true])
      have h3 : vec2 (0 : ℝ) (Y : ℝ) (Y : ℝ) (Z : ℝ) ![true, true] = Z := by simp [vec2]
      linarith
    refine tendsto_nrm (vec2 (0 : ℝ) (Y : ℝ) (Y : ℝ) (Z : ℝ)) hpos _ 0 (Eventually.of_forall fun κ u => ?_)
    simp only [hz]
    rw [cnt2_altN]
    unfold vec2
    split_ifs <;> push_cast <;> simp
  -- The limit of Q (the 1^{κZ+1-ι} after the alternating tail)
  have hQlim : Tendsto (fun κ => mu 2 (T^[τ κ] (z κ))) atTop (𝓝 (nor2 (0 : ℝ) (0 : ℝ) (1 : ℝ))) := by
    have : (fun κ => mu 2 (T^[τ κ] (z κ))) = fun κ => nrm (fun u => (cnt 2 (T^[τ κ] (z κ)) u : ℝ)) := by
      funext κ; exact mu_eq_nrm 2 _ (by norm_num)
    rw [this]
    have hone : onesI 2 ![true, true] = 1 := by decide
    have hpos : 0 < ∑ u, (Z : ℝ) * (onesI 2 u : ℝ) := by
      have h1 : ∀ u ∈ Finset.univ, 0 ≤ (Z : ℝ) * (onesI 2 u : ℝ) := by intro u _; positivity
      have h2 := Finset.single_le_sum h1 (Finset.mem_univ ![true, true])
      rw [hone] at h2
      simp only [Nat.cast_one, mul_one] at h2
      linarith
    have hnq : nrm (fun u => (Z : ℝ) * (onesI 2 u : ℝ)) = nor2 (0 : ℝ) (0 : ℝ) (1 : ℝ) := by
      rw [nrm_smul (fun u => (onesI 2 u : ℝ)) (Z : ℝ) hZr.ne', onesI_two]
      rfl
    rw [← hnq]
    refine tendsto_nrm (fun u => (Z : ℝ) * (onesI 2 u : ℝ)) hpos _ (3 * (r : ℝ)) ?_
    filter_upwards [eventually_gt_atTop (N0 + r)] with κ hκ u
    obtain ⟨h1τ, hτJ, hJτ, -⟩ := hτ κ hκ
    simp only [hJ] at hτJ hJτ
    obtain ⟨ι, hι⟩ : ∃ ι, τ κ = 2 * (κ * Y) + ι := ⟨τ κ - 2 * (κ * Y), by omega⟩
    have hι1 : 1 ≤ ι := by omega
    have hιr : ι ≤ r := by omega
    have hιc : ι ≤ κ * Z := by have := hκZ κ; omega
    have hform : T^[τ κ] (z κ) = (3 ^ ι - 1) * 2 ^ (2 - 1 + (κ * Z - ι)) + (2 ^ (2 - 1 + (κ * Z - ι)) - 1) := by
      simp only [hz]
      rw [hι, T_iter_altN_tail (κ * Z) (κ * Y) ι hι1 (by omega),
        show κ * Z + 1 - ι = 2 - 1 + (κ * Z - ι) by omega]
      have hA : 1 ≤ 3 ^ ι := Nat.one_le_pow _ _ (by norm_num)
      have hP : 1 ≤ 2 ^ (2 - 1 + (κ * Z - ι)) := Nat.one_le_two_pow
      generalize 3 ^ ι = A at hA ⊢
      generalize 2 ^ (2 - 1 + (κ * Z - ι)) = P at hP ⊢
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hA
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hP
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      ring_nf
      omega
    have hb := cnt_tail_ones 2 (by norm_num) (3 ^ ι - 1) (κ * Z - ι) u
    rw [← hform] at hb
    have hL : (wd (3 ^ ι - 1)).length ≤ 2 * r := by
      apply length_wd_le
      have h1 : 3 ^ ι ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hιr
      have h2 : 3 ^ r < 4 ^ r := Nat.pow_lt_pow_left (by norm_num) (by omega)
      have h3 : (4 : ℕ) ^ r = 2 ^ (2 * r) := by rw [pow_mul]; norm_num
      have h0 : 3 ^ ι - 1 < 3 ^ ι := Nat.sub_lt (by positivity) one_pos
      rw [← h3]
      exact lt_of_lt_of_le h0 (h1.trans h2.le)
    have ho : onesI 2 u = 0 ∨ onesI 2 u = 1 := by unfold onesI; split_ifs <;> simp
    obtain ⟨hlo, hhi⟩ := hb
    set cc := cnt 2 (T^[τ κ] (z κ)) u
    have hj : (κ * Z - ι) + ι = κ * Z := by omega
    have hjr : ((κ * Z - ι : ℕ) : ℝ) + ι = κ * Z := by exact_mod_cast hj
    have hιr' : (ι : ℝ) ≤ r := by exact_mod_cast hιr
    have hL' : ((wd (3 ^ ι - 1)).length : ℝ) ≤ 2 * r := by exact_mod_cast hL
    have hι0 : (0 : ℝ) ≤ ι := Nat.cast_nonneg _
    rcases ho with ho | ho
    · rw [ho] at hlo hhi ⊢
      simp only [mul_zero, zero_add, Nat.cast_zero] at hlo hhi ⊢
      have : (cc : ℝ) ≤ (wd (3 ^ ι - 1)).length := by exact_mod_cast hhi
      rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) cc]
    · rw [ho] at hlo hhi ⊢
      simp only [mul_one, Nat.cast_one] at hlo hhi ⊢
      have h1 : ((κ * Z - ι : ℕ) : ℝ) ≤ cc := by exact_mod_cast hlo
      have h2 : (cc : ℝ) ≤ ((κ * Z - ι : ℕ) : ℝ) + (wd (3 ^ ι - 1)).length := by exact_mod_cast hhi
      rw [abs_le]; constructor <;> nlinarith
  have hpM : nor2 (0 : ℝ) (Y : ℝ) (Z : ℝ) ∈ Minv 1 := nor2_mem _ _ _ le_rfl (Nat.cast_nonneg _) hZr
  have hqM : nor2 (0 : ℝ) (0 : ℝ) (1 : ℝ) ∈ Minv 1 := nor2_mem _ _ _ le_rfl le_rfl one_pos
  refine le_of_tendsto_lt Ψ (Splx 2) _ _ (hΨ _ hpM) (hΨ _ hqM) _ _ hPlim hQlim ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop (N0 + r)] with κ hκ
    exact mu_mem_splx 2 _ (by norm_num) (hlen2 _ (by simpa using (hbig κ hκ 0 (Nat.zero_le _)).2))
  · filter_upwards [eventually_gt_atTop (N0 + r)] with κ hκ
    exact mu_mem_splx 2 _ (by norm_num) (hlen2 _ (hbig κ hκ (τ κ) (hτ κ hκ).2.1).2)
  · filter_upwards [eventually_gt_atTop (N0 + r)] with κ hκ
    exact (hτ κ hκ).2.2.2

/-- Cycles for all $1 \le b \le 5$ (self-loops for $b = 1, 2$, families for $b = 3, 4, 5$). -/
theorem hasCycles_le_five (b : ℕ) (hb : 1 ≤ b) (hb5 : b ≤ 5) : HasCycles b := by
  interval_cases b
  · exact hasCycles_one
  · exact hasCycles_two
  · exact hasCycles_of_base 3 355 (by norm_num) (by norm_num) famBase3
  · exact hasCycles_of_base 4 7 (by norm_num) (by norm_num) famBase4
  · exact hasCycles_of_base 5 1844911 (by norm_num) (by norm_num) famBase5

/-- **`Z50.claimA_stmt`**. -/
theorem claimA_holds : claimA_stmt := by
  intro b hb hb5 R htrans hirr
  exact claimA_of_cycles b (hasCycles_le_five b hb hb5) R htrans hirr

/-- A corollary of `Z50.claimA_stmt`: real-valued $\Phi$. -/
theorem claimA_real_holds : claimA_real_stmt := by
  intro b hb hb5 Φ
  exact claimA_holds b hb hb5 (fun x y => Φ x < Φ y) (fun _ _ _ h1 h2 => lt_trans h1 h2)
    (fun _ => lt_irrefl _)

/-- A corollary of `Z50.claimA_stmt`: the forms (I), (E) at every step ($\mu_b$ and $\ell$ are functions of $c_b$, in the range $\ell \ge b$). -/
theorem claimA_IE_holds : claimA_IE_stmt := by
  intro b hb hb5 Ψ
  have hTn : ∀ n, n ≤ 2 * T n := by
    intro n; unfold T; split_ifs <;> omega
  have hlen : ∀ n, 2 ^ b < n → b ≤ (wd n).length ∧ b ≤ (wd (T n)).length := by
    intro n hn
    have h1 := lt_two_pow_length n
    have h2 := lt_two_pow_length (T n)
    have h3 := hTn n
    constructor
    · by_contra hc
      have : 2 ^ (wd n).length ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · by_contra hc
      have : 2 ^ (wd (T n)).length ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 2 ^ b = 2 * 2 ^ (b - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
  have hl : ∀ m, b ≤ (wd m).length → (wd m).length = ∑ u, cnt b m u + b - 1 := by
    intro m hm; rw [sum_cnt b m hb]; omega
  constructor
  · rintro ⟨N0, hN⟩
    apply claimA_real_holds b hb hb5 (fun c => Ψ (nrm (fun u => (c u : ℝ))))
    refine ⟨N0, fun n hn => ?_⟩
    have := hN n hn
    rwa [mu_eq_nrm b _ hb, mu_eq_nrm b _ hb] at this
  · rintro ⟨N0, hN⟩
    apply claimA_real_holds b hb hb5
      (fun c => (((∑ u, c u) + b - 1 : ℕ) : ℝ) * Ψ (nrm (fun u => (c u : ℝ))))
    refine ⟨max N0 (2 ^ b), fun n hn => ?_⟩
    have h1 := hN n (lt_of_le_of_lt (le_max_left _ _) hn)
    obtain ⟨hl1, hl2⟩ := hlen n (lt_of_le_of_lt (le_max_right _ _) hn)
    rw [mu_eq_nrm b _ hb, mu_eq_nrm b _ hb, hl n hl1, hl (T n) hl2] at h1
    exact h1

/-- **`Z50.claimB_stmt` for $b = 1$**: steps 1 and 3 ($a = N_0 + r + 2 \ge r + 2$). -/
theorem claimB1_holds (Ψ : ((Fin 1 → Bool) → ℝ) → ℝ) (hΨ : ∀ p ∈ Minv 0, ContinuousWithinAt Ψ (Splx 1) p)
    (r : ℕ) (hr : 1 ≤ r) :
    ¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n → ∃ s : ℕ, 1 ≤ s ∧ s ≤ r ∧ Ψ (mu 1 (T^[s] n)) < Ψ (mu 1 n) := by
  rintro ⟨N0, hdesc⟩
  have hN : N0 < 2 ^ (N0 + r + 2) - 1 := by
    have : N0 + r + 2 < 2 ^ (N0 + r + 2) := Nat.lt_two_pow_self
    omega
  obtain ⟨s, hs1, hsr, hlt⟩ := hdesc _ hN
  have hmu_n : mu 1 (2 ^ (N0 + r + 2) - 1) = nor1 0 1 := by
    rw [mu_eq_nrm 1 _ le_rfl, cnt_mersenne 1 _ le_rfl]
    simp only [Nat.cast_mul]
    rw [nrm_smul (fun u => (onesI 1 u : ℝ)) _ (by
      have : (1 : ℝ) ≤ ((N0 + r + 2 + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      positivity), onesI_one]
    rfl
  have hodd := odd_T_iter_mersenne (N0 + r + 2) s (by omega)
  set m := T^[s] (2 ^ (N0 + r + 2) - 1) with hm
  have hm0 : m ≠ 0 := by omega
  obtain ⟨X, Z, hXZ⟩ : ∃ X Z, cnt 1 m = vec1 X Z := ⟨_, _, eta1 _⟩
  have hZ : 1 ≤ Z := by
    have := cnt1_one_pos m hm0
    rw [hXZ] at this
    simpa [vec1] using this
  have hmu_m : mu 1 m = nor1 (X : ℝ) (Z : ℝ) := by
    rw [mu_eq_nrm 1 m le_rfl, hXZ, cast_vec1]; rfl
  have h1 := step1_b1 Ψ hΨ r N0 hr hdesc X Z hZ
  rw [hmu_m, hmu_n] at hlt
  linarith

/-- **`Z50.claimB_stmt` for $b = 2$**: steps 0, 1, 2, 3 ($a = N_0 + r + 2 \ge r + 2$, and the points used have $Z \ge 1$). -/
theorem claimB2_holds (Ψ : ((Fin 2 → Bool) → ℝ) → ℝ) (hΨ : ∀ p ∈ Minv 1, ContinuousWithinAt Ψ (Splx 2) p)
    (r : ℕ) (hr : 1 ≤ r) :
    ¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n → ∃ s : ℕ, 1 ≤ s ∧ s ≤ r ∧ Ψ (mu 2 (T^[s] n)) < Ψ (mu 2 n) := by
  rintro ⟨N0, hdesc⟩
  have hN : N0 < 2 ^ (N0 + r + 2) - 1 := by
    have : N0 + r + 2 < 2 ^ (N0 + r + 2) := Nat.lt_two_pow_self
    omega
  obtain ⟨s, hs1, hsr, hlt⟩ := hdesc _ hN
  have hmu_n : mu 2 (2 ^ (N0 + r + 2) - 1) = nor2 0 0 1 := by
    rw [mu_eq_nrm 2 _ (by norm_num), cnt_mersenne 2 _ (by norm_num)]
    simp only [Nat.cast_mul]
    rw [nrm_smul (fun u => (onesI 2 u : ℝ)) _ (by
      have : (1 : ℝ) ≤ ((N0 + r + 2 + 1 - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      positivity), onesI_two]
    rfl
  have hodd := odd_T_iter_mersenne (N0 + r + 2) s (by omega)
  have hmform := T_iter_mersenne' (N0 + r + 2) s (by omega)
  set m := T^[s] (2 ^ (N0 + r + 2) - 1) with hm
  have hZ : 1 ≤ cnt 2 m ![true, true] := by
    have h := (cnt_tail_ones 2 (by norm_num) (3 ^ s - 1) (N0 + r + 2 - s - 1) ![true, true]).1
    rw [show 2 - 1 + (N0 + r + 2 - s - 1) = N0 + r + 2 - s by omega, ← hmform] at h
    have h1 : onesI 2 ![true, true] = 1 := by decide
    rw [h1] at h
    omega
  have hcnt : cnt 2 m = vec2 (cnt 2 m ![false, false]) (cnt 2 m ![false, true]) (cnt 2 m ![false, true])
      (cnt 2 m ![true, true]) := by
    have := eta2 (cnt 2 m)
    rw [← cnt2_odd m hodd] at this
    exact this
  have hmu_m : mu 2 m = nor2 (cnt 2 m ![false, false] : ℝ) (cnt 2 m ![false, true] : ℝ)
      (cnt 2 m ![true, true] : ℝ) := by
    rw [mu_eq_nrm 2 m (by norm_num), hcnt, cast_vec2]; rfl
  have h1 := step1_b2 Ψ hΨ r N0 hr hdesc (cnt 2 m ![false, false]) (cnt 2 m ![false, true])
    (cnt 2 m ![true, true]) hZ
  have h2 := step2_b2 Ψ hΨ r N0 hr hdesc (cnt 2 m ![false, true]) (cnt 2 m ![true, true]) hZ
  rw [hmu_m, hmu_n] at hlt
  linarith

/-- **`Z50.claimB_stmt`**. -/
theorem claimB_holds : claimB_stmt := by
  intro d hd Ψ hΨ r hr
  interval_cases d
  · exact claimB1_holds Ψ hΨ r hr
  · exact claimB2_holds Ψ hΨ r hr

/-- **The whole statement of `R3/Z50`** (`f44_stmt`). -/
theorem f44_holds : f44_stmt := by
  exact ⟨claimA_holds, claimA_real_holds, claimA_IE_holds, claimB_holds⟩

end Collatz.Buchi.R3.Z50
