/-
Module `U_U2` of R5A.
Basic properties of the maximal growth rate $\gamma = \inf_{L \ge 1}\Lambda_L^{1/L}$
(the opening of the written argument on the growth rate, and `r5C_3_stmt`), and the limit by Fekete's lemma (`gam_tendsto`).
Uses the lemmas of `U_U0` and `U_U1`.
Upstream lemmas used: `lamMax_spec`, `lamMax_pos`, `lamMax_submul` (`U_U1`).
Added import: Mathlib's `Mathlib.Analysis.Subadditive`, for Fekete's lemma (`Subadditive`) (the other import
lines are unchanged; it is not in the import closure of `Statements`).
-/
import CollatzProof.Buchi.R3.R5A.Statements
import CollatzProof.Buchi.R3.F7.Main
import CollatzProof.Buchi.R3.R5A.U_U0
import CollatzProof.Buchi.R3.R5A.U_U1
import Mathlib.Analysis.Subadditive

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU2

variable {p K M' : ℕ} (G : P2Map p K M')

/-- The set $\{\Lambda_L^{1/L} \mid L \ge 1\}$ in the definition of $\gamma$. -/
noncomputable def gset : Set ℝ :=
  (fun L : ℕ => ((G.LamMax L : ℚ) : ℝ) ^ ((1 : ℝ) / (L : ℝ))) '' Set.Ici 1

lemma gam_eq : G.gam = sInf (gset G) := rfl

lemma gset_nonempty : (gset G).Nonempty := ⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩

lemma lamMax_real_pos (L : ℕ) : (0 : ℝ) < ((G.LamMax L : ℚ) : ℝ) := by
  exact_mod_cast G.lamMax_pos L

lemma gset_nonneg : ∀ y ∈ gset G, 0 ≤ y := by
  rintro _ ⟨L, -, rfl⟩
  exact Real.rpow_nonneg (lamMax_real_pos G L).le _

lemma gset_bdd : BddBelow (gset G) := ⟨0, gset_nonneg G⟩

/-- $\Lambda_0 = 1$ (empty product). -/
lemma lamMax_zero : G.LamMax 0 = 1 := by
  obtain ⟨x, -, -, hx⟩ := (G.lamMax_spec 0).2
  rw [← hx]
  simp [P2Map.lam]

/-- $\Lambda_{LT} \le \Lambda_L^T$ (repeated submultiplicativity). -/
lemma lamMax_mul_le (L : ℕ) : ∀ T : ℕ, G.LamMax (L * T) ≤ G.LamMax L ^ T
  | 0 => by simp [lamMax_zero]
  | T + 1 => by
    rw [Nat.mul_succ, pow_succ]
    exact (G.lamMax_submul (L * T) L).trans
      (mul_le_mul_of_nonneg_right (lamMax_mul_le L T) (G.lamMax_pos L).le)

/-- $(\Lambda_L^{1/L})^L = \Lambda_L$ ($L \ge 1$). -/
lemma rpow_pow_eq (L : ℕ) (hL : 1 ≤ L) :
    (((G.LamMax L : ℚ) : ℝ) ^ ((1 : ℝ) / (L : ℝ))) ^ L = ((G.LamMax L : ℚ) : ℝ) := by
  rw [one_div]
  exact Real.rpow_inv_natCast_pow (lamMax_real_pos G L).le (by omega)

/-- The slope of a branch is at least $1/M$. -/
lemma slope_ge (s : Fin (p ^ K * M')) : 1 / ((p ^ K * M' : ℕ) : ℚ) ≤ G.slope s := by
  have hA : 1 ≤ (G.br s).A := (G.G1 s).1
  have hd1 : 1 ≤ (G.br s).d := (G.F2 s).1
  have hM : 0 < p ^ K * M' := Nat.mul_pos (pow_pos G.prime.pos K) (by have := G.two_le_M'; omega)
  have hdM : (G.br s).d ≤ p ^ K * M' := Nat.le_of_dvd hM (G.F2 s).2
  unfold P2Map.slope
  have hMq : (0 : ℚ) < ((p ^ K * M' : ℕ) : ℚ) := by exact_mod_cast hM
  have hdq : (0 : ℚ) < ((G.br s).d : ℚ) := by exact_mod_cast hd1
  rw [div_le_div_iff₀ hMq hdq, one_mul]
  have h1 : ((G.br s).d : ℚ) ≤ ((p ^ K * M' : ℕ) : ℚ) := by exact_mod_cast hdM
  have h2 : (1 : ℚ) ≤ ((G.br s).A : ℚ) := by exact_mod_cast hA
  nlinarith

/-- $\Lambda_L \ge (1/M)^L$. -/
lemma lamMax_ge_pow (L : ℕ) : (1 / ((p ^ K * M' : ℕ) : ℚ)) ^ L ≤ G.LamMax L := by
  refine le_trans ?_ ((G.lamMax_spec L).1 1 le_rfl)
  unfold P2Map.lam
  have hM : 0 < p ^ K * M' := Nat.mul_pos (pow_pos G.prime.pos K) (by have := G.two_le_M'; omega)
  have h0 : (0 : ℚ) ≤ 1 / ((p ^ K * M' : ℕ) : ℚ) := by positivity
  have h := Finset.prod_le_prod₀ (s := Finset.range L) (f := fun _ => 1 / ((p ^ K * M' : ℕ) : ℚ))
    (g := fun l => G.slope (G.cls (G.step^[l] 1))) (fun _ _ => h0) (fun l _ => slope_ge G _)
  simpa [Finset.prod_const, Finset.card_range] using h

/-- $u_L := \log\Lambda_L$. -/
noncomputable def uL (L : ℕ) : ℝ := Real.log ((G.LamMax L : ℚ) : ℝ)

lemma uL_sub : Subadditive (uL G) := by
  intro m n
  unfold uL
  rw [← Real.log_mul (ne_of_gt (lamMax_real_pos G m)) (ne_of_gt (lamMax_real_pos G n))]
  apply Real.log_le_log (lamMax_real_pos G (m + n))
  exact_mod_cast G.lamMax_submul m n

/-- $u_L \ge -L\log M$. -/
lemma uL_ge (L : ℕ) : -((L : ℝ) * Real.log ((p ^ K * M' : ℕ) : ℝ)) ≤ uL G L := by
  have hM : 0 < p ^ K * M' := Nat.mul_pos (pow_pos G.prime.pos K) (by have := G.two_le_M'; omega)
  have hMr : (0 : ℝ) < ((p ^ K * M' : ℕ) : ℝ) := by exact_mod_cast hM
  have h : ((1 / ((p ^ K * M' : ℕ) : ℚ)) ^ L : ℚ) ≤ G.LamMax L := lamMax_ge_pow G L
  have h' : (((1 / ((p ^ K * M' : ℕ) : ℚ)) ^ L : ℚ) : ℝ) ≤ ((G.LamMax L : ℚ) : ℝ) := Rat.cast_le.mpr h
  rw [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at h'
  have hpos : (0 : ℝ) < (1 / ((p ^ K * M' : ℕ) : ℝ)) ^ L := by positivity
  have hl := Real.log_le_log hpos h'
  rw [Real.log_pow, one_div, Real.log_inv] at hl
  unfold uL
  linarith

lemma uL_bdd : BddBelow (Set.range fun n : ℕ => uL G n / (n : ℝ)) := by
  have hM : 0 < p ^ K * M' := Nat.mul_pos (pow_pos G.prime.pos K) (by have := G.two_le_M'; omega)
  have hM1 : (1 : ℝ) ≤ ((p ^ K * M' : ℕ) : ℝ) := by exact_mod_cast hM
  have hlog : 0 ≤ Real.log ((p ^ K * M' : ℕ) : ℝ) := Real.log_nonneg hM1
  refine ⟨-Real.log ((p ^ K * M' : ℕ) : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · show -Real.log ((p ^ K * M' : ℕ) : ℝ) ≤ uL G 0 / ((0 : ℕ) : ℝ)
    rw [Nat.cast_zero, div_zero]
    linarith
  · have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    show -Real.log ((p ^ K * M' : ℕ) : ℝ) ≤ uL G n / (n : ℝ)
    rw [le_div_iff₀ hn']
    have := uL_ge G n
    linarith

end UU2

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ## `U_U2` $\gamma$ -/

lemma gam_le (L : ℕ) (hL : 1 ≤ L) : G.gam ≤ ((G.LamMax L : ℚ) : ℝ) ^ ((1 : ℝ) / (L : ℝ)) :=
  csInf_le (UU2.gset_bdd G) ⟨L, hL, rfl⟩

lemma gam_nonneg : 0 ≤ G.gam :=
  le_csInf (UU2.gset_nonempty G) (UU2.gset_nonneg G)

/-- `r5C_3_stmt`. -/
lemma gam_lt_one_iff : G.gam < 1 ↔ ∃ L, 1 ≤ L ∧ G.LamMax L < 1 := by
  constructor
  · intro h
    have h' : sInf (UU2.gset G) < 1 := h
    obtain ⟨_, ⟨L, hL, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (UU2.gset_nonempty G) h'
    refine ⟨L, hL, ?_⟩
    by_contra hge
    have h1 : (1 : ℝ) ≤ ((G.LamMax L : ℚ) : ℝ) := by exact_mod_cast not_lt.mp hge
    have h2 : (0 : ℝ) ≤ (1 : ℝ) / (L : ℝ) := by positivity
    have := Real.one_le_rpow h1 h2
    linarith
  · rintro ⟨L, hL, hlt⟩
    have h1 : ((G.LamMax L : ℚ) : ℝ) < 1 := by exact_mod_cast hlt
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hL' : (0 : ℝ) < (1 : ℝ) / (L : ℝ) := by positivity
    exact lt_of_le_of_lt (G.gam_le L hL) (Real.rpow_lt_one (UU2.lamMax_real_pos G L).le h1 hL')

lemma pow_le_lamMax_of_one_lt_gam (h : 1 < G.gam) :
    ∃ r : ℚ, 1 < r ∧ ∀ L, r ^ L ≤ G.LamMax L := by
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h
  refine ⟨r, by exact_mod_cast hr1, fun L => ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [UU2.lamMax_zero G]
  · have hle : (r : ℝ) ≤ ((G.LamMax L : ℚ) : ℝ) ^ ((1 : ℝ) / (L : ℝ)) :=
      hr2.le.trans (G.gam_le L hL)
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := by linarith
    have hpow := pow_le_pow_left₀ hr0 hle L
    rw [UU2.rpow_pow_eq G L hL] at hpow
    exact_mod_cast hpow

lemma gam_le_one_of_bdd (C : ℚ) (h : ∀ L, G.LamMax L ≤ C) : G.gam ≤ 1 := by
  by_contra hlt
  obtain ⟨r, hr, hrL⟩ := G.pow_le_lamMax_of_one_lt_gam (not_le.mp hlt)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hr
  exact absurd ((hrL n).trans (h n)) (not_le.mpr hn)

/-- $\gamma > 1$ from a lower bound along a subsequence (uses only submultiplicativity; Fekete is not needed). -/
lemma one_lt_gam_of_sub (T : ℕ) (hT : 1 ≤ T) (π : ℚ) (hπ : 1 < π)
    (h : ∀ k, π ^ k ≤ G.LamMax (k * T)) : 1 < G.gam := by
  have hπR : (1 : ℝ) < (π : ℝ) := by exact_mod_cast hπ
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < (1 : ℝ) / (T : ℝ) := by positivity
  have hc1 : (1 : ℝ) < (π : ℝ) ^ ((1 : ℝ) / (T : ℝ)) := Real.one_lt_rpow hπR hTpos
  refine lt_of_lt_of_le hc1 (le_csInf (UU2.gset_nonempty G) ?_)
  rintro _ ⟨L, hL, rfl⟩
  have hL1 : 1 ≤ L := hL
  have hkey : π ^ L ≤ G.LamMax L ^ T := (h L).trans (UU2.lamMax_mul_le G L T)
  have hkeyR : (π : ℝ) ^ L ≤ ((G.LamMax L : ℚ) : ℝ) ^ T := by exact_mod_cast hkey
  have hc0 : (0 : ℝ) ≤ (π : ℝ) ^ ((1 : ℝ) / (T : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hx0 : (0 : ℝ) ≤ ((G.LamMax L : ℚ) : ℝ) ^ ((1 : ℝ) / (L : ℝ)) :=
    Real.rpow_nonneg (UU2.lamMax_real_pos G L).le _
  have hLT : L * T ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  refine (pow_le_pow_iff_left₀ hc0 hx0 hLT).mp ?_
  have e1 : ((π : ℝ) ^ ((1 : ℝ) / (T : ℝ))) ^ (L * T) = (π : ℝ) ^ L := by
    rw [mul_comm L T, pow_mul, one_div, Real.rpow_inv_natCast_pow (by linarith) (by omega)]
  have e2 : (((G.LamMax L : ℚ) : ℝ) ^ ((1 : ℝ) / (L : ℝ))) ^ (L * T) = ((G.LamMax L : ℚ) : ℝ) ^ T := by
    rw [pow_mul, UU2.rpow_pow_eq G L hL1]
  rw [e1, e2]
  exact hkeyR

/-- `gam_tendsto_stmt` (Fekete; Mathlib's `Subadditive.tendsto_lim`). -/
lemma gam_tendsto :
    Filter.Tendsto (fun L : ℕ => ((G.LamMax L : ℚ) : ℝ) ^ ((1 : ℝ) / (L : ℝ))) Filter.atTop (nhds G.gam) := by
  have hs := UU2.uL_sub G
  have hb := UU2.uL_bdd G
  have ht := hs.tendsto_lim hb
  have hfun : (fun L : ℕ => ((G.LamMax L : ℚ) : ℝ) ^ ((1 : ℝ) / (L : ℝ))) =
      fun L : ℕ => Real.exp (UU2.uL G L / (L : ℝ)) := by
    funext L
    rw [Real.rpow_def_of_pos (UU2.lamMax_real_pos G L)]
    unfold UU2.uL
    congr 1
    ring
  -- $\gamma = \exp(\lim)$: $\exp$ is monotone and continuous, so it commutes with $\inf$.
  have hne : ((fun n : ℕ => UU2.uL G n / (n : ℝ)) '' Set.Ici 1).Nonempty :=
    ⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hbd : BddBelow ((fun n : ℕ => UU2.uL G n / (n : ℝ)) '' Set.Ici 1) :=
    hb.mono (Set.image_subset_range _ _)
  have hlim : G.gam = Real.exp hs.lim := by
    rw [Subadditive.lim, Monotone.map_csInf_of_continuousAt (Real.continuous_exp.continuousAt)
      Real.exp_monotone hne hbd, Set.image_image, UU2.gam_eq, UU2.gset, hfun]
  rw [hfun, hlim]
  exact (Real.continuous_exp.tendsto _).comp ht

end P2Map

end Collatz.Buchi.R3.R5A
