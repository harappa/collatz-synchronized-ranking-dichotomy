/-
The method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`): implementation of the module `U_Step`.
Written proof: lemma `F28b.step` and its proof. Route
of the proof (a slight change of the written proof's route): the written proof takes the minimum of $\mathcal A(\pi') := \{Q \ge 1 \mid \lVert Q\vartheta\rVert < \pi'\}$ to get
$Q_2 > Q_1$; here the width of the second Dirichlet step is $\min(\lvert\varepsilon_1\rvert/2, \kappa(Q_1))$, and
$Q_2 \ge Q_1 + 2$ follows from the definition of $\kappa$ (`kappaStep_le`) (no minimum is used). If both signs are wrong, take
$Q_2 - Q_1$, $n_2 - n_1$ (as in the written proof). Finally $\lVert Q\vartheta\rVert < \kappa(q_*)$ gives $Q \ge q_* + 2$, and $q := Q + \beta$.
Existing results used: the module `U_Basic` (`dirichlet_vartheta`, `distZ_pos_mul`, `distZ_le`, `distZ_le_half`).
-/
import CollatzProof.Buchi.R3.F28b.U_Basic

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

open Collatz.Buchi

universe u v

theorem kappaStep_le (qs Q : ℕ) (h1 : 1 ≤ Q) (h2 : Q ≤ qs + 1) :
    2 * kappaStep qs ≤ distZ ((Q : ℝ) * vartheta) := by
  unfold kappaStep
  have := Finset.inf'_le (fun Q : ℕ => distZ ((Q : ℝ) * vartheta))
    (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  linarith

theorem kappaStep_pos (qs : ℕ) : 0 < kappaStep qs := by
  unfold kappaStep
  apply mul_pos (by norm_num)
  rw [Finset.lt_inf'_iff]
  intro Q hQ
  exact distZ_pos_mul Q (Finset.mem_Icc.mp hQ).1

theorem kappaStep_le_quarter (qs : ℕ) : kappaStep qs ≤ 1 / 4 := by
  have h1 : 2 * kappaStep qs ≤ 1 / 2 :=
    le_trans (kappaStep_le qs 1 le_rfl (by omega)) (distZ_le_half _)
  linarith

namespace UStep

/-- If $\lVert Q\vartheta\rVert \le \lvert Q\vartheta - n\rvert < \kappa(q)$, then $Q \ge q + 2$ (the contrapositive of `kappaStep_le`). -/
theorem ge_of_lt_kappa {q Q : ℕ} {n : ℤ} (hQ : 1 ≤ Q)
    (h : |(Q : ℝ) * vartheta - n| < kappaStep q) : q + 2 ≤ Q := by
  by_contra hcon
  have h2 := kappaStep_le q Q hQ (by omega)
  have h3 := distZ_le ((Q : ℝ) * vartheta) n
  have h4 := kappaStep_pos q
  linarith

/-- Signed Dirichlet ($\lvert s\rvert = 1$): there are $Q \ge 1$ and $n$ with $0 < s(Q\vartheta - n) < \pi$. The case split
of the proof of lemma `F28b.step` in the written proof (if the sign of $\varepsilon_1$ is wrong use $\varepsilon_2$; if that is wrong too, $\varepsilon_2 - \varepsilon_1$). -/
theorem signed_dirichlet (π : ℝ) (hπ : 0 < π) (s : ℝ) (hs : |s| = 1) :
    ∃ (Q : ℕ) (n : ℤ), 1 ≤ Q ∧ 0 < s * ((Q : ℝ) * vartheta - n) ∧
      s * ((Q : ℝ) * vartheta - n) < π := by
  obtain ⟨Q1, n1, hQ1, hp1, hl1⟩ := dirichlet_vartheta π hπ
  set ε1 : ℝ := (Q1 : ℝ) * vartheta - n1 with hε1
  have habs1 : |s * ε1| = |ε1| := by rw [abs_mul, hs, one_mul]
  rcases lt_or_ge 0 (s * ε1) with h | h
  · refine ⟨Q1, n1, hQ1, h, ?_⟩
    rw [← abs_of_pos h, habs1]
    exact hl1
  · have hneg1 : s * ε1 = -|ε1| := by
      rw [← habs1, abs_of_nonpos h]; ring
    have hπ2 : 0 < min (|ε1| / 2) (kappaStep Q1) :=
      lt_min (by linarith) (kappaStep_pos Q1)
    obtain ⟨Q2, n2, hQ2, hp2, hl2⟩ := dirichlet_vartheta _ hπ2
    set ε2 : ℝ := (Q2 : ℝ) * vartheta - n2 with hε2
    have hl2a : |ε2| < |ε1| / 2 := lt_of_lt_of_le hl2 (min_le_left _ _)
    have hl2b : |ε2| < kappaStep Q1 := lt_of_lt_of_le hl2 (min_le_right _ _)
    have hQ12 : Q1 + 2 ≤ Q2 := ge_of_lt_kappa hQ2 hl2b
    have habs2 : |s * ε2| = |ε2| := by rw [abs_mul, hs, one_mul]
    rcases lt_or_ge 0 (s * ε2) with h' | h'
    · refine ⟨Q2, n2, hQ2, h', ?_⟩
      rw [← abs_of_pos h', habs2]
      linarith
    · have hneg2 : s * ε2 = -|ε2| := by
        rw [← habs2, abs_of_nonpos h']; ring
      have hval : ((Q2 - Q1 : ℕ) : ℝ) * vartheta - ((n2 - n1 : ℤ) : ℝ) = ε2 - ε1 := by
        rw [Nat.cast_sub (by omega : Q1 ≤ Q2), hε1, hε2]
        push_cast
        ring
      have hsv : s * (((Q2 - Q1 : ℕ) : ℝ) * vartheta - ((n2 - n1 : ℤ) : ℝ)) = |ε1| - |ε2| := by
        rw [hval, mul_sub, hneg1, hneg2]; ring
      refine ⟨Q2 - Q1, n2 - n1, by omega, ?_, ?_⟩
      · rw [hsv]; linarith
      · rw [hsv]; linarith [abs_nonneg ε2]

/-- The $Q$ and $n$ of lemma `F28b.step` in the written proof: $Q \ge 1$, $0 < \lvert Q\vartheta - n\rvert < \pi$, and if $\sigma \ne 0$ then
$\sigma(Q\vartheta - n) > 0$ ($\sigma \in \{-1, 0, 1\}$). -/
theorem approx (π : ℝ) (hπ : 0 < π) (σ : ℤ) (hσ : σ = -1 ∨ σ = 0 ∨ σ = 1) :
    ∃ (Q : ℕ) (n : ℤ), 1 ≤ Q ∧ 0 < |(Q : ℝ) * vartheta - n| ∧ |(Q : ℝ) * vartheta - n| < π ∧
      (σ ≠ 0 → 0 < (σ : ℝ) * ((Q : ℝ) * vartheta - n)) := by
  by_cases h0 : σ = 0
  · obtain ⟨Q, n, hQ, hp, hl⟩ := dirichlet_vartheta π hπ
    exact ⟨Q, n, hQ, hp, hl, fun h => absurd h0 h⟩
  · have hs : |(σ : ℝ)| = 1 := by
      rcases hσ with rfl | rfl | rfl
      · norm_num
      · exact absurd rfl h0
      · norm_num
    obtain ⟨Q, n, hQ, hp, hl⟩ := signed_dirichlet π hπ (σ : ℝ) hs
    have habs : |(Q : ℝ) * vartheta - n| = (σ : ℝ) * ((Q : ℝ) * vartheta - n) := by
      rw [← abs_of_pos hp, abs_mul, hs, one_mul]
    refine ⟨Q, n, hQ, ?_, ?_, fun _ => hp⟩
    · rw [habs]; exact hp
    · rw [habs]; exact hl

end UStep

/-- **Lemma `F28b.step`**. -/
theorem step : step_stmt := by
  intro qs _hqs β hβ π hπ hπκ σ hσ
  obtain ⟨Q, n, hQ1, hpos, hlt, hsgn⟩ := UStep.approx π hπ σ hσ
  have hQ : qs + 2 ≤ Q := UStep.ge_of_lt_kappa hQ1 (lt_of_lt_of_le hlt hπκ)
  have hnn : 0 ≤ (Q : ℤ) + β := by omega
  have hQβ : (((Q : ℤ) + β).toNat : ℤ) = (Q : ℤ) + β := Int.toNat_of_nonneg hnn
  have hcast : ((((Q : ℤ) + β).toNat : ℕ) : ℝ) - (β : ℝ) = (Q : ℝ) := by
    have h : ((((Q : ℤ) + β).toNat : ℕ) : ℝ) = (((Q : ℤ) + β : ℤ) : ℝ) := by
      exact_mod_cast hQβ
    rw [h]
    push_cast
    ring
  refine ⟨((Q : ℤ) + β).toNat, n, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [hcast]; exact hpos
  · rw [hcast]; exact hlt
  · intro hσ0
    rw [hcast]
    exact hsgn hσ0

end Collatz.Buchi.R3.F28b
