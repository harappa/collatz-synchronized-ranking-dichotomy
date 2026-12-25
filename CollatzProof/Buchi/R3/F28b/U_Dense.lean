/-
The method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`): implementation of the module `U_Dense`.
Written proof: the proof of lemma `F28b.dense`.

Route: `dirichlet_vartheta π` (from the module `U_Basic`) gives $Q \ge 1$, an integer $n_Q$ and $\eta := Q\vartheta - n_Q$ ($0 < \lvert\eta\rvert < \pi$).
With $q := (q_* + m)Q$ and $n := (q_* + m)n_Q + \sigma N$ we get $\sigma(q\vartheta - \xi - n) = m(\sigma\eta) + (q_*\sigma\eta - \sigma\xi) - N$.
The arithmetic progression $ma + b$ with step $a := \sigma\eta$ ($0 < \lvert a\rvert < \pi$) cannot jump over the open interval $(N, N + \pi)$ of length $\pi$
(`UDense.step_hit`: for $a > 0$ take "the first $m$ with $N < ma + b$", for $a < 0$ "the first $m$ with $(m+1)a + b \le N$", by `Nat.find`).
-/
import CollatzProof.Buchi.R3.F28b.U_Basic

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

open Collatz.Buchi

universe u v

namespace UDense

/-- The arithmetic progression $ma + b$ ($m \in \mathbb N$) with step $a$ ($0 < \lvert a\rvert < \pi$) enters $(N, N + \pi)$ for some integer $N$. -/
lemma step_hit (a b π : ℝ) (ha : a ≠ 0) (haπ : |a| < π) :
    ∃ (m : ℕ) (N : ℤ), 0 < (m : ℝ) * a + b - N ∧ (m : ℝ) * a + b - N < π := by
  classical
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · -- $a < 0$: the first $m$ with $(m+1)a + b \le N$
    have habs : |a| = -a := abs_of_neg hneg
    set N : ℤ := ⌊b⌋ - 1 with hN
    have hNb : (N : ℝ) < b := by
      have := Int.floor_le b
      rw [hN]; push_cast; linarith
    have hex : ∃ m : ℕ, ((m : ℝ) + 1) * a + b ≤ N := by
      obtain ⟨m, hm⟩ := exists_nat_gt ((b - N) / (-a))
      refine ⟨m, ?_⟩
      have hna : 0 < -a := by linarith
      have h1 : b - N < (m : ℝ) * (-a) := by
        rwa [div_lt_iff₀ hna] at hm
      nlinarith
    refine ⟨Nat.find hex, N, ?_, ?_⟩
    · -- $f(m) > N$
      rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h0 | hs
      · rw [h0]; push_cast; linarith
      · have hmin := not_le.mp (Nat.find_min hex (Nat.pred_lt (by omega : Nat.find hex ≠ 0)))
        rw [hs]
        push_cast
        linarith
    · have hspec := Nat.find_spec hex
      linarith
  · -- $a > 0$: the first $m$ with $N < ma + b$
    have habs : |a| = a := abs_of_pos hpos
    set N : ℤ := ⌊b⌋ + 1 with hN
    have hNb : b < (N : ℝ) := by
      have := Int.lt_floor_add_one b
      rw [hN]; push_cast; linarith
    have hex : ∃ m : ℕ, (N : ℝ) < (m : ℝ) * a + b := by
      obtain ⟨m, hm⟩ := exists_nat_gt ((N - b) / a)
      refine ⟨m, ?_⟩
      have h1 : (N : ℝ) - b < (m : ℝ) * a := by
        rwa [div_lt_iff₀ hpos] at hm
      linarith
    have hspec := Nat.find_spec hex
    have hne : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hspec
      push_cast at hspec
      linarith
    have hmin := not_lt.mp (Nat.find_min hex (Nat.pred_lt hne))
    refine ⟨Nat.find hex, N, by linarith, ?_⟩
    have hcast : ((Nat.find hex : ℕ) : ℝ) = ((Nat.find hex - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [Nat.pred_eq_sub_one] at hmin
    rw [hcast]
    nlinarith

end UDense

/-- **Lemma `F28b.dense`**. -/
theorem dense : dense_stmt := by
  intro ξ qs hqs π hπ _hπ2 σ hσ
  obtain ⟨Q, nQ, hQ, hpos, hlt⟩ := dirichlet_vartheta π hπ
  set η : ℝ := (Q : ℝ) * vartheta - nQ with hη
  have hσσ : (σ : ℝ) * σ = 1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσabs : |(σ : ℝ)| = 1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  have ha : (σ : ℝ) * η ≠ 0 := by
    rw [abs_pos] at hpos
    have : (σ : ℝ) ≠ 0 := by
      intro h0; rw [h0] at hσσ; norm_num at hσσ
    exact mul_ne_zero this hpos
  have haπ : |(σ : ℝ) * η| < π := by
    rw [abs_mul, hσabs, one_mul]; exact hlt
  obtain ⟨m, N, h1, h2⟩ :=
    UDense.step_hit ((σ : ℝ) * η) ((qs : ℝ) * ((σ : ℝ) * η) - (σ : ℝ) * ξ) π ha haπ
  refine ⟨(qs + m) * Q, (qs + m) * nQ + σ * N, ?_, ?_, ?_⟩
  · calc qs ≤ qs + m := Nat.le_add_right _ _
      _ = (qs + m) * 1 := (Nat.mul_one _).symm
      _ ≤ (qs + m) * Q := Nat.mul_le_mul_left _ hQ
  · have hkey : (σ : ℝ) * ((((qs + m) * Q : ℕ) : ℝ) * vartheta - ξ - (((qs + m) * nQ + σ * N : ℤ) : ℝ)) =
        (m : ℝ) * ((σ : ℝ) * η) + ((qs : ℝ) * ((σ : ℝ) * η) - (σ : ℝ) * ξ) - N := by
      rw [hη]; push_cast
      linear_combination (-(N : ℝ)) * hσσ
    rw [hkey]; exact h1
  · have hkey : (σ : ℝ) * ((((qs + m) * Q : ℕ) : ℝ) * vartheta - ξ - (((qs + m) * nQ + σ * N : ℤ) : ℝ)) =
        (m : ℝ) * ((σ : ℝ) * η) + ((qs : ℝ) * ((σ : ℝ) * η) - (σ : ℝ) * ξ) - N := by
      rw [hη]; push_cast
      linear_combination (-(N : ℝ)) * hσσ
    rw [hkey]; exact h2

end Collatz.Buchi.R3.F28b
