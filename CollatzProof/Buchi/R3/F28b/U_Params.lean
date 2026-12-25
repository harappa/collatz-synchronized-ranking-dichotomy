/-
The method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`): implementation of the module `U_Params`.
Proves `params`. Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.F28b.UParams`.
Written proof: the choice of parameters in the proof of corollary `F28b.altChainL`
(block 0: $\xi_0 := \log_2D + c_1/2$, $\ell_0 := 0$; block $k \ge 1$: $\xi_k := \log_2(\lambda_{k+1}/\lambda_k)$ and the $\ell_k$ of the window;
lemma `F28b.dense` gives $q_k \ge q_*$ and $n_k$, and $s_k := n_k - \ell_k$; the ends of the window are avoided by the sign $\sigma_k$).
The tolerance of block $k$ is determined by $R_k = 3^{Q_k}/2^{J_k}$ (which depends only on the earlier blocks), so the parameter sequence
is built by folding "a function choosing the next $(q_k, s_k)$ from the sums so far $(Q_k, J_k)$" (`UParams.accum`).
-/
import CollatzProof.Buchi.R3.F28b.Defs
import CollatzProof.Buchi.R3.F28b.U_Basic
import CollatzProof.Buchi.R3.F28b.U_Dense

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

open Collatz.Buchi

universe u v

namespace UParams

/-- Turns the window inequality $\log_2D < q\vartheta - s < \log_2(1.5D)$ back into the integer inequalities $D2^s < 3^q$, $2\cdot3^q < 3D2^s$. -/
theorem window_of_log {D : ℕ} (hD : 0 < D) {q s : ℕ}
    (h1 : Real.logb 2 (D : ℝ) < (q : ℝ) * vartheta - s)
    (h2 : (q : ℝ) * vartheta - s < Real.logb 2 ((3 / 2 : ℝ) * (D : ℝ))) :
    D * 2 ^ s < 3 ^ q ∧ 2 * 3 ^ q < 3 * D * 2 ^ s := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have h2pos : (0 : ℝ) < 2 ^ s := by positivity
  have h3pos : (0 : ℝ) < 3 ^ q := by positivity
  have hl3 : Real.logb 2 ((3 : ℝ) ^ q) = (q : ℝ) * vartheta := by
    rw [Real.logb_pow]; rfl
  have hl2 : Real.logb 2 ((2 : ℝ) ^ s) = (s : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  constructor
  · have hlt : Real.logb 2 ((D : ℝ) * 2 ^ s) < Real.logb 2 ((3 : ℝ) ^ q) := by
      rw [Real.logb_mul hDr.ne' h2pos.ne', hl2, hl3]; linarith
    have hr := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity) h3pos).1 hlt
    exact_mod_cast hr
  · have hlt : Real.logb 2 ((3 : ℝ) ^ q) < Real.logb 2 ((3 / 2 : ℝ) * (D : ℝ) * 2 ^ s) := by
      rw [Real.logb_mul (by positivity) h2pos.ne', hl2, hl3]; linarith
    have hr := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) h3pos (by positivity)).1 hlt
    have hr' : (2 : ℝ) * 3 ^ q < 3 * D * 2 ^ s := by nlinarith
    exact_mod_cast hr'

/-- The parameters of one block (one step of the proof of the corollary in the written proof): for a point $\xi + \ell$ in the closed window
$\log_2D \le \xi + \ell \le \log_2(1.5D)$ and $\pi > 0$, there are $q, s \in \mathbb N$ and $n \in \mathbb Z$ with $1 \le q \le s$, $D2^s < 3^q$,
$2\cdot3^q < 3D2^s$, $\lvert q\vartheta - \xi - n\rvert < \pi$. Lemma `F28b.dense` (with $q_*$ such that $q_*c_1 \ge \log_2(1.5D)$) is used with $\sigma = +1$ unless
the point is the right end of the window, and with $\sigma = -1$ at the right end; $s := n - \ell$. -/
theorem pick {D : ℕ} (hD : 8 ≤ D) (ξ : ℝ) (ℓ : ℤ)
    (hw1 : Real.logb 2 (D : ℝ) ≤ ξ + ℓ) (hw2 : ξ + ℓ ≤ Real.logb 2 ((3 / 2 : ℝ) * (D : ℝ)))
    {π : ℝ} (hπ : 0 < π) :
    ∃ q s : ℕ, (1 ≤ q ∧ q ≤ s) ∧ (D * 2 ^ s < 3 ^ q ∧ 2 * 3 ^ q < 3 * D * 2 ^ s) ∧
      ∃ n : ℤ, |(q : ℝ) * vartheta - ξ - n| < π := by
  obtain ⟨_, _, hc1, _, _⟩ := c_bounds
  have hc1pos : 0 < c1 := by linarith
  have hD0 : 0 < D := by omega
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hU : Real.logb 2 ((3 / 2 : ℝ) * (D : ℝ)) = Real.logb 2 (D : ℝ) + c1 := logb_three_halves_mul hDr
  set L := Real.logb 2 (D : ℝ) with hL
  rw [hU] at hw2
  -- $q_*$: $q_*c_1 \ge \log_2(1.5D)$
  obtain ⟨qs, hqs1, hqs2⟩ : ∃ qs : ℕ, 1 ≤ qs ∧ L + c1 ≤ (qs : ℝ) * c1 := by
    obtain ⟨m, hm⟩ := exists_nat_ge ((L + c1) / c1)
    refine ⟨m + 1, by omega, ?_⟩
    rw [div_le_iff₀ hc1pos] at hm
    push_cast
    nlinarith
  -- The choice of the sign and of the tolerance ($\sigma = -1$ only at the right end of the window)
  have key : ∃ (σ : ℤ) (π' : ℝ), (σ = -1 ∨ σ = 1) ∧ 0 < π' ∧ π' < 1 / 2 ∧ π' ≤ π ∧
      ∀ e : ℝ, 0 < (σ : ℝ) * e → (σ : ℝ) * e < π' → L < ξ + ℓ + e ∧ ξ + ℓ + e < L + c1 := by
    rcases lt_or_eq_of_le hw2 with hlt | heq
    · refine ⟨1, min (min π (L + c1 - (ξ + ℓ))) (1 / 4), Or.inr rfl,
        lt_min (lt_min hπ (by linarith)) (by norm_num),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num),
        le_trans (min_le_left _ _) (min_le_left _ _), ?_⟩
      intro e he1 he2
      have hm : min (min π (L + c1 - (ξ + ℓ))) (1 / 4) ≤ L + c1 - (ξ + ℓ) :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      simp only [Int.cast_one, one_mul] at he1 he2
      constructor <;> linarith
    · refine ⟨-1, min (min π c1) (1 / 4), Or.inl rfl,
        lt_min (lt_min hπ hc1pos) (by norm_num),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num),
        le_trans (min_le_left _ _) (min_le_left _ _), ?_⟩
      intro e he1 he2
      have hm : min (min π c1) (1 / 4) ≤ c1 := le_trans (min_le_left _ _) (min_le_right _ _)
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at he1 he2
      constructor <;> linarith
  obtain ⟨σ, π', hσ, hπ'0, hπ'h, hπ'π, hwin⟩ := key
  obtain ⟨q, n, hq, he1, he2⟩ := dense ξ qs hqs1 π' hπ'0 hπ'h σ hσ
  obtain ⟨hlo, hhi⟩ := hwin _ he1 he2
  have hv : vartheta = c1 + 1 := by unfold c1; ring
  have hqr : (qs : ℝ) ≤ q := by exact_mod_cast hq
  have hid : (q : ℝ) * vartheta - ((n - ℓ : ℤ) : ℝ) = ξ + ℓ + ((q : ℝ) * vartheta - ξ - n) := by
    push_cast; ring
  -- $s = n - \ell > q\vartheta - \log_2(1.5D) \ge q$
  have hsint : (q : ℝ) < ((n - ℓ : ℤ) : ℝ) := by
    have hqc : (qs : ℝ) * c1 ≤ (q : ℝ) * c1 := mul_le_mul_of_nonneg_right hqr hc1pos.le
    rw [hv] at hid
    nlinarith
  have hsnn : 0 ≤ n - ℓ := by
    have h0 : (0 : ℝ) < ((n - ℓ : ℤ) : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg q) hsint
    exact_mod_cast h0.le
  have hs : (((n - ℓ).toNat : ℕ) : ℝ) = ((n - ℓ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hsnn
  refine ⟨q, (n - ℓ).toNat, ⟨by omega, ?_⟩, ?_, n, ?_⟩
  · have h' : (q : ℝ) < (((n - ℓ).toNat : ℕ) : ℝ) := by rw [hs]; exact hsint
    exact_mod_cast h'.le
  · apply window_of_log hD0
    · rw [hs, hid]; exact hlo
    · rw [hs, hid, hU]; exact hhi
  · rw [abs_lt]
    rcases hσ with rfl | rfl
    · simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at he1 he2
      constructor <;> linarith
    · simp only [Int.cast_one, one_mul] at he1 he2
      constructor <;> linarith

/-- The sums obtained by folding the function `c` that chooses the parameters of the next block from the sums so far $(Q_k, J_k)$: `accum c k = (Q_k, J_k)`. -/
def accum (c : ℕ → ℕ → ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 => ((accum c k).1 + (c k (accum c k).1 (accum c k).2).1,
      (accum c k).2 + (c k (accum c k).1 (accum c k).2).2)

/-- $q_k$ of block $k$. -/
def qOf (c : ℕ → ℕ → ℕ → ℕ × ℕ) (k : ℕ) : ℕ := (c k (accum c k).1 (accum c k).2).1

/-- $s_k$ of block $k$. -/
def sOf (c : ℕ → ℕ → ℕ → ℕ × ℕ) (k : ℕ) : ℕ := (c k (accum c k).1 (accum c k).2).2

theorem jsum_accum (c : ℕ → ℕ → ℕ → ℕ × ℕ) (k : ℕ) :
    Jsum (qOf c) k = (accum c k).1 ∧ Jsum (sOf c) k = (accum c k).2 := by
  induction k with
  | zero => simp [Jsum, accum]
  | succ k ih =>
    simp only [Jsum, Finset.sum_range_succ] at ih ⊢
    rw [ih.1, ih.2]
    simp [accum, qOf, sOf]

end UParams

/-- **The parameter lemma** (the choice of parameters in the proof of corollary `F28b.altChainL` in the written proof; lemma `F28b.dense` is used block by block):
(1) $1 \le q_k \le s_k$, (2) $D < \rho_k < 1.5D$ (as integers $D2^{s_k} < 3^{q_k}$, $2\cdot3^{q_k} < 3D2^{s_k}$),
(3) for $1 \le k < t$, $\lvert q_k\vartheta - \log_2(\lambda_{k+1}/\lambda_k) - n_k\rvert < 2^{-k-3}\min(b/(2R_k), 1/4)$
($\lvert\varepsilon_k\rvert < \pi_k \le 2^{-k-3}\delta_k$ in the written proof). -/
theorem params {D t : ℕ} (hD : 8 ≤ D) {b : ℝ} (hb : 0 < b) {lam : ℕ → ℕ}
    (hlam : ∀ k, 1 ≤ k → k ≤ t → 0 < lam k)
    (hedge : ∀ k, 1 ≤ k → k < t → WinEdge D (lam k) (lam (k + 1))) :
    ∃ q s : ℕ → ℕ,
      (∀ k, k < t → 1 ≤ q k ∧ q k ≤ s k) ∧
      (∀ k, k < t → D * 2 ^ s k < 3 ^ q k ∧ 2 * 3 ^ q k < 3 * D * 2 ^ s k) ∧
      (∀ k, 1 ≤ k → k < t → ∃ n : ℤ,
        |(q k : ℝ) * vartheta - Real.logb 2 ((lam (k + 1) : ℝ) / (lam k : ℝ)) - n| <
          (1 / 2 : ℝ) ^ (k + 3) * min (b / (2 * Rk q s k)) (1 / 4)) := by
  have _hlam := hlam
  have hex : ∀ k Jq Js : ℕ, ∃ p : ℕ × ℕ, (1 ≤ p.1 ∧ p.1 ≤ p.2) ∧
      (D * 2 ^ p.2 < 3 ^ p.1 ∧ 2 * 3 ^ p.1 < 3 * D * 2 ^ p.2) ∧
      (1 ≤ k → k < t → ∃ n : ℤ,
        |(p.1 : ℝ) * vartheta - Real.logb 2 ((lam (k + 1) : ℝ) / (lam k : ℝ)) - n| <
          (1 / 2 : ℝ) ^ (k + 3) * min (b / (2 * ((3 : ℝ) ^ Jq / (2 : ℝ) ^ Js))) (1 / 4)) := by
    intro k Jq Js
    by_cases hk : 1 ≤ k ∧ k < t
    · obtain ⟨ℓ, hℓ1, hℓ2⟩ := hedge k hk.1 hk.2
      have hπ : 0 < (1 / 2 : ℝ) ^ (k + 3) * min (b / (2 * ((3 : ℝ) ^ Jq / (2 : ℝ) ^ Js))) (1 / 4) :=
        mul_pos (by positivity) (lt_min (div_pos hb (by positivity)) (by norm_num))
      obtain ⟨q, s, h1, h2, n, hn⟩ := UParams.pick hD _ ℓ hℓ1 hℓ2 hπ
      exact ⟨(q, s), h1, h2, fun _ _ => ⟨n, hn⟩⟩
    · obtain ⟨_, _, hc1, _, _⟩ := c_bounds
      have hDr : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
      have hU := logb_three_halves_mul hDr
      obtain ⟨q, s, h1, h2, -⟩ := UParams.pick hD (Real.logb 2 (D : ℝ) + c1 / 2) 0
        (by push_cast; linarith) (by push_cast; rw [hU]; linarith) one_pos
      exact ⟨(q, s), h1, h2, fun h1k h2k => absurd ⟨h1k, h2k⟩ hk⟩
  choose c hc using hex
  refine ⟨UParams.qOf c, UParams.sOf c, fun k _ => (hc k _ _).1, fun k _ => (hc k _ _).2.1,
    fun k hk1 hk2 => ?_⟩
  have hR : Rk (UParams.qOf c) (UParams.sOf c) k =
      (3 : ℝ) ^ (UParams.accum c k).1 / (2 : ℝ) ^ (UParams.accum c k).2 := by
    unfold Rk
    rw [(UParams.jsum_accum c k).1, (UParams.jsum_accum c k).2]
  rw [hR]
  exact (hc k _ _).2.2 hk1 hk2

end Collatz.Buchi.R3.F28b
