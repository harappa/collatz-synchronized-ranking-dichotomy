/-
The method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`): implementation of the module `U_DichoA`.
Written proof: the proof of theorem `F28b.dicho*` (a).
Differences from the written proof (same strength):
- $\eta_{\min}$ is the finite minimum of the gaps over pairs (1 if there is no non-edge pair). Here $\eta := \min(\eta_{\min}, 1)$ is used.
- The choice of $k_0$: the written proof takes $bD^{-k_0} \le 1/8$ and $(4b + 2)D^{-k_0} < \eta_{\min}$. Here $5(1 + 2b) < \eta D^{k_0}$ (since $\eta \le 1$,
  $bD^{-k_0} < 1/10$ also follows). Instead of $\lvert\log_2(1 + w)\rvert < 1.65\lvert w\rvert$, only $\log z \le z - 1$ and $\log 2 \ge 1/2$ are used
  (lemma `UDichoA.logb_sub_lt`). The statement only asserts that $k_0$ exists, so the different choice does not change the conclusion.
-/
import CollatzProof.Buchi.R3.F28b.U_Basic
import CollatzProof.Buchi.R3.F28b.U_RBBar
import CollatzProof.Buchi.R3.TransCh.U_ChainA

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

open Collatz.Buchi

universe u v

namespace UDichoA

/-- The gap of one pair: if the lattice $w + \mathbb Z$ does not meet the closed interval $[A, B]$, it stays some $\eta > 0$ away
($\ell_0 := \lceil A - w\rceil$ falls to the right of the interval and $\ell_0 - 1$ to the left). $A \le B$ is not used. -/
theorem gap_one (A B w : ℝ) (h : ¬ ∃ ℓ : ℤ, A ≤ w + ℓ ∧ w + ℓ ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ℓ : ℤ, w + ℓ ≤ A - η ∨ B + η ≤ w + ℓ := by
  set ℓ0 : ℤ := ⌈A - w⌉ with hℓ0
  have h1 : A - w ≤ (ℓ0 : ℝ) := Int.le_ceil _
  have h2 : (ℓ0 : ℝ) < A - w + 1 := Int.ceil_lt_add_one _
  have h3 : B < w + ℓ0 := by
    by_contra hc
    exact h ⟨ℓ0, by linarith, by linarith⟩
  refine ⟨min (A - (w + ℓ0 - 1)) (w + ℓ0 - B), lt_min (by linarith) (by linarith), ?_⟩
  intro ℓ
  rcases lt_or_ge ℓ ℓ0 with hl | hl
  · left
    have h4 : (ℓ : ℝ) ≤ (ℓ0 : ℝ) - 1 := by
      have : ℓ ≤ ℓ0 - 1 := by omega
      exact_mod_cast this
    have := min_le_left (A - (w + ℓ0 - 1)) (w + ℓ0 - B)
    linarith
  · right
    have h4 : (ℓ0 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl
    have := min_le_right (A - (w + ℓ0 - 1)) (w + ℓ0 - B)
    linarith

/-- A uniform lower bound on a finite set for a property of positive values (one preserved when the value is made smaller): if each point has a positive $\eta$,
there is a positive $\eta$ common to all points (take the minimum; 1 if the set is empty). -/
theorem exists_pos_forall {α : Type u} (s : Finset α) (Q : α → ℝ → Prop)
    (hmono : ∀ a η η', 0 < η' → η' ≤ η → Q a η → Q a η')
    (h : ∀ a ∈ s, ∃ η, 0 < η ∧ Q a η) : ∃ η, 0 < η ∧ ∀ a ∈ s, Q a η := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨η1, h1, hq1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨η2, h2, hq2⟩ := ih (fun c hc => h c (Finset.mem_insert_of_mem hc))
    refine ⟨min η1 η2, lt_min h1 h2, ?_⟩
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hmono _ _ _ (lt_min h1 h2) (min_le_left _ _) hq1
    · exact hmono _ _ _ (lt_min h1 h2) (min_le_right _ _) (hq2 c hc)

/-- $\log 2 \ge 1/2$ ($\log(1/2) \le 1/2 - 1$). -/
theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 : Real.log (1 / 2 : ℝ) = - Real.log 2 := by
    rw [one_div, Real.log_inv]
  linarith

/-- An estimate for a difference of logarithms: if $0 < c \le r + s$, $2s < \eta r$, $\eta > 0$, then $\log_2c - \log_2r < \eta$
($\log(c/r) \le c/r - 1 \le s/r < \eta/2 \le \eta\log2$). Replaces $\lvert\log_2(1 + w)\rvert < 1.65\lvert w\rvert$ in the written proof. -/
theorem logb_sub_lt {c r s η : ℝ} (hc : 0 < c) (hr : 0 < r) (hη : 0 < η)
    (h1 : c ≤ r + s) (h2 : 2 * s < η * r) : Real.logb 2 c - Real.logb 2 r < η := by
  rw [← Real.logb_div hc.ne' hr.ne']
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hlpos : 0 < Real.log 2 := by linarith
  unfold Real.logb
  rw [div_lt_iff₀ hlpos]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hc hr)
  have h3 : c / r ≤ (r + s) / r := (div_le_div_iff_of_pos_right hr).mpr h1
  have h4 : (r + s) / r = 1 + s / r := by field_simp
  have h5 : s / r < η / 2 := by
    rw [div_lt_iff₀ hr]
    linarith
  have h6 : η / 2 ≤ η * Real.log 2 := by nlinarith
  linarith

/-- The lower estimate (the $\log_2D < \log_2(y'/y)$ and the $\lvert u\rvert$ term in (a) in the written proof): $c = DP$, $r = P'$, $s = 2De$ in
`logb_sub_lt`. -/
theorem edge_low {D e η P P' Y Y' : ℝ} (hD : 1 ≤ D) (he : 0 ≤ e) (hη : 0 < η) (hP : 0 < P) (hP' : 0 < P')
    (hPb : P ≤ Y + e) (hP'a : Y' - e ≤ P') (hY' : D * (Y + 1) ≤ Y') (hA : 4 * e < η * (Y - e)) :
    Real.logb 2 (D * P) - Real.logb 2 P' < η := by
  have hDpos : 0 < D := by linarith
  have hDe : e ≤ D * e := le_mul_of_one_le_left he hD
  have hP'low : D * (Y - e) ≤ P' := by linarith
  have hDP : D * P ≤ D * (Y + e) := mul_le_mul_of_nonneg_left hPb hDpos.le
  have hc : D * P ≤ P' + 2 * D * e := by linarith
  have h1 : η * (D * (Y - e)) ≤ η * P' := mul_le_mul_of_nonneg_left hP'low hη.le
  have h2 : D * (4 * e) < D * (η * (Y - e)) := mul_lt_mul_of_pos_left hA hDpos
  have hs : 2 * (2 * D * e) < η * P' := by linarith
  exact logb_sub_lt (mul_pos hDpos hP) hP' hη hc hs

/-- The upper estimate (lemma `F28a.win_stmt` and the $\log_2(1 + 1/y)$ term in (a) in the written proof): $c = P'$, $r = 1.5DP$, $s = 1.5D(1 + 2e)$ in
`logb_sub_lt`. -/
theorem edge_high {D e η P P' Y Y' : ℝ} (hD : 1 ≤ D) (he : 0 ≤ e) (hη : 0 < η) (hP : 0 < P) (hP' : 0 < P')
    (hPa : Y - e ≤ P) (hP'b : P' ≤ Y' + e) (hwin : 2 * Y' + 2 ≤ 3 * D * (Y + 1))
    (hB : 2 * (1 + 2 * e) < η * (Y - e)) :
    Real.logb 2 P' - Real.logb 2 (3 / 2 * D * P) < η := by
  have hDpos : 0 < D := by linarith
  have hDe : e ≤ D * e := le_mul_of_one_le_left he hD
  have hDe0 : 0 ≤ D * e := mul_nonneg hDpos.le he
  have hr : 0 < 3 / 2 * D * P := by positivity
  have hrlow : 3 / 2 * D * (Y - e) ≤ 3 / 2 * D * P :=
    mul_le_mul_of_nonneg_left hPa (by positivity)
  have hc : P' ≤ 3 / 2 * D * P + 3 / 2 * D * (1 + 2 * e) := by linarith
  have h1 : η * (3 / 2 * D * (Y - e)) ≤ η * (3 / 2 * D * P) := mul_le_mul_of_nonneg_left hrlow hη.le
  have h2 : (3 / 2 * D) * (2 * (1 + 2 * e)) < (3 / 2 * D) * (η * (Y - e)) :=
    mul_lt_mul_of_pos_left hB (by positivity)
  have hs : 2 * (3 / 2 * D * (1 + 2 * e)) < η * (3 / 2 * D * P) := by linarith
  exact logb_sub_lt hP' hr hη hc hs

/-- The common estimate: if $MX \le Y$, $5(1 + 2b) < \eta M$, $0 < \eta \le 1$, $b > 0$, $X \ge 1$, then for $e := bX$,
$4e < \eta(Y - e)$ and $2(1 + 2e) < \eta(Y - e)$ (the role of $(4b + 2)D^{-k} < \eta_{\min}$ in the written proof). -/
theorem edge_margin {b η X Y M : ℝ} (hb : 0 < b) (hη : 0 < η) (hη1 : η ≤ 1)
    (hX : 1 ≤ X) (hMY : M * X ≤ Y) (hM : 5 * (1 + 2 * b) < η * M) :
    4 * (b * X) < η * (Y - b * X) ∧ 2 * (1 + 2 * (b * X)) < η * (Y - b * X) := by
  have hXpos : 0 < X := by linarith
  have hbX : 0 < b * X := mul_pos hb hXpos
  have h1 : η * (M * X) ≤ η * Y := mul_le_mul_of_nonneg_left hMY hη.le
  have h2 : 5 * (1 + 2 * b) * X < η * M * X := mul_lt_mul_of_pos_right hM hXpos
  have h3 : η * (b * X) ≤ b * X := mul_le_of_le_one_left hbX.le hη1
  constructor <;> nlinarith

/-- The body of the proof of (a) in the written proof (real estimates). With $Y := y_k$, $Y' := y_{k+1}$, $X := x + 1$, $M := D^k$: if $MX \le Y$,
$D(Y + 1) \le Y'$, $2Y' + 2 \le 3D(Y + 1)$ (lemma `F28a.win_stmt`), $\lvert Y - \lambda2^m\rvert \le bX$, $\lvert Y' - \lambda'2^{m'}\rvert \le bX$,
$5(1 + 2b) < \eta M$, $\eta \le 1$, then $\log_2(\lambda'/\lambda) + (m' - m)$ lies in $(\log_2D - \eta, \log_2(1.5D) + \eta)$. -/
theorem edge_real {D lam lam' b η X Y Y' M : ℝ} {m m' : ℕ}
    (hD : 1 ≤ D) (hl : 0 < lam) (hl' : 0 < lam') (hb : 0 < b) (hη : 0 < η) (hη1 : η ≤ 1)
    (hX : 1 ≤ X) (hMY : M * X ≤ Y) (hM : 5 * (1 + 2 * b) < η * M)
    (hY' : D * (Y + 1) ≤ Y') (hwin : 2 * Y' + 2 ≤ 3 * D * (Y + 1))
    (hP : |Y - lam * 2 ^ m| ≤ b * X) (hP' : |Y' - lam' * 2 ^ m'| ≤ b * X) :
    Real.logb 2 D - η < Real.logb 2 (lam' / lam) + (((m' : ℤ) - (m : ℤ) : ℤ) : ℝ) ∧
    Real.logb 2 (lam' / lam) + (((m' : ℤ) - (m : ℤ) : ℤ) : ℝ) < Real.logb 2 (3 / 2 * D) + η := by
  have hPpos : 0 < lam * (2 : ℝ) ^ m := by positivity
  have hP'pos : 0 < lam' * (2 : ℝ) ^ m' := by positivity
  have hDpos : 0 < D := by linarith
  have he0 : 0 ≤ b * X := by positivity
  obtain ⟨hPa, hPb⟩ := abs_le.mp hP
  obtain ⟨hP'a, hP'b⟩ := abs_le.mp hP'
  -- Rewriting the logarithms: $\log_2(\lambda'/\lambda) + (m' - m) = \log_2P' - \log_2P$
  have hlogP : Real.logb 2 (lam * (2 : ℝ) ^ m) = Real.logb 2 lam + m := by
    rw [Real.logb_mul hl.ne' (pow_ne_zero _ two_ne_zero), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
  have hlogP' : Real.logb 2 (lam' * (2 : ℝ) ^ m') = Real.logb 2 lam' + m' := by
    rw [Real.logb_mul hl'.ne' (pow_ne_zero _ two_ne_zero), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
  have hid : Real.logb 2 (lam' / lam) + (((m' : ℤ) - (m : ℤ) : ℤ) : ℝ) =
      Real.logb 2 (lam' * (2 : ℝ) ^ m') - Real.logb 2 (lam * (2 : ℝ) ^ m) := by
    rw [hlogP, hlogP', Real.logb_div hl'.ne' hl.ne']
    push_cast
    ring
  rw [hid]
  obtain ⟨hA, hB⟩ := edge_margin hb hη hη1 hX hMY hM
  have hlo := edge_low hD he0 hη hPpos hP'pos (by linarith) (by linarith) hY' hA
  have hhi := edge_high hD he0 hη hPpos hP'pos (by linarith) (by linarith) hwin hB
  rw [Real.logb_mul hDpos.ne' hPpos.ne'] at hlo
  rw [Real.logb_mul (by positivity) hPpos.ne'] at hhi
  constructor <;> linarith

end UDichoA

open UDichoA

/-- A uniform lower bound $\eta_{\min} > 0$ on the distance of non-edge pairs from the window (the first step of the proof of (a) in the written proof). -/
theorem gap_of_not_edge (D : ℕ) (Λ : Finset ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ lam ∈ Λ, ∀ lam' ∈ Λ, ¬ WinEdge D lam lam' → ∀ ℓ : ℤ,
      Real.logb 2 ((lam' : ℝ) / (lam : ℝ)) + ℓ ≤ Real.logb 2 (D : ℝ) - η ∨
      Real.logb 2 ((3 / 2 : ℝ) * (D : ℝ)) + η ≤ Real.logb 2 ((lam' : ℝ) / (lam : ℝ)) + ℓ := by
  obtain ⟨η, hη, hall⟩ := exists_pos_forall (Λ ×ˢ Λ)
    (fun p η => ¬ WinEdge D p.1 p.2 → ∀ ℓ : ℤ,
      Real.logb 2 ((p.2 : ℝ) / (p.1 : ℝ)) + ℓ ≤ Real.logb 2 (D : ℝ) - η ∨
      Real.logb 2 ((3 / 2 : ℝ) * (D : ℝ)) + η ≤ Real.logb 2 ((p.2 : ℝ) / (p.1 : ℝ)) + ℓ)
    (by
      intro p η η' _ hle hq hne ℓ
      rcases hq hne ℓ with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith))
    (by
      intro p _
      by_cases hne : WinEdge D p.1 p.2
      · exact ⟨1, one_pos, fun h => absurd hne h⟩
      · obtain ⟨η, hη, h⟩ := gap_one (Real.logb 2 (D : ℝ)) (Real.logb 2 ((3 / 2 : ℝ) * (D : ℝ)))
          (Real.logb 2 ((p.2 : ℝ) / (p.1 : ℝ))) hne
        exact ⟨η, hη, fun _ => h⟩)
  exact ⟨η, hη, fun lam hl lam' hl' => hall (lam, lam') (Finset.mem_product.mpr ⟨hl, hl'⟩)⟩

/-- Classes of consecutive chain points of large index are joined by an edge (body of the proof of (a) in the written proof; lemma `F28a.win_stmt`, the estimate of $\log_2(1 + w)$). -/
theorem edge_of_consecutive {D : ℕ} (hD : 8 ≤ D) {b : ℝ} (hb : 0 < b) (Λ : Finset ℕ)
    (hΛ : ∀ lam ∈ Λ, lam % 2 = 1) :
    ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ (x k : ℕ) (y : ℕ → ℕ), k0 ≤ k → TransCh.IsChain D x (k + 1) y →
      ∀ lam ∈ Λ, ∀ lam' ∈ Λ, Rab lam b (y k) x → Rab lam' b (y (k + 1)) x → WinEdge D lam lam' := by
  obtain ⟨η0, hη0, hgap⟩ := gap_of_not_edge D Λ
  have hη : 0 < min η0 1 := lt_min hη0 one_pos
  have hη1 : min η0 1 ≤ 1 := min_le_right _ _
  have hηle : min η0 1 ≤ η0 := min_le_left _ _
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (by omega : 1 < D)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (5 * (1 + 2 * b) / min η0 1) hD1
  refine ⟨n + 1, by omega, ?_⟩
  intro x k y hk hy lam hl lam' hl' hR hR'
  by_contra hne
  obtain ⟨m, hm⟩ := hR
  obtain ⟨m', hm'⟩ := hR'
  have hlam : (0 : ℝ) < lam := by
    have := hΛ lam hl
    exact_mod_cast (by omega : 0 < lam)
  have hlam' : (0 : ℝ) < lam' := by
    have := hΛ lam' hl'
    exact_mod_cast (by omega : 0 < lam')
  -- Chain facts: $y_k \ge D^k(x+1)$, $y_{k+1} \ge D(y_k + 1)$, $2y_{k+1} + 2 \le 3D(y_k + 1)$
  have hlow := TransCh.isChain_lower hy k (by omega) (by omega)
  have hFL := hy.2 k (by omega)
  have hwin := TransCh.firstLong_win (by omega) hFL
  obtain ⟨j, hj, hjle, -⟩ := hFL
  rw [← hj] at hjle
  have hlowR : (D : ℝ) ^ k * ((x : ℝ) + 1) ≤ (y k : ℝ) := by exact_mod_cast hlow
  have hjleR : (D : ℝ) * ((y k : ℝ) + 1) ≤ (y (k + 1) : ℝ) := by exact_mod_cast hjle
  have hwinR : 2 * (y (k + 1) : ℝ) + 2 ≤ 3 * (D : ℝ) * ((y k : ℝ) + 1) := by exact_mod_cast hwin
  have hM : 5 * (1 + 2 * b) < min η0 1 * (D : ℝ) ^ k := by
    rw [div_lt_iff₀ hη] at hn
    have : (D : ℝ) ^ n ≤ (D : ℝ) ^ k := pow_le_pow_right₀ hD1.le (by omega)
    nlinarith
  obtain ⟨h1, h2⟩ := edge_real (D := (D : ℝ)) (m := m) (m' := m') hD1.le hlam hlam' hb hη hη1
    (by linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]) hlowR hM hjleR hwinR hm hm'
  rcases hgap lam hl lam' hl' hne ((m' : ℤ) - (m : ℤ)) with h | h
  · linarith
  · linarith

/-- Pigeonhole: a walk with at least $\lvert\Lambda\rvert$ edges contains a cycle. -/
theorem hasCycle_of_walk {D : ℕ} {Λ : Finset ℕ} {r : ℕ} (hr : Λ.card ≤ r) (w : ℕ → ℕ)
    (hw : ∀ i, i ≤ r → w i ∈ Λ) (he : ∀ i, i < r → WinEdge D (w i) (w (i + 1))) : HasCycle D Λ := by
  have hc : Λ.card < (Finset.range (r + 1)).card := by
    rw [Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc (f := w)
    (fun i hi => Finset.mem_coe.mpr (hw i (by
      rw [Finset.coe_range, Set.mem_Iio] at hi
      omega)))
  have key : ∀ i j, i < j → j ≤ r → w i = w j → HasCycle D Λ := by
    intro i j hij hj heq
    refine ⟨j - i, by omega, fun k => w (i + k), ?_, ?_, ?_⟩
    · intro k hk
      exact hw _ (by omega)
    · intro k hk
      exact he (i + k) (by omega)
    · show w (i + (j - i)) = w (i + 0)
      rw [Nat.add_sub_cancel' hij.le, Nat.add_zero]
      exact heq.symm
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h (by omega) heq
  · exact key j i h (by omega) heq.symm

/-- **Theorem `F28b.dicho*` (a), first half**. -/
theorem dichoA : dichoA_stmt := by
  intro Λ hΛ D hD b hb hnc
  obtain ⟨k0, hk0, hedge⟩ := edge_of_consecutive hD hb Λ hΛ
  refine ⟨k0, le_max_left _ _, hk0, ?_⟩
  intro x k y hk hy hall
  have hcls : ∀ j, k ≤ j → j ≤ k + max 1 Λ.card → ∃ lam, lam ∈ Λ ∧ Rab lam b (y j) x := hall
  choose! w hwΛ hwR using hcls
  apply hnc
  refine hasCycle_of_walk (r := max 1 Λ.card) (le_max_right _ _) (fun i => w (k + i)) ?_ ?_
  · intro i hi
    exact hwΛ (k + i) (by omega) (by omega)
  · intro i hi
    have hy' : TransCh.IsChain D x (k + i + 1) y := TransCh.isChain_le_len hy (by omega)
    show WinEdge D (w (k + i)) (w (k + i + 1))
    exact hedge x (k + i) y (by omega) hy' _ (hwΛ _ (by omega) (by omega)) _ (hwΛ _ (by omega) (by omega))
      (hwR _ (by omega) (by omega)) (hwR (k + i + 1) (by omega) (by omega))

/-- **Theorem `F28b.dicho*` (a), second half**. From `dichoA` and `rbBarOne`. -/
theorem dichoABar : dichoABar_stmt := by
  intro R hB Λ hΛ D hD b hb hnc ιG ιH iG iH G E K hG H φ hH X0 hcov
  obtain ⟨k0, hk0⟩ := dichoA Λ hΛ D hD b hb hnc
  exact rbBarOne hB D hD G E K hG H φ hH (RLam Λ b) _ k0 hk0 X0 hcov

end Collatz.Buchi.R3.F28b
