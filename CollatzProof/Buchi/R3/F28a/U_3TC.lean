/-
Implementation of module `U_3TC` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: stages 3 and 4 of the proof of lemma `F28a.chain3T_stmt` in the written proof (counting $\mathcal K_C$). The original orientation of the mirror image `ChainDio.U_3TC`.

Notation (for each $k \in \mathcal K_C$): $\ell_k = \min(n_k, n'_k)$, $A_k = \max(n_k, n'_k) - \ell_k \ge 1$,
$N_k = \sigma_k3^{A_k} + \tau_k$ ($\sigma_k$ is the coefficient of the term with the larger exponent; the `Bool` of `fval` is "$n'_k < n_k$"),
$e_k = 2^{m_k} - \alpha3^{n_k} - \beta3^{n'_k}$. Then $2^{m_k} = 3^{\ell_k}N_k + e_k$ and $3 \nmid N_k$.
Stage 3: for $k < k'$ in the same window (difference less than $\Delta$), with $d := m_{k'} - m_k$ (`dio_gap`), `ChainDio.p23_match`
($\alpha = 1$, $e_1 := -e_k$, $e_2 := -e_{k'}$) gives $N_{k'} = 2^dN_k$, and `p3o_exact` gives $\min(A_k, A_{k'}) \le A^*_\Delta$.
Stage 4: the indices with $A_k > A^*_\Delta$ are at distance at least $\Delta$ apart, so `block_count` gives at most $\lceil t/\Delta\rceil$ of them. For the rest,
$N_k$ is constant for each value of $(A_k, [n'_k < n_k])$ (at most $2\lfloor A^*_\Delta\rfloor$ values), so `F28a.chainDioInh_stmt` ($\gamma = N_k > 0$,
$L = \ell$, $c' = c$) is applied. $N_k > 0$ follows from ($*$) (`hstar`) and $\lvert e_k\rvert \le cx$.
Differences from the written proof: "split into intervals of length $\Delta$, at most one in each" in stage 4 is replaced by `block_count` (the number of indices at mutual distance at least $\Delta$)
(the same bound). The LTE ($\nu_3(2^d - 1)$) of stage 3 and the impossibility of $3^{A'} = 4^d3^A$ are contained in `p3o_exact` of module `U_OCORE`.
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.F28a.U_OCORE
import CollatzProof.Buchi.R3.F28a.U_DIO2A
import CollatzProof.Buchi.R3.F28a.U_DIO2B
import CollatzProof.Buchi.R3.ChainDio.U_P23core
import CollatzProof.Buchi.R3.TransCh.U_Tools
import CollatzProof.Buchi.R3.TransCh.U_ChainB

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a.U3TC

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh
open Collatz.Buchi.R3.F28a

/-- $N = \sigma3^A + \tau$ for the pair $(A, b)$ ($(\sigma, \tau) = (\alpha, \beta)$ if $b$ is true, and $(\beta, \alpha)$ if it is false). -/
def fval (α β : ℤ) (p : ℕ × Bool) : ℤ := if p.2 then α * 3 ^ p.1 + β else β * 3 ^ p.1 + α

/-- $\ell_k = \min(n_k, n'_k)$. -/
def ell (n n' : ℕ → ℕ) (k : ℕ) : ℕ := min (n k) (n' k)

/-- $A_k = \max(n_k, n'_k) - \min(n_k, n'_k)$. -/
def AA (n n' : ℕ → ℕ) (k : ℕ) : ℕ := max (n k) (n' k) - min (n k) (n' k)

/-- The pair $(A_k, [n'_k < n_k])$ of $k$. -/
def pm (n n' : ℕ → ℕ) (k : ℕ) : ℕ × Bool := (AA n n' k, decide (n' k < n k))

/-- $e_k = 2^{m_k} - \alpha3^{n_k} - \beta3^{n'_k}$. -/
def ee (α β : ℤ) (m n n' : ℕ → ℕ) (k : ℕ) : ℤ := 2 ^ m k - α * 3 ^ n k - β * 3 ^ n' k

/-- $A^*_\Delta$. -/
noncomputable def Astar (D : ℕ) (α β : ℤ) (t : ℕ) : ℝ :=
  Real.logb 3 (max |(α : ℝ)| |(β : ℝ)| * (1 + 6 * (2 * (D : ℝ)) ^ ChainDio.Delta t)) + 1 +
    Real.logb 3 (3 + (ChainDio.Delta t : ℝ) * Real.logb 2 (2 * D))

theorem fval_eq (α β : ℤ) (A : ℕ) (bo : Bool) :
    fval α β (A, bo) = (if bo then α else β) * 3 ^ A + (if bo then β else α) := by
  cases bo <;> simp [fval]

theorem pair_of (α β : ℤ) (bo : Bool) :
    ((if bo then α else β) = α ∧ (if bo then β else α) = β) ∨
      ((if bo then α else β) = β ∧ (if bo then β else α) = α) := by
  cases bo <;> simp

/-- $3 \nmid N$ ($A \ge 1$, $3 \nmid \tau$). -/
theorem fval_not_dvd {α β : ℤ} (hα : ¬ (3 : ℤ) ∣ α) (hβ : ¬ (3 : ℤ) ∣ β) {A : ℕ} (hA : 1 ≤ A)
    (bo : Bool) : ¬ (3 : ℤ) ∣ fval α β (A, bo) := by
  have h3 : (3 : ℤ) ∣ 3 ^ A := dvd_pow_self 3 (by omega)
  cases bo
  · simp only [fval, Bool.false_eq_true, ite_false]
    intro h
    exact hα ((dvd_add_right (h3.mul_left β)).mp h)
  · simp only [fval, ite_true]
    intro h
    exact hβ ((dvd_add_right (h3.mul_left α)).mp h)

/-- An integer prime to 3 is nonzero. -/
theorem ne_zero_of_not_dvd {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) : z ≠ 0 := by
  rintro rfl
  exact hz (dvd_zero 3)

/-- $3^{\ell}N = \alpha3^n + \beta3^{n'}$ ($n \ne n'$). -/
theorem split_eq (α β : ℤ) (n n' : ℕ → ℕ) (k : ℕ) (hne : n k ≠ n' k) :
    (3 : ℤ) ^ ell n n' k * fval α β (pm n n' k) = α * 3 ^ n k + β * 3 ^ n' k := by
  simp only [ell, pm, AA]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h1 : ¬ n' k < n k := by omega
    rw [min_eq_left h.le, max_eq_right h.le, fval_eq]
    simp only [h1, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨d, hd⟩ : ∃ d, n' k = n k + d := ⟨n' k - n k, by omega⟩
    rw [hd, Nat.add_sub_cancel_left, pow_add]; ring
  · rw [min_eq_right h.le, max_eq_left h.le, fval_eq]
    simp only [h, decide_true, ite_true]
    obtain ⟨d, hd⟩ : ∃ d, n k = n' k + d := ⟨n k - n' k, by omega⟩
    rw [hd, Nat.add_sub_cancel_left, pow_add]; ring

/-- $2^{m_k} = 3^{\ell_k}N_k + e_k$. -/
theorem decomp (α β : ℤ) (m n n' : ℕ → ℕ) (k : ℕ) (hne : n k ≠ n' k) :
    (2 : ℤ) ^ m k = 3 ^ ell n n' k * fval α β (pm n n' k) + ee α β m n n' k := by
  rw [split_eq α β n n' k hne, ee]; ring

theorem natCast_le_logb_of_three_pow_le {Am : ℕ} {X : ℝ} (h : (3 : ℝ) ^ Am ≤ X) :
    (Am : ℝ) ≤ Real.logb 3 X := by
  have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (by positivity) h
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this

/-- If $2^d \le 6(2D)^\Delta$, then $d \le 3 + \Delta\log_2(2D)$. -/
theorem d_le {D Δ d : ℕ} (hD : 1 ≤ D) (h : (2 : ℝ) ^ d ≤ 6 * (2 * (D : ℝ)) ^ Δ) :
    (d : ℝ) ≤ 3 + (Δ : ℝ) * Real.logb 2 (2 * D) := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hpos : (0 : ℝ) < (2 * (D : ℝ)) ^ Δ := by positivity
  have h8 : (2 : ℝ) ^ d ≤ 2 ^ 3 * (2 * (D : ℝ)) ^ Δ := by nlinarith
  have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h8
  rw [Real.logb_mul (by positivity) hpos.ne', Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at this
  push_cast at this
  linarith

theorem mu_cast (α β : ℤ) :
    ((max α.natAbs β.natAbs : ℕ) : ℝ) = max |(α : ℝ)| |(β : ℝ)| := by
  rw [Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

/-- The two parts of $A^*_\Delta$ are nonnegative. -/
theorem astar_parts {D : ℕ} {α β : ℤ} (hD : 1 ≤ D) (hα : ¬ (3 : ℤ) ∣ α) (t : ℕ) :
    0 ≤ Real.logb 3 (max |(α : ℝ)| |(β : ℝ)| * (1 + 6 * (2 * (D : ℝ)) ^ ChainDio.Delta t)) ∧
      0 ≤ 1 + Real.logb 3 (3 + (ChainDio.Delta t : ℝ) * Real.logb 2 (2 * D)) := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hα1 : (1 : ℝ) ≤ |(α : ℝ)| := by
    rw [← Int.cast_abs]
    have : (1 : ℤ) ≤ |α| := Int.one_le_abs (ne_zero_of_not_dvd hα)
    exact_mod_cast this
  have hμ1 : (1 : ℝ) ≤ max |(α : ℝ)| |(β : ℝ)| := hα1.trans (le_max_left _ _)
  have hpow : (0 : ℝ) ≤ (2 * (D : ℝ)) ^ ChainDio.Delta t := by positivity
  have hl2 : 0 ≤ Real.logb 2 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  have hΔ0 : (0 : ℝ) ≤ (ChainDio.Delta t : ℝ) := Nat.cast_nonneg _
  refine ⟨Real.logb_nonneg (by norm_num) ?_, ?_⟩
  · nlinarith
  · have : 0 ≤ Real.logb 3 (3 + (ChainDio.Delta t : ℝ) * Real.logb 2 (2 * D)) :=
      Real.logb_nonneg (by norm_num) (by nlinarith)
    linarith

/-- Stage 3 (two indices in the same window): $\min(A_k, A_{k'}) \le A^*_\Delta$. -/
theorem step3 {D a : ℕ} {b c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a)
    (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2) (hc : 0 < c) (hα : ¬ (3 : ℤ) ∣ α) (hβ : ¬ (3 : ℤ) ∣ β)
    {x t : ℕ} {y : ℕ → ℕ} (hch : IsChain D x t y) (m n n' : ℕ → ℕ)
    {k k' : ℕ} (hk1 : 1 ≤ k) (hkk : k < k') (hk't : k' ≤ t) (hgap : k' - k < ChainDio.Delta t)
    (hw1 : |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m k - α * (3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k| ≤ c * x)
    (hw2 : |(y k' : ℝ) - a * (2 : ℝ) ^ m k'| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m k' - α * (3 : ℝ) ^ n k' - β * (3 : ℝ) ^ n' k'| ≤ c * x)
    (hne1 : n k ≠ n' k) (hne2 : n k' ≠ n' k')
    (hbig1 : c * (6 * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1) * x < (3 : ℝ) ^ min (n k) (n' k))
    (hbig2 : c * (6 * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1) * x < (3 : ℝ) ^ min (n k') (n' k')) :
    ((min (AA n n' k) (AA n n' k') : ℕ) : ℝ) ≤ Astar D α β t := by
  have hD1 : 1 ≤ D := by omega
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  obtain ⟨hmlt, h2pow⟩ := dio_gap hD ha hb0 hb hch hk1 hkk hk't hw1.1 hw2.1
  set d := m k' - m k with hddef
  have hd1 : 1 ≤ d := by omega
  have hmk' : m k' = m k + d := by omega
  have h2D : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have h2Δ : (2 : ℝ) ^ d ≤ 6 * (2 * (D : ℝ)) ^ ChainDio.Delta t := by
    exact h2pow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2D (by omega)) (by norm_num))
  -- comparing the errors: $\lvert2^d e_k - e_{k'}\rvert \le (2^d + 1)cx \le M x < 3^{\min(\ell_k, \ell_{k'})}$.
  have he1 : |((ee α β m n n' k : ℤ) : ℝ)| ≤ c * x := by
    simp only [ee]; push_cast; exact hw1.2
  have he2 : |((ee α β m n n' k' : ℤ) : ℝ)| ≤ c * x := by
    simp only [ee]; push_cast; exact hw2.2
  have h2d0 : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
  have hR0 : |(2 : ℝ) ^ d * (ee α β m n n' k : ℝ) - (ee α β m n n' k' : ℝ)| ≤
      c * (6 * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1) * x := by
    calc |(2 : ℝ) ^ d * (ee α β m n n' k : ℝ) - (ee α β m n n' k' : ℝ)|
        ≤ |(2 : ℝ) ^ d * (ee α β m n n' k : ℝ)| + |(ee α β m n n' k' : ℝ)| := abs_sub _ _
      _ = (2 : ℝ) ^ d * |(ee α β m n n' k : ℝ)| + |(ee α β m n n' k' : ℝ)| := by
          rw [abs_mul, abs_of_nonneg h2d0]
      _ ≤ (2 : ℝ) ^ d * (c * x) + c * x := by gcongr
      _ ≤ (6 * (2 * (D : ℝ)) ^ ChainDio.Delta t) * (c * x) + c * x := by gcongr
      _ = c * (6 * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1) * x := by ring
  have hR : |(2 : ℝ) ^ d * (ee α β m n n' k : ℝ) - (ee α β m n n' k' : ℝ)| <
      (3 : ℝ) ^ min (ell n n' k) (ell n n' k') := by
    simp only [ell]
    rcases le_total (min (n k) (n' k)) (min (n k') (n' k')) with h | h
    · rw [min_eq_left h]; exact hR0.trans_lt hbig1
    · rw [min_eq_right h]; exact hR0.trans_lt hbig2
  have hZ : |(2 : ℤ) ^ d * ee α β m n n' k - ee α β m n n' k'| <
      3 ^ min (ell n n' k) (ell n n' k') := by
    exact_mod_cast hR
  -- exact agreement (`p23_match` of `ChainDio`, $\alpha = 1$, $e_1 = -e_k$, $e_2 = -e_{k'}$).
  have hdec1 := decomp α β m n n' k hne1
  have hdec2 : (2 : ℤ) ^ (m k + d) =
      3 ^ ell n n' k' * fval α β (pm n n' k') + ee α β m n n' k' := by
    rw [← hmk']; exact decomp α β m n n' k' hne2
  have h1 : (1 : ℤ) * 2 ^ m k = 3 ^ ell n n' k * fval α β (pm n n' k) - (-ee α β m n n' k) := by
    linear_combination hdec1
  have h2 : (1 : ℤ) * 2 ^ (m k + d) =
      3 ^ ell n n' k' * fval α β (pm n n' k') - (-ee α β m n n' k') := by
    linear_combination hdec2
  have hbd : |2 ^ d * (-ee α β m n n' k) - (-ee α β m n n' k')| <
      3 ^ min (ell n n' k) (ell n n' k') := by
    have : (2 : ℤ) ^ d * (-ee α β m n n' k) - (-ee α β m n n' k') =
        -((2 : ℤ) ^ d * ee α β m n n' k - ee α β m n n' k') := by ring
    rw [this, abs_neg]; exact hZ
  have hA1 : 1 ≤ AA n n' k := by simp only [AA]; omega
  have hA2 : 1 ≤ AA n n' k' := by simp only [AA]; omega
  have hnd1 : ¬ (3 : ℤ) ∣ fval α β (pm n n' k) := fval_not_dvd hα hβ hA1 _
  have hnd2 : ¬ (3 : ℤ) ∣ fval α β (pm n n' k') := fval_not_dvd hα hβ hA2 _
  obtain ⟨-, -, hNN⟩ := ChainDio.p23_match hnd1 hnd2 h1 h2 hbd
  -- the claim of stage 3 (`p3o_exact`).
  have heq := hNN
  simp only [pm] at heq
  rw [fval_eq, fval_eq] at heq
  have hμα : |α| ≤ ((max α.natAbs β.natAbs : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast le_max_left _ _
  have hμβ : |β| ≤ ((max α.natAbs β.natAbs : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast le_max_right _ _
  obtain ⟨hP1, hP2⟩ := astar_parts (β := β) hD1 hα t
  have hex := p3o_exact (pair_of α β _) (pair_of α β _) hα hβ hμα hμβ hd1 heq
  unfold Astar
  rcases hex with h | h
  · -- $3^{A_{\min}} \le 3d$, $d \le 3 + \Delta\log_2(2D)$.
    have hdW := d_le hD1 h2Δ
    have hW1 : (1 : ℝ) ≤ 3 + (ChainDio.Delta t : ℝ) * Real.logb 2 (2 * D) := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (ChainDio.Delta t))
        (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h2D)
      linarith
    have h2 : (3 : ℝ) ^ min (AA n n' k) (AA n n' k') ≤
        3 * (3 + (ChainDio.Delta t : ℝ) * Real.logb 2 (2 * D)) := by
      have : (3 : ℝ) ^ min (AA n n' k) (AA n n' k') ≤ 3 * (d : ℝ) := by exact_mod_cast h
      linarith
    have h3 := natCast_le_logb_of_three_pow_le h2
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at h3
    linarith
  · -- $3^{A_{\min}} \le \mu(1 + 2^d) \le \mu(1 + 6(2D)^\Delta)$.
    have h2 : (3 : ℝ) ^ min (AA n n' k) (AA n n' k') ≤
        max |(α : ℝ)| |(β : ℝ)| * (1 + 6 * (2 * (D : ℝ)) ^ ChainDio.Delta t) := by
      have h' : (3 : ℝ) ^ min (AA n n' k) (AA n n' k') ≤
          ((max α.natAbs β.natAbs : ℕ) : ℝ) * (1 + 2 ^ d) := by exact_mod_cast h
      rw [mu_cast] at h'
      refine h'.trans ?_
      gcongr
    have h3 := natCast_le_logb_of_three_pow_le h2
    linarith

end Collatz.Buchi.R3.F28a.U3TC

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

/-- Stages 3 and 4: the number of elements of $\mathcal K_C$ ($n_k \ne n'_k$, $3^{\min(n_k, n'_k)} > M_\Delta x$) is at most
$\lceil t/\Delta\rceil + 2A^*_\Delta(1 + \max(0, g(t; a, c)))$. `hstar` is ($*$) of stage 0. -/
theorem p3o_KC_count (hM : MatveevCor23Hyp) {D a : ℕ} {b c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a)
    (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2) (hc : 0 < c) (hα : ¬ (3 : ℤ) ∣ α) (hβ : ¬ (3 : ℤ) ∣ β)
    {x t : ℕ} {y : ℕ → ℕ} (ht : 1 ≤ t) (hch : IsChain D x t y) (Kc : Finset ℕ)
    (hK : Kc ⊆ Finset.Icc 1 t) (m n n' : ℕ → ℕ)
    (hwit : ∀ k ∈ Kc, |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m k - α * (3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k| ≤ c * x)
    (hne : ∀ k ∈ Kc, n k ≠ n' k)
    (hbig : ∀ k ∈ Kc, c * (6 * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1) * x < (3 : ℝ) ^ min (n k) (n' k))
    (hstar : ∀ k ∈ Kc, (c + max |(α : ℝ)| |(β : ℝ)| * (c * (6 * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1))) *
      (x + 1) < (2 : ℝ) ^ m k) :
    (Kc.card : ℝ) ≤ (⌈(t : ℝ) / (ChainDio.Delta t : ℝ)⌉₊ : ℝ) +
      2 * (Real.logb 3 (max |(α : ℝ)| |(β : ℝ)| * (1 + 6 * (2 * (D : ℝ)) ^ ChainDio.Delta t)) + 1 +
        Real.logb 3 (3 + (ChainDio.Delta t : ℝ) * Real.logb 2 (2 * D))) * (1 + max 0 (gO D t a c)) := by
  classical
  have hD1 : 1 ≤ D := by omega
  have hΔ1 : 1 ≤ ChainDio.Delta t := by
    unfold ChainDio.Delta
    have : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr (by exact_mod_cast ht)
    exact Nat.ceil_pos.mpr this
  obtain ⟨hP1, hP2⟩ := U3TC.astar_parts (β := β) hD1 hα t
  have hA0 : 0 ≤ U3TC.Astar D α β t := by unfold U3TC.Astar; linarith
  -- $e_k$ and $N_k > 0$.
  have hee : ∀ k ∈ Kc, |((U3TC.ee α β m n n' k : ℤ) : ℝ)| ≤ c * x := by
    intro k hk; simp only [U3TC.ee]; push_cast; exact (hwit k hk).2
  have hdecR : ∀ k ∈ Kc, (2 : ℝ) ^ m k = (3 : ℝ) ^ U3TC.ell n n' k *
      (U3TC.fval α β (U3TC.pm n n' k) : ℝ) + (U3TC.ee α β m n n' k : ℝ) := by
    intro k hk
    have := U3TC.decomp α β m n n' k (hne k hk)
    exact_mod_cast this
  have hNpos : ∀ k ∈ Kc, (0 : ℝ) < (U3TC.fval α β (U3TC.pm n n' k) : ℝ) := by
    intro k hk
    have hμ : (0 : ℝ) ≤ max |(α : ℝ)| |(β : ℝ)| := (abs_nonneg _).trans (le_max_left _ _)
    have hM0 : (0 : ℝ) ≤ c * (6 * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1) := by positivity
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
    have h1 : c * x ≤ (c + max |(α : ℝ)| |(β : ℝ)| *
        (c * (6 * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1))) * (x + 1) := by
      nlinarith [mul_nonneg hμ hM0]
    have h2 := hstar k hk
    have h3 := (abs_le.mp (hee k hk)).2
    have h4 := hdecR k hk
    have h5 : (0 : ℝ) < (3 : ℝ) ^ U3TC.ell n n' k := by positivity
    by_contra hneg
    push Not at hneg
    have : (3 : ℝ) ^ U3TC.ell n n' k * (U3TC.fval α β (U3TC.pm n n' k) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h5.le hneg
    linarith
  -- stage 4: the indices with $A_k > A^*_\Delta$, and the rest.
  set P := Kc.filter (fun k => U3TC.Astar D α β t < (U3TC.AA n n' k : ℝ)) with hPdef
  set Q := Kc.filter (fun k => ¬ U3TC.Astar D α β t < (U3TC.AA n n' k : ℝ)) with hQdef
  have hsplit : P.card + Q.card = Kc.card := Finset.card_filter_add_card_filter_not _
  have hPK : P ⊆ Kc := Finset.filter_subset _ _
  have hQK : Q ⊆ Kc := Finset.filter_subset _ _
  have hPcard : P.card ≤ ⌈(t : ℝ) / (ChainDio.Delta t : ℝ)⌉₊ := by
    refine block_count t (ChainDio.Delta t) hΔ1 P (hPK.trans hK) ?_
    intro k hk k' hk' hkk
    by_contra hlt
    push Not at hlt
    have hkK := hPK hk
    have hk'K := hPK hk'
    have hk1 := (Finset.mem_Icc.mp (hK hkK)).1
    have hk't := (Finset.mem_Icc.mp (hK hk'K)).2
    have h3 := U3TC.step3 hD ha hb0 hb hc hα hβ hch m n n' hk1 hkk hk't hlt (hwit k hkK)
      (hwit k' hk'K) (hne k hkK) (hne k' hk'K) (hbig k hkK) (hbig k' hk'K)
    have hgk := (Finset.mem_filter.mp hk).2
    have hgk' := (Finset.mem_filter.mp hk').2
    rcases le_total (U3TC.AA n n' k) (U3TC.AA n n' k') with h | h
    · rw [min_eq_left h] at h3; linarith
    · rw [min_eq_right h] at h3; linarith
  -- the rest: `F28a.chainDioInh_stmt` for each pair $(A_k, [n'_k < n_k])$.
  set F := ⌊U3TC.Astar D α β t⌋₊ with hFdef
  have himg : Q.image (U3TC.pm n n') ⊆ Finset.Icc 1 F ×ˢ (Finset.univ : Finset Bool) := by
    intro p hp
    obtain ⟨k, hkQ, rfl⟩ := Finset.mem_image.mp hp
    have hkK := hQK hkQ
    have hle : (U3TC.AA n n' k : ℝ) ≤ U3TC.Astar D α β t := not_lt.mp (Finset.mem_filter.mp hkQ).2
    have hA1 : 1 ≤ U3TC.AA n n' k := by
      have := hne k hkK; simp only [U3TC.AA]; omega
    simp only [U3TC.pm, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
    exact ⟨hA1, Nat.le_floor hle⟩
  have hcardimg : (Q.image (U3TC.pm n n')).card ≤ F * 2 := by
    refine (Finset.card_le_card himg).trans ?_
    simp [Finset.card_product]
  have hfib : ∀ p ∈ Q.image (U3TC.pm n n'),
      ((Q.filter (fun k => U3TC.pm n n' k = p)).card : ℝ) ≤ 1 + max 0 (gO D t a c) := by
    intro p hp
    obtain ⟨k0, hk0, hk0p⟩ := Finset.mem_image.mp hp
    have hγ : (0 : ℝ) < (U3TC.fval α β p : ℝ) := by rw [← hk0p]; exact hNpos k0 (hQK hk0)
    have hKs : Q.filter (fun k => U3TC.pm n n' k = p) ⊆ Finset.Icc 1 t :=
      ((Finset.filter_subset _ _).trans hQK).trans hK
    have hw : ∀ k ∈ Q.filter (fun k => U3TC.pm n n' k = p),
        |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
          |(2 : ℝ) ^ m k - (U3TC.fval α β p : ℝ) * (3 : ℝ) ^ U3TC.ell n n' k| ≤ c * x := by
      intro k hk
      obtain ⟨hkQ, hkp⟩ := Finset.mem_filter.mp hk
      have hkK := hQK hkQ
      refine ⟨(hwit k hkK).1, ?_⟩
      have h1 := hdecR k hkK
      rw [hkp] at h1
      have h2 : (2 : ℝ) ^ m k - (U3TC.fval α β p : ℝ) * (3 : ℝ) ^ U3TC.ell n n' k =
          (U3TC.ee α β m n n' k : ℝ) := by rw [h1]; ring
      rw [h2]; exact hee k hkK
    exact (chainDioInh_thm hM D a b (U3TC.fval α β p) c hD ha hb0 hb hγ hc x t y ht hch
      (Q.filter (fun k => U3TC.pm n n' k = p)) m (U3TC.ell n n') hKs hw).2
  have hQcard : (Q.card : ℝ) ≤ ((Q.image (U3TC.pm n n')).card : ℝ) * (1 + max 0 (gO D t a c)) := by
    rw [Finset.card_eq_sum_card_image (U3TC.pm n n') Q, Nat.cast_sum]
    calc ∑ p ∈ Q.image (U3TC.pm n n'), ((Q.filter (fun k => U3TC.pm n n' k = p)).card : ℝ)
        ≤ ∑ _p ∈ Q.image (U3TC.pm n n'), (1 + max 0 (gO D t a c)) := Finset.sum_le_sum hfib
      _ = ((Q.image (U3TC.pm n n')).card : ℝ) * (1 + max 0 (gO D t a c)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hF : (F : ℝ) ≤ U3TC.Astar D α β t := Nat.floor_le hA0
  have hg1 : (0 : ℝ) ≤ 1 + max 0 (gO D t a c) := by
    have := le_max_left (0 : ℝ) (gO D t a c); linarith
  have hQ2 : (Q.card : ℝ) ≤ 2 * U3TC.Astar D α β t * (1 + max 0 (gO D t a c)) := by
    refine hQcard.trans ?_
    have hc2 : ((Q.image (U3TC.pm n n')).card : ℝ) ≤ 2 * U3TC.Astar D α β t := by
      have : ((Q.image (U3TC.pm n n')).card : ℝ) ≤ (F : ℝ) * 2 := by exact_mod_cast hcardimg
      linarith
    exact mul_le_mul_of_nonneg_right hc2 hg1
  have hPR : (P.card : ℝ) ≤ (⌈(t : ℝ) / (ChainDio.Delta t : ℝ)⌉₊ : ℝ) := by exact_mod_cast hPcard
  rw [← hsplit, Nat.cast_add]
  have : 2 * U3TC.Astar D α β t * (1 + max 0 (gO D t a c)) =
      2 * (Real.logb 3 (max |(α : ℝ)| |(β : ℝ)| * (1 + 6 * (2 * (D : ℝ)) ^ ChainDio.Delta t)) + 1 +
        Real.logb 3 (3 + (ChainDio.Delta t : ℝ) * Real.logb 2 (2 * D))) *
          (1 + max 0 (gO D t a c)) := rfl
  linarith

end Collatz.Buchi.R3.F28a
