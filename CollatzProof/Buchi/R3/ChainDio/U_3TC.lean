/-
Implementation of module `U_3TC` of the mirror lemmas (`ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P`).
Written proof: steps 3 and 4 of the proof of Lemma `ChainDio.chain3TP`.

Notation (for each $k \in \mathcal K_C$): $\ell_k = \min(m_k, m'_k)$, $A_k = \max(m_k, m'_k) - \ell_k \ge 1$,
$N_k = \sigma_k2^{A_k} + \tau_k$ ($\sigma_k$ is the coefficient of the term with the larger exponent; the `Bool` of `fval` is "$m'_k < m_k$"),
$e_k = 3^{n_k} - \alpha2^{m_k} - \beta2^{m'_k}$. $3^{n_k} = 2^{\ell_k}N_k + e_k$, and $N_k$ is odd.
Step 3: for $k < k'$ in the same window (difference less than $\Delta$), `p3_match` and `p3_exact` give $\min(A_k, A_{k'}) \le A'^*_\Delta$.
Step 4: the indices with $A_k > A'^*_\Delta$ are at least $\Delta$ apart, so `block_count` gives at most $\lceil t/\Delta\rceil$ of them. For the rest,
$N_k$ is constant for each value of $(A_k, [m'_k < m_k])$ (at most $2\lfloor A'^*_\Delta\rfloor$ values), so `ChainDio.chainDioInhP` ($\gamma = N_k > 0$,
$L = \ell$, $c' = c$) applies.
Difference from the written proof: step 4's "split into intervals of length $\Delta$, at most one in each interval" is replaced by `block_count`
(the number of indices pairwise at least $\Delta$ apart) (the same bound).
-/
import CollatzProof.Buchi.R3.ChainDio.Statements
import CollatzProof.Buchi.R3.ChainDio.U_P3core
import CollatzProof.Buchi.R3.TransCh.U_Tools
import CollatzProof.Buchi.R3.ChainDio.U_DioC

set_option autoImplicit false

namespace Collatz.Buchi.R3.ChainDio.U3TC

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh
open Collatz.Buchi.R3.ChainDio

/-- $N = \sigma2^A + \tau$ for the pair $(A, b)$ ($(\sigma, \tau) = (\alpha, \beta)$ if $b$ is true, $(\beta, \alpha)$ if false). -/
def fval (α β : ℤ) (p : ℕ × Bool) : ℤ := if p.2 then α * 2 ^ p.1 + β else β * 2 ^ p.1 + α

/-- $\ell_k = \min(m_k, m'_k)$. -/
def ell (m m' : ℕ → ℕ) (k : ℕ) : ℕ := min (m k) (m' k)

/-- $A_k = \max(m_k, m'_k) - \min(m_k, m'_k)$. -/
def AA (m m' : ℕ → ℕ) (k : ℕ) : ℕ := max (m k) (m' k) - min (m k) (m' k)

/-- The pair $(A_k, [m'_k < m_k])$ of $k$. -/
def pm (m m' : ℕ → ℕ) (k : ℕ) : ℕ × Bool := (AA m m' k, decide (m' k < m k))

/-- $e_k = 3^{n_k} - \alpha2^{m_k} - \beta2^{m'_k}$. -/
def ee (α β : ℤ) (n m m' : ℕ → ℕ) (k : ℕ) : ℤ := 3 ^ n k - α * 2 ^ m k - β * 2 ^ m' k

/-- $A'^*_\Delta$. -/
noncomputable def Astar (D : ℕ) (α β : ℤ) (t : ℕ) : ℝ :=
  Real.logb 2 (max |(α : ℝ)| |(β : ℝ)| * (1 + 6 * (2 * (D : ℝ)) ^ Delta t)) + 2 +
    Real.logb 2 (2 + (Delta t : ℝ) * Real.logb 3 (2 * D))

/-- An odd integer is nonzero (the same as the auxiliary lemma in `U_P3core`, copied here). -/
theorem odd_ne_zero {z : ℤ} (hz : Odd z) : z ≠ 0 := by
  have := Int.odd_iff.mp hz
  omega

theorem fval_eq (α β : ℤ) (A : ℕ) (bo : Bool) :
    fval α β (A, bo) = (if bo then α else β) * 2 ^ A + (if bo then β else α) := by
  cases bo <;> simp [fval]

theorem pair_of (α β : ℤ) (bo : Bool) :
    ((if bo then α else β) = α ∧ (if bo then β else α) = β) ∨
      ((if bo then α else β) = β ∧ (if bo then β else α) = α) := by
  cases bo <;> simp

theorem fval_odd {α β : ℤ} (hα : Odd α) (hβ : Odd β) {A : ℕ} (hA : 1 ≤ A) (bo : Bool) :
    Odd (fval α β (A, bo)) := by
  have h2 : Even ((2 : ℤ) ^ A) := (even_two).pow_of_ne_zero (by omega)
  cases bo
  · simpa [fval] using (h2.mul_left β).add_odd hα
  · simpa [fval] using (h2.mul_left α).add_odd hβ

/-- $2^{\ell}N = \alpha2^m + \beta2^{m'}$ ($m \ne m'$). -/
theorem split_eq (α β : ℤ) (m m' : ℕ → ℕ) (k : ℕ) (hne : m k ≠ m' k) :
    (2 : ℤ) ^ ell m m' k * fval α β (pm m m' k) = α * 2 ^ m k + β * 2 ^ m' k := by
  simp only [ell, pm, AA]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h1 : ¬ m' k < m k := by omega
    rw [min_eq_left h.le, max_eq_right h.le, fval_eq]
    simp only [h1, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨d, hd⟩ : ∃ d, m' k = m k + d := ⟨m' k - m k, by omega⟩
    rw [hd, Nat.add_sub_cancel_left, pow_add]; ring
  · rw [min_eq_right h.le, max_eq_left h.le, fval_eq]
    simp only [h, decide_true, ite_true]
    obtain ⟨d, hd⟩ : ∃ d, m k = m' k + d := ⟨m k - m' k, by omega⟩
    rw [hd, Nat.add_sub_cancel_left, pow_add]; ring

/-- $3^{n_k} = 2^{\ell_k}N_k + e_k$. -/
theorem decomp (α β : ℤ) (n m m' : ℕ → ℕ) (k : ℕ) (hne : m k ≠ m' k) :
    (3 : ℤ) ^ n k = 2 ^ ell m m' k * fval α β (pm m m' k) + ee α β n m m' k := by
  rw [split_eq α β m m' k hne, ee]; ring

theorem natCast_le_logb_of_two_pow_le {Am : ℕ} {X : ℝ} (h : (2 : ℝ) ^ Am ≤ X) :
    (Am : ℝ) ≤ Real.logb 2 X := by
  have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this

/-- If $3^\varsigma \le 6(2D)^\Delta$, then $\varsigma \le 2 + \Delta\log_3(2D)$. -/
theorem vs_le {D Δ s : ℕ} (hD : 1 ≤ D) (h : (3 : ℝ) ^ s ≤ 6 * (2 * (D : ℝ)) ^ Δ) :
    (s : ℝ) ≤ 2 + (Δ : ℝ) * Real.logb 3 (2 * D) := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hpos : (0 : ℝ) < (2 * (D : ℝ)) ^ Δ := by positivity
  have h9 : (3 : ℝ) ^ s ≤ 3 ^ 2 * (2 * (D : ℝ)) ^ Δ := by nlinarith
  have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (by positivity) h9
  rw [Real.logb_mul (by positivity) hpos.ne', Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at this
  push_cast at this
  linarith

theorem mu_cast (α β : ℤ) :
    ((max α.natAbs β.natAbs : ℕ) : ℝ) = max |(α : ℝ)| |(β : ℝ)| := by
  rw [Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

/-- $A'^*_\Delta \ge 0$, and lower bounds for its two parts. -/
theorem astar_parts {D : ℕ} {α β : ℤ} (hD : 1 ≤ D) (hα : Odd α) (t : ℕ) :
    0 ≤ Real.logb 2 (max |(α : ℝ)| |(β : ℝ)| * (1 + 6 * (2 * (D : ℝ)) ^ Delta t)) ∧
      0 ≤ 2 + Real.logb 2 (2 + (Delta t : ℝ) * Real.logb 3 (2 * D)) := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hα1 : (1 : ℝ) ≤ |(α : ℝ)| := by
    rw [← Int.cast_abs]
    have : (1 : ℤ) ≤ |α| := Int.one_le_abs (odd_ne_zero hα)
    exact_mod_cast this
  have hμ1 : (1 : ℝ) ≤ max |(α : ℝ)| |(β : ℝ)| := hα1.trans (le_max_left _ _)
  have hpow : (0 : ℝ) ≤ (2 * (D : ℝ)) ^ Delta t := by positivity
  have hl3 : 0 ≤ Real.logb 3 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  have hΔ0 : (0 : ℝ) ≤ (Delta t : ℝ) := Nat.cast_nonneg _
  refine ⟨Real.logb_nonneg (by norm_num) ?_, ?_⟩
  · nlinarith
  · have : 0 ≤ Real.logb 2 (2 + (Delta t : ℝ) * Real.logb 3 (2 * D)) :=
      Real.logb_nonneg (by norm_num) (by nlinarith)
    linarith

/-- Step 3 (two indices in the same window): $\min(A_k, A_{k'}) \le A'^*_\Delta$. -/
theorem step3 {D a : ℕ} {b c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a)
    (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2) (hc : 0 < c) (hα : Odd α) (hβ : Odd β)
    {x t : ℕ} {y : ℕ → ℕ} (hch : IsChain D x t y) (n m m' : ℕ → ℕ)
    {k k' : ℕ} (hk1 : 1 ≤ k) (hkk : k < k') (hk't : k' ≤ t) (hgap : k' - k < Delta t)
    (hw1 : |(y k : ℝ) - a * (3 : ℝ) ^ n k| ≤ b * (x + 1) ∧
      |(3 : ℝ) ^ n k - α * (2 : ℝ) ^ m k - β * (2 : ℝ) ^ m' k| ≤ c * x)
    (hw2 : |(y k' : ℝ) - a * (3 : ℝ) ^ n k'| ≤ b * (x + 1) ∧
      |(3 : ℝ) ^ n k' - α * (2 : ℝ) ^ m k' - β * (2 : ℝ) ^ m' k'| ≤ c * x)
    (hne1 : m k ≠ m' k) (hne2 : m k' ≠ m' k')
    (hbig1 : c * (6 * (2 * (D : ℝ)) ^ Delta t + 1) * x < (2 : ℝ) ^ min (m k) (m' k))
    (hbig2 : c * (6 * (2 * (D : ℝ)) ^ Delta t + 1) * x < (2 : ℝ) ^ min (m k') (m' k')) :
    ((min (AA m m' k) (AA m m' k') : ℕ) : ℝ) ≤ Astar D α β t := by
  have hD1 : 1 ≤ D := by omega
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  obtain ⟨hnlt, h3pow⟩ := dioP_gap hD ha hb0 hb hch hk1 hkk hk't hw1.1 hw2.1
  set s := n k' - n k with hsdef
  have hs1 : 1 ≤ s := by omega
  have hnk' : n k' = n k + s := by omega
  have h2D : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have h3Δ : (3 : ℝ) ^ s ≤ 6 * (2 * (D : ℝ)) ^ Delta t := by
    exact h3pow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2D (by omega)) (by norm_num))
  -- Comparing the errors: $\lvert3^s e_k - e_{k'}\rvert \le (3^s + 1)cx \le M x < 2^{\min(\ell_k, \ell_{k'})}$.
  have he1 : |((ee α β n m m' k : ℤ) : ℝ)| ≤ c * x := by
    simp only [ee]; push_cast; exact hw1.2
  have he2 : |((ee α β n m m' k' : ℤ) : ℝ)| ≤ c * x := by
    simp only [ee]; push_cast; exact hw2.2
  have hcx : (0 : ℝ) ≤ c * x := by positivity
  have h3s0 : (0 : ℝ) ≤ (3 : ℝ) ^ s := by positivity
  have hR0 : |(3 : ℝ) ^ s * (ee α β n m m' k : ℝ) - (ee α β n m m' k' : ℝ)| ≤
      c * (6 * (2 * (D : ℝ)) ^ Delta t + 1) * x := by
    calc |(3 : ℝ) ^ s * (ee α β n m m' k : ℝ) - (ee α β n m m' k' : ℝ)|
        ≤ |(3 : ℝ) ^ s * (ee α β n m m' k : ℝ)| + |(ee α β n m m' k' : ℝ)| := abs_sub _ _
      _ = (3 : ℝ) ^ s * |(ee α β n m m' k : ℝ)| + |(ee α β n m m' k' : ℝ)| := by
          rw [abs_mul, abs_of_nonneg h3s0]
      _ ≤ (3 : ℝ) ^ s * (c * x) + c * x := by gcongr
      _ ≤ (6 * (2 * (D : ℝ)) ^ Delta t) * (c * x) + c * x := by gcongr
      _ = c * (6 * (2 * (D : ℝ)) ^ Delta t + 1) * x := by ring
  have hR : |(3 : ℝ) ^ s * (ee α β n m m' k : ℝ) - (ee α β n m m' k' : ℝ)| <
      (2 : ℝ) ^ min (ell m m' k) (ell m m' k') := by
    simp only [ell]
    rcases le_total (min (m k) (m' k)) (min (m k') (m' k')) with h | h
    · rw [min_eq_left h]; exact hR0.trans_lt hbig1
    · rw [min_eq_right h]; exact hR0.trans_lt hbig2
  have hZ : |(3 : ℤ) ^ s * ee α β n m m' k - ee α β n m m' k'| <
      2 ^ min (ell m m' k) (ell m m' k') := by
    exact_mod_cast hR
  have hdec1 := decomp α β n m m' k hne1
  have hdec2 : (3 : ℤ) ^ (n k + s) = 2 ^ ell m m' k' * fval α β (pm m m' k') + ee α β n m m' k' := by
    rw [← hnk']; exact decomp α β n m m' k' hne2
  have hA1 : 1 ≤ AA m m' k := by simp only [AA]; omega
  have hA2 : 1 ≤ AA m m' k' := by simp only [AA]; omega
  have hodd1 : Odd (fval α β (pm m m' k)) := fval_odd hα hβ hA1 _
  have hodd2 : Odd (fval α β (pm m m' k')) := fval_odd hα hβ hA2 _
  obtain ⟨-, -, hNN⟩ := p3_match hodd1 hodd2 hdec1 hdec2 hZ
  -- The claim of step 3 (`p3_exact`).
  have heq := hNN
  simp only [pm] at heq
  rw [fval_eq, fval_eq] at heq
  have hμα : |α| ≤ ((max α.natAbs β.natAbs : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast le_max_left _ _
  have hμβ : |β| ≤ ((max α.natAbs β.natAbs : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast le_max_right _ _
  obtain ⟨hP1, hP2⟩ := astar_parts (β := β) hD1 hα t
  have hex := p3_exact (pair_of α β _) (pair_of α β _) hα hβ hμα hμβ hs1 heq
  unfold Astar
  rcases hex with h | h
  · -- $2^{A_{\min}} \le 4s$, $s \le 2 + \Delta\log_3(2D)$.
    have hsW := vs_le hD1 h3Δ
    have hW1 : (1 : ℝ) ≤ 2 + (Delta t : ℝ) * Real.logb 3 (2 * D) := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Delta t))
        (Real.logb_nonneg (by norm_num : (1 : ℝ) < 3) h2D)
      linarith
    have h2 : (2 : ℝ) ^ min (AA m m' k) (AA m m' k') ≤
        4 * (2 + (Delta t : ℝ) * Real.logb 3 (2 * D)) := by
      have : (2 : ℝ) ^ min (AA m m' k) (AA m m' k') ≤ 4 * (s : ℝ) := by exact_mod_cast h
      linarith
    have h3 := natCast_le_logb_of_two_pow_le h2
    rw [Real.logb_mul (by norm_num) (by linarith),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      Nat.cast_ofNat, mul_one] at h3
    linarith
  · -- $2^{A_{\min}} \le \mu(1 + 3^s) \le \mu(1 + 6(2D)^\Delta)$.
    have hμ : (0 : ℝ) ≤ max |(α : ℝ)| |(β : ℝ)| := (abs_nonneg _).trans (le_max_left _ _)
    have h2 : (2 : ℝ) ^ min (AA m m' k) (AA m m' k') ≤
        max |(α : ℝ)| |(β : ℝ)| * (1 + 6 * (2 * (D : ℝ)) ^ Delta t) := by
      have h' : (2 : ℝ) ^ min (AA m m' k) (AA m m' k') ≤
          ((max α.natAbs β.natAbs : ℕ) : ℝ) * (1 + 3 ^ s) := by exact_mod_cast h
      rw [mu_cast] at h'
      refine h'.trans ?_
      gcongr
    have h3 := natCast_le_logb_of_two_pow_le h2
    linarith

end Collatz.Buchi.R3.ChainDio.U3TC

namespace Collatz.Buchi.R3.ChainDio

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

/-- Steps 3 and 4: the number of elements of $\mathcal K_C$ of (P3′) ($m_k \ne m'_k$, $2^{\ell_k} > M'_\Delta x$) is at most
$\lceil t/\Delta\rceil + 2A'^*_\Delta(1 + \max(0, g'(t; a, c)))$. `hstar` is ($*'$) of step 0. -/
theorem p3_KC_count (hM : MatveevCor23Hyp) {D a : ℕ} {b c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a)
    (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2) (hc : 0 < c) (hα : Odd α) (hβ : Odd β)
    {x t : ℕ} {y : ℕ → ℕ} (ht : 1 ≤ t) (hch : IsChain D x t y) (Kc : Finset ℕ)
    (hK : Kc ⊆ Finset.Icc 1 t) (n m m' : ℕ → ℕ)
    (hwit : ∀ k ∈ Kc, |(y k : ℝ) - a * (3 : ℝ) ^ n k| ≤ b * (x + 1) ∧
      |(3 : ℝ) ^ n k - α * (2 : ℝ) ^ m k - β * (2 : ℝ) ^ m' k| ≤ c * x)
    (hne : ∀ k ∈ Kc, m k ≠ m' k)
    (hbig : ∀ k ∈ Kc,
      c * (6 * (2 * (D : ℝ)) ^ Delta t + 1) * x < (2 : ℝ) ^ min (m k) (m' k))
    (hstar : ∀ k ∈ Kc, (c + max |(α : ℝ)| |(β : ℝ)| * (c * (6 * (2 * (D : ℝ)) ^ Delta t + 1))) *
      (x + 1) < (3 : ℝ) ^ n k) :
    (Kc.card : ℝ) ≤ (⌈(t : ℝ) / (Delta t : ℝ)⌉₊ : ℝ) +
      2 * (Real.logb 2 (max |(α : ℝ)| |(β : ℝ)| * (1 + 6 * (2 * (D : ℝ)) ^ Delta t)) + 2 +
        Real.logb 2 (2 + (Delta t : ℝ) * Real.logb 3 (2 * D))) * (1 + max 0 (gP D t a c)) := by
  classical
  have hD1 : 1 ≤ D := by omega
  have hΔ1 : 1 ≤ Delta t := by
    unfold Delta
    have : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr (by exact_mod_cast ht)
    exact Nat.ceil_pos.mpr this
  obtain ⟨hP1, hP2⟩ := U3TC.astar_parts (β := β) hD1 hα t
  have hA0 : 0 ≤ U3TC.Astar D α β t := by unfold U3TC.Astar; linarith
  -- $e_k$ and $N_k > 0$.
  have hee : ∀ k ∈ Kc, |((U3TC.ee α β n m m' k : ℤ) : ℝ)| ≤ c * x := by
    intro k hk; simp only [U3TC.ee]; push_cast; exact (hwit k hk).2
  have hdecR : ∀ k ∈ Kc, (3 : ℝ) ^ n k = (2 : ℝ) ^ U3TC.ell m m' k *
      (U3TC.fval α β (U3TC.pm m m' k) : ℝ) + (U3TC.ee α β n m m' k : ℝ) := by
    intro k hk
    have := U3TC.decomp α β n m m' k (hne k hk)
    exact_mod_cast this
  have hNpos : ∀ k ∈ Kc, (0 : ℝ) < (U3TC.fval α β (U3TC.pm m m' k) : ℝ) := by
    intro k hk
    have hμ : (0 : ℝ) ≤ max |(α : ℝ)| |(β : ℝ)| := (abs_nonneg _).trans (le_max_left _ _)
    have hM0 : (0 : ℝ) ≤ c * (6 * (2 * (D : ℝ)) ^ Delta t + 1) := by positivity
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
    have h1 : c * x ≤ (c + max |(α : ℝ)| |(β : ℝ)| * (c * (6 * (2 * (D : ℝ)) ^ Delta t + 1))) *
        (x + 1) := by nlinarith [mul_nonneg hμ hM0]
    have h2 := hstar k hk
    have h3 := (abs_le.mp (hee k hk)).2
    have h4 := hdecR k hk
    have h5 : (0 : ℝ) < (2 : ℝ) ^ U3TC.ell m m' k := by positivity
    by_contra hneg
    push Not at hneg
    have : (2 : ℝ) ^ U3TC.ell m m' k * (U3TC.fval α β (U3TC.pm m m' k) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h5.le hneg
    linarith
  -- Step 4: the indices with $A_k > A'^*_\Delta$, and the rest.
  set P := Kc.filter (fun k => U3TC.Astar D α β t < (U3TC.AA m m' k : ℝ)) with hPdef
  set Q := Kc.filter (fun k => ¬ U3TC.Astar D α β t < (U3TC.AA m m' k : ℝ)) with hQdef
  have hsplit : P.card + Q.card = Kc.card := Finset.card_filter_add_card_filter_not _
  have hPK : P ⊆ Kc := Finset.filter_subset _ _
  have hQK : Q ⊆ Kc := Finset.filter_subset _ _
  have hPcard : P.card ≤ ⌈(t : ℝ) / (Delta t : ℝ)⌉₊ := by
    refine block_count t (Delta t) hΔ1 P (hPK.trans hK) ?_
    intro k hk k' hk' hkk
    by_contra hlt
    push Not at hlt
    have hkK := hPK hk
    have hk'K := hPK hk'
    have hk1 := (Finset.mem_Icc.mp (hK hkK)).1
    have hk't := (Finset.mem_Icc.mp (hK hk'K)).2
    have h3 := U3TC.step3 hD ha hb0 hb hc hα hβ hch n m m' hk1 hkk hk't hlt (hwit k hkK)
      (hwit k' hk'K) (hne k hkK) (hne k' hk'K) (hbig k hkK) (hbig k' hk'K)
    have hgk := (Finset.mem_filter.mp hk).2
    have hgk' := (Finset.mem_filter.mp hk').2
    rcases le_total (U3TC.AA m m' k) (U3TC.AA m m' k') with h | h
    · rw [min_eq_left h] at h3; linarith
    · rw [min_eq_right h] at h3; linarith
  -- The rest: `ChainDio.chainDioInhP` for each pair $(A_k, [m'_k < m_k])$.
  set F := ⌊U3TC.Astar D α β t⌋₊ with hFdef
  have himg : Q.image (U3TC.pm m m') ⊆ Finset.Icc 1 F ×ˢ (Finset.univ : Finset Bool) := by
    intro p hp
    obtain ⟨k, hkQ, rfl⟩ := Finset.mem_image.mp hp
    have hkK := hQK hkQ
    have hle : (U3TC.AA m m' k : ℝ) ≤ U3TC.Astar D α β t := not_lt.mp (Finset.mem_filter.mp hkQ).2
    have hA1 : 1 ≤ U3TC.AA m m' k := by
      have := hne k hkK; simp only [U3TC.AA]; omega
    simp only [U3TC.pm, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
    exact ⟨hA1, Nat.le_floor hle⟩
  have hcardimg : (Q.image (U3TC.pm m m')).card ≤ F * 2 := by
    refine (Finset.card_le_card himg).trans ?_
    simp [Finset.card_product]
  have hfib : ∀ p ∈ Q.image (U3TC.pm m m'),
      ((Q.filter (fun k => U3TC.pm m m' k = p)).card : ℝ) ≤ 1 + max 0 (gP D t a c) := by
    intro p hp
    obtain ⟨k0, hk0, hk0p⟩ := Finset.mem_image.mp hp
    have hγ : (0 : ℝ) < (U3TC.fval α β p : ℝ) := by rw [← hk0p]; exact hNpos k0 (hQK hk0)
    have hKs : Q.filter (fun k => U3TC.pm m m' k = p) ⊆ Finset.Icc 1 t :=
      ((Finset.filter_subset _ _).trans hQK).trans hK
    have hw : ∀ k ∈ Q.filter (fun k => U3TC.pm m m' k = p),
        |(y k : ℝ) - a * (3 : ℝ) ^ n k| ≤ b * (x + 1) ∧
          |(3 : ℝ) ^ n k - (U3TC.fval α β p : ℝ) * (2 : ℝ) ^ U3TC.ell m m' k| ≤ c * x := by
      intro k hk
      obtain ⟨hkQ, hkp⟩ := Finset.mem_filter.mp hk
      have hkK := hQK hkQ
      refine ⟨(hwit k hkK).1, ?_⟩
      have h1 := hdecR k hkK
      rw [hkp] at h1
      have h2 : (3 : ℝ) ^ n k - (U3TC.fval α β p : ℝ) * (2 : ℝ) ^ U3TC.ell m m' k =
          (U3TC.ee α β n m m' k : ℝ) := by rw [h1]; ring
      rw [h2]; exact hee k hkK
    exact (chainDioInhP hM D a b (U3TC.fval α β p) c hD ha hb0 hb hγ hc x t y ht hch
      (Q.filter (fun k => U3TC.pm m m' k = p)) n (U3TC.ell m m') hKs hw).2
  have hQcard : (Q.card : ℝ) ≤ ((Q.image (U3TC.pm m m')).card : ℝ) * (1 + max 0 (gP D t a c)) := by
    rw [Finset.card_eq_sum_card_image (U3TC.pm m m') Q, Nat.cast_sum]
    calc ∑ p ∈ Q.image (U3TC.pm m m'), ((Q.filter (fun k => U3TC.pm m m' k = p)).card : ℝ)
        ≤ ∑ _p ∈ Q.image (U3TC.pm m m'), (1 + max 0 (gP D t a c)) := Finset.sum_le_sum hfib
      _ = ((Q.image (U3TC.pm m m')).card : ℝ) * (1 + max 0 (gP D t a c)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hF : (F : ℝ) ≤ U3TC.Astar D α β t := Nat.floor_le hA0
  have hg1 : (0 : ℝ) ≤ 1 + max 0 (gP D t a c) := by
    have := le_max_left (0 : ℝ) (gP D t a c); linarith
  have hQ2 : (Q.card : ℝ) ≤ 2 * U3TC.Astar D α β t * (1 + max 0 (gP D t a c)) := by
    refine hQcard.trans ?_
    have hc2 : ((Q.image (U3TC.pm m m')).card : ℝ) ≤ 2 * U3TC.Astar D α β t := by
      have : ((Q.image (U3TC.pm m m')).card : ℝ) ≤ (F : ℝ) * 2 := by exact_mod_cast hcardimg
      linarith
    exact mul_le_mul_of_nonneg_right hc2 hg1
  have hPR : (P.card : ℝ) ≤ (⌈(t : ℝ) / (Delta t : ℝ)⌉₊ : ℝ) := by exact_mod_cast hPcard
  rw [← hsplit, Nat.cast_add]
  have : 2 * U3TC.Astar D α β t * (1 + max 0 (gP D t a c)) =
      2 * (Real.logb 2 (max |(α : ℝ)| |(β : ℝ)| * (1 + 6 * (2 * (D : ℝ)) ^ Delta t)) + 2 +
        Real.logb 2 (2 + (Delta t : ℝ) * Real.logb 3 (2 * D))) * (1 + max 0 (gP D t a c)) := rfl
  linarith

end Collatz.Buchi.R3.ChainDio
