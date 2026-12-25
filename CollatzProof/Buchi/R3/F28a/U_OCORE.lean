/-
Implementation of module `U_OCORE` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: stage 3 of the proofs of `F28a.chain3T_stmt` and `F28a.chain23_stmt` in the written proof (integer propositions), and $\eta_\beta$ (an infimum) in its adjusted form.
The forms of `ChainDio.U_P3core` and `U_P23core` with the bases swapped (original orientation: the powers in $y$ are powers of 2, the offsets are powers of 3).
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.F28a.UOCORE`.

Difference from the written proof (`p3o_exact`): as in `p3_exact` of `ChainDio`, even in the case $\tau' = \tau$ we have $d' := \tau' - 2^d\tau \ne 0$
($d' = \tau(1 - 2^d)$, $3 \nmid \tau$, $d \ge 1$), so in every case the second disjunct $3^{\min(A,A')} \le \lvert d'\rvert \le \mu(1 + 2^d)$
is shown (the LTE of the first disjunct is not used).
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.TransCh.U_Tools
import CollatzProof.Buchi.R3.ChainDio.U_P3core
import CollatzProof.Buchi.R3.ChainDio.U_P23core

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

namespace UOCORE

/-- If $3 \nmid \tau$, then $\tau \ne 0$. -/
theorem ne_zero_of_not_three_dvd {τ : ℤ} (h : ¬ (3 : ℤ) ∣ τ) : τ ≠ 0 := by
  rintro rfl
  exact h (dvd_zero _)

/-- $4^d$ is not divisible by 3. -/
theorem not_three_dvd_four_pow (d : ℕ) : ¬ (3 : ℤ) ∣ 4 ^ d := by
  intro h
  have : (3 : ℤ) ∣ 4 := Int.prime_three.dvd_of_dvd_pow h
  norm_num at this

/-- For odd $\beta$, $2^w$ and $\beta$ are coprime. -/
theorem isCoprime_two_pow_of_odd {β : ℤ} (hβ : Odd β) (w : ℕ) : IsCoprime ((2 : ℤ) ^ w) β := by
  obtain ⟨k, hk⟩ := hβ
  have h2 : IsCoprime (2 : ℤ) β := ⟨-k, 1, by rw [hk]; ring⟩
  exact h2.pow_left

/-- The term $\lvert 1 - \beta/2^{u+1}\rvert$ is positive ($\beta$ odd). -/
theorem term_pos {β : ℤ} (hβ : Odd β) (u : ℕ) :
    0 < |1 - (β : ℝ) / (2 : ℝ) ^ (u + 1)| := by
  apply abs_pos.mpr
  intro h0
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (u + 1) := by positivity
  have hb : (β : ℝ) = (2 : ℝ) ^ (u + 1) := by
    have h1 : (β : ℝ) / (2 : ℝ) ^ (u + 1) = 1 := by linarith
    rw [div_eq_one_iff_eq (ne_of_gt h2)] at h1
    exact h1
  have hb' : β = 2 ^ (u + 1) := by exact_mod_cast hb
  exact (Int.not_even_iff_odd.mpr hβ) ⟨2 ^ u, by rw [hb', pow_succ]; ring⟩

/-- The terms are nonnegative, so the family is bounded below. -/
theorem bdd_terms (β : ℤ) :
    BddBelow (Set.range fun u : ℕ => |1 - (β : ℝ) / (2 : ℝ) ^ (u + 1)|) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact abs_nonneg _⟩

end UOCORE

/-- The agreement in stage 3 of the proof of `F28a.chain23_stmt` (powers of 3 with coefficient $\alpha$; $N, N'$ odd). -/
theorem p3o_match {α N N' e e' : ℤ} {n s l l' : ℕ} (hN : Odd N) (hN' : Odd N')
    (h : α * 3 ^ n = 2 ^ l * N + e) (h' : α * 3 ^ (n + s) = 2 ^ l' * N' + e')
    (hbd : |3 ^ s * e - e'| < 2 ^ min l l') : e' = 3 ^ s * e ∧ l' = l ∧ N' = 3 ^ s * N := by
  have hkey : 2 ^ l' * N' + e' = 3 ^ s * (2 ^ l * N + e) := by
    rw [← h', ← h, pow_add]; ring
  have hdvd : (2 : ℤ) ^ min l l' ∣ 3 ^ s * e - e' := by
    have hdiff : 3 ^ s * e - e' = 2 ^ l' * N' - 2 ^ l * (3 ^ s * N) := by
      linear_combination -hkey
    rw [hdiff]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow 2 (min_le_right _ _)) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 (min_le_left _ _)) _)
  have h0 : 3 ^ s * e - e' = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hbd
  have he : e' = 3 ^ s * e := by linear_combination -h0
  have hprod : (2 : ℤ) ^ l' * N' = 2 ^ l * (3 ^ s * N) := by
    linear_combination hkey - he
  have hodd : Odd ((3 : ℤ) ^ s * N) := (Odd.pow (by decide : Odd (3 : ℤ))).mul hN
  obtain ⟨hl, hN''⟩ := ChainDio.UP3core.two_pow_mul_odd_inj hN' hodd hprod
  exact ⟨he, hl, hN''⟩

/-- The claim of stage 3 of the proof of `F28a.chain3T_stmt` (the integer form of $A_{\min} < A^*_\Delta$): if $\{\sigma, \tau\} = \{\alpha, \beta\}$ (as multisets) and
$\sigma'3^{A'} + \tau' = 2^d(\sigma3^A + \tau)$, then $3^{\min(A, A')} \le 3d$ or $3^{\min(A,A')} \le \mu(1 + 2^d)$. -/
theorem p3o_exact {α β σ τ σ' τ' : ℤ} {A A' d μ : ℕ}
    (hpair : (σ = α ∧ τ = β) ∨ (σ = β ∧ τ = α)) (hpair' : (σ' = α ∧ τ' = β) ∨ (σ' = β ∧ τ' = α))
    (hα : ¬ (3 : ℤ) ∣ α) (hβ : ¬ (3 : ℤ) ∣ β) (hμα : |α| ≤ μ) (hμβ : |β| ≤ μ) (hd : 1 ≤ d)
    (heq : σ' * 3 ^ A' + τ' = 2 ^ d * (σ * 3 ^ A + τ)) :
    3 ^ min A A' ≤ 3 * d ∨ (3 : ℤ) ^ min A A' ≤ μ * (1 + 2 ^ d) := by
  right
  have hτ : |τ| ≤ μ := by rcases hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
  have hτ' : |τ'| ≤ μ := by rcases hpair' with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
  have hτ3 : ¬ (3 : ℤ) ∣ τ := by rcases hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
  have hτ0 : τ ≠ 0 := UOCORE.ne_zero_of_not_three_dvd hτ3
  have h2d : (1 : ℤ) < 2 ^ d := one_lt_pow₀ (by norm_num) (by omega)
  -- $3^{A_{\min}}$ divides $d' := \tau' - 2^d\tau$ (look at the relation modulo $3^{A_{\min}}$).
  have hdvd : (3 : ℤ) ^ min A A' ∣ τ' - 2 ^ d * τ := by
    have hdiff : τ' - 2 ^ d * τ = 2 ^ d * σ * 3 ^ A - σ' * 3 ^ A' := by
      linear_combination heq
    rw [hdiff]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow 3 (min_le_left _ _)) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow 3 (min_le_right _ _)) _)
  -- $d' \ne 0$.
  have hd0 : τ' - 2 ^ d * τ ≠ 0 := by
    intro h0
    have hτ'eq : τ' = 2 ^ d * τ := by linear_combination h0
    by_cases hττ : τ' = τ
    · -- $\tau = 2^d\tau$ contradicts $\tau \ne 0$ and $2^d > 1$.
      have : τ * (2 ^ d - 1) = 0 := by linear_combination -(hττ.symm.trans hτ'eq)
      rcases mul_eq_zero.mp this with h | h
      · exact hτ0 h
      · linarith
    · -- the pair is swapped: $\sigma = \tau'$, $\sigma' = \tau$. $3^{A'} = 4^d3^A$ does not occur.
      have hsw : σ = τ' ∧ σ' = τ := by
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpair' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
      obtain ⟨hσ, hσ'⟩ := hsw
      rw [hσ, hσ', hτ'eq] at heq
      have h4 : (4 : ℤ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
      have hcan : τ * (3 ^ A' * 1) = τ * (3 ^ A * 4 ^ d) := by
        linear_combination heq - τ * 3 ^ A * h4
      have h3 : (3 : ℤ) ^ A' * 1 = 3 ^ A * 4 ^ d := mul_left_cancel₀ hτ0 hcan
      have hle1 : A ≤ A' :=
        ChainDio.UP23core.le_of_three_pow_mul_eq (by norm_num : ¬ (3 : ℤ) ∣ 1) h3
      have hle2 : A' ≤ A :=
        ChainDio.UP23core.le_of_three_pow_mul_eq (UOCORE.not_three_dvd_four_pow d) h3.symm
      have hA : A' = A := le_antisymm hle2 hle1
      rw [hA] at h3
      have h41 : (1 : ℤ) = 4 ^ d := mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h3
      have : (1 : ℤ) < 4 ^ d := one_lt_pow₀ (by norm_num) (by omega)
      omega
  have hle : (3 : ℤ) ^ min A A' ≤ |τ' - 2 ^ d * τ| :=
    Int.le_of_dvd (abs_pos.mpr hd0) ((dvd_abs _ _).mpr hdvd)
  have h2d0 : (0 : ℤ) ≤ 2 ^ d := by positivity
  calc (3 : ℤ) ^ min A A' ≤ |τ' - 2 ^ d * τ| := hle
    _ ≤ |τ'| + |2 ^ d * τ| := abs_sub _ _
    _ = |τ'| + 2 ^ d * |τ| := by rw [abs_mul, abs_of_nonneg h2d0]
    _ ≤ μ + 2 ^ d * μ := by gcongr
    _ = μ * (1 + 2 ^ d) := by ring

set_option linter.unusedVariables false in
/-- The last item of stage 3 of the proof of `F28a.chain23_stmt`: if $2^{u'} - \beta = 3^s(2^u - \beta)$ ($\beta$ odd), then $2^{\min(u,u')} \le 4s$.
The hypotheses `hu` and `hu'` ($u, u' \ge 1$) are not used in the proof (kept in the type). -/
theorem p23o_exact {β : ℤ} {u u' s : ℕ} (hβ : Odd β) (hu : 1 ≤ u) (hu' : 1 ≤ u') (hs : 1 ≤ s)
    (heq : (2 : ℤ) ^ u' - β = 3 ^ s * (2 ^ u - β)) : 2 ^ min u u' ≤ 4 * s := by
  -- modulo $2^{\min(u,u')}$, $\beta \equiv 3^s\beta$, and $\beta$ is odd, so $2^{\min} \mid 3^s - 1$.
  set w := min u u' with hw
  have hrel : (3 ^ s - 1) * β = 3 ^ s * 2 ^ u - 2 ^ u' := by linear_combination heq
  have hdvd : (2 : ℤ) ^ w ∣ (3 ^ s - 1) * β := by
    rw [hrel]
    apply dvd_sub
    · exact Dvd.dvd.mul_left (pow_dvd_pow 2 (min_le_left _ _)) _
    · exact pow_dvd_pow 2 (min_le_right _ _)
  have hdvd' : (2 : ℤ) ^ w ∣ 3 ^ s - 1 :=
    (UOCORE.isCoprime_two_pow_of_odd hβ w).dvd_of_dvd_mul_right hdvd
  have h1 : 1 ≤ 3 ^ s := Nat.one_le_pow _ _ (by norm_num)
  have hnat : 2 ^ w ∣ 3 ^ s - 1 := by
    have : ((2 ^ w : ℕ) : ℤ) ∣ ((3 ^ s - 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h1]
      exact hdvd'
    exact Int.natCast_dvd_natCast.mp this
  exact two_pow_dvd_three_pow_sub_one hs hnat

/-- Properties of $\eta_\beta$ (an infimum) in its adjusted form. -/
theorem etaBetaO_spec (β : ℤ) (hβ : Odd β) :
    0 < etaBetaO β ∧ etaBetaO β ≤ 1 ∧
      ∀ u : ℕ, 1 ≤ u → etaBetaO β ≤ |1 - (β : ℝ) / (2 : ℝ) ^ u| := by
  set f : ℕ → ℝ := fun u => |1 - (β : ℝ) / (2 : ℝ) ^ (u + 1)| with hf
  have hη : etaBetaO β = ⨅ u : ℕ, f u := rfl
  refine ⟨?_, ?_, ?_⟩
  · -- positivity: the later terms are at least $1/2$, and the finitely many earlier ones are at least the minimum of positive numbers.
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * |(β : ℝ)|) (by norm_num : (1 : ℝ) < 2)
    obtain ⟨c, hc, hlow⟩ := ChainDio.UP23core.exists_pos_lb_lt f (fun u => UOCORE.term_pos hβ u) N
    have hall : ∀ u, min c (1 / 2) ≤ f u := by
      intro u
      by_cases hu : u < N
      · exact (min_le_left _ _).trans (hlow u hu)
      · replace hu := not_lt.mp hu
        refine (min_le_right _ _).trans ?_
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (u + 1) := by positivity
        have hmono : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (u + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hsmall : |(β : ℝ) / (2 : ℝ) ^ (u + 1)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos h2pos, div_le_iff₀ h2pos]
          linarith
        have := abs_sub_abs_le_abs_sub (1 : ℝ) ((β : ℝ) / (2 : ℝ) ^ (u + 1))
        simp only [hf]
        rw [abs_one] at this
        linarith
    rw [hη]
    exact lt_of_lt_of_le (lt_min hc (by norm_num)) (le_ciInf hall)
  · -- $\le 1$: the terms are at most $1 + \lvert\beta\rvert/2^{u+1}$, which tends to $1$.
    rw [hη]
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (|(β : ℝ)| / ε) (by norm_num : (1 : ℝ) < 2)
    refine (ciInf_le (UOCORE.bdd_terms β) N).trans ?_
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
    have hmono : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsmall : |(β : ℝ) / (2 : ℝ) ^ (N + 1)| ≤ ε := by
      rw [abs_div, abs_of_pos h2pos, div_le_iff₀ h2pos]
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have := abs_sub (1 : ℝ) ((β : ℝ) / (2 : ℝ) ^ (N + 1))
    show |1 - (β : ℝ) / (2 : ℝ) ^ (N + 1)| ≤ 1 + ε
    rw [abs_one] at this
    linarith
  · intro u hu
    obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [hη]
    exact ciInf_le (UOCORE.bdd_terms β) v

end Collatz.Buchi.R3.F28a
