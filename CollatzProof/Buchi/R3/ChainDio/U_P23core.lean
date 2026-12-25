/-
Implementation of module `U_P23core` of the base `TransCh.transCh` and the mirror lemmas (`ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P`).
Written proof: the step on the constants and step 3 of the proof of Lemma `ChainDio.chain23P`.
Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.ChainDio.UP23core`.
-/
import CollatzProof.Buchi.R3.ChainDio.Statements
import CollatzProof.Buchi.R3.TransCh.U_Tools

set_option autoImplicit false

namespace Collatz.Buchi.R3.ChainDio

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

namespace UP23core

/-- If $3 \nmid N$, then $3^n N = 3^{n'} N'$ gives $n' \le n$. -/
theorem le_of_three_pow_mul_eq {n n' : ℕ} {N N' : ℤ} (hN : ¬ (3 : ℤ) ∣ N)
    (h : (3 : ℤ) ^ n * N = 3 ^ n' * N') : n' ≤ n := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  obtain ⟨r, rfl⟩ : ∃ r, n' = n + (r + 1) := ⟨n' - n - 1, by omega⟩
  have h3 : (3 : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h' : (3 : ℤ) ^ n * N = 3 ^ n * (3 ^ (r + 1) * N') := by rw [h]; ring
  have hN' : N = 3 ^ (r + 1) * N' := mul_left_cancel₀ h3 h'
  exact hN ⟨3 ^ r * N', by rw [hN', pow_succ]; ring⟩

/-- Since $3 \nmid \beta$ and $3$ is prime, $3^m$ and $\beta$ are coprime. -/
theorem isCoprime_three_pow {β : ℤ} (hβ : ¬ (3 : ℤ) ∣ β) (m : ℕ) : IsCoprime ((3 : ℤ) ^ m) β := by
  have h3 : IsCoprime (3 : ℤ) β :=
    (Irreducible.coprime_iff_not_dvd Int.prime_three.irreducible).mpr hβ
  exact h3.pow_left

/-- A positive lower bound for the first finitely many terms of a family of positive terms. -/
theorem exists_pos_lb_lt (f : ℕ → ℝ) (hf : ∀ u, 0 < f u) :
    ∀ N : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ u, u < N → c ≤ f u := by
  intro N
  induction N with
  | zero => exact ⟨1, one_pos, fun u hu => absurd hu (Nat.not_lt_zero u)⟩
  | succ N ih =>
    obtain ⟨c, hc, hle⟩ := ih
    refine ⟨min c (f N), lt_min hc (hf N), fun u hu => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h | h
    · exact (min_le_left _ _).trans (hle u h)
    · rw [h]; exact min_le_right _ _

/-- The term $\lvert 1 - \beta/3^{u+1}\rvert$ is positive ($3 \nmid \beta$). -/
theorem term_pos {β : ℤ} (hβ : ¬ (3 : ℤ) ∣ β) (u : ℕ) :
    0 < |1 - (β : ℝ) / (3 : ℝ) ^ (u + 1)| := by
  apply abs_pos.mpr
  intro h0
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (u + 1) := by positivity
  have hb : (β : ℝ) = (3 : ℝ) ^ (u + 1) := by
    field_simp at h0
    linarith
  have hb' : β = 3 ^ (u + 1) := by exact_mod_cast hb
  exact hβ (by rw [hb', pow_succ]; exact Dvd.intro_left _ rfl)

/-- The terms are nonnegative, so the family is bounded below. -/
theorem bdd_terms (β : ℤ) :
    BddBelow (Set.range fun u : ℕ => |1 - (β : ℝ) / (3 : ℝ) ^ (u + 1)|) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact abs_nonneg _⟩

end UP23core

/-- The second and third items of step 3 of the proof of Lemma `ChainDio.chain23P` (exact match, after ordering so that $d^+ \ge 0$). -/
theorem p23_match {α e1 e2 N1 N2 : ℤ} {n1 n2 m1 d : ℕ} (hN1 : ¬ (3 : ℤ) ∣ N1)
    (hN2 : ¬ (3 : ℤ) ∣ N2) (h1 : α * 2 ^ m1 = 3 ^ n1 * N1 - e1)
    (h2 : α * 2 ^ (m1 + d) = 3 ^ n2 * N2 - e2) (hbd : |2 ^ d * e1 - e2| < 3 ^ min n1 n2) :
    e2 = 2 ^ d * e1 ∧ n2 = n1 ∧ N2 = 2 ^ d * N1 := by
  -- $2^d e_1 - e_2 = 2^d 3^{n_1}N_1 - 3^{n_2}N_2$ is divisible by $3^{\min(n_1,n_2)}$.
  have hid : 2 ^ d * e1 - e2 = 2 ^ d * (3 ^ n1 * N1) - 3 ^ n2 * N2 := by
    have : α * 2 ^ (m1 + d) = 2 ^ d * (α * 2 ^ m1) := by ring
    rw [h1, h2] at this
    linarith
  have hdvd : (3 : ℤ) ^ min n1 n2 ∣ 2 ^ d * e1 - e2 := by
    rw [hid]
    apply dvd_sub
    · exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 3 (min_le_left _ _)) _) _
    · exact Dvd.dvd.mul_right (pow_dvd_pow 3 (min_le_right _ _)) _
  have h0 : 2 ^ d * e1 - e2 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hbd
  have he : e2 = 2 ^ d * e1 := by linarith
  have hprod : (3 : ℤ) ^ n2 * N2 = 3 ^ n1 * (2 ^ d * N1) := by
    have : 2 ^ d * (3 ^ n1 * N1) - 3 ^ n2 * N2 = 0 := by rw [← hid]; exact h0
    linarith
  have hN1' : ¬ (3 : ℤ) ∣ 2 ^ d * N1 := by
    intro h3
    rcases (Int.prime_three.dvd_or_dvd h3) with h | h
    · have : (3 : ℤ) ∣ 2 := Int.prime_three.dvd_of_dvd_pow h
      norm_num at this
    · exact hN1 h
  have hle1 : n1 ≤ n2 := UP23core.le_of_three_pow_mul_eq hN2 hprod
  have hle2 : n2 ≤ n1 := UP23core.le_of_three_pow_mul_eq hN1' hprod.symm
  have hn : n2 = n1 := le_antisymm hle2 hle1
  refine ⟨he, hn, ?_⟩
  rw [hn] at hprod
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hprod

set_option linter.unusedVariables false in
/-- The last item of step 3 of the proof of Lemma `ChainDio.chain23P` (the integer form of $u_{\min} \le U''^*_\Delta$).
The hypotheses `hu`, `hu'` ($u, u' \ge 1$) are not used in the proof (kept in the type; $1 \le 3d$ holds even if $\min = 0$). -/
theorem p23_exact {β : ℤ} {u u' d : ℕ} (hβ : ¬ (3 : ℤ) ∣ β) (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (hd : 1 ≤ d) (heq : (3 : ℤ) ^ u' - β = 2 ^ d * (3 ^ u - β)) : 3 ^ min u u' ≤ 3 * d := by
  -- Modulo $3^{\min(u,u')}$, $\beta \equiv 2^d\beta$; since $\beta$ is coprime to $3$, $3^{\min} \mid 2^d - 1$.
  set w := min u u' with hw
  have hrel : (2 ^ d - 1) * β = 2 ^ d * 3 ^ u - 3 ^ u' := by linarith
  have hdvd : (3 : ℤ) ^ w ∣ (2 ^ d - 1) * β := by
    rw [hrel]
    apply dvd_sub
    · exact Dvd.dvd.mul_left (pow_dvd_pow 3 (min_le_left _ _)) _
    · exact pow_dvd_pow 3 (min_le_right _ _)
  have hdvd' : (3 : ℤ) ^ w ∣ 2 ^ d - 1 :=
    (UP23core.isCoprime_three_pow hβ w).dvd_of_dvd_mul_right hdvd
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hnat : 3 ^ w ∣ 2 ^ d - 1 := by
    have : ((3 ^ w : ℕ) : ℤ) ∣ ((2 ^ d - 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h1]
      exact hdvd'
    exact Int.natCast_dvd_natCast.mp this
  exact three_pow_dvd_two_pow_sub_one hd hnat

theorem etaBeta_spec (β : ℤ) (hβ : ¬ (3 : ℤ) ∣ β) :
    0 < etaBeta β ∧ etaBeta β ≤ 1 ∧
      ∀ u : ℕ, 1 ≤ u → etaBeta β ≤ |1 - (β : ℝ) / (3 : ℝ) ^ u| := by
  set f : ℕ → ℝ := fun u => |1 - (β : ℝ) / (3 : ℝ) ^ (u + 1)| with hf
  have hη : etaBeta β = ⨅ u : ℕ, f u := rfl
  refine ⟨?_, ?_, ?_⟩
  · -- Positivity: the later terms are at least $1/2$, and the first finitely many are at least the minimum of finitely many positive numbers.
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * |(β : ℝ)|) (by norm_num : (1 : ℝ) < 3)
    obtain ⟨c, hc, hlow⟩ := UP23core.exists_pos_lb_lt f (fun u => UP23core.term_pos hβ u) N
    have hall : ∀ u, min c (1 / 2) ≤ f u := by
      intro u
      by_cases hu : u < N
      · exact (min_le_left _ _).trans (hlow u hu)
      · replace hu := not_lt.mp hu
        refine (min_le_right _ _).trans ?_
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (u + 1) := by positivity
        have hmono : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ (u + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hsmall : |(β : ℝ) / (3 : ℝ) ^ (u + 1)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos h3pos, div_le_iff₀ h3pos]
          linarith
        have := abs_sub_abs_le_abs_sub (1 : ℝ) ((β : ℝ) / (3 : ℝ) ^ (u + 1))
        simp only [hf]
        rw [abs_one] at this
        linarith
    rw [hη]
    exact lt_of_lt_of_le (lt_min hc (by norm_num)) (le_ciInf hall)
  · -- $\le 1$: the terms are at most $1 + \lvert\beta\rvert/3^{u+1}$, which tends to $1$.
    rw [hη]
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (|(β : ℝ)| / ε) (by norm_num : (1 : ℝ) < 3)
    refine (ciInf_le (UP23core.bdd_terms β) N).trans ?_
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (N + 1) := by positivity
    have hmono : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsmall : |(β : ℝ) / (3 : ℝ) ^ (N + 1)| ≤ ε := by
      rw [abs_div, abs_of_pos h3pos, div_le_iff₀ h3pos]
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have := abs_sub (1 : ℝ) ((β : ℝ) / (3 : ℝ) ^ (N + 1))
    show |1 - (β : ℝ) / (3 : ℝ) ^ (N + 1)| ≤ 1 + ε
    rw [abs_one] at this
    linarith
  · intro u hu
    obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [hη]
    exact ciInf_le (UP23core.bdd_terms β) v

end Collatz.Buchi.R3.ChainDio
