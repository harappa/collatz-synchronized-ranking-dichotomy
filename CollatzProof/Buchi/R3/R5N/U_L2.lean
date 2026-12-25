/-
Implementation of module `U_L2` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
The source in the written proof is part 2 of Proposition `R5N.r5L_*`
with its remark (the strengthening by Baker), and `R5N.r5H1*`.

Route:
1. `r5H1C`: $\iota \cdot x \le 0$ (`dot_iota_le_zero` of module `U_HP`) and $\iota \cdot x \ge 0$ (`dot_iota_ge_zero` of module `U_HN`).
2. `r5L_2C`: the value at a maximal point $x$ is $f \cdot x = \log\gamma = 0$ (`r5F1C`, `log_gam_eq_zero` of module `U_NF`).
   From $f \cdot x = \ell(\vec\phi(x)) = (\iota \cdot x)\log p + \sum_{P \in \mathcal P}u_P\log P$ (`dotR_fvec_eq_ell`, `phiLin_zero` of module `U_FACT1`) and
   $\iota \cdot x = 0$ (step 1), $\sum_Pu_P\log P = 0$. If $\vec u = t\vec r$ ($\vec r$ rational, nonzero on $\mathcal P$), then
   for $t = 0$, $\vec u = 0$ contradicts part 1 of Proposition `R5N.r5L_*` (`r5L_1C` of module `U_L1`), and for $t \ne 0$, $\sum_Pr_P\log P = 0$ gives every $r_P = 0$ by
   unique factorization (`sum_log_rat_eq_zero` of module `U_FACT2`), a contradiction (the written proof assumes $t \ne 0$, but
   the statement puts no condition on $t$, so $t = 0$ is handled by part 1 of `R5N.r5L_*`). Second half: $\vec u \ne 0$ (part 1 of `R5N.r5L_*`) and $\log P > 0$ ($P$ prime,
   `prime_of_mem_PSet` of `U_FACT1`), and the sum is 0, so there are $P$ with $u_P > 0$ and $P'$ with $u_{P'} < 0$; then `pos_weight_of_phiLin` of `U_FACT1`
   (frequencies are nonnegative: `freqSetC_nonneg`).
3. `r5L_bakerC`: of the same form as the first half of step 2, with algebraic coefficients instead
   of rational ones (with `BakerPrimesOn (PSet G)` as hypothesis, `sum_log_alg_eq_zero` of `U_FACT2`).

Hypotheses (written every time): (P2), every class active (`P2Map` of `R5A`), $g \in \mathcal O$ (`InO` of `R5A`), $x$ a maximal point of $f \cdot$ on
`FreqSetC` (`IsMaxFreqC`, no ergodicity). Only `r5L_bakerC` also assumes the case of logarithms of primes of Baker's theorem,
`BakerPrimesOn (PSet G)` (a hypothesis on an external theorem, as in the statement). Neither the base nor (a) appears. The lemmas of the upstream modules
`U_NF`, `U_FACT1`, `U_FACT2`, `U_L1`, `U_HP`, `U_HN` are imported and used.
The modules `U_CVX` and `U_FREQ` are imported but not used in the proofs of this module.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_CVX
import CollatzProof.Buchi.R3.R5N.U_FREQ
import CollatzProof.Buchi.R3.R5N.U_NF
import CollatzProof.Buchi.R3.R5N.U_FACT1
import CollatzProof.Buchi.R3.R5N.U_FACT2
import CollatzProof.Buchi.R3.R5N.U_L1
import CollatzProof.Buchi.R3.R5N.U_HP
import CollatzProof.Buchi.R3.R5N.U_HN

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N.UL2

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A Collatz.Buchi.R3.R5N

/-- If the sum $\sum_{P \in S}a_Pb_P$ with positive weights $b_P$ is 0 and some $a_P \ne 0$, then there are both a positive $a_P$ and a negative $a_{P'}$. -/
lemma pos_and_neg_of_sum_eq_zero (S : Finset ℕ) (a b : ℕ → ℝ) (hb : ∀ P ∈ S, 0 < b P)
    (hsum : ∑ P ∈ S, a P * b P = 0) (hne : ∃ P ∈ S, a P ≠ 0) :
    (∃ P ∈ S, 0 < a P) ∧ ∃ P ∈ S, a P < 0 := by
  obtain ⟨P₀, hP₀, ha₀⟩ := hne
  constructor
  · by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    have hnp : ∀ P ∈ S, a P * b P ≤ 0 := fun P hP =>
      mul_nonpos_of_nonpos_of_nonneg (hcon P hP) (hb P hP).le
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp hsum P₀ hP₀
    rcases mul_eq_zero.mp hz with h | h
    · exact ha₀ h
    · exact (hb P₀ hP₀).ne' h
  · by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    have hnn : ∀ P ∈ S, 0 ≤ a P * b P := fun P hP =>
      mul_nonneg (hcon P hP) (hb P hP).le
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum P₀ hP₀
    rcases mul_eq_zero.mp hz with h | h
    · exact ha₀ h
    · exact (hb P₀ hP₀).ne' h

/-- $\log P > 0$ for a prime $P$ of $\mathcal P$. -/
lemma log_pos_of_mem_PSet {p K M' : ℕ} (G : P2Map p K M') (P : ℕ) (hP : P ∈ PSet G) :
    0 < Real.log (P : ℝ) := by
  have hpr := prime_of_mem_PSet G P hP
  exact Real.log_pos (by exact_mod_cast hpr.one_lt)

/-- $\iota \cdot x = 0$ at a maximal point in $\mathcal O$ (the body of `r5H1C`). -/
lemma dot_iota_eq_zero {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (x : Fin (p ^ K * M') → ℝ)
    (hx : IsMaxFreqC G x) : dotR (iotaVec G) x = 0 :=
  le_antisymm (dot_iota_le_zero G hO x hx) (dot_iota_ge_zero G hO x hx)

/-- $\sum_{P \in \mathcal P}u_P\log P = 0$ at a maximal point in $\mathcal O$. -/
lemma sum_u_log_eq_zero {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (x : Fin (p ^ K * M') → ℝ)
    (hx : IsMaxFreqC G x) : ∑ P ∈ PSet G, phiLin G x P * Real.log P = 0 := by
  have hval : dotR (fvec G) x = 0 := by
    rw [(r5F1C p K M' G).2 x hx, log_gam_eq_zero G hO]
  have hell := dotR_fvec_eq_ell G x
  have h0 : phiLin G x 0 = 0 := by
    rw [phiLin_zero G x]
    exact dot_iota_eq_zero G hO x hx
  rw [hval] at hell
  unfold ellFun at hell
  rw [h0, zero_mul, zero_add] at hell
  exact hell.symm

end Collatz.Buchi.R3.R5N.UL2

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

theorem r5H1C : r5H1C_stmt := by
  intro p K M' G x hO hx
  exact UL2.dot_iota_eq_zero G hO x hx

theorem r5L_2C : r5L_2C_stmt := by
  intro p K M' G x hO hx
  have hsum := UL2.sum_u_log_eq_zero G hO x hx
  have hL1 := r5L_1C p K M' G x hO hx
  refine ⟨hsum, ?_, ?_⟩
  · -- Not in a rational direction
    rintro ⟨t, r, ⟨P₀, hP₀, hr₀⟩, hu⟩
    by_cases ht : t = 0
    · obtain ⟨P, hP, hPne⟩ := hL1.1
      apply hPne
      rw [hu P hP, ht, zero_mul]
    · have hsum' : ∑ P ∈ PSet G, phiLin G x P * Real.log P =
          t * ∑ P ∈ PSet G, (r P : ℝ) * Real.log P := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun P hP => ?_
        rw [hu P hP]
        ring
      rw [hsum'] at hsum
      have hr : ∑ P ∈ PSet G, (r P : ℝ) * Real.log P = 0 :=
        (mul_eq_zero.mp hsum).resolve_left ht
      exact hr₀ (sum_log_rat_eq_zero G r hr P₀ hP₀)
  · -- Positive weight both on classes with $A' > 1$ and on classes with $d' > 1$
    have hnn : ∀ s, 0 ≤ x s := fun s => freqSetC_nonneg G x hx.1 s
    have hpn := UL2.pos_and_neg_of_sum_eq_zero (PSet G) (phiLin G x) (fun P => Real.log (P : ℝ))
      (fun P hP => UL2.log_pos_of_mem_PSet G P hP) hsum hL1.1
    have hw := pos_weight_of_phiLin G x hnn
    exact ⟨hw.1 hpn.1, hw.2 hpn.2⟩

theorem r5L_bakerC : r5L_bakerC_stmt := by
  intro p K M' G x hB hO hx
  rintro ⟨t, β, hβ, ⟨P₀, hP₀, hβ₀⟩, hu⟩
  have hsum := UL2.sum_u_log_eq_zero G hO x hx
  have hL1 := r5L_1C p K M' G x hO hx
  by_cases ht : t = 0
  · obtain ⟨P, hP, hPne⟩ := hL1.1
    apply hPne
    rw [hu P hP, ht, zero_mul]
  · have hsum' : ∑ P ∈ PSet G, phiLin G x P * Real.log P =
        t * ∑ P ∈ PSet G, β P * Real.log P := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [hu P hP]
      ring
    rw [hsum'] at hsum
    have hb : ∑ P ∈ PSet G, β P * Real.log P = 0 :=
      (mul_eq_zero.mp hsum).resolve_left ht
    exact hβ₀ (sum_log_alg_eq_zero G hB β hβ hb P₀ hP₀)

end Collatz.Buchi.R3.R5N
