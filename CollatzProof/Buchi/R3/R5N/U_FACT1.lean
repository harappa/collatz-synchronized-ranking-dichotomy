/-
Implementation of module `U_FACT1` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
The source in the written proof is the sign rule and
the second half of part 2 of `R5N.r5L_*` (if $u_P > 0$, positive weight on classes with $A'_s > 1$; if $u_P < 0$, positive weight on classes with $d'_s > 1$).

The hypotheses are those of `P2Map` ((P2): $p$ is prime, $\gcd(A_s, M') = 1$. (G1): $A_s \ge 1$, $\gcd(A_s, d_s) = 1$. (F2): $d_s \ge 1$,
$d_s \mid p^KM'$). Only `coprime_ap` ($\gcd(A'_s, pM') = 1$), `dq_dvd` ($d'_s \mid M'$), `UU0.coprime_div`,
`UU0.div_pow_pos`, `UU0.pow_mul_div` of module `U_U0` of `R3/R5A` are used; the lemmas of the upstream modules `U_CVX` and `U_FREQ` are not used.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_CVX
import CollatzProof.Buchi.R3.R5N.U_FREQ

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UFACT1

/-- $A'_s \ge 1$. -/
lemma Ap_pos {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) : 1 ≤ G.Ap s := by
  unfold P2Map.Ap
  exact UU0.div_pow_pos (G.G1 s).1

/-- $d'_s \ge 1$. -/
lemma dq_pos {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) : 1 ≤ G.dq s := by
  unfold P2Map.dq
  exact UU0.div_pow_pos (G.F2 s).1

lemma Ap_ne_zero {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) : G.Ap s ≠ 0 := by
  have := Ap_pos G s; omega

lemma dq_ne_zero {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) : G.dq s ≠ 0 := by
  have := dq_pos G s; omega

/-- Membership in $\mathcal P$. -/
lemma mem_PSet {p K M' : ℕ} (G : P2Map p K M') (P : ℕ) :
    P ∈ PSet G ↔ ∃ s, P ∈ (G.Ap s).primeFactors ∨ P ∈ (G.dq s).primeFactors := by
  unfold PSet
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]

/-- If a prime $P$ divides $A'_s$, then $P \in \mathcal P$. -/
lemma mem_PSet_of_dvd_Ap {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) (P : ℕ) (hP : P.Prime)
    (h : P ∣ G.Ap s) : P ∈ PSet G :=
  (mem_PSet G P).2 ⟨s, Or.inl (Nat.mem_primeFactors.2 ⟨hP, h, Ap_ne_zero G s⟩)⟩

/-- If a prime $P$ divides $d'_s$, then $P \in \mathcal P$. -/
lemma mem_PSet_of_dvd_dq {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) (P : ℕ) (hP : P.Prime)
    (h : P ∣ G.dq s) : P ∈ PSet G :=
  (mem_PSet G P).2 ⟨s, Or.inr (Nat.mem_primeFactors.2 ⟨hP, h, dq_ne_zero G s⟩)⟩

/-- `phiVec` at the coordinate of a prime: $v_P(A'_s) - v_P(d'_s)$. -/
lemma phiVec_prime {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) (P : ℕ) (hP : P.Prime) :
    R5E.phiVec G s P = (padicValNat P (G.Ap s) : ℤ) - (padicValNat P (G.dq s) : ℤ) := by
  simp only [R5E.phiVec, hP.ne_zero, hP, ↓reduceIte]

/-- $\gcd(A'_s, M') = 1$. -/
lemma coprime_Ap_M' {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) : Nat.Coprime (G.Ap s) M' :=
  Nat.Coprime.coprime_dvd_right (dvd_mul_left M' p) (G.coprime_ap s)

/-- $\gcd(A'_s, d'_s) = 1$ (from (G1)). -/
lemma coprime_Ap_dq {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) : Nat.Coprime (G.Ap s) (G.dq s) := by
  have h1 : G.Ap s ∣ (G.br s).A := by
    unfold P2Map.Ap; exact Nat.div_dvd_of_dvd pow_padicValNat_dvd
  have h2 : G.dq s ∣ (G.br s).d := by
    unfold P2Map.dq; exact Nat.div_dvd_of_dvd pow_padicValNat_dvd
  exact Nat.Coprime.coprime_dvd_right h2 (Nat.Coprime.coprime_dvd_left h1 (G.G1 s).2)

/-- The logarithm of a natural number is the sum of $v_P(n)\log P$ over a finite set of primes containing its prime factors. -/
lemma log_nat_eq_sum (n : ℕ) (S : Finset ℕ) (hS : n.primeFactors ⊆ S) (hSp : ∀ P ∈ S, P.Prime) :
    Real.log (n : ℝ) = ∑ P ∈ S, (padicValNat P n : ℝ) * Real.log P := by
  have hsupp : n.factorization.support ⊆ S := by
    rw [Nat.support_factorization]; exact hS
  rw [Real.log_nat_eq_sum_factorization n,
    Finsupp.sum_of_support_subset n.factorization hsupp (fun P t => (t : ℝ) * Real.log P) (fun i _ => by simp)]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [Nat.factorization_def n (hSp P hP)]

end UFACT1

open UFACT1

theorem prime_of_mem_PSet {p K M' : ℕ} (G : P2Map p K M') (P : ℕ) (hP : P ∈ PSet G) : P.Prime := by
  obtain ⟨s, hs | hs⟩ := (mem_PSet G P).1 hP
  · exact Nat.prime_of_mem_primeFactors hs
  · exact Nat.prime_of_mem_primeFactors hs

theorem p_notMem_PSet {p K M' : ℕ} (G : P2Map p K M') : p ∉ PSet G := by
  intro h
  obtain ⟨s, hs | hs⟩ := (mem_PSet G p).1 h
  · have hd : p ∣ G.Ap s := Nat.dvd_of_mem_primeFactors hs
    have hc : Nat.Coprime (G.Ap s) p := Nat.Coprime.coprime_dvd_right (dvd_mul_right p M') (G.coprime_ap s)
    exact ((Nat.Prime.coprime_iff_not_dvd G.prime).1 hc.symm) hd
  · have hd : p ∣ G.dq s := Nat.dvd_of_mem_primeFactors hs
    have hd0 : (G.br s).d ≠ 0 := by have := (G.F2 s).1; omega
    have hc : Nat.Coprime p (G.dq s) := by
      unfold P2Map.dq; exact UU0.coprime_div G.prime hd0
    exact ((Nat.Prime.coprime_iff_not_dvd G.prime).1 hc) hd

theorem phiVec_zero {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) : R5E.phiVec G s 0 = G.iota s := by
  simp only [R5E.phiVec, ↓reduceIte]

theorem phiVec_eq_zero_of_notMem {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) (i : ℕ) (hi0 : i ≠ 0)
    (hi : i ∉ PSet G) : R5E.phiVec G s i = 0 := by
  simp only [R5E.phiVec, hi0, ↓reduceIte]
  split_ifs with hp
  · have hA : ¬ i ∣ G.Ap s := fun hd => hi (mem_PSet_of_dvd_Ap G s i hp hd)
    have hD : ¬ i ∣ G.dq s := fun hd => hi (mem_PSet_of_dvd_dq G s i hp hd)
    rw [padicValNat.eq_zero_of_not_dvd hA, padicValNat.eq_zero_of_not_dvd hD]
    simp
  · rfl

/-- $\log(A_s/d_s) = \iota(s)\log p + \sum_{P \in \mathcal P}e_P(s)\log P$ (prime factorization). -/
theorem fvec_eq {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) :
    fvec G s = (G.iota s : ℝ) * Real.log p + ∑ P ∈ PSet G, (R5E.phiVec G s P : ℝ) * Real.log P := by
  have hA0 : (G.br s).A ≠ 0 := by have := (G.G1 s).1; omega
  have hd0 : (G.br s).d ≠ 0 := by have := (G.F2 s).1; omega
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast G.prime.ne_zero
  -- $A = p^{e}A'$, $d = p^{v}d'$
  have hA : ((G.br s).A : ℝ) = (p : ℝ) ^ padicValNat p (G.br s).A * (G.Ap s : ℝ) := by
    have := UU0.pow_mul_div (p := p) (n := (G.br s).A)
    unfold P2Map.Ap
    exact_mod_cast this.symm
  have hD : ((G.br s).d : ℝ) = (p : ℝ) ^ padicValNat p (G.br s).d * (G.dq s : ℝ) := by
    have := UU0.pow_mul_div (p := p) (n := (G.br s).d)
    unfold P2Map.dq
    exact_mod_cast this.symm
  have hAp0 : (G.Ap s : ℝ) ≠ 0 := by exact_mod_cast Ap_ne_zero G s
  have hdq0 : (G.dq s : ℝ) ≠ 0 := by exact_mod_cast dq_ne_zero G s
  have hSp : ∀ P ∈ PSet G, P.Prime := fun P hP => prime_of_mem_PSet G P hP
  have hlogA : Real.log (G.Ap s : ℝ) = ∑ P ∈ PSet G, (padicValNat P (G.Ap s) : ℝ) * Real.log P :=
    log_nat_eq_sum _ _
      (fun P hP => (mem_PSet G P).2 ⟨s, Or.inl hP⟩) hSp
  have hlogD : Real.log (G.dq s : ℝ) = ∑ P ∈ PSet G, (padicValNat P (G.dq s) : ℝ) * Real.log P :=
    log_nat_eq_sum _ _
      (fun P hP => (mem_PSet G P).2 ⟨s, Or.inr hP⟩) hSp
  have hsl : ((G.slope s : ℚ) : ℝ) = ((G.br s).A : ℝ) / ((G.br s).d : ℝ) := by
    unfold P2Map.slope; push_cast; rfl
  unfold fvec
  rw [hsl, Real.log_div (by exact_mod_cast hA0) (by exact_mod_cast hd0), hA, hD,
    Real.log_mul (pow_ne_zero _ hp0) hAp0, Real.log_mul (pow_ne_zero _ hp0) hdq0, Real.log_pow, Real.log_pow,
    hlogA, hlogD]
  have hphi : ∀ P ∈ PSet G, (R5E.phiVec G s P : ℝ) * Real.log P =
      (padicValNat P (G.Ap s) : ℝ) * Real.log P - (padicValNat P (G.dq s) : ℝ) * Real.log P := by
    intro P hP
    rw [phiVec_prime G s P (hSp P hP), Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    ring
  rw [Finset.sum_congr rfl hphi, Finset.sum_sub_distrib]
  unfold P2Map.iota
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  ring

theorem dotR_fvec_eq_ell {p K M' : ℕ} (G : P2Map p K M') (x : Fin (p ^ K * M') → ℝ) :
    dotR (fvec G) x = ellFun G (phiLin G x) := by
  unfold dotR ellFun phiLin
  simp only [fvec_eq, phiVec_zero, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun s _ => ?_
    ring

theorem phiLin_zero {p K M' : ℕ} (G : P2Map p K M') (x : Fin (p ^ K * M') → ℝ) :
    phiLin G x 0 = dotR (iotaVec G) x := by
  unfold phiLin dotR iotaVec
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [phiVec_zero, mul_comm]

/-- The sign rule: if $P \mid M'$ then $e_P \le 0$; if $P \nmid M$ then $e_P \ge 0$. -/
theorem phiVec_sign {p K M' : ℕ} (G : P2Map p K M') (P : ℕ) (hP : P ∈ PSet G) :
    (P ∣ M' → ∀ s, R5E.phiVec G s P ≤ 0) ∧ (¬ P ∣ M' → ∀ s, 0 ≤ R5E.phiVec G s P) := by
  have hPp := prime_of_mem_PSet G P hP
  refine ⟨fun hM s => ?_, fun hM s => ?_⟩
  · have hA : ¬ P ∣ G.Ap s := by
      intro hd
      have hc : Nat.Coprime P M' := Nat.Coprime.coprime_dvd_left hd (coprime_Ap_M' G s)
      exact hPp.ne_one (Nat.Coprime.eq_one_of_dvd hc hM)
    rw [phiVec_prime G s P hPp, padicValNat.eq_zero_of_not_dvd hA]
    simp
  · have hD : ¬ P ∣ G.dq s := fun hd => hM (dvd_trans hd (G.dq_dvd s))
    rw [phiVec_prime G s P hPp, padicValNat.eq_zero_of_not_dvd hD]
    simp

theorem isPure_iff {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) :
    IsPure G s ↔ ∀ P ∈ PSet G, R5E.phiVec G s P = 0 := by
  constructor
  · rintro ⟨h1, h2⟩ P hP
    rw [phiVec_prime G s P (prime_of_mem_PSet G P hP), h1, h2]
    simp
  · intro h
    have hcop := coprime_Ap_dq G s
    refine ⟨?_, ?_⟩
    · by_contra hne
      obtain ⟨P, hPp, hPd⟩ := Nat.exists_prime_and_dvd hne
      have hmem := mem_PSet_of_dvd_Ap G s P hPp hPd
      have hD : ¬ P ∣ G.dq s := by
        intro hd
        exact hPp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hPd hd)
      have : Fact P.Prime := ⟨hPp⟩
      have h1 := one_le_padicValNat_of_dvd (Ap_ne_zero G s) hPd
      have h0 := h P hmem
      rw [phiVec_prime G s P hPp, padicValNat.eq_zero_of_not_dvd hD] at h0
      omega
    · by_contra hne
      obtain ⟨P, hPp, hPd⟩ := Nat.exists_prime_and_dvd hne
      have hmem := mem_PSet_of_dvd_dq G s P hPp hPd
      have hA : ¬ P ∣ G.Ap s := by
        intro hd
        exact hPp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hd hPd)
      have : Fact P.Prime := ⟨hPp⟩
      have h1 := one_le_padicValNat_of_dvd (dq_ne_zero G s) hPd
      have h0 := h P hmem
      rw [phiVec_prime G s P hPp, padicValNat.eq_zero_of_not_dvd hA] at h0
      omega

/-- For nonnegative frequencies, $\vec u(x) = 0$ ⇔ $x$ is carried by pure classes only. -/
theorem phiLin_eq_zero_iff {p K M' : ℕ} (G : P2Map p K M') (x : Fin (p ^ K * M') → ℝ) (hx : ∀ s, 0 ≤ x s) :
    (∀ P ∈ PSet G, phiLin G x P = 0) ↔ ∀ s, ¬ IsPure G s → x s = 0 := by
  constructor
  · intro h s hs
    by_contra hxs
    have hxpos : 0 < x s := lt_of_le_of_ne (hx s) (Ne.symm hxs)
    have hnp : ∃ P ∈ PSet G, R5E.phiVec G s P ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hs ((isPure_iff G s).2 hc)
    obtain ⟨P, hP, hne⟩ := hnp
    have hsum : ∑ t, x t * (R5E.phiVec G t P : ℝ) = 0 := h P hP
    have hsign := phiVec_sign G P hP
    have hterm : x s * (R5E.phiVec G s P : ℝ) = 0 := by
      by_cases hM : P ∣ M'
      · have hle : ∀ t ∈ (Finset.univ : Finset (Fin (p ^ K * M'))), x t * (R5E.phiVec G t P : ℝ) ≤ 0 :=
          fun t _ => mul_nonpos_of_nonneg_of_nonpos (hx t) (by exact_mod_cast hsign.1 hM t)
        exact (Finset.sum_eq_zero_iff_of_nonpos hle).1 hsum s (Finset.mem_univ s)
      · have hge : ∀ t ∈ (Finset.univ : Finset (Fin (p ^ K * M'))), 0 ≤ x t * (R5E.phiVec G t P : ℝ) :=
          fun t _ => mul_nonneg (hx t) (by exact_mod_cast hsign.2 hM t)
        exact (Finset.sum_eq_zero_iff_of_nonneg hge).1 hsum s (Finset.mem_univ s)
    rcases mul_eq_zero.1 hterm with h0 | h0
    · exact hxs h0
    · exact hne (by exact_mod_cast h0)
  · intro h P hP
    unfold phiLin
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : IsPure G s
    · rw [(isPure_iff G s).1 hs P hP]; simp
    · rw [h s hs]; simp

/-- If some prime has $u_P > 0$, there is positive weight on classes with $A'_s > 1$; if $u_P < 0$, positive weight on classes with $d'_s > 1$. -/
theorem pos_weight_of_phiLin {p K M' : ℕ} (G : P2Map p K M') (x : Fin (p ^ K * M') → ℝ) (hx : ∀ s, 0 ≤ x s) :
    ((∃ P ∈ PSet G, 0 < phiLin G x P) → ∃ s, 1 < G.Ap s ∧ 0 < x s) ∧
      ((∃ P ∈ PSet G, phiLin G x P < 0) → ∃ s, 1 < G.dq s ∧ 0 < x s) := by
  refine ⟨fun ⟨P, hP, hpos⟩ => ?_, fun ⟨P, hP, hneg⟩ => ?_⟩
  · have hPp := prime_of_mem_PSet G P hP
    have hex : ∃ s, 0 < x s * (R5E.phiVec G s P : ℝ) := by
      by_contra hc
      push Not at hc
      have : phiLin G x P ≤ 0 := Finset.sum_nonpos fun s _ => hc s
      linarith
    obtain ⟨s, hs⟩ := hex
    have hxs : 0 < x s := by
      by_contra h0
      have : x s = 0 := le_antisymm (not_lt.1 h0) (hx s)
      rw [this, zero_mul] at hs
      exact lt_irrefl _ hs
    have hphi : 0 < (R5E.phiVec G s P : ℝ) := (pos_iff_pos_of_mul_pos hs).1 hxs
    have hphi' : 0 < R5E.phiVec G s P := by exact_mod_cast hphi
    rw [phiVec_prime G s P hPp] at hphi'
    have hv : 1 ≤ padicValNat P (G.Ap s) := by omega
    have hd : P ∣ G.Ap s := dvd_of_one_le_padicValNat hv
    have hle : P ≤ G.Ap s := Nat.le_of_dvd (Ap_pos G s) hd
    exact ⟨s, lt_of_lt_of_le hPp.one_lt hle, hxs⟩
  · have hPp := prime_of_mem_PSet G P hP
    have hex : ∃ s, x s * (R5E.phiVec G s P : ℝ) < 0 := by
      by_contra hc
      push Not at hc
      have : 0 ≤ phiLin G x P := Finset.sum_nonneg fun s _ => hc s
      linarith
    obtain ⟨s, hs⟩ := hex
    have hxs : 0 < x s := by
      by_contra h0
      have : x s = 0 := le_antisymm (not_lt.1 h0) (hx s)
      rw [this, zero_mul] at hs
      exact lt_irrefl _ hs
    have hphi : (R5E.phiVec G s P : ℝ) < 0 := by
      by_contra h0
      have : 0 ≤ x s * (R5E.phiVec G s P : ℝ) := mul_nonneg hxs.le (not_lt.1 h0)
      linarith
    have hphi' : R5E.phiVec G s P < 0 := by exact_mod_cast hphi
    rw [phiVec_prime G s P hPp] at hphi'
    have hv : 1 ≤ padicValNat P (G.dq s) := by omega
    have hd : P ∣ G.dq s := dvd_of_one_le_padicValNat hv
    have hle : P ≤ G.dq s := Nat.le_of_dvd (dq_pos G s) hd
    exact ⟨s, lt_of_lt_of_le hPp.one_lt hle, hxs⟩

theorem freqSetC_nonneg {p K M' : ℕ} (G : P2Map p K M') (x : Fin (p ^ K * M') → ℝ) (hx : x ∈ FreqSetC G)
    (s : Fin (p ^ K * M')) : 0 ≤ x s := by
  have h1 : x ∈ convexHull ℝ (wfreq '' LangLen G 1) := by
    unfold FreqSetC at hx
    exact Set.mem_iInter₂.1 hx 1 le_rfl
  have hsub : wfreq '' LangLen G 1 ⊆ {y : Fin (p ^ K * M') → ℝ | 0 ≤ y s} := by
    rintro _ ⟨W, _, rfl⟩
    show 0 ≤ wfreq W s
    unfold wfreq
    positivity
  have hconv : Convex ℝ {y : Fin (p ^ K * M') → ℝ | 0 ≤ y s} := by
    intro y hy z hz a b ha hb _
    have hy' : 0 ≤ y s := hy
    have hz' : 0 ≤ z s := hz
    show 0 ≤ (a • y + b • z) s
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    positivity
  exact convexHull_min hsub hconv h1

end Collatz.Buchi.R3.R5N
