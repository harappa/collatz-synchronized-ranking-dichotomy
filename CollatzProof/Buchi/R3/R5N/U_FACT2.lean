/-
Implementation of module `U_FACT2` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms) (no holes in the proofs;
adapted from earlier Lean code for `sum_log_rat_eq_zero_S`, `ell_rat_eq_zero'`, `ell_alg_eq_zero_w`, `sum_log_alg_eq_zero_w`). For rational coefficients,
unique factorization (`UFACT2.log_primes_linIndep`, no external hypotheses). For algebraic coefficients, the hypothesis `BakerPrimesOn` of the statement is
used as it is. That the elements of $\mathcal P$ are primes and that $p \notin \mathcal P$ are proved here (the declarations of module `U_FACT1` are not used).
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_FACT1

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N.UFACT2

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A Collatz.Buchi.R3.R5N MeasureTheory Filter Topology

/-! ## §1 Linear independence over $\mathbb Q$ of the logarithms of primes (unique factorization, no hypotheses) -/

/-- The logarithms of distinct primes $q_0, \dots, q_{n-1}$ are linearly independent over $\mathbb Q$. -/
theorem log_primes_linIndep {n : ℕ} (q : Fin n → ℕ) (hq : ∀ i, (q i).Prime)
    (hinj : Function.Injective q) : LinearIndependent ℚ (fun i => Real.log (q i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  -- The common denominator
  set d : ℕ := ∏ i, (g i).den with hd
  have hdpos : 0 < d := Finset.prod_pos (fun i _ => (g i).den_pos)
  have hz : ∀ i, ∃ z : ℤ, (d : ℚ) * g i = z := by
    intro i
    obtain ⟨k, hk⟩ : (g i).den ∣ d := Finset.dvd_prod_of_mem (fun i => (g i).den) (Finset.mem_univ i)
    refine ⟨(k : ℤ) * (g i).num, ?_⟩
    rw [hk]
    push_cast
    rw [mul_comm ((g i).den : ℚ) (k : ℚ), mul_assoc, Rat.den_mul_eq_num]
  choose z hz using hz
  have hzR : ∀ i, (z i : ℝ) = (d : ℝ) * (g i : ℝ) := by
    intro i
    have := congrArg (fun x : ℚ => (x : ℝ)) (hz i)
    push_cast at this
    linarith
  have hg' : ∑ i, (g i : ℝ) * Real.log (q i) = 0 := by
    simpa [Rat.smul_def] using hg
  have hsum : ∑ i, (z i : ℝ) * Real.log (q i) = 0 := by
    simp_rw [hzR]
    calc ∑ i, (d : ℝ) * (g i : ℝ) * Real.log (q i)
        = (d : ℝ) * ∑ i, (g i : ℝ) * Real.log (q i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = 0 := by rw [hg', mul_zero]
  -- The product $X = \prod_iq_i^{z_i}$ is 1
  set X : ℚ := ∏ i, ((q i : ℚ) ^ (z i)) with hX
  have hqpos : ∀ i, (0 : ℝ) < (q i : ℝ) := fun i => by exact_mod_cast (hq i).pos
  have hXR : ((X : ℚ) : ℝ) = ∏ i, ((q i : ℝ) ^ (z i)) := by
    rw [hX, Rat.cast_prod]
    exact Finset.prod_congr rfl (fun i _ => by push_cast; rfl)
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    rw [hXR]; exact Finset.prod_pos (fun i _ => zpow_pos (hqpos i) _)
  have hlog : Real.log (X : ℝ) = 0 := by
    rw [hXR, Real.log_prod (fun i _ => (zpow_pos (hqpos i) _).ne')]
    simp_rw [Real.log_zpow]
    exact hsum
  have hX1 : X = 1 := by
    have := Real.eq_one_of_pos_of_log_eq_zero hXpos hlog
    exact_mod_cast this
  -- The $q_j$-adic valuation
  have : Fact (q j).Prime := ⟨hq j⟩
  have hne : ∀ i, ((q i : ℚ) ^ (z i)) ≠ 0 := fun i =>
    zpow_ne_zero _ (by exact_mod_cast (hq i).ne_zero)
  have key : ∀ s : Finset (Fin n),
      padicValRat (q j) (∏ i ∈ s, ((q i : ℚ) ^ (z i))) = if j ∈ s then z j else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, padicValRat.mul (hne a) (Finset.prod_ne_zero_iff.mpr fun i _ => hne i), ih,
        padicValRat.zpow]
      by_cases haj : a = j
      · subst haj
        simp [ha, padicValRat.self (hq a).one_lt]
      · have hv : padicValRat (q j) (q a : ℚ) = 0 := by
          rw [← padicValRat_of_nat]
          have : Fact (q a).Prime := ⟨hq a⟩
          rw [padicValNat_primes (fun h => haj (hinj h.symm))]
          simp
        have hj : (j ∈ insert a s) ↔ j ∈ s := by
          simp [Finset.mem_insert, Ne.symm haj]
        simp only [hv, mul_zero, zero_add, hj]
  have hval : padicValRat (q j) X = z j := by
    rw [hX]; simpa using key Finset.univ
  rw [hX1, padicValRat.one] at hval
  have h1 := hz j
  rw [← hval] at h1
  push_cast at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h (by exact_mod_cast hdpos.ne')
  · exact h

/-- For primes in a finite set $S$ and rational coefficients: if $\sum_{P \in S}r_P\log P = 0$, then every $r_P = 0$ (no hypotheses). -/
theorem sum_log_rat_eq_zero_S {S : Finset ℕ} (hS : ∀ P ∈ S, P.Prime) (r : ℕ → ℚ)
    (h : ∑ P ∈ S, (r P : ℝ) * Real.log P = 0) : ∀ P ∈ S, r P = 0 := by
  set e : Fin S.card ≃ S := S.equivFin.symm
  have hlin := log_primes_linIndep (fun i => (e i : ℕ)) (fun i => hS _ (e i).2)
    (fun a b hab => e.injective (Subtype.ext hab))
  rw [Fintype.linearIndependent_iff] at hlin
  have h0 := hlin (fun i => r (e i)) (by
    simp only [Rat.smul_def]
    rw [← h, ← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e (fun x : S => (r x : ℝ) * Real.log ((x : ℕ) : ℝ)))
  intro P hP
  have := h0 (e.symm ⟨P, hP⟩)
  simpa using this

/-! ## §2 Properties of $\mathcal P$ -/

theorem prime_of_mem_PSet' {p K M' : ℕ} (G : P2Map p K M') {P : ℕ} (hP : P ∈ PSet G) : P.Prime := by
  unfold PSet at hP
  obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hP
  rcases Finset.mem_union.mp hs with h | h
  · exact Nat.prime_of_mem_primeFactors h
  · exact Nat.prime_of_mem_primeFactors h

/-- $p \notin \mathcal P$ ($A'_s$ and $d'_s$ are the parts with the powers of $p$ removed). -/
theorem p_notMem_PSet' {p K M' : ℕ} (G : P2Map p K M') : p ∉ PSet G := by
  intro hp
  unfold PSet at hp
  obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hp
  have hpr := G.prime
  rcases Finset.mem_union.mp hs with h | h
  · obtain ⟨_, hdvd, _⟩ := Nat.mem_primeFactors.mp h
    have hA : (G.br s).A ≠ 0 := by have := (G.G1 s).1; omega
    have := Nat.not_dvd_ordCompl hpr hA
    rw [Nat.factorization_def _ hpr] at this
    exact this hdvd
  · obtain ⟨_, hdvd, _⟩ := Nat.mem_primeFactors.mp h
    have hd : (G.br s).d ≠ 0 := by have := (G.F2 s).1; omega
    have := Nat.not_dvd_ordCompl hpr hd
    rw [Nat.factorization_def _ hpr] at this
    exact this hdvd

theorem primes_insert_PSet {p K M' : ℕ} (G : P2Map p K M') :
    ∀ P ∈ insert p (PSet G), P.Prime := by
  intro P hP
  rcases Finset.mem_insert.mp hP with rfl | h
  · exact G.prime
  · exact prime_of_mem_PSet' G h

/-! ## §3 Zeros of $\ell$ (rational coordinates, algebraic coordinates) -/

/-- If a point $y$ with rational coordinates (0 outside $\{0\} \cup \mathcal P$) satisfies $\ell(y) = 0$, then $y = 0$ (no external hypotheses). -/
theorem ell_rat_eq_zero' {p K M' : ℕ} (G : P2Map p K M') (y : ℕ → ℝ) (hy : ∀ i, ∃ q : ℚ, y i = q)
    (hsupp : ∀ i, i ≠ 0 → i ∉ PSet G → y i = 0) (h : ellFun G y = 0) : y = 0 := by
  classical
  choose r hr using hy
  have hpP := p_notMem_PSet' G
  let r' : ℕ → ℚ := fun i => if i = p then r 0 else r i
  have h2 : ∑ P ∈ insert p (PSet G), (r' P : ℝ) * Real.log P = 0 := by
    rw [Finset.sum_insert hpP]
    have : ∑ P ∈ PSet G, (r' P : ℝ) * Real.log P = ∑ P ∈ PSet G, y P * Real.log P :=
      Finset.sum_congr rfl (fun P hP => by
        have : P ≠ p := fun e => hpP (e ▸ hP)
        simp [r', this, hr])
    rw [this]
    simpa [r', hr, ellFun] using h
  have h3 := sum_log_rat_eq_zero_S (primes_insert_PSet G) r' h2
  funext i
  by_cases hi0 : i = 0
  · subst hi0
    have := h3 p (Finset.mem_insert_self _ _)
    simp [r'] at this
    simp [hr, this]
  · by_cases hiP : i ∈ PSet G
    · have := h3 i (Finset.mem_insert_of_mem hiP)
      have hip : i ≠ p := fun e => hpP (e ▸ hiP)
      simp [r', hip] at this
      simp [hr, this]
    · simpa using hsupp i hi0 hiP

/-- The same for points with algebraic coordinates: the only hypothesis is `BakerPrimesOn (insert p (PSet G))`. -/
theorem ell_alg_eq_zero_w {p K M' : ℕ} (G : P2Map p K M') (hB : BakerPrimesOn (insert p (PSet G)))
    (y : ℕ → ℝ) (hy : ∀ i, IsAlgebraic ℚ (y i)) (hsupp : ∀ i, i ≠ 0 → i ∉ PSet G → y i = 0)
    (h : ellFun G y = 0) : y = 0 := by
  classical
  have hpP := p_notMem_PSet' G
  let β : ℕ → ℝ := fun i => if i = p then y 0 else y i
  have h1 : ∀ P ∈ insert p (PSet G), IsAlgebraic ℚ (β P) := by
    intro P _
    by_cases hP : P = p
    · simpa [β, hP] using hy 0
    · simpa [β, hP] using hy P
  have h2 : ∑ P ∈ insert p (PSet G), β P * Real.log P = 0 := by
    rw [Finset.sum_insert hpP]
    have : ∑ P ∈ PSet G, β P * Real.log P = ∑ P ∈ PSet G, y P * Real.log P :=
      Finset.sum_congr rfl (fun P hP => by
        have : P ≠ p := fun e => hpP (e ▸ hP)
        simp [β, this])
    rw [this]
    simpa [β, ellFun] using h
  have h3 := hB β h1 h2
  funext i
  by_cases hi0 : i = 0
  · subst hi0
    have := h3 p (Finset.mem_insert_self _ _)
    simpa [β] using this
  · by_cases hiP : i ∈ PSet G
    · have := h3 i (Finset.mem_insert_of_mem hiP)
      have hip : i ≠ p := fun e => hpP (e ▸ hiP)
      simpa [β, hip] using this
    · simpa using hsupp i hi0 hiP

/-- If $\sum_{P \in \mathcal P}\beta_P\log P = 0$ ($\beta_P$ algebraic), then every $\beta_P = 0$: this is `BakerPrimesOn (PSet G)` itself. -/
theorem sum_log_alg_eq_zero_w {p K M' : ℕ} (G : P2Map p K M') (hB : BakerPrimesOn (PSet G)) (β : ℕ → ℝ)
    (hβ : ∀ P ∈ PSet G, IsAlgebraic ℚ (β P)) (h : ∑ P ∈ PSet G, β P * Real.log P = 0) :
    ∀ P ∈ PSet G, β P = 0 :=
  hB β hβ h

end Collatz.Buchi.R3.R5N.UFACT2

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

/-- Rational coefficients: if $\sum_{P \in \mathcal P}r_P\log P = 0$, then every $r_P = 0$ (unique factorization). -/
theorem sum_log_rat_eq_zero {p K M' : ℕ} (G : P2Map p K M') (r : ℕ → ℚ)
    (h : ∑ P ∈ PSet G, (r P : ℝ) * Real.log P = 0) : ∀ P ∈ PSet G, r P = 0 :=
  UFACT2.sum_log_rat_eq_zero_S (fun _ hP => UFACT2.prime_of_mem_PSet' G hP) r h

/-- If a point $y$ with rational coordinates (0 outside $\{0\} \cup \mathcal P$) satisfies $\ell(y) = 0$, then $y = 0$ ($p \notin \mathcal P$). -/
theorem ell_rat_eq_zero {p K M' : ℕ} (G : P2Map p K M') (y : ℕ → ℝ) (hy : ∀ i, ∃ q : ℚ, y i = q)
    (hsupp : ∀ i, i ≠ 0 → i ∉ PSet G → y i = 0) (h : ellFun G y = 0) : y = 0 :=
  UFACT2.ell_rat_eq_zero' G y hy hsupp h

/-- Assuming the case of logarithms of primes of Baker's theorem (`BakerPrimesOn`, $\{p\} \cup \mathcal P$; a weakening), the same holds for algebraic points. -/
theorem ell_alg_eq_zero {p K M' : ℕ} (G : P2Map p K M') (hB : BakerPrimesOn (insert p (PSet G))) (y : ℕ → ℝ)
    (hy : ∀ i, IsAlgebraic ℚ (y i)) (hsupp : ∀ i, i ≠ 0 → i ∉ PSet G → y i = 0) (h : ellFun G y = 0) :
    y = 0 :=
  UFACT2.ell_alg_eq_zero_w G hB y hy hsupp h

/-- Under Baker's theorem for prime logarithms (`BakerPrimesOn`, $\mathcal P$): if $\sum_{P \in \mathcal P}\beta_P\log P = 0$ ($\beta_P$ algebraic), then every $\beta_P = 0$. -/
theorem sum_log_alg_eq_zero {p K M' : ℕ} (G : P2Map p K M') (hB : BakerPrimesOn (PSet G)) (β : ℕ → ℝ)
    (hβ : ∀ P ∈ PSet G, IsAlgebraic ℚ (β P)) (h : ∑ P ∈ PSet G, β P * Real.log P = 0) :
    ∀ P ∈ PSet G, β P = 0 :=
  UFACT2.sum_log_alg_eq_zero_w G hB β hβ h

end Collatz.Buchi.R3.R5N
