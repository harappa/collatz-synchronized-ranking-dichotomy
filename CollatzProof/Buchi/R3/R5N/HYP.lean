import CollatzProof.Buchi.R3.R5N.Statements
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Computability.DFA

/-!
# Module `R5N.HYP`: implications between the hypotheses on external theorems

Proves the three implications listed below (their statements are in `Statements.lean`).

* `bakerPrimeHyp_of_bakerHyp : bakerPrimeHyp_of_bakerHyp_stmt` (`BakerHyp → BakerPrimeHyp`). The linear independence over $\mathbb Q$
  of the logarithms of distinct primes is proved by unique factorization (`UHYP.log_primes_linIndep`, no hypotheses).
* `parikhHull_of_parikh : parikhHull_of_parikh_stmt` (`ParikhHyp → ParikhHullHyp`). Semilinear sets have bounded pumping (`UHYP.pumpV_of_semilinear`), and
  the closed convex hull of the frequencies of a $V$ with bounded pumping and $0 \notin V$ is a polytope with rational vertices (`UHYP.ratPolytope_of_pumpV`).
* `parikhHull_of_pump : parikhHull_of_pump_stmt` (`CFPumpHyp → ParikhHullHyp`, a route not through Parikh's theorem).

Also: properties of `BakerPrimesOn` (monotonicity, at most one prime, the equivalence for two primes), the hull of frequencies for regular languages (`regHull`,
no external hypotheses, Mathlib's `DFA.pumping_lemma`), and corollaries in the original forms of the hypotheses (`BakerHyp`, `ParikhHyp`): `r5Lp_alg_ofBaker`,
`r5Lp_algC_ofBaker`, `r5L_baker_ofBaker`, `r5L_bakerC_ofBaker`, `r5O_cf_ofParikh` (taking the statements as hypotheses). Auxiliary lemmas are in the namespace `UHYP`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N.UHYP

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A Collatz.Buchi.R3.R5N MeasureTheory
open scoped Pointwise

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

/-! ## §2 The elements of $\mathcal P$ are primes -/

theorem prime_of_mem_PSet {p K M' : ℕ} (G : P2Map p K M') {P : ℕ} (hP : P ∈ PSet G) : P.Prime := by
  unfold PSet at hP
  obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hP
  rcases Finset.mem_union.mp hs with h | h
  · exact Nat.prime_of_mem_primeFactors h
  · exact Nat.prime_of_mem_primeFactors h

theorem primes_insert_PSet {p K M' : ℕ} (G : P2Map p K M') :
    ∀ P ∈ insert p (PSet G), P.Prime := by
  intro P hP
  rcases Finset.mem_insert.mp hP with rfl | h
  · exact G.prime
  · exact prime_of_mem_PSet G h

/-! ## §3 The lemma on the hull of frequencies (from the pumping form to a polytope with rational vertices) -/

/-- The frequency $v/\lvert v\rvert$ of a vector ($\lvert v\rvert = \sum_sv_s$; 0 for $v = 0$). -/
noncomputable def vfreq {n : ℕ} (v : Fin n → ℕ) : Fin n → ℝ := fun s => (v s : ℝ) / ((∑ t, v t : ℕ) : ℝ)

/-- The pumping form (a set of vectors $V$, bound $c$): every $v \in V$ with $\lvert v\rvert \ge c$ can be written $v = v' + e$ ($v' \in V$, $e \ne 0$,
$\lvert e\rvert \le c$, $v' + ke \in V$ for every $k$). -/
def PumpV {n : ℕ} (V : Set (Fin n → ℕ)) (c : ℕ) : Prop :=
  ∀ v ∈ V, c ≤ ∑ s, v s → ∃ v' e : Fin n → ℕ, v' ∈ V ∧ e ≠ 0 ∧ ∑ s, e s ≤ c ∧ v = v' + e ∧
    ∀ k : ℕ, v' + k • e ∈ V

theorem sum_pos_of_ne_zero {n : ℕ} {e : Fin n → ℕ} (he : e ≠ 0) : 0 < ∑ s, e s := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp he
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hs) (Finset.single_le_sum (fun t _ => Nat.zero_le (e t))
    (Finset.mem_univ s))

theorem vfreq_add {n : ℕ} (v e : Fin n → ℕ) (hv : 0 < ∑ s, v s) (he : 0 < ∑ s, e s) :
    vfreq (v + e) = (((∑ s, v s : ℕ) : ℝ) / ((∑ s, v s : ℕ) + (∑ s, e s : ℕ) : ℝ)) • vfreq v +
      (((∑ s, e s : ℕ) : ℝ) / ((∑ s, v s : ℕ) + (∑ s, e s : ℕ) : ℝ)) • vfreq e := by
  have hsum : (∑ s, (v + e) s) = (∑ s, v s) + ∑ s, e s := by
    simp [Finset.sum_add_distrib]
  have hA : (0 : ℝ) < ((∑ s, v s : ℕ) : ℝ) := by exact_mod_cast hv
  have hB : (0 : ℝ) < ((∑ s, e s : ℕ) : ℝ) := by exact_mod_cast he
  funext s
  have e1 : vfreq (v + e) s = ((v s : ℝ) + e s) / (((∑ t, v t : ℕ) : ℝ) + ((∑ t, e t : ℕ) : ℝ)) := by
    simp only [vfreq]
    rw [hsum]
    simp only [Pi.add_apply, Nat.cast_add]
  rw [e1]
  simp only [vfreq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  generalize ((∑ t, v t : ℕ) : ℝ) = A at *
  generalize ((∑ t, e t : ℕ) : ℝ) = B at *
  have hAB : A + B ≠ 0 := by linarith
  field_simp

theorem tendsto_vfreq_pump {n : ℕ} (v e : Fin n → ℕ) (he : 0 < ∑ s, e s) :
    Filter.Tendsto (fun k : ℕ => vfreq (v + k • e)) Filter.atTop (nhds (vfreq e)) := by
  rw [tendsto_pi_nhds]
  intro s
  have hsum : ∀ k : ℕ, (∑ t, (v + k • e) t) = (∑ t, v t) + k * ∑ t, e t := by
    intro k; simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hB : (0 : ℝ) < ((∑ t, e t : ℕ) : ℝ) := by exact_mod_cast he
  have h1 : Filter.Tendsto
      (fun k : ℕ => ((v s : ℝ) / k + e s) / (((∑ t, v t : ℕ) : ℝ) / k + ((∑ t, e t : ℕ) : ℝ)))
      Filter.atTop (nhds ((0 + (e s : ℝ)) / (0 + ((∑ t, e t : ℕ) : ℝ)))) := by
    apply Filter.Tendsto.div
    · exact (tendsto_const_div_atTop_nhds_zero_nat _).add tendsto_const_nhds
    · exact (tendsto_const_div_atTop_nhds_zero_nat _).add tendsto_const_nhds
    · simpa using hB.ne'
  simp only [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : vfreq (v + k • e) s =
      ((v s : ℝ) + k * e s) / (((∑ t, v t : ℕ) : ℝ) + k * ((∑ t, e t : ℕ) : ℝ)) := by
    simp only [vfreq]
    rw [hsum k]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
  rw [e1]
  have hA0 : (0 : ℝ) ≤ ((∑ t, v t : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize ((∑ t, v t : ℕ) : ℝ) = A at *
  generalize ((∑ t, e t : ℕ) : ℝ) = B at *
  have hd1 : A / k + B ≠ 0 := by have : 0 ≤ A / k := div_nonneg hA0 hk'.le; linarith
  have hd2 : A + k * B ≠ 0 := by have : 0 < k * B := mul_pos hk' hB; linarith
  have hk0 : (k : ℝ) ≠ 0 := hk'.ne'
  field_simp

/-- **The lemma on the hull of frequencies**: if $V$ has the pumping form and $0 \notin V$, the closed convex hull of frequencies is a polytope with rational vertices. -/
theorem ratPolytope_of_pumpV {n : ℕ} (V : Set (Fin n → ℕ)) (c : ℕ) (h0 : (0 : Fin n → ℕ) ∉ V)
    (hP : PumpV V c) : R5E.RatPolytope (closure (convexHull ℝ (vfreq '' V))) := by
  classical
  set C := closure (convexHull ℝ (vfreq '' V)) with hC
  have hCc : Convex ℝ C := (convex_convexHull ℝ _).closure
  set Bx : Set (Fin n → ℕ) := Set.Icc 0 (fun _ => c) with hBxd
  have hBx : Bx.Finite := Set.finite_Icc _ _
  have hle : ∀ v : Fin n → ℕ, ∑ t, v t ≤ c → v ∈ Bx := by
    intro v hv
    refine ⟨fun s => Nat.zero_le _, fun s => ?_⟩
    exact le_trans (Finset.single_le_sum (fun t _ => Nat.zero_le (v t)) (Finset.mem_univ s)) hv
  set D0 : Set (Fin n → ℕ) := {v | v ∈ V ∧ ∑ s, v s < c} with hD0
  set D1 : Set (Fin n → ℕ) := {e | e ≠ 0 ∧ ∑ s, e s ≤ c ∧ vfreq e ∈ C} with hD1
  have hsub : D0 ∪ D1 ⊆ Bx := by
    rintro v (hv | hv)
    · exact hle v hv.2.le
    · exact hle v hv.2.1
  set Fs : Set (Fin n → ℝ) := vfreq '' (D0 ∪ D1) with hFsd
  have hFs : Fs.Finite := (hBx.subset hsub).image _
  refine ⟨hFs.toFinset, ?_, ?_⟩
  · intro x hx i
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨u, _, rfl⟩ := hx
    exact ⟨(u i : ℚ) / ((∑ t, u t : ℕ) : ℚ), by simp [vfreq]⟩
  · rw [hFs.coe_toFinset]
    apply Set.Subset.antisymm
    · apply closure_minimal _ (hFs.isCompact_convexHull ℝ).isClosed
      apply convexHull_min _ (convex_convexHull ℝ _)
      have key : ∀ N, ∀ v ∈ V, ∑ s, v s = N → vfreq v ∈ convexHull ℝ Fs := by
        intro N
        induction N using Nat.strong_induction_on with
        | _ N ih =>
          intro v hv hN
          by_cases hlt : N < c
          · exact subset_convexHull ℝ _ ⟨v, Or.inl ⟨hv, hN ▸ hlt⟩, rfl⟩
          · obtain ⟨v', e, hv', he0, hec, hve, hk⟩ := hP v hv (by omega)
            have hEpos : 0 < ∑ s, e s := sum_pos_of_ne_zero he0
            have hv'0 : v' ≠ 0 := fun h => h0 (h ▸ hv')
            have hV'pos : 0 < ∑ s, v' s := sum_pos_of_ne_zero hv'0
            have hsum : ∑ s, v s = ∑ s, v' s + ∑ s, e s := by
              rw [hve]; simp [Finset.sum_add_distrib]
            have h1 : vfreq v' ∈ convexHull ℝ Fs := ih _ (by omega) v' hv' rfl
            have h2 : vfreq e ∈ convexHull ℝ Fs := by
              apply subset_convexHull
              refine ⟨e, Or.inr ⟨he0, hec, ?_⟩, rfl⟩
              apply mem_closure_of_tendsto (tendsto_vfreq_pump v' e hEpos)
              exact Filter.Eventually.of_forall (fun k => subset_convexHull ℝ _ ⟨_, hk k, rfl⟩)
            rw [hve, vfreq_add v' e hV'pos hEpos]
            have hA : (0 : ℝ) < ((∑ s, v' s : ℕ) : ℝ) := by exact_mod_cast hV'pos
            have hB : (0 : ℝ) < ((∑ s, e s : ℕ) : ℝ) := by exact_mod_cast hEpos
            apply convex_convexHull ℝ Fs h1 h2 (by positivity) (by positivity)
            field_simp
      rintro _ ⟨v, hv, rfl⟩
      exact key _ v hv rfl
    · apply convexHull_min _ hCc
      rintro _ ⟨v, hv | hv, rfl⟩
      · exact subset_closure (subset_convexHull ℝ _ ⟨v, hv.1, rfl⟩)
      · exact hv.2.2

/-! ## §4 From words to Parikh vectors -/

/-- The Parikh vector of a word (the same as the map of `ParikhHyp`). -/
def pvec {n : ℕ} (w : List (Fin n)) : Fin n → ℕ := fun a => w.count a

theorem sum_pvec {n : ℕ} (w : List (Fin n)) : ∑ a, pvec w a = w.length := by
  induction w with
  | nil => simp [pvec]
  | cons b w ih =>
    simp only [pvec, List.count_cons, Finset.sum_add_distrib, List.length_cons] at ih ⊢
    rw [ih]
    simp [beq_iff_eq]

theorem wfreq_eq_vfreq {n : ℕ} (w : List (Fin n)) : wfreq w = vfreq (pvec w) := by
  funext s
  simp only [wfreq, vfreq, sum_pvec]
  rfl

theorem pvec_append {n : ℕ} (u w : List (Fin n)) : pvec (u ++ w) = pvec u + pvec w := by
  funext a; simp [pvec, List.count_append]

theorem pvec_wpow {n : ℕ} (u : List (Fin n)) (k : ℕ) : pvec (wpow u k) = k • pvec u := by
  funext a
  simp [pvec, wpow, List.count_flatten, List.map_replicate, List.sum_replicate]

theorem image_wfreq {n : ℕ} (L : Language (Fin n)) :
    wfreq '' {w | w ∈ L} = vfreq '' (pvec '' {w | w ∈ L}) := by
  rw [Set.image_image]
  exact Set.image_congr (fun w _ => wfreq_eq_vfreq w)

theorem zero_notMem_pvec {n : ℕ} (L : Language (Fin n)) (hL : [] ∉ L) :
    (0 : Fin n → ℕ) ∉ pvec '' {w | w ∈ L} := by
  rintro ⟨w, hw, h0⟩
  have hlen : w.length = 0 := by rw [← sum_pvec, h0]; simp
  exact hL (List.length_eq_zero_iff.mp hlen ▸ hw)

/-- From pumping of words to pumping of vectors. -/
theorem pumpV_of_words {n : ℕ} (L : Language (Fin n)) (c : ℕ)
    (h : ∀ w ∈ L, c ≤ w.length → ∃ w' e : List (Fin n), w' ∈ L ∧ e ≠ [] ∧ e.length ≤ c ∧
      pvec w = pvec w' + pvec e ∧ ∀ k : ℕ, ∃ wk ∈ L, pvec wk = pvec w' + k • pvec e) :
    PumpV (pvec '' {w | w ∈ L}) c := by
  rintro _ ⟨w, hw, rfl⟩ hc
  rw [sum_pvec] at hc
  obtain ⟨w', e, hw', he, hec, hsum, hk⟩ := h w hw hc
  refine ⟨pvec w', pvec e, ⟨w', hw', rfl⟩, ?_, by rw [sum_pvec]; exact hec, hsum, ?_⟩
  · intro h0
    have : e.length = 0 := by rw [← sum_pvec, h0]; simp
    exact he (List.length_eq_zero_iff.mp this)
  · intro k
    obtain ⟨wk, hwk, hpk⟩ := hk k
    exact ⟨wk, hwk, hpk⟩

/-! ## §5 Pumping of semilinear sets -/

/-- A nonzero element of the generated additive submonoid is of the form (something) plus one (nonzero) generator. -/
theorem closure_decomp {n : ℕ} (T : Set (Fin n → ℕ)) {m : Fin n → ℕ} (hm : m ∈ AddSubmonoid.closure T)
    (h0 : m ≠ 0) : ∃ p ∈ T, p ≠ 0 ∧ ∃ m' ∈ AddSubmonoid.closure T, m = p + m' := by
  refine AddSubmonoid.closure_induction
    (motive := fun m _ => m ≠ 0 → ∃ p ∈ T, p ≠ 0 ∧ ∃ m' ∈ AddSubmonoid.closure T, m = p + m')
    ?_ ?_ ?_ hm h0
  · intro x hx hx0
    exact ⟨x, hx, hx0, 0, zero_mem _, (add_zero x).symm⟩
  · intro h; exact absurd rfl h
  · intro x y hx hy ihx ihy hxy
    by_cases hx0 : x = 0
    · subst hx0
      rw [zero_add] at hxy ⊢
      exact ihy hxy
    · obtain ⟨p, hp, hp0, m', hm', rfl⟩ := ihx hx0
      exact ⟨p, hp, hp0, m' + y, add_mem hm' hy, by rw [add_assoc]⟩

/-- Semilinear sets have the pumping form. -/
theorem pumpV_of_semilinear {n : ℕ} (V : Set (Fin n → ℕ)) (hV : IsSemilinearSet V) : ∃ c, PumpV V c := by
  classical
  obtain ⟨S, hlin, rfl⟩ := isSemilinearSet_iff.mp hV
  have hrep : ∀ t ∈ S, ∃ (a : Fin n → ℕ) (T : Finset (Fin n → ℕ)),
      t = a +ᵥ (AddSubmonoid.closure (T : Set (Fin n → ℕ)) : Set (Fin n → ℕ)) :=
    fun t ht => isLinearSet_iff.mp (hlin t ht)
  choose a T hat using hrep
  let nrm : (Fin n → ℕ) → ℕ := fun x => ∑ s, x s
  refine ⟨∑ t ∈ S.attach, (nrm (a t.1 t.2) + 1 + ∑ q ∈ T t.1 t.2, nrm q), ?_⟩
  intro v hv hc
  obtain ⟨t, htS, hvt⟩ := Set.mem_sUnion.mp hv
  have htS' : t ∈ S := htS
  have hbound : nrm (a t htS') + 1 + ∑ q ∈ T t htS', nrm q ≤
      ∑ t ∈ S.attach, (nrm (a t.1 t.2) + 1 + ∑ q ∈ T t.1 t.2, nrm q) :=
    Finset.single_le_sum (f := fun t : S => nrm (a t.1 t.2) + 1 + ∑ q ∈ T t.1 t.2, nrm q)
      (fun _ _ => Nat.zero_le _) (Finset.mem_attach S ⟨t, htS'⟩)
  have hvt' := hvt
  rw [hat t htS'] at hvt'
  obtain ⟨m, hm, hvm⟩ := Set.mem_vadd_set.mp hvt'
  rw [vadd_eq_add] at hvm
  have hnv : nrm v = nrm (a t htS') + nrm m := by
    rw [← hvm]; simp [nrm, Finset.sum_add_distrib]
  have hcv : nrm (a t htS') + 1 + ∑ q ∈ T t htS', nrm q ≤ nrm v := le_trans hbound hc
  have hm0 : m ≠ 0 := by
    intro h
    rw [h] at hnv
    have : nrm 0 = 0 := by simp [nrm]
    omega
  obtain ⟨p, hpT, hp0, m', hm', hmp⟩ := closure_decomp _ hm hm0
  have hmem : ∀ x ∈ AddSubmonoid.closure (T t htS' : Set (Fin n → ℕ)),
      a t htS' + x ∈ ⋃₀ (S : Set (Set (Fin n → ℕ))) := by
    intro x hx
    refine Set.mem_sUnion.mpr ⟨t, htS, ?_⟩
    have key : a t htS' + x ∈
        a t htS' +ᵥ (AddSubmonoid.closure (T t htS' : Set (Fin n → ℕ)) : Set (Fin n → ℕ)) :=
      Set.mem_vadd_set.mpr ⟨x, hx, by rw [vadd_eq_add]⟩
    exact (congrArg (fun u : Set (Fin n → ℕ) => a t htS' + x ∈ u) (hat t htS')).mpr key
  refine ⟨a t htS' + m', p, hmem m' hm', hp0, ?_, ?_, ?_⟩
  · have : nrm p ≤ ∑ q ∈ T t htS', nrm q :=
      Finset.single_le_sum (f := nrm) (fun _ _ => Nat.zero_le _) hpT
    change nrm p ≤ _
    have := hbound
    omega
  · rw [← hvm, hmp]; abel
  · intro k
    have : m' + k • p ∈ AddSubmonoid.closure (T t htS' : Set (Fin n → ℕ)) :=
      add_mem hm' (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure hpT) k)
    have h2 := hmem _ this
    rwa [← add_assoc] at h2

end Collatz.Buchi.R3.R5N.UHYP

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory

/-! ## §6 The form of Baker's theorem that is used -/

/-- **`BakerHyp ⇒ BakerPrimeHyp`**: the linear independence over $\mathbb Q$ of the logarithms of primes is `UHYP.log_primes_linIndep` (unique factorization). -/
theorem bakerPrimeHyp_of_bakerHyp : bakerPrimeHyp_of_bakerHyp_stmt := by
  intro hB S hS β hβ hsum
  set e : Fin S.card ≃ S := S.equivFin.symm
  have hlin := UHYP.log_primes_linIndep (fun i => (e i : ℕ)) (fun i => hS _ (e i).2)
    (fun a b hab => e.injective (Subtype.ext hab))
  have h0 := hB S.card (fun i => ((e i : ℕ) : ℝ)) (fun i => β (e i))
    (fun i => ⟨by exact_mod_cast (hS _ (e i).2).pos, isAlgebraic_natCast _⟩) hlin
    (fun i => hβ _ (e i).2) (by
      rw [← hsum, ← Finset.sum_coe_sort S]
      exact Equiv.sum_comp e (fun x : S => β x * Real.log ((x : ℕ) : ℝ)))
  intro P hP
  have := h0 (e.symm ⟨P, hP⟩)
  simpa using this

/-- Passing to a smaller set: if $S \subseteq T$, then `BakerPrimesOn T` gives `BakerPrimesOn S`. -/
theorem BakerPrimesOn.mono {S T : Finset ℕ} (hST : S ⊆ T) (hT : BakerPrimesOn T) : BakerPrimesOn S := by
  classical
  intro β hβ hsum P hP
  let β' : ℕ → ℝ := fun P => if P ∈ S then β P else 0
  have h1 : ∀ P ∈ T, IsAlgebraic ℚ (β' P) := by
    intro P _
    by_cases h : P ∈ S
    · simpa [β', h] using hβ P h
    · simpa [β', h] using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℝ))
  have h2 : ∑ P ∈ T, β' P * Real.log P = 0 := by
    rw [← Finset.sum_subset hST (fun x _ hx => by simp [β', hx])]
    rw [← hsum]
    exact Finset.sum_congr rfl (fun x hx => by simp [β', hx])
  have := hT β' h1 h2 P (hST hP)
  simpa [β', hP] using this

/-- With at most one prime it holds without hypotheses. -/
theorem bakerPrimesOn_of_card_le_one {S : Finset ℕ} (hS : ∀ P ∈ S, P.Prime) (hc : S.card ≤ 1) :
    BakerPrimesOn S := by
  intro β _ hsum P hP
  have hSP : S = {P} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hP, fun x hx => Finset.card_le_one.mp hc x hx P hP⟩
  rw [hSP, Finset.sum_singleton] at hsum
  have hlog : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (hS P hP).one_lt)
  rcases mul_eq_zero.mp hsum with h | h
  · exact h
  · exact absurd h hlog.ne'

/-- With two primes, `BakerPrimesOn` is equivalent to "$\log P/\log Q$ is not an algebraic number" (the form of a corollary of Gelfond–Schneider). -/
theorem bakerPrimesOn_pair_iff {P Q : ℕ} (hP : P.Prime) (hQ : Q.Prime) (hPQ : P ≠ Q) :
    BakerPrimesOn {P, Q} ↔ ¬ IsAlgebraic ℚ (Real.log P / Real.log Q) := by
  have hlP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast hP.one_lt)
  have hlQ : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast hQ.one_lt)
  constructor
  · intro hB hc
    set c := Real.log P / Real.log Q
    let β : ℕ → ℝ := fun x => if x = P then 1 else -c
    have h1 : ∀ x ∈ ({P, Q} : Finset ℕ), IsAlgebraic ℚ (β x) := by
      intro x _
      by_cases hx : x = P
      · simpa [β, hx] using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℝ))
      · simpa [β, hx] using hc.neg
    have h2 : ∑ x ∈ ({P, Q} : Finset ℕ), β x * Real.log x = 0 := by
      rw [Finset.sum_pair hPQ]
      simp only [β, c, ↓reduceIte, Ne.symm hPQ]
      field_simp
      ring
    have := hB β h1 h2 P (by simp)
    simp [β] at this
  · intro hn β hβ hsum
    rw [Finset.sum_pair hPQ] at hsum
    have hβP := hβ P (by simp)
    have hβQ := hβ Q (by simp)
    have hP0 : β P = 0 := by
      by_contra hne
      apply hn
      have hdiv : Real.log P / Real.log Q = -β Q * (β P)⁻¹ := by
        field_simp
        linarith
      rw [hdiv]
      exact hβQ.neg.mul hβP.inv
    have hQ0 : β Q = 0 := by
      rw [hP0, zero_mul, zero_add] at hsum
      rcases mul_eq_zero.mp hsum with h | h
      · exact h
      · exact absurd h hlQ.ne'
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hP0
    · rw [Finset.mem_singleton.mp hx]; exact hQ0

/-! ## §7 The form of Parikh's theorem that is used -/

/-- **`ParikhHyp ⇒ ParikhHullHyp`**: semilinear Parikh images have bounded pumping, and the closed convex hull of frequencies is a polytope with rational vertices. -/
theorem parikhHull_of_parikh : parikhHull_of_parikh_stmt := by
  intro hP n L hcf hL
  rw [UHYP.image_wfreq]
  obtain ⟨c, hc⟩ := UHYP.pumpV_of_semilinear _ (hP n L hcf)
  exact UHYP.ratPolytope_of_pumpV _ c (UHYP.zero_notMem_pvec L hL) hc

/-- **`CFPumpHyp ⇒ ParikhHullHyp`** (a route not through Parikh's theorem). -/
theorem parikhHull_of_pump : parikhHull_of_pump_stmt := by
  intro hP n L hcf hL
  rw [UHYP.image_wfreq]
  obtain ⟨c, hc⟩ := hP n L hcf
  refine UHYP.ratPolytope_of_pumpV _ c (UHYP.zero_notMem_pvec L hL) (UHYP.pumpV_of_words L c ?_)
  intro w hw hlen
  obtain ⟨x, u, y, v, z, rfl, huv, huyv, hk⟩ := hc w hw hlen
  refine ⟨x ++ y ++ z, u ++ v, by simpa [wpow] using hk 0, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h] at huv
    simp at huv
  · simp only [List.length_append] at huyv ⊢
    omega
  · simp only [UHYP.pvec_append]; abel
  · intro k
    refine ⟨_, hk k, ?_⟩
    simp only [UHYP.pvec_append, UHYP.pvec_wpow, smul_add]
    abel

/-- **Regular languages (no hypotheses)**: for a regular language without the empty word, the closed convex hull of word frequencies is a polytope with rational vertices. -/
theorem regHull {n : ℕ} (L : Language (Fin n)) (hreg : L.IsRegular) (hL : [] ∉ L) :
    R5E.RatPolytope (closure (convexHull ℝ (wfreq '' {w | w ∈ L}))) := by
  obtain ⟨σ, hσ, M, rfl⟩ := hreg
  rw [UHYP.image_wfreq]
  refine UHYP.ratPolytope_of_pumpV _ (Fintype.card σ) (UHYP.zero_notMem_pvec _ hL)
    (UHYP.pumpV_of_words _ _ ?_)
  intro w hw hlen
  obtain ⟨a, b, c, rfl, hab, hb, hsub⟩ := M.pumping_lemma hw hlen
  have hpump : ∀ k : ℕ, a ++ wpow b k ++ c ∈ M.accepts := by
    intro k
    apply hsub
    refine Language.mem_mul.mpr ⟨a ++ wpow b k, ?_, c, rfl, rfl⟩
    refine Language.mem_mul.mpr ⟨a, rfl, wpow b k, ?_, rfl⟩
    exact Language.mem_kstar.mpr ⟨List.replicate k b, rfl, fun y hy => (List.eq_of_mem_replicate hy : y = b)⟩
  refine ⟨a ++ c, b, by simpa [wpow] using hpump 0, hb, by omega, ?_, ?_⟩
  · simp only [UHYP.pvec_append]; abel
  · intro k
    refine ⟨_, hpump k, ?_⟩
    simp only [UHYP.pvec_append, UHYP.pvec_wpow]
    abel

/-! ## §8 Corollaries in the original forms of the hypotheses (`BakerHyp`, `ParikhHyp`) -/

/-- The parenthetical of Corollary `R5N.r5Lp` (measure form), in the form with the original hypothesis `BakerHyp`. -/
theorem r5Lp_alg_ofBaker (h : r5Lp_alg_stmt) :
    ∀ (p K M' : ℕ) (G : P2Map p K M'), BakerHyp → IsAlgPolytope (R5E.USet G) → ¬ G.InO :=
  fun p K M' G hB hA => h p K M' G (bakerPrimeHyp_of_bakerHyp hB _ (UHYP.primes_insert_PSet G)) hA

/-- The parenthetical of Corollary `R5N.r5Lp` (combinatorial form), in the form with the original hypothesis `BakerHyp`. -/
theorem r5Lp_algC_ofBaker (h : r5Lp_algC_stmt) :
    ∀ (p K M' : ℕ) (G : P2Map p K M'), BakerHyp → IsAlgPolytope (USetC G) → ¬ G.InO :=
  fun p K M' G hB hA => h p K M' G (bakerPrimeHyp_of_bakerHyp hB _ (UHYP.primes_insert_PSet G)) hA

/-- The remark of Proposition `R5N.r5L_*` (measure form), in the form with the original hypothesis `BakerHyp`. -/
theorem r5L_baker_ofBaker (h : r5L_baker_stmt) :
    ∀ (p K M' : ℕ) (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M'))), BakerHyp → G.InO →
      R5E.IsErgMax G ν →
      ¬ ∃ (t : ℝ) (β : ℕ → ℝ), (∀ P ∈ PSet G, IsAlgebraic ℚ (β P)) ∧ (∃ P ∈ PSet G, β P ≠ 0) ∧
        ∀ P ∈ PSet G, phiLin G (R5E.freq ν) P = t * β P :=
  fun p K M' G ν hB hO hE =>
    h p K M' G ν (bakerPrimeHyp_of_bakerHyp hB _ (fun _ hP => UHYP.prime_of_mem_PSet G hP)) hO hE

/-- The remark of Proposition `R5N.r5L_*` (combinatorial form), in the form with the original hypothesis `BakerHyp`. -/
theorem r5L_bakerC_ofBaker (h : r5L_bakerC_stmt) :
    ∀ (p K M' : ℕ) (G : P2Map p K M') (x : Fin (p ^ K * M') → ℝ), BakerHyp → G.InO → IsMaxFreqC G x →
      ¬ ∃ (t : ℝ) (β : ℕ → ℝ), (∀ P ∈ PSet G, IsAlgebraic ℚ (β P)) ∧ (∃ P ∈ PSet G, β P ≠ 0) ∧
        ∀ P ∈ PSet G, phiLin G x P = t * β P :=
  fun p K M' G x hB hO hx =>
    h p K M' G x (bakerPrimeHyp_of_bakerHyp hB _ (fun _ hP => UHYP.prime_of_mem_PSet G hP)) hO hx

/-- The "in particular" of Corollary `R5N.r5O`, in the form with the original hypothesis `ParikhHyp`. -/
theorem r5O_cf_ofParikh (h : r5O_cf_stmt) :
    ∀ (p K M' : ℕ) (G : P2Map p K M'), ParikhHyp →
      Language.IsContextFree (show Language (Fin (p ^ K * M')) from {W | PerWord G W}) → ¬ G.InO :=
  fun p K M' G hP hcf => h p K M' G (parikhHull_of_parikh hP) hcf

end Collatz.Buchi.R3.R5N
