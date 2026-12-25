/-
Implementation of module `U_O1` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms) (no holes in the proofs;
adapted from earlier Lean code: `semilinear_closure_conv'` and the lemmas on the hull of frequencies `ratPolytope_of_pumpV`, `pumpV_of_semilinear`).
Route: a semilinear set (not containing 0) has bounded pumping (`UO1.pumpV_of_semilinear`), and for $0 \notin V$ with bounded pumping the closed convex hull of
the frequencies is a polytope with rational vertices (`UO1.ratPolytope_of_pumpV`: induction on the length, and the limit $\varphi(v' + ke) \to \varphi(e)$ in the pumping
direction). $P'$ does not contain the empty word, so $0 \notin \Psi(P')$. Copies of the same lemmas as `UHYP` of module `R5N.HYP`.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_CVX

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N.UO1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A Collatz.Buchi.R3.R5N MeasureTheory Filter Topology
open scoped Pointwise

/-! ## §1 The lemma on the hull of frequencies (from the pumping form to a polytope with rational vertices) -/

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

/-! ## §2 From words to Parikh vectors -/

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

theorem image_wfreq {n : ℕ} (L : Language (Fin n)) :
    wfreq '' {w | w ∈ L} = vfreq '' (pvec '' {w | w ∈ L}) := by
  rw [Set.image_image]
  exact Set.image_congr (fun w _ => wfreq_eq_vfreq w)

theorem zero_notMem_pvec {n : ℕ} (L : Language (Fin n)) (hL : [] ∉ L) :
    (0 : Fin n → ℕ) ∉ pvec '' {w | w ∈ L} := by
  rintro ⟨w, hw, h0⟩
  have hlen : w.length = 0 := by rw [← sum_pvec, h0]; simp
  exact hL (List.length_eq_zero_iff.mp hlen ▸ hw)

/-! ## §3 Pumping of semilinear sets -/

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

end Collatz.Buchi.R3.R5N.UO1

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

theorem semilinear_closure_conv {p K M' : ℕ} (G : P2Map p K M')
    (hS : IsSemilinearSet (parikh '' {W | PerWord G W})) :
    R5E.RatPolytope (closure (convexHull ℝ (PerFreq G))) := by
  have hne : [] ∉ (show Language (Fin (p ^ K * M')) from {W | PerWord G W}) := by
    rintro ⟨hW, _⟩
    exact hW rfl
  have heq : PerFreq G =
      UO1.vfreq '' (UO1.pvec '' {w | w ∈ (show Language (Fin (p ^ K * M')) from {W | PerWord G W})}) := by
    rw [← UO1.image_wfreq]; rfl
  rw [heq]
  obtain ⟨c, hc⟩ := UO1.pumpV_of_semilinear
    (UO1.pvec '' {w | w ∈ (show Language (Fin (p ^ K * M')) from {W | PerWord G W})}) hS
  exact UO1.ratPolytope_of_pumpV _ c (UO1.zero_notMem_pvec _ hne) hc

end Collatz.Buchi.R3.R5N
