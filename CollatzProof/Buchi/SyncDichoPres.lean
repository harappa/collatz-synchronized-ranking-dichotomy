import CollatzProof.Buchi.SyncDicho
import Mathlib.ModelTheory.Arithmetic.Presburger.Definability

/-! ## Auxiliary lemmas for the Presburger form of the dichotomy (placed before the fixed statements)

Written with AI assistance and checked by the Lean kernel. The statements at the end of this file were fixed before the proofs were written and
have not been changed (the SHA-256 of the file that fixed them begins with `5a0bf15d4feabf93`). -/

namespace Collatz.SyncDicho.PresAux

open Set Pointwise FirstOrder FirstOrder.Language

/-- The graph of a function that is affine on each residue class is semilinear: its part on the class `s` is `(s, a_s s + c_s) + ℕ (M, a_s M)`. -/
lemma classAffine_semilinear {M : ℕ} (g : FMap M) (a c : Fin M → ℕ) :
    IsSemilinearSet {v : Fin 2 → ℕ | v 1 = g.classAffine a c (v 0)} := by
  have hM := g.M_pos
  have heq : {v : Fin 2 → ℕ | v 1 = g.classAffine a c (v 0)} =
      ⋃ s : Fin M, ((![(s : ℕ), a s * s + c s] : Fin 2 → ℕ) +ᵥ
        (AddSubmonoid.closure ({![M, a s * M]} : Set (Fin 2 → ℕ)) : Set (Fin 2 → ℕ))) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_vadd_set, SetLike.mem_coe,
      AddSubmonoid.mem_closure_singleton]
    constructor
    · intro hv
      refine ⟨g.cls (v 0), _, ⟨v 0 / M, rfl⟩, ?_⟩
      have hd := Nat.mod_add_div (v 0) M
      have hc : ((g.cls (v 0) : Fin M) : ℕ) = v 0 % M := rfl
      have h1 : v 1 = a (g.cls (v 0)) * (v 0 % M) + c (g.cls (v 0)) +
          v 0 / M * (a (g.cls (v 0)) * M) := by
        rw [hv, FMap.classAffine]
        generalize g.cls (v 0) = s
        conv_lhs => rw [← hd]
        ring
      funext i
      fin_cases i
      · simp [FMap.cls]
        rw [mul_comm]
        exact hd
      · simp [hc]
        rw [h1]
    · rintro ⟨s, _, ⟨k, rfl⟩, rfl⟩
      have hcls : g.cls ((s : ℕ) + k * M) = s := by
        ext
        simp [FMap.cls, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.2]
      simp [FMap.classAffine, hcls]
      ring
  rw [heq]
  exact IsSemilinearSet.iUnion fun s =>
    ((IsLinearSet.closure_of_finite (Set.finite_singleton _)).vadd _).isSemilinearSet

/-- The graph of a function that is affine on each residue class is definable in Presburger arithmetic. -/
lemma classAffine_definable {M : ℕ} (g : FMap M) (a c : Fin M → ℕ) :
    (∅ : Set ℕ).Definable presburger {v : Fin 2 → ℕ | v 1 = g.classAffine a c (v 0)} :=
  (classAffine_semilinear g a c).definable

/-- On a linear set contained in the graph of a function `Φ` with finite fibres, each of `v 1` and `v 0` is bounded linearly in the other. -/
lemma linear_bound {Φ : ℕ → ℕ} (hfib : ∀ v, (Φ ⁻¹' {v}).Finite) {L : Set (Fin 2 → ℕ)}
    (hL : IsLinearSet L) (hsub : L ⊆ {v | v 1 = Φ (v 0)}) :
    ∃ C : ℕ, ∀ v ∈ L, v 1 ≤ C * v 0 + C ∧ v 0 ≤ C * v 1 + C := by
  rw [isLinearSet_iff] at hL
  obtain ⟨a, T, rfl⟩ := hL
  have hmem : ∀ t ∈ T, ∀ k : ℕ, a 1 + k * t 1 = Φ (a 0 + k * t 0) := by
    intro t ht k
    have := hsub (Set.mem_vadd_set.mpr ⟨k • t,
      nsmul_mem (AddSubmonoid.subset_closure ht) k, rfl⟩)
    simpa using this
  have hgen1 : ∀ t ∈ T, t 0 = 0 → t 1 = 0 := by
    intro t ht h0
    have e0 := hmem t ht 0
    have e1 := hmem t ht 1
    simp only [h0, zero_mul, add_zero, one_mul] at e0 e1
    omega
  have hgen0 : ∀ t ∈ T, t 1 = 0 → t 0 = 0 := by
    intro t ht h1
    by_contra hne
    have hinf : (Φ ⁻¹' {a 1}).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => a 0 + k * t 0) ?_ ?_
      · intro k l hkl
        simp only at hkl
        have hpos : 0 < t 0 := Nat.pos_of_ne_zero hne
        exact Nat.eq_of_mul_eq_mul_right hpos (by omega)
      · intro k
        have := hmem t ht k
        simp only [h1, mul_zero, add_zero] at this
        simp [← this]
    exact hinf (hfib _)
  set K := ∑ t ∈ T, (t 0 + t 1) with hKdef
  have hK : ∀ t ∈ T, t 0 + t 1 ≤ K := fun t ht =>
    Finset.single_le_sum (f := fun t : Fin 2 → ℕ => t 0 + t 1) (fun _ _ => Nat.zero_le _) ht
  have hcl : ∀ w ∈ AddSubmonoid.closure (T : Set (Fin 2 → ℕ)),
      w 1 ≤ K * w 0 ∧ w 0 ≤ K * w 1 := by
    intro w hw
    induction hw using AddSubmonoid.closure_induction with
    | mem t ht =>
      have hKt := hK t ht
      constructor
      · by_cases h0 : t 0 = 0
        · rw [hgen1 t ht h0]
          exact Nat.zero_le _
        · calc t 1 ≤ K := by omega
            _ ≤ K * t 0 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)
      · by_cases h1 : t 1 = 0
        · rw [hgen0 t ht h1]
          exact Nat.zero_le _
        · calc t 0 ≤ K := by omega
            _ ≤ K * t 1 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h1)
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, mul_add]
      omega
  refine ⟨K + a 0 + a 1, ?_⟩
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hv
  obtain ⟨hw1, hw0⟩ := hcl w hw
  simp only [vadd_eq_add, Pi.add_apply]
  have m1 : K * w 0 ≤ (K + a 0 + a 1) * (a 0 + w 0) := Nat.mul_le_mul (by omega) (by omega)
  have m0 : K * w 1 ≤ (K + a 0 + a 1) * (a 1 + w 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- If the graph is semilinear (and the fibres are finite), each of `Φ n` and `n` is bounded linearly in the other. -/
lemma semilinear_bound {Φ : ℕ → ℕ} (hfib : ∀ v, (Φ ⁻¹' {v}).Finite)
    (hs : IsSemilinearSet {v : Fin 2 → ℕ | v 1 = Φ (v 0)}) :
    ∃ C : ℕ, ∀ n, Φ n ≤ C * n + C ∧ n ≤ C * Φ n + C := by
  rw [isSemilinearSet_iff] at hs
  obtain ⟨S, hS, heq⟩ := hs
  have key : ∀ S' : Finset (Set (Fin 2 → ℕ)), (∀ t ∈ S', IsLinearSet t) →
      ⋃₀ (S' : Set (Set (Fin 2 → ℕ))) ⊆ {v | v 1 = Φ (v 0)} →
      ∃ C : ℕ, ∀ v ∈ ⋃₀ (S' : Set (Set (Fin 2 → ℕ))), v 1 ≤ C * v 0 + C ∧ v 0 ≤ C * v 1 + C := by
    intro S'
    induction S' using Finset.induction_on with
    | empty => intro _ _; exact ⟨0, by simp⟩
    | insert t S' _ ih =>
      intro hlin hsub
      rw [Finset.coe_insert, Set.sUnion_insert] at hsub ⊢
      obtain ⟨C1, h1⟩ := linear_bound hfib (hlin t (Finset.mem_insert_self _ _))
        (fun v hv => hsub (Or.inl hv))
      obtain ⟨C2, h2⟩ := ih (fun u hu => hlin u (Finset.mem_insert_of_mem hu))
        (fun v hv => hsub (Or.inr hv))
      refine ⟨C1 + C2, ?_⟩
      intro v hv
      have e0 := Nat.mul_le_mul_right (v 0) (Nat.le_add_right C1 C2)
      have e0' := Nat.mul_le_mul_right (v 0) (Nat.le_add_left C2 C1)
      have e1 := Nat.mul_le_mul_right (v 1) (Nat.le_add_right C1 C2)
      have e1' := Nat.mul_le_mul_right (v 1) (Nat.le_add_left C2 C1)
      rcases hv with hv | hv
      · obtain ⟨h, h'⟩ := h1 v hv
        constructor <;> omega
      · obtain ⟨h, h'⟩ := h2 v hv
        constructor <;> omega
  obtain ⟨C, hC⟩ := key S hS (by rw [← heq])
  refine ⟨C, fun n => ?_⟩
  have hv : (![n, Φ n] : Fin 2 → ℕ) ∈ ⋃₀ (S : Set (Set (Fin 2 → ℕ))) := by
    rw [← heq]
    simp
  simpa using hC _ hv

/-- Linear bounds between `Φ` and `n`, together with descent outside a finite set, give linearly bounded excursions (as in `condA_to_condB`). -/
lemma condB_of_bounds {M : ℕ} (g : FMap M) {Φ : ℕ → ℕ} {C : ℕ}
    (hC : ∀ n, Φ n ≤ C * n + C ∧ n ≤ C * Φ n + C) (F : Finset ℕ)
    (hdesc : ∀ n, g.Active n → n ∉ F → Φ (g.step n) < Φ n) : g.CondB := by
  refine ⟨C * C + C * C + C * F.sup (fun f => Φ (g.step f)) + C, ?_⟩
  intro n j _ hact
  have key : ∀ j', j' ≤ j → Φ (g.step^[j'] n) ≤ Φ n + F.sup (fun f => Φ (g.step f)) := by
    intro j'
    induction j' with
    | zero => intro _; simp
    | succ j' ih =>
      intro hj'
      rw [Function.iterate_succ_apply']
      by_cases hF : g.step^[j'] n ∈ F
      · have : Φ (g.step (g.step^[j'] n)) ≤ F.sup (fun f => Φ (g.step f)) :=
          Finset.le_sup (f := fun f => Φ (g.step f)) hF
        omega
      · have := hdesc _ (hact j' (by omega)) hF
        have := ih (by omega)
        omega
  have h3 := key j le_rfl
  have h1 := (hC (g.step^[j] n)).2
  have h2 := (hC n).1
  generalize F.sup (fun f => Φ (g.step f)) = Bv at h3 ⊢
  generalize Φ (g.step^[j] n) = P at h1 h3
  generalize g.step^[j] n = y at h1 ⊢
  generalize Φ n = Q at h2 h3
  have h4 : C * P ≤ C * (C * n + C + Bv) := Nat.mul_le_mul_left C (by omega)
  have e : C * (C * n + C + Bv) = C * C * n + (C * C + C * Bv) := by ring
  rw [e] at h4
  have h6 : C * C * n ≤ (C * C + C * C + C * Bv + C) * n := Nat.mul_le_mul_right n (by omega)
  omega

end Collatz.SyncDicho.PresAux

/-!
# The dichotomy with Presburger-definable rankings

`CondAPres`: there is a ranking function (finite fibres, strictly decreasing at the active points outside a finite set) whose graph is
definable by a formula of Presburger arithmetic without parameters. It uses `FirstOrder.Language.presburger` and `Set.Definable` of
Mathlib.

* `condA''_to_condAPres`: a function that is affine on each residue class has a Presburger-definable graph.
* `condAPres_to_condB`: a ranking with Presburger-definable graph gives linearly bounded excursions (neither halting nor the absence of neutral cycles is assumed).
* `sync_dicho_pres`: for a map without neutral cycles, `CondA` ⇔ `CondAPres`.
-/

namespace Collatz.SyncDicho

open FirstOrder FirstOrder.Language

namespace FMap

variable {M : ℕ} (g : FMap M)

/-- A ranking function whose graph is definable in Presburger arithmetic. -/
def CondAPres : Prop :=
  ∃ Φ : ℕ → ℕ, (∅ : Set ℕ).Definable presburger {v : Fin 2 → ℕ | v 1 = Φ (v 0)} ∧
    (∀ v, (Φ ⁻¹' {v}).Finite) ∧
    ∃ F : Finset ℕ, ∀ n, g.Active n → n ∉ F → Φ (g.step n) < Φ n

theorem condA''_to_condAPres : g.CondA'' → g.CondAPres := by
  rintro ⟨a, c, hfib, F, hdesc⟩
  exact ⟨g.classAffine a c, PresAux.classAffine_definable g a c, hfib, F, hdesc⟩

theorem condAPres_to_condB : g.CondAPres → g.CondB := by
  rintro ⟨Φ, hdef, hfib, F, hdesc⟩
  obtain ⟨C, hC⟩ := PresAux.semilinear_bound hfib
    (presburger.definable_iff_isSemilinearSet.mp hdef)
  exact PresAux.condB_of_bounds g hC F hdesc

theorem sync_dicho_pres (hn : g.NoNeutral) : g.CondA ↔ g.CondAPres := by
  exact ⟨fun h => g.condA''_to_condAPres ((g.sync_dicho_strong hn).2.2.2.1 h),
    fun h => (g.sync_dicho_strong hn).1.2 (g.condAPres_to_condB h)⟩

end FMap

end Collatz.SyncDicho
