import CollatzProof.Buchi.R3.F56.UB
import CollatzProof.Buchi.R3.F56.UCD

/-!
# Assembly of the most-significant-digit results

Assembles `btopGen_assembly` and `wtop_assembly` from the lemmas proved in `UA.lean`–`UI.lean`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F56

open Collatz.Buchi

/-- Assembles the widened form `btopGen_stmt` from `restrict_top`, `fam_class`, `goodPt_of_rel`, and `final_gen`. Transitivity is not used. -/
theorem btopGen_assembly {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ} (hA : TopShort.RelRecognizedTop k R A)
    (hwf : WellFounded R)
    {D : Set ℕ} {c d0 : ℕ} (hD : ContainsClass D c d0) : ¬ HD D R := by
  intro hH
  classical
  set D' : Set ℕ := {n | n % 2 ^ c = d0 % 2 ^ c} with hD'
  have hper : ClassUnion D' c := fun n => by simp [hD']
  have hmem : ∀ n, n ∈ D' → d0 ≤ n → n ∈ D := by
    intro n hn hle
    have h1 : n ≡ d0 [MOD 2 ^ c] := hn
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).mp h1.symm
    have := hD m
    rwa [← hm, Nat.add_sub_cancel' hle] at this
  obtain ⟨A', hA'⟩ := restrict_top hk hA hper
  set R' : ℕ → ℕ → Prop := fun y x => R y x ∧ y ∈ D' ∧ x ∈ D' with hR'
  have hwf' : WellFounded R' := Subrelation.wf (fun h => h.1) hwf
  have key : ∀ P : ℕ → Prop, TopShort.Fam k P → (∀ y, P y → y ∈ D') →
      ∃ y, P y ∧ TopShort.GoodPt k A' y := by
    intro P hP hPD
    obtain ⟨y, M, Λ, hPy, hrM, hB, hwin⟩ := final_gen hk A' 1 (d0 + 2) c d0 le_rfl (Or.inl rfl) hP
    obtain ⟨hgrow, hK, hcls⟩ := hwin M (by omega) le_rfl
    have hy : d0 + 2 < y := by simpa using hB 0 (Nat.zero_le _)
    have hyle : y ≤ T^[M] y :=
      le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hgrow
    have hyD' : y ∈ D' := hPD y hPy
    have hYD' : T^[M] y ∈ D' := hcls
    refine ⟨y, hPy, goodPt_of_rel hk hA' (by omega) hgrow hK ⟨?_, hYD', hyD'⟩⟩
    exact hH y M (hmem y hyD' (by omega)) (by omega) (hmem _ hYD' (by omega)) (by omega)
  obtain ⟨y0, -, hg0⟩ := key _ (fam_class hk c d0) (fun y h => h)
  obtain ⟨x, hx, hmin⟩ := hwf'.has_min {x | TopShort.GoodPt k A' x} ⟨y0, hg0⟩
  obtain ⟨y, hyx, hy⟩ := key _ (TopShort.fam_of_goodPt hk hA' hx) (fun y h => h.2.1)
  exact hmin y hy hyx

/-- Assembles `wtop_stmt` from `goodPt_of_rel` and `final_gen` (`c = 0`) and `chainW`. -/
theorem wtop_assembly {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ} (hA : TopShort.RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (B r : ℕ) (hr : 1 ≤ r) :
    ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x := by
  by_contra hne
  have hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x := by
    intro x hx
    by_contra hd
    exact hne ⟨x, hx, fun d h1 h2 hR => hd ⟨d, h1, h2, hR⟩⟩
  have key : ∀ P : ℕ → Prop, TopShort.Fam k P → ∃ y, P y ∧ TopShort.GoodPt k A y := by
    intro P hP
    obtain ⟨y, M, Λ, hPy, hrM, hB, hwin⟩ := final_gen hk A r B 0 0 hr (Or.inr rfl) hP
    obtain ⟨s, hsM, hMs, hg⟩ := AutoWFWindowAux.chainW htrans hr hdesc y M hB
    have hy0 : y ≠ 0 := by have := hB 0 (Nat.zero_le _); simp at this; omega
    rcases hg with h0 | hR
    · omega
    · obtain ⟨hgrow, hK, -⟩ := hwin s hMs hsM
      exact ⟨y, hPy, goodPt_of_rel hk hA hy0 hgrow hK hR⟩
  obtain ⟨y0, -, hg0⟩ := key _ (TopShort.fam_univ hk)
  obtain ⟨x, hx, hmin⟩ := hwf.has_min {x | TopShort.GoodPt k A x} ⟨y0, hg0⟩
  obtain ⟨y, hyx, hy⟩ := key _ (TopShort.fam_of_goodPt hk hA hx)
  exact hmin y hy hyx

end Collatz.Buchi.R3.F56
