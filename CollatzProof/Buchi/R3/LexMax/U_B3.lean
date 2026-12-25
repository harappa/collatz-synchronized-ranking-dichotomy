/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_B3`: bridges for densities and $c^*$.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UB3`.
Written proof: the definitions ($\underline d$, $\bar d$, $d$, $c^*(k,N)$). The sequence `cnt S X / X` lies in $[0,1]$ (0 at `X = 0`), so
the boundedness conditions for `liminf` come from here.
-/
import CollatzProof.Buchi.R3.LexMax.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

namespace UB3

/-- `cnt S X ≤ X`. -/
lemma cnt_le_self (S : Set ℕ) (X : ℕ) : cnt S X ≤ X := by
  unfold cnt
  calc (S ∩ Set.Iio X).ncard ≤ (Set.Iio X).ncard :=
        Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio X)
    _ = X := by rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

lemma ratio_nonneg (S : Set ℕ) (X : ℕ) : 0 ≤ (cnt S X : ℝ) / (X : ℝ) := by positivity

lemma ratio_le_one (S : Set ℕ) (X : ℕ) : (cnt S X : ℝ) / (X : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos X with h | h
  · subst h
    simp
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast cnt_le_self S X

lemma bdd_above (S : Set ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun X : ℕ => (cnt S X : ℝ) / (X : ℝ)) :=
  isBoundedUnder_of ⟨1, ratio_le_one S⟩

lemma bdd_below (S : Set ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun X : ℕ => (cnt S X : ℝ) / (X : ℝ)) :=
  isBoundedUnder_of ⟨0, ratio_nonneg S⟩

lemma cobdd (S : Set ℕ) :
    IsCoboundedUnder (· ≥ ·) atTop (fun X : ℕ => (cnt S X : ℝ) / (X : ℝ)) :=
  (bdd_above S).isCoboundedUnder_flip

/-- `LDGeR` from a lower bound with uniform error `K`. -/
lemma LDGeR_of_bound (S : Set ℕ) (c K : ℝ) (h : ∀ X : ℕ, c * (X : ℝ) - K ≤ (cnt S X : ℝ)) :
    LDGeR S c := by
  intro δ hδ
  refine ⟨⌈K / δ⌉₊, fun X hX => ?_⟩
  have h1 : K / δ ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hX)
  have h2 : K ≤ δ * (X : ℝ) := by
    rw [div_le_iff₀ hδ] at h1
    linarith
  have h3 : (c - δ) * (X : ℝ) = c * X - δ * X := by ring
  rw [h3]
  linarith [h X]

/-- `UDLeR` from an upper bound with uniform error `K`. -/
lemma UDLeR_of_bound (S : Set ℕ) (c K : ℝ) (h : ∀ X : ℕ, (cnt S X : ℝ) ≤ c * (X : ℝ) + K) :
    UDLeR S c := by
  intro δ hδ
  refine ⟨⌈K / δ⌉₊, fun X hX => ?_⟩
  have h1 : K / δ ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hX)
  have h2 : K ≤ δ * (X : ℝ) := by
    rw [div_le_iff₀ hδ] at h1
    linarith
  have h3 : (c + δ) * (X : ℝ) = c * X + δ * X := by ring
  rw [h3]
  linarith [h X]

/-- Counting when covering by a union. -/
lemma cnt_le_of_subset_union (A B C : Set ℕ) (h : A ⊆ B ∪ C) (X : ℕ) :
    cnt A X ≤ cnt B X + cnt C X := by
  unfold cnt
  calc (A ∩ Set.Iio X).ncard ≤ ((B ∩ Set.Iio X) ∪ (C ∩ Set.Iio X)).ncard := by
        apply Set.ncard_le_ncard
        · intro x hx
          rcases h hx.1 with h1 | h1
          · exact Or.inl ⟨h1, hx.2⟩
          · exact Or.inr ⟨h1, hx.2⟩
        · exact ((Set.finite_Iio X).inter_of_right B).union ((Set.finite_Iio X).inter_of_right C)
    _ ≤ _ := Set.ncard_union_le _ _

/-- The count of a finite set is at most its number of elements. -/
lemma cnt_le_ncard (C : Set ℕ) (hC : C.Finite) (X : ℕ) : cnt C X ≤ C.ncard := by
  unfold cnt
  exact Set.ncard_le_ncard Set.inter_subset_left hC

/-- The count of `[0, B]` is at most `B + 1`. -/
lemma cnt_Iic_le (B X : ℕ) : cnt (Set.Iic B) X ≤ B + 1 := by
  have hI : Set.Iic B = ↑(Finset.range (B + 1)) := by
    ext x
    simp only [Set.mem_Iic, Finset.coe_range, Set.mem_Iio]
    omega
  calc cnt (Set.Iic B) X ≤ (Set.Iic B).ncard := cnt_le_ncard _ (Set.finite_Iic B) X
    _ = B + 1 := by rw [hI, Set.ncard_coe_finset, Finset.card_range]

/-- Reducing the count of a periodic set to a count over a `Finset`. -/
lemma cnt_periodic_eq (M X : ℕ) (F : Finset ℕ) :
    cnt {x | x % M ∈ F} X = ((Finset.range X).filter (fun x => x % M ∈ F)).card := by
  have h : {x | x % M ∈ F} ∩ Set.Iio X = ↑((Finset.range X).filter (fun x => x % M ∈ F)) := by
    ext n
    simp [and_comm]
  rw [cnt, h, Set.ncard_coe_finset]

/-- The number of elements of one class `r < M` in `[0, X)` is at least `X / M` and at most `X / M + 1`. -/
lemma card_mod_bounds (M r X : ℕ) (hM : 0 < M) (hr : r < M) :
    X / M ≤ ((Finset.range X).filter (fun x => x % M = r)).card ∧
      ((Finset.range X).filter (fun x => x % M = r)).card ≤ X / M + 1 := by
  have hinj : Function.Injective (fun k : ℕ => M * k + r) := by
    intro a b hab
    have : M * a = M * b := by simpa using hab
    exact Nat.eq_of_mul_eq_mul_left hM this
  constructor
  · calc X / M = ((Finset.range (X / M)).image (fun k => M * k + r)).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      _ ≤ _ := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_image, Finset.mem_range] at hx
          obtain ⟨k, hk, rfl⟩ := hx
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · have h1 : M * (k + 1) ≤ M * (X / M) := Nat.mul_le_mul_left _ hk
            have h2 : M * (X / M) ≤ X := Nat.mul_div_le X M
            have h3 : M * (k + 1) = M * k + M := by ring
            omega
          · rw [Nat.mul_add_mod]
            exact Nat.mod_eq_of_lt hr
  · calc _ ≤ ((Finset.range (X / M + 1)).image (fun k => M * k + r)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_range] at hx
          simp only [Finset.mem_image, Finset.mem_range]
          refine ⟨x / M, ?_, ?_⟩
          · have := Nat.div_le_div_right (c := M) hx.1.le
            omega
          · rw [← hx.2]
            exact Nat.div_add_mod x M
      _ ≤ X / M + 1 := by
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_range]

/-- The number of elements of a periodic set in `[0, X)` is at least `|F|·(X/M)` and at most `|F|·(X/M + 1)`. -/
lemma card_periodic_bounds (M X : ℕ) (hM : 0 < M) (F : Finset ℕ) (hF : ∀ r ∈ F, r < M) :
    F.card * (X / M) ≤ ((Finset.range X).filter (fun x => x % M ∈ F)).card ∧
      ((Finset.range X).filter (fun x => x % M ∈ F)).card ≤ F.card * (X / M + 1) := by
  have hsum : ((Finset.range X).filter (fun x => x % M ∈ F)).card =
      ∑ r ∈ F, ((Finset.range X).filter (fun x => x % M = r)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x % M) (t := F)]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro x _
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ hr, h⟩
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_range] at hx
      exact hx.2
  rw [hsum]
  constructor
  · calc F.card * (X / M) = ∑ _r ∈ F, X / M := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun r hr => (card_mod_bounds M r X hM (hF r hr)).1)
  · calc _ ≤ ∑ _r ∈ F, (X / M + 1) :=
          Finset.sum_le_sum (fun r hr => (card_mod_bounds M r X hM (hF r hr)).2)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- A real estimate of the count of a periodic set: $\lvert \mathrm{cnt} - (\lvert F\rvert/M)X \rvert \le \lvert F\rvert$. -/
lemma cnt_periodic_real (M : ℕ) (hM : 1 ≤ M) (F : Finset ℕ) (hF : ∀ r ∈ F, r < M) (X : ℕ) :
    (F.card : ℝ) / (M : ℝ) * (X : ℝ) - F.card ≤ (cnt {x | x % M ∈ F} X : ℝ) ∧
      (cnt {x | x % M ∈ F} X : ℝ) ≤ (F.card : ℝ) / (M : ℝ) * (X : ℝ) + F.card := by
  have hM0 : 0 < M := hM
  rw [cnt_periodic_eq]
  obtain ⟨h1, h2⟩ := card_periodic_bounds M X hM0 F hF
  have h1r : (F.card : ℝ) * ((X / M : ℕ) : ℝ) ≤
      (((Finset.range X).filter (fun x => x % M ∈ F)).card : ℝ) := by exact_mod_cast h1
  have h2r : (((Finset.range X).filter (fun x => x % M ∈ F)).card : ℝ) ≤
      (F.card : ℝ) * (((X / M : ℕ) : ℝ) + 1) := by exact_mod_cast h2
  have hq1 : ((X / M : ℕ) : ℝ) * (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_mul_le_self X M
  have hq2 : (X : ℝ) < (M : ℝ) * (((X / M : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ X hM0
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hFr : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  set q : ℝ := ((X / M : ℕ) : ℝ) with hq
  have hlo : (X : ℝ) / M - 1 ≤ q := by
    rw [div_sub_one hMr.ne', div_le_iff₀ hMr]
    linarith
  have hhi : q ≤ (X : ℝ) / M := by
    rw [le_div_iff₀ hMr]
    exact hq1
  have he : (F.card : ℝ) / (M : ℝ) * (X : ℝ) = F.card * ((X : ℝ) / M) := by ring
  rw [he]
  constructor
  · have := mul_le_mul_of_nonneg_left hlo hFr
    nlinarith
  · have := mul_le_mul_of_nonneg_left hhi hFr
    nlinarith

end UB3

theorem ldens_ge (S : Set ℕ) (c : ℝ) (h : LDGeR S c) : c ≤ ldens S := by
  apply le_of_forall_sub_le
  intro δ hδ
  obtain ⟨X0, hX0⟩ := h δ hδ
  unfold ldens
  apply Filter.le_liminf_of_le (UB3.cobdd S)
  filter_upwards [eventually_ge_atTop (max X0 1)] with X hX
  have hX1 : (0 : ℝ) < X := by
    have : 1 ≤ X := le_of_max_le_right hX
    exact_mod_cast this
  rw [le_div_iff₀ hX1]
  exact hX0 X (le_of_max_le_left hX)

theorem ldens_le (S : Set ℕ) (c : ℝ) (h : UDLeR S c) : ldens S ≤ c := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨X0, hX0⟩ := h δ hδ
  unfold ldens
  apply Filter.liminf_le_of_frequently_le _ (UB3.bdd_below S)
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (max X0 1)] with X hX
  have hX1 : (0 : ℝ) < X := by
    have : 1 ≤ X := le_of_max_le_right hX
    exact_mod_cast this
  rw [div_le_iff₀ hX1]
  have := hX0 X (le_of_max_le_left hX)
  linarith

theorem ldens_nonneg (S : Set ℕ) : 0 ≤ ldens S := by
  unfold ldens
  exact Filter.le_liminf_of_le (UB3.cobdd S) (Eventually.of_forall (UB3.ratio_nonneg S))

theorem ldens_le_one (S : Set ℕ) : ldens S ≤ 1 := by
  unfold ldens
  exact Filter.liminf_le_of_frequently_le
    (Eventually.of_forall (UB3.ratio_le_one S)).frequently (UB3.bdd_below S)

theorem hasDens_periodic (M : ℕ) (hM : 1 ≤ M) (F : Finset ℕ) (hF : ∀ r ∈ F, r < M) (S : Set ℕ)
    (h : (symmDiff S {x | x % M ∈ F}).Finite) : HasDensR S ((F.card : ℝ) / (M : ℝ)) := by
  set P : Set ℕ := {x | x % M ∈ F} with hP
  set D : ℕ := (symmDiff S P).ncard with hD
  have hSP : ∀ X, cnt S X ≤ cnt P X + D := by
    intro X
    refine (UB3.cnt_le_of_subset_union S P (symmDiff S P) ?_ X).trans
      (Nat.add_le_add_left (UB3.cnt_le_ncard _ h X) _)
    intro x hx
    by_cases hxP : x ∈ P
    · exact Or.inl hxP
    · exact Or.inr (Set.mem_symmDiff.2 (Or.inl ⟨hx, hxP⟩))
  have hPS : ∀ X, cnt P X ≤ cnt S X + D := by
    intro X
    refine (UB3.cnt_le_of_subset_union P S (symmDiff S P) ?_ X).trans
      (Nat.add_le_add_left (UB3.cnt_le_ncard _ h X) _)
    intro x hx
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · exact Or.inr (Set.mem_symmDiff.2 (Or.inr ⟨hx, hxS⟩))
  constructor
  · apply UB3.LDGeR_of_bound S _ ((F.card : ℝ) + D)
    intro X
    have h1 := (UB3.cnt_periodic_real M hM F hF X).1
    have h2 : (cnt P X : ℝ) ≤ cnt S X + D := by exact_mod_cast hPS X
    linarith
  · apply UB3.UDLeR_of_bound S _ ((F.card : ℝ) + D)
    intro X
    have h1 := (UB3.cnt_periodic_real M hM F hF X).2
    have h2 : (cnt S X : ℝ) ≤ cnt P X + D := by exact_mod_cast hSP X
    linarith

theorem LDGeR_of_contains (M : ℕ) (hM : 1 ≤ M) (F : Finset ℕ) (hF : ∀ r ∈ F, r < M) (B : ℕ)
    (S : Set ℕ) (h : ∀ x, B < x → x % M ∈ F → x ∈ S) : LDGeR S ((F.card : ℝ) / (M : ℝ)) := by
  apply UB3.LDGeR_of_bound S _ ((F.card : ℝ) + (B + 1 : ℕ))
  intro X
  have hsub : {x | x % M ∈ F} ⊆ S ∪ Set.Iic B := by
    intro x hx
    by_cases hxB : B < x
    · exact Or.inl (h x hxB hx)
    · exact Or.inr (Set.mem_Iic.2 (not_lt.1 hxB))
  have h1 := (UB3.cnt_periodic_real M hM F hF X).1
  have h2 : cnt {x | x % M ∈ F} X ≤ cnt S X + (B + 1) :=
    (UB3.cnt_le_of_subset_union _ S _ hsub X).trans (Nat.add_le_add_left (UB3.cnt_Iic_le B X) _)
  have h2r : (cnt {x | x % M ∈ F} X : ℝ) ≤ cnt S X + ((B + 1 : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

theorem LDGeR_mono (S : Set ℕ) (c c' : ℝ) (hc : c' ≤ c) (h : LDGeR S c) : LDGeR S c' := by
  intro δ hδ
  obtain ⟨X0, hX0⟩ := h δ hδ
  refine ⟨X0, fun X hX => le_trans ?_ (hX0 X hX)⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg X)

theorem UDLeR_mono (S : Set ℕ) (c c' : ℝ) (hc : c ≤ c') (h : UDLeR S c) : UDLeR S c' := by
  intro δ hδ
  obtain ⟨X0, hX0⟩ := h δ hδ
  refine ⟨X0, fun X hX => le_trans (hX0 X hX) ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg X)

theorem OClass_empty (k N : ℕ) (hN : 1 ≤ N) : OClass k N (fun _ _ => False) := by
  refine ⟨Unit, inferInstance, { step := fun _ _ => (), start := (), accept := ∅ }, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_unit]
    exact hN
  · intro y x p
    rw [DFA.mem_accepts]
    simp
  · intro x y z hxy _
    exact hxy.elim
  · exact ⟨fun a => ⟨a, fun b hb => hb.elim⟩⟩

theorem OClass_mono (k N N' : ℕ) (R : ℕ → ℕ → Prop) (h : N ≤ N') (hR : OClass k N R) :
    OClass k N' R := by
  obtain ⟨σ, hσ, M, hcard, hrec, htr, hwf⟩ := hR
  exact ⟨σ, hσ, M, hcard.trans h, hrec, htr, hwf⟩

theorem cStar_le (k N : ℕ) (R : ℕ → ℕ → Prop) (hR : OClass k N R) (c : ℝ) (h : UDLeR (EPrec R) c) :
    cStar k N ≤ c := by
  unfold cStar
  have hbdd : BddBelow {d : ℝ | ∃ R : ℕ → ℕ → Prop, OClass k N R ∧ ldens (EPrec R) = d} := by
    refine ⟨0, ?_⟩
    rintro d ⟨R', -, rfl⟩
    exact ldens_nonneg _
  exact (csInf_le hbdd ⟨R, hR, rfl⟩).trans (ldens_le _ _ h)

theorem le_cStar (k N : ℕ) (hN : 1 ≤ N) (c : ℝ) (h : ∀ R, OClass k N R → c ≤ ldens (EPrec R)) :
    c ≤ cStar k N := by
  unfold cStar
  refine le_csInf ⟨ldens (EPrec (fun _ _ => False)), (fun _ _ => False), OClass_empty k N hN, rfl⟩ ?_
  rintro d ⟨R, hR, rfl⟩
  exact h R hR

theorem cStarAff_le (k N : ℕ) (R : ℕ → ℕ → Prop) (hR : OClass k N R) (hA : InAff R) (c : ℝ)
    (h : UDLeR (EPrec R) c) : cStarAff k N ≤ c := by
  unfold cStarAff
  have hbdd : BddBelow
      {d : ℝ | ∃ R : ℕ → ℕ → Prop, OClass k N R ∧ InAff R ∧ ldens (EPrec R) = d} := by
    refine ⟨0, ?_⟩
    rintro d ⟨R', -, -, rfl⟩
    exact ldens_nonneg _
  exact (csInf_le hbdd ⟨R, hR, hA, rfl⟩).trans (ldens_le _ _ h)

theorem le_cStarAff (k N : ℕ) (hne : ∃ R, OClass k N R ∧ InAff R) (c : ℝ)
    (h : ∀ R, OClass k N R → InAff R → c ≤ ldens (EPrec R)) : c ≤ cStarAff k N := by
  unfold cStarAff
  obtain ⟨R0, hR0, hA0⟩ := hne
  refine le_csInf ⟨ldens (EPrec R0), R0, hR0, hA0, rfl⟩ ?_
  rintro d ⟨R, hR, hA, rfl⟩
  exact h R hR hA

end Collatz.Buchi.R3.LexMax
