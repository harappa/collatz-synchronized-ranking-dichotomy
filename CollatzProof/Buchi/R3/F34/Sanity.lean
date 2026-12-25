import CollatzProof.Buchi.R3.F34.TopSeg
import CollatzProof.Buchi.R3.F34.Z16Seg
import CollatzProof.Buchi.R3.F34.AccWin
import CollatzProof.Buchi.R3.F34.Order

/-!
# Checks of the statements of the main theorems on the segment forms and the order propositions

For the statements `*_stmt` in `Statements.lean`:

1. Non-vacuity: concrete examples satisfying all hypotheses simultaneously (except the negated hypothesis); relations satisfying the negated hypothesis
   (segment descent) exist; the conclusion does not follow trivially from the remaining hypotheses (without well-foundedness the full relation
   is a counterexample; without recognition `Rseg` is a counterexample under the conjecture; `R_T` satisfies (D) but neither (Seg↑) nor (Seg′)).
2. Controls: `<name>_for f` with the map `f` as a parameter, and `<name>_stmt ↔ <name>_for T` (unfolding the definitions);
   `¬ <name>_for half` for the map `half n = n / 2`, which has a rank (with relations such as `<`).
3. Necessity of the hypotheses: the forms without `2 ≤ k`, `Fintype`, well-foundedness, or recognition are false (under the conjecture, or unconditionally).
   The periodicity of `D` in `accSeg`, and `1 ≤ r` in `windowCh` and `windowChExists`, can be dropped and the results still hold.
   The forms of `orderK` and `orderK0` without `1 ≤ K` imply the conjecture.
4. Order propositions: `R_T ⊊ RK K ⊊ RK0 K`, and the well-foundedness part of `orderK` follows from `orderK0` and `orderWF`.

No `sorry`. No new axioms.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F34.Sanity

open Collatz.Buchi Collatz.Buchi.R3.F34

universe u

/-! ## 0. Tools -/

/-- The machine accepting everything. -/
def allDFA (α : Type) : DFA α Unit where
  step _ _ := ()
  start := ()
  accept := Set.univ

lemma allDFA_mem {α : Type} (w : List α) : w ∈ (allDFA α).accepts := by
  rw [DFA.mem_accepts]; exact Set.mem_univ _

lemma rec_true (k : ℕ) : RelRecognizedBy k (fun _ _ => True) (allDFA (ℕ × ℕ)) :=
  fun _ _ => iff_of_true (allDFA_mem _) trivial

lemma recTop_true (k : ℕ) :
    TopShort.RelRecognizedTop k (fun _ _ => True) (allDFA (Option ℕ × Option ℕ)) :=
  fun _ _ => iff_of_true (allDFA_mem _) trivial

lemma rec4_true (k : ℕ) :
    TimeVarying.RelRecognized4 k (fun _ _ => True) (allDFA (ℕ × ℕ × ℕ × ℕ)) :=
  fun _ _ _ _ => iff_of_true (allDFA_mem _) trivial

lemma not_wf_true {α : Type*} [h : Nonempty α] : ¬ WellFounded (fun _ _ : α => True) := by
  intro hwf
  obtain ⟨a⟩ := h
  obtain ⟨m, -, hm⟩ := hwf.has_min Set.univ ⟨a, trivial⟩
  exact hm m trivial trivial

/-- A representative map with a rank. -/
def half (n : ℕ) : ℕ := n / 2

lemma half_iter (j n : ℕ) : half^[j] n = n / 2 ^ j := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [half, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

lemma half_iter_le (j n : ℕ) : half^[j] n ≤ n := by
  rw [half_iter]; exact Nat.div_le_self _ _

lemma half_iter_lt {j n : ℕ} (hj : 1 ≤ j) (hn : 0 < n) : half^[j] n < n := by
  rw [half_iter]
  exact Nat.div_lt_self hn (Nat.one_lt_two_pow (by omega))

lemma half_desc {j n : ℕ} (hj : 1 ≤ j) (h : 0 < half^[j] n) : half^[j] n < n :=
  half_iter_lt hj (lt_of_lt_of_le h (half_iter_le j n))

/-- A relation having each segment descent as a single step (well-founded under the conjecture): from `x > 2` to `T^j x` (`j ≥ 1`). -/
def Rseg : ℕ → ℕ → Prop := fun y x => 2 < x ∧ ∃ j, 1 ≤ j ∧ y = T^[j] x

lemma wf_Rseg (hc : CollatzConj) : WellFounded Rseg :=
  l4_wf (l4_hits_of_conj hc) (fun _ _ h => h)

lemma segP_Rseg : SegP Rseg := fun z J hJ h2 =>
  ⟨by simpa using AutoWFAccAux.gt_two_of_later h2 0 (Nat.zero_le _), J, hJ, rfl⟩

lemma segUp_Rseg : SegUp Rseg := segUp_of_segP segP_Rseg

/-- `Rseg` on `ℕ²` (looking only at the second component). -/
def Rseg4 : ℕ × ℕ → ℕ × ℕ → Prop := fun a b => Rseg a.2 b.2

lemma wf_Rseg4 (hc : CollatzConj) : WellFounded Rseg4 :=
  InvImage.wf (fun p : ℕ × ℕ => p.2) (wf_Rseg hc)

lemma seg4P_Rseg4 : Seg4P Rseg4 := fun _ z J hJ h2 => segP_Rseg z J hJ h2

lemma seg4_Rseg4 : Seg4 Rseg4 := fun _ z J hJ hm =>
  ⟨by simpa using hm 0 (by omega), J, hJ, rfl⟩

lemma segD_Rseg (D : Set ℕ) : SegD D Rseg := fun z s _ hs _ h2 => segP_Rseg z s hs h2

lemma syr_Rseg : ∀ z j, z % 2 = 1 → 1 ≤ j → 3 ≤ AutoWFAcc.syr^[j] z →
    Rseg (AutoWFAcc.syr^[j] z) z := by
  intro z j hz hj h3
  obtain ⟨s, hs, hseq, -⟩ := l3c_syr_T j z hz
  rw [hseq] at h3 ⊢
  exact segP_Rseg z s (hs hj) (by omega)

lemma ch_Rseg {B r : ℕ} (hB : 2 ≤ B) (hr : 1 ≤ r) : Ch Rseg B r := by
  intro z J hz
  refine ⟨J, le_rfl, by omega, ?_⟩
  rcases Nat.eq_zero_or_pos J with h | h
  · exact Or.inl h
  · exact Or.inr (segP_Rseg z J h (by have := hz J le_rfl; omega))

lemma thr_Rseg {X0 : ℕ} (hX : 2 ≤ X0) :
    ∀ z J, 1 ≤ J → (∀ m, m ≤ J → X0 < T^[m] z) → Rseg (T^[J] z) z :=
  fun z J hJ hgt => segP_Rseg z J hJ (by have := hgt J le_rfl; omega)

/-! ## 1. Non-vacuity: examples satisfying all hypotheses simultaneously (except the negated hypothesis) -/

/-- Most-significant-digit alignment: the comparison of numbers of digits (`lenDFA`) is recognized and well-founded. -/
lemma sat_top (k : ℕ) :
    TopShort.RelRecognizedTop k (fun y x => (Nat.digits k y).length < (Nat.digits k x).length)
      TopShort.lenDFA ∧
    WellFounded (fun y x : ℕ => (Nat.digits k y).length < (Nat.digits k x).length) :=
  ⟨TopShort.len_recognized k, InvImage.wf (fun n => (Nat.digits k n).length) Nat.lt_wfRel.wf⟩

/-- Least-significant-digit alignment: `(<)` (`ltDFA`) is recognized and well-founded. -/
lemma sat_low {k : ℕ} (hk : 2 ≤ k) :
    RelRecognizedBy k (· < ·) ltDFA ∧ WellFounded (· < · : ℕ → ℕ → Prop) :=
  ⟨lt_relRecognized hk, Nat.lt_wfRel.wf⟩

/-- Four tracks: `<` on the second component (`lt4DFA`) is recognized and well-founded. -/
lemma sat_four {k : ℕ} (hk : 2 ≤ k) :
    TimeVarying.RelRecognized4 k (fun a b => a.2 < b.2) TimeVarying.lt4DFA ∧
      WellFounded (fun a b : ℕ × ℕ => a.2 < b.2) :=
  ⟨TimeVarying.lt4_recognized hk, InvImage.wf (fun p : ℕ × ℕ => p.2) Nat.lt_wfRel.wf⟩

/-- The condition on `D` in `accSeg_stmt`: the set of all odd numbers (`c = 1`) and the whole set (`c = 0`). -/
lemma sat_D :
    ((∀ n, n ∈ ({m | m % 2 = 1} : Set ℕ) ↔ n % 2 ^ 1 ∈ ({m | m % 2 = 1} : Set ℕ)) ∧
      (∀ n, n % 2 = 1 → n ∈ ({m | m % 2 = 1} : Set ℕ))) ∧
    ((∀ n, n ∈ (Set.univ : Set ℕ) ↔ n % 2 ^ 0 ∈ (Set.univ : Set ℕ)) ∧
      (∀ n, n % 2 = 1 → n ∈ (Set.univ : Set ℕ))) :=
  ⟨⟨fun n => by simp, fun _ hn => hn⟩, ⟨fun _ => iff_of_true trivial trivial, fun _ _ => trivial⟩⟩

/-- The negated hypothesis can be satisfied (the full relation). Hence the conclusion `¬ Seg… R` is not vacuously true. -/
lemma seg_true :
    SegUp (fun _ _ => True) ∧ SegP (fun _ _ => True) ∧ Seg4P (fun _ _ => True) ∧
      Seg4 (fun _ _ => True) ∧ (∀ D, SegD D (fun _ _ => True)) ∧
      (∀ B r, 1 ≤ r → Ch (fun _ _ => True) B r) ∧
      (∀ X0 : ℕ, ∀ z J, 1 ≤ J → (∀ m, m ≤ J → X0 < T^[m] z) → True) ∧
      (∀ z j, z % 2 = 1 → 1 ≤ j → 3 ≤ AutoWFAcc.syr^[j] z → True) :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial,
    fun _ _ hr z J _ => ⟨J, le_rfl, by omega, Or.inr trivial⟩,
    fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩

/-! ## 2. `R_T` satisfies (D) but not the segment descents -/

lemma desc_RT : ∀ n, 2 < n → RT (T n) n := fun _ hn => ⟨hn, rfl⟩

lemma not_segUp_RT : ¬ SegUp RT := by
  intro h
  obtain ⟨-, h'⟩ := h 3 2 (by norm_num) (fun i hi => by interval_cases i <;> decide) (by decide)
  revert h'; decide

lemma not_segP_RT : ¬ SegP RT := fun h => not_segUp_RT (segUp_of_segP h)

/-- The most-significant-digit form with (Seg↑) replaced by (D) implies the negation of the conjecture (`R_T` is a counterexample). -/
lemma propTopD_conj
    (h : ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k → ∀ {R : ℕ → ℕ → Prop}
      {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A → WellFounded R →
        ¬ ∀ n, 2 < n → R (T n) n) : ¬ CollatzConj := by
  intro hc
  obtain ⟨σ, hσ, A, hA⟩ := orderRecTop 2 le_rfl
  exact h le_rfl hA (orderWF.mpr hc) desc_RT

/-- The same for the least-significant-digit form with (Seg′) replaced by (D). -/
lemma autoWFD_conj
    (h : ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ {R : ℕ → ℕ → Prop}
      {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
        ¬ ∀ n, 2 < n → R (T n) n) : ¬ CollatzConj := by
  intro hc
  obtain ⟨σ, hσ, N, hN⟩ := orderRecLow 2 le_rfl
  exact h le_rfl hN (orderWF.mpr hc) desc_RT

/-! ## 3. False without well-foundedness (the full relation); false under the conjecture without recognition (`Rseg`) -/

lemma not_propTopSeg_noWF :
    ¬ ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k → ∀ {R : ℕ → ℕ → Prop}
      {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A → ¬ SegUp R :=
  fun h => h (k := 2) le_rfl (recTop_true 2) seg_true.1

lemma not_autoWFSegP_noWF :
    ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ {R : ℕ → ℕ → Prop}
      {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → ¬ SegP R :=
  fun h => h (k := 2) le_rfl (rec_true 2) seg_true.2.1

lemma not_z16SegP_noWF :
    ¬ ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k → ∀ {R : ℕ × ℕ → ℕ × ℕ → Prop}
      {A : DFA (ℕ × ℕ × ℕ × ℕ) σ}, TimeVarying.RelRecognized4 k R A → ¬ Seg4P R :=
  fun h => h (k := 2) le_rfl (rec4_true 2) seg_true.2.2.1

lemma not_z16Seg_noWF :
    ¬ ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k → ∀ {R : ℕ × ℕ → ℕ × ℕ → Prop}
      {A : DFA (ℕ × ℕ × ℕ × ℕ) σ}, TimeVarying.RelRecognized4 k R A → ¬ Seg4 R :=
  fun h => h (k := 2) le_rfl (rec4_true 2) seg_true.2.2.2.1

lemma not_accSeg_noWF :
    ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ {R : ℕ → ℕ → Prop}
      {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      ∀ {D : Set ℕ} {c : ℕ}, (∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) → (∀ n, n % 2 = 1 → n ∈ D) →
        ¬ SegD D R :=
  fun h => h (k := 2) le_rfl (rec_true 2) sat_D.1.1 sat_D.1.2 (seg_true.2.2.2.2.1 _)

lemma not_syrSeg_noWF :
    ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ {R : ℕ → ℕ → Prop}
      {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
        ¬ ∀ z j, z % 2 = 1 → 1 ≤ j → 3 ≤ AutoWFAcc.syr^[j] z → R (AutoWFAcc.syr^[j] z) z :=
  fun h => h (k := 2) le_rfl (rec_true 2) seg_true.2.2.2.2.2.2.2

lemma not_windowCh_noWF :
    ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ {R : ℕ → ℕ → Prop}
      {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → ∀ B r, 1 ≤ r → ¬ Ch R B r :=
  fun h => h (k := 2) le_rfl (rec_true 2) 0 1 le_rfl (seg_true.2.2.2.2.2.1 0 1 le_rfl)

lemma not_windowChExists_noWF :
    ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ {R : ℕ → ℕ → Prop}
      {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → ∀ B r, 1 ≤ r →
        ∃ z J, r ≤ J ∧ (∀ m, m ≤ J → B < T^[m] z) ∧ ∀ s, s ≤ J → J < s + r → ¬ R (T^[s] z) z := by
  intro h
  obtain ⟨z, J, -, -, hno⟩ := h (k := 2) le_rfl (rec_true 2) 0 1 le_rfl
  exact hno J le_rfl (by omega) trivial

lemma not_thresholdSeg_noWF :
    ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ {R : ℕ → ℕ → Prop}
      {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → ∀ X0 : ℕ,
        ¬ ∀ z J, 1 ≤ J → (∀ m, m ≤ J → X0 < T^[m] z) → R (T^[J] z) z :=
  fun h => h (k := 2) le_rfl (rec_true 2) 0 (fun _ _ _ _ => trivial)

/-- The form without recognition (well-foundedness only) is false under the conjecture. -/
lemma noRec_conj :
    (∀ {R : ℕ → ℕ → Prop}, WellFounded R → ¬ SegUp R) → ¬ CollatzConj :=
  fun h hc => h (wf_Rseg hc) segUp_Rseg

lemma noRec_conj4 :
    (∀ {R : ℕ × ℕ → ℕ × ℕ → Prop}, WellFounded R → ¬ Seg4P R) → ¬ CollatzConj :=
  fun h hc => h (wf_Rseg4 hc) seg4P_Rseg4

/-! ## 4. In base `k = 0` every relation is recognized by a machine on one-letter words (without `2 ≤ k` the statement is false under the conjecture) -/

open Classical in
/-- The machine accepting the word of length 0 iff `p0`, and a word `[a]` of length 1 iff `P a`. -/
noncomputable def oneDFA {α : Type} (P : α → Prop) (p0 : Prop) : DFA α (Fin 3) where
  step q a := if q = 0 then (if P a then 1 else 2) else 2
  start := 0
  accept := {q | q = 1 ∨ (q = 0 ∧ p0)}

lemma oneDFA_nil {α : Type} (P : α → Prop) (p0 : Prop) :
    ([] : List α) ∈ (oneDFA P p0).accepts ↔ p0 := by
  rw [DFA.mem_accepts]
  simp [oneDFA]

lemma oneDFA_single {α : Type} (P : α → Prop) (p0 : Prop) (a : α) :
    [a] ∈ (oneDFA P p0).accepts ↔ P a := by
  rw [DFA.mem_accepts]
  by_cases h : P a <;> simp [oneDFA, h]

lemma digits_zero_base (n : ℕ) : Nat.digits 0 n = if n = 0 then [] else [n] := by
  split_ifs with h
  · subst h; rfl
  · exact Nat.digits_zero_succ' h

lemma encPair_zero (y x : ℕ) :
    encPair 0 y x = if y = 0 ∧ x = 0 then [] else [(y, x)] := by
  unfold encPair padTo
  rw [digits_zero_base y, digits_zero_base x]
  by_cases hy : y = 0 <;> by_cases hx : x = 0 <;> simp [hy, hx]

lemma rec0 (R : ℕ → ℕ → Prop) :
    RelRecognizedBy 0 R (oneDFA (fun a : ℕ × ℕ => R a.1 a.2) (R 0 0)) := by
  intro y x
  rw [encPair_zero]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; exact oneDFA_nil _ _
  · exact oneDFA_single _ _ _

lemma encTop_zero (y x : ℕ) :
    TopShort.encTop 0 y x = if y = 0 ∧ x = 0 then [] else
      [(if y = 0 then none else some y, if x = 0 then none else some x)] := by
  unfold TopShort.encTop TopShort.digUp
  rw [digits_zero_base y, digits_zero_base x]
  by_cases hy : y = 0 <;> by_cases hx : x = 0 <;> simp [hy, hx]

lemma recTop0 (R : ℕ → ℕ → Prop) :
    TopShort.RelRecognizedTop 0 R
      (oneDFA (fun a : Option ℕ × Option ℕ => R (a.1.getD 0) (a.2.getD 0)) (R 0 0)) := by
  intro y x
  rw [encTop_zero]
  by_cases h : y = 0 ∧ x = 0
  · simp only [h, and_self, ↓reduceIte]; obtain ⟨rfl, rfl⟩ := h; exact oneDFA_nil _ _
  · simp only [h, ↓reduceIte]; rw [oneDFA_single]
    by_cases hy : y = 0 <;> by_cases hx : x = 0 <;> simp [hy, hx]

lemma encQuad_zero (τ y t x : ℕ) :
    TimeVarying.encQuad 0 τ y t x =
      if τ = 0 ∧ y = 0 ∧ t = 0 ∧ x = 0 then [] else [(τ, y, t, x)] := by
  unfold TimeVarying.encQuad TimeVarying.len4 padTo
  rw [digits_zero_base τ, digits_zero_base y, digits_zero_base t, digits_zero_base x]
  by_cases hτ : τ = 0 <;> by_cases hy : y = 0 <;> by_cases ht : t = 0 <;> by_cases hx : x = 0 <;>
    simp [hτ, hy, ht, hx]

lemma rec40 (R : ℕ × ℕ → ℕ × ℕ → Prop) :
    TimeVarying.RelRecognized4 0 R
      (oneDFA (fun a : ℕ × ℕ × ℕ × ℕ => R (a.1, a.2.1) (a.2.2.1, a.2.2.2)) (R (0, 0) (0, 0))) := by
  intro τ y t x
  rw [encQuad_zero]
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact oneDFA_nil _ _
  · exact oneDFA_single _ _ _

/-- The most-significant-digit form without `2 ≤ k` implies the negation of the conjecture. -/
lemma propTopSeg_noK_conj
    (h : ∀ {σ : Type} [Fintype σ] {k : ℕ} {R : ℕ → ℕ → Prop}
      {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A → WellFounded R →
        ¬ SegUp R) : ¬ CollatzConj :=
  fun hc => h (recTop0 Rseg) (wf_Rseg hc) segUp_Rseg

lemma autoWFSegP_noK_conj
    (h : ∀ {τ : Type} [Fintype τ] {k : ℕ} {R : ℕ → ℕ → Prop}
      {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R → ¬ SegP R) :
    ¬ CollatzConj :=
  fun hc => h (rec0 Rseg) (wf_Rseg hc) segP_Rseg

lemma z16SegP_noK_conj
    (h : ∀ {σ : Type} [Fintype σ] {k : ℕ} {R : ℕ × ℕ → ℕ × ℕ → Prop}
      {A : DFA (ℕ × ℕ × ℕ × ℕ) σ}, TimeVarying.RelRecognized4 k R A → WellFounded R →
        ¬ Seg4P R) : ¬ CollatzConj :=
  fun hc => h (rec40 Rseg4) (wf_Rseg4 hc) seg4P_Rseg4

lemma z16Seg_noK_conj
    (h : ∀ {σ : Type} [Fintype σ] {k : ℕ} {R : ℕ × ℕ → ℕ × ℕ → Prop}
      {A : DFA (ℕ × ℕ × ℕ × ℕ) σ}, TimeVarying.RelRecognized4 k R A → WellFounded R →
        ¬ Seg4 R) : ¬ CollatzConj :=
  fun hc => h (rec40 Rseg4) (wf_Rseg4 hc) seg4_Rseg4

lemma accSeg_noK_conj
    (h : ∀ {τ : Type} [Fintype τ] {k : ℕ} {R : ℕ → ℕ → Prop}
      {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, (∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) → (∀ n, n % 2 = 1 → n ∈ D) →
        ¬ SegD D R) : ¬ CollatzConj :=
  fun hc => h (rec0 Rseg) (wf_Rseg hc) sat_D.1.1 sat_D.1.2 (segD_Rseg _)

lemma syrSeg_noK_conj
    (h : ∀ {τ : Type} [Fintype τ] {k : ℕ} {R : ℕ → ℕ → Prop}
      {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
        ¬ ∀ z j, z % 2 = 1 → 1 ≤ j → 3 ≤ AutoWFAcc.syr^[j] z → R (AutoWFAcc.syr^[j] z) z) :
    ¬ CollatzConj :=
  fun hc => h (rec0 Rseg) (wf_Rseg hc) syr_Rseg

lemma windowCh_noK_conj
    (h : ∀ {τ : Type} [Fintype τ] {k : ℕ} {R : ℕ → ℕ → Prop}
      {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R → ∀ B r, 1 ≤ r → ¬ Ch R B r) :
    ¬ CollatzConj :=
  fun hc => h (rec0 Rseg) (wf_Rseg hc) 2 1 le_rfl (ch_Rseg le_rfl le_rfl)

lemma windowChExists_noK_conj
    (h : ∀ {τ : Type} [Fintype τ] {k : ℕ} {R : ℕ → ℕ → Prop}
      {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R → ∀ B r, 1 ≤ r →
        ∃ z J, r ≤ J ∧ (∀ m, m ≤ J → B < T^[m] z) ∧ ∀ s, s ≤ J → J < s + r → ¬ R (T^[s] z) z) :
    ¬ CollatzConj := by
  intro hc
  obtain ⟨z, J, hJ, hgt, hno⟩ := h (rec0 Rseg) (wf_Rseg hc) 2 1 le_rfl
  exact hno J le_rfl (by omega) (segP_Rseg z J hJ (hgt J le_rfl))

lemma thresholdSeg_noK_conj
    (h : ∀ {τ : Type} [Fintype τ] {k : ℕ} {R : ℕ → ℕ → Prop}
      {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R → ∀ X0 : ℕ,
        ¬ ∀ z J, 1 ≤ J → (∀ m, m ≤ J → X0 < T^[m] z) → R (T^[J] z) z) : ¬ CollatzConj :=
  fun hc => h (rec0 Rseg) (wf_Rseg hc) 2 (thr_Rseg le_rfl)

/-! ## 5. Without `Fintype`, the machine whose states are the words themselves recognizes every relation -/

/-- The machine whose state is the word read so far, accepting by decoding the word and evaluating `R` (infinitely many states). -/
def wordDFA (k : ℕ) (R : ℕ → ℕ → Prop) : DFA (ℕ × ℕ) (List (ℕ × ℕ)) where
  step w a := w ++ [a]
  start := []
  accept := {w | R (Nat.ofDigits k (w.map Prod.fst)) (Nat.ofDigits k (w.map Prod.snd))}

lemma wordDFA_evalFrom (k : ℕ) (R : ℕ → ℕ → Prop) :
    ∀ (w l : List (ℕ × ℕ)), (wordDFA k R).evalFrom l w = l ++ w := by
  intro w
  induction w with
  | nil => intro l; simp [DFA.evalFrom_nil]
  | cons a w ih =>
    intro l
    rw [DFA.evalFrom_cons, ih]
    simp [wordDFA]

lemma recWord (k : ℕ) (R : ℕ → ℕ → Prop) : RelRecognizedBy k R (wordDFA k R) := by
  intro y x
  rw [DFA.mem_accepts]
  show (wordDFA k R).evalFrom [] (encPair k y x) ∈ (wordDFA k R).accept ↔ R y x
  rw [wordDFA_evalFrom]
  show R _ _ ↔ R y x
  rw [List.nil_append, map_fst_encPair, map_snd_encPair, Nat.ofDigits_append_replicate_zero,
    Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits, Nat.ofDigits_digits]

/-- The least-significant-digit form without `Fintype` implies the negation of the conjecture. -/
lemma autoWFSegP_noFin_conj
    (h : ∀ {τ : Type} {k : ℕ}, 2 ≤ k → ∀ {R : ℕ → ℕ → Prop}
      {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R → ¬ SegP R) :
    ¬ CollatzConj :=
  fun hc => h (k := 2) le_rfl (recWord 2 Rseg) (wf_Rseg hc) segP_Rseg

/-! ## 6. Hypotheses that can be dropped: the periodicity in `accSeg`, `1 ≤ r` in `windowCh` -/

/-- (Seg$_D$′) is monotone in `D`: if it holds for some `D` containing the odd numbers, it holds for the set of all odd numbers. -/
lemma segD_odd_of {D : Set ℕ} {R : ℕ → ℕ → Prop} (hodd : ∀ n, n % 2 = 1 → n ∈ D)
    (h : SegD D R) : SegD {m | m % 2 = 1} R :=
  fun z s hz hs hsD h2 => h z s (hodd z hz) hs (hodd _ hsD) h2

/-- `accSeg` holds without the periodicity of `D` (reduced to the case of the set of all odd numbers). -/
theorem accSeg_noPer : ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R →
      ∀ {D : Set ℕ}, (∀ n, n % 2 = 1 → n ∈ D) → ¬ SegD D R :=
  fun hk _ _ hN hwf _ hodd hseg =>
    accSeg hk hN hwf sat_D.1.1 sat_D.1.2 (segD_odd_of hodd hseg)

/-- Conversely, `accSeg_stmt` follows from the case of the set of all odd numbers alone. -/
lemma accSeg_of_odd
    (h : ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ¬ SegD {m | m % 2 = 1} R) : accSeg_stmt.{u} :=
  fun hk _ _ hN hwf _ _ _ hodd hseg => h hk hN hwf (segD_odd_of hodd hseg)

/-- False without `hodd` (`D = ∅`). -/
lemma not_accSeg_noOdd :
    ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, (∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) → ¬ SegD D R := by
  intro h
  refine h (k := 2) le_rfl (lt_relRecognized le_rfl) Nat.lt_wfRel.wf (D := ∅) (c := 0)
    (fun n => by simp) (fun z _ hz => ?_)
  simp at hz

/-- For `r = 0`, (Ch$_{0,B}$) is false (`z = B + 1`, `J = 0`). -/
lemma not_ch_zero (R : ℕ → ℕ → Prop) (B : ℕ) : ¬ Ch R B 0 := by
  intro h
  obtain ⟨s, hs, hJs, -⟩ := h (B + 1) 0 (fun m hm => by
    have : m = 0 := by omega
    subst this; simp)
  omega

/-- `windowCh` holds without `1 ≤ r`. -/
theorem windowCh_noR : ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ∀ B r, ¬ Ch R B r := by
  intro τ _ k hk R N hN hwf B r
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · subst h0; exact not_ch_zero R B
  · exact windowCh hk hN hwf B r hr

/-- `windowChExists` also holds without `1 ≤ r` (for `r = 0`: `z = B + 1`, `J = 0`). -/
theorem windowChExists_noR : ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ∀ B r,
        ∃ z J, r ≤ J ∧ (∀ m, m ≤ J → B < T^[m] z) ∧ ∀ s, s ≤ J → J < s + r → ¬ R (T^[s] z) z := by
  intro τ _ k hk R N hN hwf B r
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · subst h0
    refine ⟨B + 1, 0, le_rfl, fun m hm => ?_, fun s _ hs => by omega⟩
    have : m = 0 := by omega
    subst this; simp
  · exact windowChExists hk hN hwf B r hr

/-! ## 7. Controls: statements with the map as a parameter -/

def SegUp_for (f : ℕ → ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ y M, 1 ≤ M → (∀ i, i < M → 2 < f^[i] y) → y < f^[M] y → R (f^[M] y) y

def SegP_for (f : ℕ → ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ z J, 1 ≤ J → 2 < f^[J] z → R (f^[J] z) z

def Seg4P_for (f : ℕ → ℕ) (R : ℕ × ℕ → ℕ × ℕ → Prop) : Prop :=
  ∀ τ z J, 1 ≤ J → 2 < f^[J] z → R (τ + J, f^[J] z) (τ, z)

def Seg4_for (f : ℕ → ℕ) (R : ℕ × ℕ → ℕ × ℕ → Prop) : Prop :=
  ∀ τ z J, 1 ≤ J → (∀ m, m < J → 2 < f^[m] z) → R (τ + J, f^[J] z) (τ, z)

def SegD_for (f : ℕ → ℕ) (D : Set ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ z s, z ∈ D → 1 ≤ s → f^[s] z ∈ D → 2 < f^[s] z → R (f^[s] z) z

def Ch_for (f : ℕ → ℕ) (R : ℕ → ℕ → Prop) (B r : ℕ) : Prop :=
  ∀ z J, (∀ m, m ≤ J → B < f^[m] z) → ∃ s, s ≤ J ∧ J < s + r ∧ (s = 0 ∨ R (f^[s] z) z)

def propTopSeg_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ},
      TopShort.RelRecognizedTop k R A → WellFounded R → ¬ SegUp_for f R

def autoWFSegP_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ¬ SegP_for f R

def z16SegP_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ × ℕ → ℕ × ℕ → Prop} {A : DFA (ℕ × ℕ × ℕ × ℕ) σ},
      TimeVarying.RelRecognized4 k R A → WellFounded R → ¬ Seg4P_for f R

def z16Seg_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ × ℕ → ℕ × ℕ → Prop} {A : DFA (ℕ × ℕ × ℕ × ℕ) σ},
      TimeVarying.RelRecognized4 k R A → WellFounded R → ¬ Seg4_for f R

def accSeg_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, (∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) → (∀ n, n % 2 = 1 → n ∈ D) →
        ¬ SegD_for f D R

/-- The Syracuse form takes `syr` as the parameter `g`. -/
def syrSeg_for (g : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R →
        ¬ ∀ z j, z % 2 = 1 → 1 ≤ j → 3 ≤ g^[j] z → R (g^[j] z) z

def windowCh_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ∀ B r, 1 ≤ r → ¬ Ch_for f R B r

def windowChExists_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ∀ B r, 1 ≤ r →
        ∃ z J, r ≤ J ∧ (∀ m, m ≤ J → B < f^[m] z) ∧ ∀ s, s ≤ J → J < s + r → ¬ R (f^[s] z) z

def thresholdSeg_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ∀ X0 : ℕ,
        ¬ ∀ z J, 1 ≤ J → (∀ m, m ≤ J → X0 < f^[m] z) → R (f^[J] z) z

/-! ### The statements are the case `T` (unfolding the definitions only) -/

lemma propTopSeg_iff : propTopSeg_stmt.{u} ↔ propTopSeg_for.{u} T := Iff.rfl
lemma autoWFSegP_iff : autoWFSegP_stmt.{u} ↔ autoWFSegP_for.{u} T := Iff.rfl
lemma z16SegP_iff : z16SegP_stmt.{u} ↔ z16SegP_for.{u} T := Iff.rfl
lemma z16Seg_iff : z16Seg_stmt.{u} ↔ z16Seg_for.{u} T := Iff.rfl
lemma accSeg_iff : accSeg_stmt.{u} ↔ accSeg_for.{u} T := Iff.rfl
lemma syrSeg_iff : syrSeg_stmt.{u} ↔ syrSeg_for.{u} AutoWFAcc.syr := Iff.rfl
lemma windowCh_iff : windowCh_stmt.{u} ↔ windowCh_for.{u} T := Iff.rfl
lemma windowChExists_iff : windowChExists_stmt.{u} ↔ windowChExists_for.{u} T := Iff.rfl
lemma thresholdSeg_iff : thresholdSeg_stmt.{u} ↔ thresholdSeg_for.{u} T := Iff.rfl

/-! ### For the map `half`, which has a rank, the statements of the same form are false -/

/-- Most-significant-digit alignment: `half` has no climb (`y < half^M y`), so (Seg↑) holds vacuously; comparing numbers of digits gives a counterexample. -/
lemma not_propTopSeg_half : ¬ propTopSeg_for.{0} half :=
  fun h => h (k := 2) le_rfl (sat_top 2).1 (sat_top 2).2
    (fun y M _ _ hlt => absurd hlt (not_lt.mpr (half_iter_le M y)))

lemma not_autoWFSegP_half : ¬ autoWFSegP_for.{0} half :=
  fun h => h (k := 2) le_rfl (sat_low le_rfl).1 (sat_low le_rfl).2
    (fun _ _ hJ h2 => half_desc hJ (by omega))

lemma not_z16SegP_half : ¬ z16SegP_for.{0} half :=
  fun h => h (k := 2) le_rfl (sat_four le_rfl).1 (sat_four le_rfl).2
    (fun _ _ _ hJ h2 => half_desc hJ (by omega))

lemma not_z16Seg_half : ¬ z16Seg_for.{0} half :=
  fun h => h (k := 2) le_rfl (sat_four le_rfl).1 (sat_four le_rfl).2
    (fun _ _ _ hJ hm => half_iter_lt hJ (by have := hm 0 (by omega); simp at this; omega))

lemma not_accSeg_half : ¬ accSeg_for.{0} half :=
  fun h => h (k := 2) le_rfl (sat_low le_rfl).1 (sat_low le_rfl).2 sat_D.2.1 sat_D.2.2
    (fun _ _ _ hs _ h2 => half_desc hs (by omega))

lemma not_syrSeg_half : ¬ syrSeg_for.{0} half :=
  fun h => h (k := 2) le_rfl (sat_low le_rfl).1 (sat_low le_rfl).2
    (fun _ _ _ hj h3 => half_desc hj (by omega))

lemma not_windowCh_half : ¬ windowCh_for.{0} half := by
  intro h
  refine h (k := 2) le_rfl (sat_low le_rfl).1 (sat_low le_rfl).2 0 1 le_rfl
    (fun z J hz => ⟨J, le_rfl, by omega, ?_⟩)
  rcases Nat.eq_zero_or_pos J with h0 | hpos
  · exact Or.inl h0
  · exact Or.inr (half_iter_lt hpos (by simpa using hz 0 (Nat.zero_le _)))

lemma not_windowChExists_half : ¬ windowChExists_for.{0} half := by
  intro h
  obtain ⟨z, J, hJ, hgt, hno⟩ := h (k := 2) le_rfl (sat_low le_rfl).1 (sat_low le_rfl).2 0 1 le_rfl
  exact hno J le_rfl (by omega) (half_desc (by omega) (hgt J le_rfl))

lemma not_thresholdSeg_half : ¬ thresholdSeg_for.{0} half :=
  fun h => h (k := 2) le_rfl (sat_low le_rfl).1 (sat_low le_rfl).2 0
    (fun _ _ hJ hgt => half_desc hJ (hgt _ le_rfl))

/-! ## 8. Order propositions: the strength of the relations and `1 ≤ K` -/

lemma RT_sub_RK {K : ℕ} (hK : 1 ≤ K) : ∀ y x, RT y x → RK K y x :=
  fun _ _ h => l4_RT_sub_RK K hK h

lemma RK_sub_RK0 (K : ℕ) : ∀ y x, RK K y x → RK0 K y x := fun _ _ h => l4_RK_sub_RK0 K h

/-- The inclusion is strict: `RK 2 8 3` but `¬ RT 8 3` (`3 → 5 → 8`). -/
lemma RT_ne_RK : RK 2 8 3 ∧ ¬ RT 8 3 := by
  refine ⟨⟨2, by norm_num, le_rfl, fun i hi => by interval_cases i <;> decide, by decide⟩, ?_⟩
  rintro ⟨-, h⟩
  revert h; decide

/-- The inclusion is strict: `RK0 2 1 4` but `¬ RK 2 1 4` (`4 → 2 → 1`; the intermediate value 2 does not exceed 2). -/
lemma RK_ne_RK0 : RK0 2 1 4 ∧ ¬ RK 2 1 4 := by
  refine ⟨⟨2, by norm_num, le_rfl, by norm_num, by decide⟩, ?_⟩
  rintro ⟨j, hj1, hj2, hgt, hy⟩
  interval_cases j
  · revert hy; decide
  · have := hgt 1 (by omega); revert this; decide

/-- From `orderWF` and `orderK0`, the well-foundedness part of `orderK` follows (`RT ⊆ RK ⊆ RK0`). -/
lemma orderK_wf_of (hW : orderWF_stmt) (h0 : orderK0_stmt) :
    ∀ K, 1 ≤ K → (WellFounded (RK K) ↔ CollatzConj) := by
  intro K hK
  constructor
  · intro hwf
    exact hW.mp (Subrelation.wf (fun {y x} h => RT_sub_RK hK y x h) hwf)
  · intro hc
    exact Subrelation.wf (fun {y x} h => RK_sub_RK0 K y x h) ((h0 K hK).2.mpr hc)

/-- From the well-foundedness part of `orderK`, the direction ⟹ of `orderWF` follows. -/
lemma conj_of_orderK (h : orderK_stmt) : WellFounded RT → CollatzConj :=
  fun hwf => ((h 1 le_rfl).2.mp) (by
    -- `RK 1` is the same as `RT`
    refine Subrelation.wf (fun {y x} hyx => ?_) hwf
    obtain ⟨j, hj1, hjK, hgt, hy⟩ := hyx
    have : j = 1 := by omega
    subst this
    exact ⟨by simpa using hgt 0 (by omega), by simpa using hy⟩)

/-- The relation for `K = 0` is empty, hence well-founded. So the form of `orderK` without `1 ≤ K` implies the conjecture. -/
lemma wf_RK_zero : WellFounded (RK 0) :=
  ⟨fun a => ⟨a, fun _ ⟨_, h1, h2, _⟩ => absurd h2 (by omega)⟩⟩

lemma wf_RK0_zero : WellFounded (RK0 0) :=
  ⟨fun a => ⟨a, fun _ ⟨_, h1, h2, _⟩ => absurd h2 (by omega)⟩⟩

lemma orderK_noK_conj (h : ∀ K, WellFounded (RK K) ↔ CollatzConj) : CollatzConj :=
  (h 0).mp wf_RK_zero

lemma orderK0_noK_conj (h : ∀ K, WellFounded (RK0 K) ↔ CollatzConj) : CollatzConj :=
  (h 0).mp wf_RK0_zero

/-- In base `0`, `R_T` is recognized by a machine on one-letter words (in base 0 the hypothesis `2 ≤ k` of `orderRecLow` is not needed). -/
lemma rec_RT_zero : ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ), RelRecognizedBy 0 RT N :=
  ⟨Fin 3, inferInstance, _, rec0 RT⟩

end Collatz.Buchi.R3.F34.Sanity
