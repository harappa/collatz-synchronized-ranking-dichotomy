-- Namespace: Collatz.Buchi.R3.Half.
import CollatzProof.Buchi.R3.Paper2
import CollatzProof.Buchi.R3.F56.Sanity
import CollatzProof.Buchi.R3.TopFin.Sanity
import CollatzProof.Buchi.NonVacuous
import CollatzProof.Buchi.R3.Sanity2.SH5Check
import CollatzProof.Buchi.R3.Sanity2.SH7Check

/-!
# Representative statements that become false when the map `T` is replaced by `⌊n/2⌋` (those without an existing Lean contrast)

Each statement is rewritten as `*_for f` with the map `f` as a parameter; `*_stmt ↔ *_for T` is checked by `Iff.rfl`,
and the statement is refuted at `f = ⌊n/2⌋`. The witnesses are `<` (`ltDFA`) for least-significant-digit alignment, `<` (`TopFin.Sanity.ltTop`) for
most-significant-digit alignment, and `Φ = id` (`eqDFA`) for the forms with `Φ`. For the statements on concrete values, the values at `n = 1` and `n = 5`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Half.Fails

open Collatz.Buchi Collatz.Buchi.R3
open Collatz.Buchi.R3.F56.Sanity (HDF DescRetF IsReturnF HDF_half classUnion_univ DescRetF_univ
  half_desc lt_trans' univ_auto three_not_pow2 containsClass_univ)

universe u v

lemma half_lt {n : ℕ} (hn : 2 < n) : n / 2 < n := by omega

/-! ## Type I: descent at every step (least-significant-digit alignment) -/

/-- `C.cor38a_stmt`. -/
def cor38a_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x, ¬ R x x) → (∀ x y z, R x y → R y z → R x z) → (∀ x, {y | R y x}.Finite) →
        ¬ ∀ n, 2 < n → R (f n) n

example : C.cor38a_stmt.{u} ↔ cor38a_for.{u} T := Iff.rfl

theorem not_cor38a_half : ¬ cor38a_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (lt_relRecognized le_rfl) (fun x => lt_irrefl x) lt_trans'
    (fun x => Set.finite_lt_nat x) (fun _ hn => half_lt hn)

/-- The main theorem `classHD_all` (`ClassAll.classHD_all_stmt`). -/
def classHD_all_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type v} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, F56.ClassUnion D c → D.Nonempty → ¬ HDF f D R

example : ClassAll.classHD_all_stmt.{v} ↔ classHD_all_for.{v} T := Iff.rfl

theorem not_classHD_all_half : ¬ classHD_all_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (lt_relRecognized le_rfl) lt_trans' wellFounded_lt (D := Set.univ) (c := 1)
    (classUnion_univ 1) ⟨0, trivial⟩ (HDF_half _)

/-- `H8.thm1All_stmt`. -/
def thm1All_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, 1 ≤ c → d0 < 2 ^ c → F56.ContainsClass D c d0 → ¬ HDF f D R

example : H8.thm1All_stmt.{u} ↔ thm1All_for.{u} T := Iff.rfl

theorem not_thm1All_half : ¬ thm1All_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (lt_relRecognized le_rfl) lt_trans' wellFounded_lt (D := Set.univ) (c := 1)
    (d0 := 0) le_rfl (by norm_num) (containsClass_univ 1 0) (HDF_half _)

/-- `H8.q4evenAll_stmt` (the first-return form). -/
def q4evenAll_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ}, (∀ n, n % 2 = 0 → n ∈ D) → ¬ DescRetF f D R

example : H8.q4evenAll_stmt.{u} ↔ q4evenAll_for.{u} T := Iff.rfl

theorem not_q4evenAll_half : ¬ q4evenAll_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (lt_relRecognized le_rfl) lt_trans' wellFounded_lt (D := Set.univ)
    (fun _ _ => trivial) (DescRetF_univ half_desc)

/-- `H8.evenHD_stmt` (without transitivity). -/
def evenHD_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type v} [Fintype τ] {k : ℕ}, 2 ≤ k → k % 2 = 0 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, F56.ClassUnion D c → D.Nonempty → ¬ HDF f D R

example : H8.evenHD_stmt.{v} ↔ evenHD_for.{v} T := Iff.rfl

theorem not_evenHD_half : ¬ evenHD_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (by norm_num) (lt_relRecognized le_rfl) wellFounded_lt (D := Set.univ) (c := 1)
    (classUnion_univ 1) ⟨0, trivial⟩ (HDF_half _)

/-- `H2.F5_stmt` (lexicographic certificates). -/
def F5_for (f : ℕ → ℕ) : Prop :=
  ∀ (k m : ℕ), 2 ≤ k → ∀ R : Fin m → ℕ → ℕ → Prop,
    (∀ i, F34.l4_Rec k (R i)) → (∀ i, H2.IsStrictWeak (R i)) → (∀ i, WellFounded (R i)) →
      ¬ ∀ n : ℕ, 2 < n → H2.lexProd R (f n) n

example : H2.F5_stmt ↔ F5_for T := Iff.rfl

theorem not_F5_half : ¬ F5_for (· / 2) := fun h =>
  h 2 1 le_rfl (fun _ => (· < ·)) (fun _ => ⟨Fin 2, inferInstance, ltDFA, lt_relRecognized le_rfl⟩)
    (fun _ => ⟨fun _ _ _ h1 h2 => lt_trans h1 h2, fun x y z h1 h2 h3 h4 => by omega⟩)
    (fun _ => wellFounded_lt) (fun n hn => ⟨0, half_lt hn, fun j hj => absurd hj (by simp)⟩)

/-- The conclusions `H2.rem46_plain_stmt` and `H2.rem46_C_stmt` (the form with finite fibres and the form without the fibre hypothesis). -/
def rem46_plain_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ}, GraphRecognizedBy k Φ M → (∀ v, (Φ ⁻¹' {v}).Finite) →
      ¬ ∃ F : Finset ℕ, ∀ n : ℕ, 1 ≤ n → n ∉ F → Φ (f n) < Φ n

def rem46_C_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ}, GraphRecognizedBy k Φ M →
      ¬ ∃ F : Finset ℕ, ∀ n : ℕ, 1 ≤ n → n ∉ F → Φ (f n) < Φ n

example : H2.rem46_plain_stmt.{u} ↔ rem46_plain_for.{u} T := Iff.rfl
example : H2.rem46_C_stmt.{u} ↔ rem46_C_for.{u} T := Iff.rfl

theorem not_rem46_plain_half : ¬ rem46_plain_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (id_graphRecognized le_rfl) (fun v => by simp)
    ⟨∅, fun n hn _ => show n / 2 < n by omega⟩

theorem not_rem46_C_half : ¬ rem46_C_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (id_graphRecognized le_rfl) ⟨∅, fun n hn _ => show n / 2 < n by omega⟩

/-- `H4.densS_stmt` (least-significant-digit alignment) and the form with bounded waiting `H4.densS_wait_stmt`. -/
def DescOffF (f : ℕ → ℕ) (R : ℕ → ℕ → Prop) (E : Set ℕ) : Prop :=
  ∀ n, 2 < n → n ∉ E → R (f n) n

def DescWaitOffF (f : ℕ → ℕ) (R : ℕ → ℕ → Prop) (K : ℕ) (E : Set ℕ) : Prop :=
  ∀ n, 2 < n → n ∉ E → ∃ j, 1 ≤ j ∧ j ≤ K ∧ R (f^[j] n) n

def densS_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ E : Set ℕ, H4.UDZero E → ¬ DescOffF f R E

def densS_wait_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → ∀ K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ E : Set ℕ, H4.UDZero E → ¬ DescWaitOffF f R K E

example : H4.densS_stmt.{u} ↔ densS_for.{u} T := Iff.rfl
example : H4.densS_wait_stmt.{u} ↔ densS_wait_for.{u} T := Iff.rfl

theorem not_densS_half : ¬ densS_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (lt_relRecognized le_rfl) lt_trans' wellFounded_lt ∅ H4.udzero_empty
    (fun _ hn _ => half_lt hn)

theorem not_densS_wait_half : ¬ densS_wait_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl 1 le_rfl (lt_relRecognized le_rfl) lt_trans' wellFounded_lt ∅ H4.udzero_empty
    (fun _ hn _ => ⟨1, le_rfl, le_rfl, by simpa using half_lt hn⟩)

/-! ## Type I′: descent at every step (most-significant-digit alignment). The witness is `<` in that alignment (`TopFin.Sanity.lt_recognized`) -/

/-- `C.prop632_stmt`. -/
def prop632_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ},
      TopShort.RelRecognizedTop k R A → (∀ x y z, R x y → R y z → R x z) → WellFounded R →
        ¬ ∀ n, 2 < n → R (f n) n

example : C.prop632_stmt.{u} ↔ prop632_for.{u} T := Iff.rfl

theorem not_prop632_half : ¬ prop632_for.{0} (· / 2) := fun h =>
  h (k := 3) (by norm_num) (TopFin.Sanity.lt_recognized (by norm_num)) lt_trans' wellFounded_lt
    (fun _ hn => half_lt hn)

/-- `q4evenTop_paper`: the contrast in the repository is `⌊n/3⌋` and the number of digits (`F56.Sanity.q4evenTop_paper_contrast`).
At `⌊n/2⌋` it is also false, with `<` in most-significant-digit alignment. -/
theorem not_q4evenTop_paper_half : ¬ F56.Sanity.q4evenTop_paper_for.{0, 0} (· / 2) := fun h =>
  h (k := 3) (by norm_num) three_not_pow2 (TopFin.Sanity.lt_recognized (by norm_num)) lt_trans'
    wellFounded_lt (D := Set.univ) (univ_auto 3) (fun _ _ => trivial) (DescRetF_univ half_desc)

/-- `H4.densSUp_stmt` (most-significant-digit alignment). -/
def densSUp_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ E : Set ℕ, H4.UDZero E → ¬ DescOffF f R E

example : H4.densSUp_stmt.{u} ↔ densSUp_for.{u} T := Iff.rfl

theorem not_densSUp_half : ¬ densSUp_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (TopFin.Sanity.lt_recognized le_rfl) lt_trans' wellFounded_lt ∅ H4.udzero_empty
    (fun _ hn _ => half_lt hn)

/-! ## Type III: counts and lower bounds on densities (with `⌊n/2⌋` and `<` the set of failures is empty) -/

def EPrecF (f : ℕ → ℕ) (R : ℕ → ℕ → Prop) : Set ℕ := {n | 2 < n ∧ ¬ R (f n) n}

lemma EPrecF_half_lt : EPrecF (· / 2) (· < ·) = ∅ := by
  ext n
  simp only [EPrecF, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  intro hn; omega

lemma not_LDGe_empty (p q : ℕ) (hp : 1 ≤ p) : ¬ H4.LDGe ∅ p q := by
  rintro ⟨X0, hX⟩
  have h := hX (X0 + 1) (by omega)
  have : H4.cnt ∅ (X0 + 1) = 0 := by simp [H4.cnt]
  rw [this, mul_zero] at h
  have : 1 * (X0 + 1) ≤ p * (X0 + 1) := Nat.mul_le_mul_right _ hp
  omega

def densS_explicit_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      H4.LDGe (EPrecF f R) (k - 1) (k ^ (2 * H4.fLow k (Fintype.card σ) + 2))

def densSUp_quant_paper_for (f : ℕ → ℕ) : Prop :=
  ∃ g : ℕ → ℕ → ℕ, ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      (∃ n : ℕ, ∃ D : DFA ℕ (Fin n), H4.RegRecognized k (EPrecF f R) D) ∧
      1 ≤ g k (Fintype.card σ) ∧ H4.LDGe (EPrecF f R) 1 (g k (Fintype.card σ))

example : H4.densS_explicit_stmt.{u} ↔ densS_explicit_for.{u} T := Iff.rfl
example : H4.densSUp_quant_paper_stmt.{u} ↔ densSUp_quant_paper_for.{u} T := Iff.rfl

theorem not_densS_explicit_half : ¬ densS_explicit_for.{0} (· / 2) := fun h => by
  have := h (k := 2) le_rfl (lt_relRecognized le_rfl) lt_trans' wellFounded_lt
  rw [EPrecF_half_lt] at this
  exact not_LDGe_empty _ _ le_rfl this

theorem not_densSUp_quant_paper_half : ¬ densSUp_quant_paper_for.{0} (· / 2) := by
  rintro ⟨g, hg⟩
  have := (hg (k := 2) le_rfl (TopFin.Sanity.lt_recognized le_rfl) lt_trans' wellFounded_lt).2.2
  rw [EPrecF_half_lt] at this
  exact not_LDGe_empty _ _ le_rfl this

/-- The equality (second half) of part (c) of `H5.optC_*` (`H5.optC_eq_stmt`). At `⌊n/2⌋`, `rate` is identically 0, and the right-hand side is positive. -/
def optC_eq_for (f : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k → ∀ B : ℕ,
    Filter.limsup (fun n => Real.logb 2 (1 + (Sanity2.SH5.FCountF f k B (· < ·) n : ℝ)) / n)
      Filter.atTop = Real.logb 2 ((k : ℝ) / 2) + H5.hEnt

example : H5.optC_eq_stmt ↔ optC_eq_for T := Iff.rfl

lemma hEnt_pos : 0 < H5.hEnt := by
  unfold H5.hEnt
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hp0 : 0 < Real.log 2 / Real.log 3 := div_pos h2 (by linarith)
  have hp1 : Real.log 2 / Real.log 3 < 1 := (div_lt_one (by linarith)).mpr h3
  exact div_pos (Real.binEntropy_pos hp0 hp1) h2

theorem not_optC_eq_half : ¬ optC_eq_for (· / 2) := by
  intro h
  have e := h 2 le_rfl even_two 0
  have hz : (fun n : ℕ => Real.logb 2 (1 + (Sanity2.SH5.FCountF (· / 2) 2 0 (· < ·) n : ℝ)) / n) =ᶠ[Filter.atTop]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Sanity2.SH5.FCountF_half_zero 2 0 n (by norm_num) hn]
    simp
  rw [Filter.limsup_congr hz, Filter.limsup_const] at e
  have : Real.logb 2 (((2 : ℕ) : ℝ) / 2) = 0 := by norm_num
  rw [this, zero_add] at e
  exact (ne_of_lt hEnt_pos) e

/-! ## Type IV: concrete facts about `T` (broken by values) -/

/-- `C.lem63_stmt` (`syr` is not replaced). -/
def lem63_for (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, n % 2 = 1 →
    1 ≤ padicValNat 2 (3 * n + 1) ∧
    (∀ i, 1 ≤ i → i ≤ padicValNat 2 (3 * n + 1) →
      f^[i] n = 2 ^ (padicValNat 2 (3 * n + 1) - i) * AutoWFAcc.syr n) ∧
    IsReturnF f {m | m % 2 = 1} n (padicValNat 2 (3 * n + 1)) ∧
    (∀ j, IsReturnF f {m | m % 2 = 1} n j → j = padicValNat 2 (3 * n + 1)) ∧
    f^[padicValNat 2 (3 * n + 1)] n = AutoWFAcc.syr n

example : C.lem63_stmt ↔ lem63_for T := Iff.rfl

theorem not_lem63_half : ¬ lem63_for (· / 2) := by
  intro h
  have hv : padicValNat 2 (3 * 1 + 1) = 2 := by
    show padicValNat 2 (2 ^ 2) = 2
    exact padicValNat.prime_pow 2
  have h5 := (h 1 rfl).2.2.2.2
  rw [hv] at h5
  have hs : AutoWFAcc.syr 1 = 1 := by
    unfold AutoWFAcc.syr; rw [hv]; norm_num
  rw [hs] at h5
  revert h5; decide

/-- A sentence of the running text, `H2.text71_stmt`. It is broken by the term `T 5 = 8` (`⌊5/2⌋ = 2`). -/
def text71_for (f : ℕ → ℕ) : Prop :=
  H2.fMap 3 = 5 ∧ f 5 = 8 ∧ H2.tau 5 = 1 ∧ H2.tau 8 = 4 ∧ ¬ H2.precF (f 5) 5 ∧
    H2.V2 (11 + H2.V2 11) = 4 ∧ H2.fMap 9 = 5 ∧ H2.fMap 13 = 5 ∧ H2.fMap 11 = 17 ∧ H2.fMap 1 = 1 ∧
    H2.fMap 2 = 1 ∧ (∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, H2.fMap^[j] n ≤ 2)

example : H2.text71_stmt ↔ text71_for T := Iff.rfl

theorem not_text71_half : ¬ text71_for (· / 2) := fun h => absurd h.2.1 (by decide)

/-- The concrete part of `H2.rem46_*`: the first conjunct `gT.step n = T n` is broken at `n = 1`. -/
theorem not_rem46_first_half : ¬ ∀ n : ℕ, H2.gT.step n = n / 2 := fun h => by
  have e := (H2.rem46.1 1).symm.trans (h 1)
  revert e; decide

/-! ## Additions: the every-base form and `thmA_base` of `H7`, the rest of the lower bounds of `H5`, the rest of `H4` -/

/-- `H7.cor2sharp_all` (`SH7.cor2sharpF` is the form with the base predicate and the map as arguments; `SH7Check` checks `rfl` with `PowTwoBase`). -/
example : H7.cor2sharp_all_stmt.{0} = Sanity2.SH7.cor2sharpF (fun k => 2 ≤ k) T := rfl

theorem not_cor2sharp_all_half : ¬ Sanity2.SH7.cor2sharpF (fun k => 2 ≤ k) (· / 2) := fun h =>
  h (k := 2) le_rfl (lt_relRecognized le_rfl) lt_trans' (fun x => lt_irrefl x) 0
    (fun n hn => show n / 2 < n by omega)

/-- The sixth conjunct `thmA_base` of the bundle of corollaries of `H7` (`cor3k_all`, `cor3k_pow2`). -/
def thmA_base_for (P : ℕ → Prop) (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ¬ ∀ n, 2 < n → R (f n) n

example (P : ℕ → Prop) : H7.thmA_base.{u} P ↔ thmA_base_for.{u} P T := Iff.rfl

theorem not_thmA_base_half {P : ℕ → Prop} (hP : P 2) : ¬ thmA_base_for.{0} P (· / 2) := fun h =>
  h (k := 2) hP (lt_relRecognized le_rfl) lt_trans' wellFounded_lt (fun _ hn => half_lt hn)

/-- The bundle `cor3k_all` with the map replaced by `⌊n/2⌋` (6 conjuncts) is false at the sixth conjunct. -/
theorem not_cor3k_all_bundle_half (A B C D E : Prop) :
    ¬ (A ∧ B ∧ C ∧ D ∧ E ∧ thmA_base_for.{0} (fun k => 2 ≤ k) (· / 2)) :=
  fun h => not_thmA_base_half le_rfl h.2.2.2.2.2

theorem not_cor3k_pow2_bundle_half (A B C D E : Prop) :
    ¬ (A ∧ B ∧ C ∧ D ∧ E ∧ thmA_base_for.{0} H7.PowTwoBase (· / 2)) :=
  fun h => not_thmA_base_half ⟨1, le_rfl, rfl⟩ h.2.2.2.2.2

/-- The first half of part (c) of the corollary `H5.optC_*` (`H5.optC_lower_stmt`). -/
def optC_lower_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, Real.logb 2 ((k : ℝ) / 2) + H5.hEnt ≤
        Filter.limsup (fun n => Real.logb 2 (1 + (Sanity2.SH5.FCountF f k B R n : ℝ)) / n) Filter.atTop

example : H5.optC_lower_stmt.{u} ↔ optC_lower_for.{u} T := Iff.rfl

theorem not_optC_lower_half : ¬ optC_lower_for.{0} (· / 2) := by
  intro h
  have e := h (k := 2) le_rfl even_two (lt_relRecognized le_rfl) lt_trans' wellFounded_lt 0
  have hz : (fun n : ℕ => Real.logb 2 (1 + (Sanity2.SH5.FCountF (· / 2) 2 0 (· < ·) n : ℝ)) / n) =ᶠ[Filter.atTop]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Sanity2.SH5.FCountF_half_zero 2 0 n (by norm_num) hn]
    simp
  rw [Filter.limsup_congr hz, Filter.limsup_const] at e
  have : Real.logb 2 (((2 : ℕ) : ℝ) / 2) = 0 := by norm_num
  rw [this, zero_add] at e
  exact absurd e (not_le.mpr hEnt_pos)

/-- The lower side of the remark on proportions in `H5` (`H5.noteFracLower_stmt`). -/
def noteFracLower_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, ∃ C : ℕ, ∃ D : ℝ, ∃ T0 : ℕ, ∀ Ts : ℕ, T0 ≤ Ts → ∃ n, Ts ≤ n ∧ n ≤ Ts + C ∧
        (2 : ℝ) ^ (-(1 - H5.hEnt) * n - D * Real.logb 2 n) * ((k : ℝ) ^ n - (k : ℝ) ^ (n - 1)) ≤
          (Sanity2.SH5.FCountF f k B R n : ℝ)

example : H5.noteFracLower_stmt.{u} ↔ noteFracLower_for.{u} T := Iff.rfl

theorem not_noteFracLower_half : ¬ noteFracLower_for.{0} (· / 2) := by
  intro h
  obtain ⟨C, D, T0, hT⟩ := h (k := 2) le_rfl even_two (lt_relRecognized le_rfl) lt_trans' wellFounded_lt 0
  obtain ⟨n, hn, -, hineq⟩ := hT (T0 + 1) (by omega)
  rw [Sanity2.SH5.FCountF_half_zero 2 0 n (by norm_num) (by omega), Nat.cast_zero] at hineq
  have hpow : (2 : ℝ) ^ (n - 1) < (2 : ℝ) ^ n := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hpos : 0 < (2 : ℝ) ^ (-(1 - H5.hEnt) * n - D * Real.logb 2 n) * ((((2 : ℕ) : ℝ)) ^ n - (((2 : ℕ) : ℝ)) ^ (n - 1)) := by
    apply mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    push_cast; linarith
  exact absurd hineq (not_le.mpr hpos)

/-- The rest of `H4`: `densS_pos`, `densSUp_pos`, `densSUp_wait`, `densSUp_explicit`, `densS_quant_paper`. -/
def densS_pos_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ¬ H4.UDZero (EPrecF f R)

def densSUp_pos_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ¬ H4.UDZero (EPrecF f R)

def densSUp_wait_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → ∀ K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ E : Set ℕ, H4.UDZero E → ¬ DescWaitOffF f R K E

def densSUp_explicit_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      H4.LDGe (EPrecF f R) (k - 1) (k ^ (2 * H4.fUp k (Fintype.card σ) + 2))

def densS_quant_paper_for (f : ℕ → ℕ) : Prop :=
  ∃ C : ℕ → ℕ, ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → k % 2 = 0 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      (∃ n : ℕ, ∃ D : DFA ℕ (Fin n), n ≤ C k * Fintype.card σ ∧ H4.RegRecognized k (EPrecF f R) D) ∧
      H4.LDGe (EPrecF f R) (k - 1) (k ^ (2 * (C k * Fintype.card σ) + 2))

example : H4.densS_pos_stmt.{u} ↔ densS_pos_for.{u} T := Iff.rfl
example : H4.densSUp_pos_stmt.{u} ↔ densSUp_pos_for.{u} T := Iff.rfl
example : H4.densSUp_wait_stmt.{u} ↔ densSUp_wait_for.{u} T := Iff.rfl
example : H4.densSUp_explicit_stmt.{u} ↔ densSUp_explicit_for.{u} T := Iff.rfl
example : H4.densS_quant_paper_stmt.{u} ↔ densS_quant_paper_for.{u} T := Iff.rfl

theorem not_densS_pos_half : ¬ densS_pos_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (lt_relRecognized le_rfl) lt_trans' wellFounded_lt
    (by rw [EPrecF_half_lt]; exact H4.udzero_empty)

theorem not_densSUp_pos_half : ¬ densSUp_pos_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (TopFin.Sanity.lt_recognized le_rfl) lt_trans' wellFounded_lt
    (by rw [EPrecF_half_lt]; exact H4.udzero_empty)

theorem not_densSUp_wait_half : ¬ densSUp_wait_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl 1 le_rfl (TopFin.Sanity.lt_recognized le_rfl) lt_trans' wellFounded_lt ∅
    H4.udzero_empty (fun _ hn _ => ⟨1, le_rfl, le_rfl, by simpa using half_lt hn⟩)

theorem not_densSUp_explicit_half : ¬ densSUp_explicit_for.{0} (· / 2) := fun h => by
  have := h (k := 2) le_rfl (TopFin.Sanity.lt_recognized le_rfl) lt_trans' wellFounded_lt
  rw [EPrecF_half_lt] at this
  exact not_LDGe_empty _ _ le_rfl this

theorem not_densS_quant_paper_half : ¬ densS_quant_paper_for.{0} (· / 2) := by
  rintro ⟨C, hC⟩
  have := (hC (k := 2) le_rfl (by norm_num) (lt_relRecognized le_rfl) lt_trans' wellFounded_lt).2
  rw [EPrecF_half_lt] at this
  exact not_LDGe_empty _ _ le_rfl this

end Collatz.Buchi.R3.Half.Fails
