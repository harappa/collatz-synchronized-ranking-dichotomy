import CollatzProof.Buchi.R3.Wide.Statements
import CollatzProof.Buchi.R3.F34.Sanity
import CollatzProof.Buchi.R3.F56.Sanity

/-!
# Proofs of the wide forms for the accompanying paper

The statements are in `Wide/Statements.lean`. The proofs use the wide-form theorems of `R3/F34/Sanity.lean` and `R3/F56/Sanity.lean`
(`accSeg_noPer`, `windowCh_noR`, `windowChExists_noR`, `thm0_wide`, `thm1_wide`, `thm2_wide`,
`thm3_wide_c`, `wtop_wide`). For each wide form, it is also shown that the original statement (`F34.*_stmt`, `F56.*_stmt`)
follows from the wide form (`<original>_of_wide`). No `sorry`, no new axioms.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Wide

open Collatz.Buchi

universe u

/-! ## F3 -/

/-- The wide form of `accSeg` (only `D ⊇ odd numbers`, no periodicity). -/
theorem accSeg : accSeg_stmt.{u} := by
  intro τ _ k hk R N hN hwf D hodd
  exact F34.Sanity.accSeg_noPer hk hN hwf hodd

/-- The original `F34.accSeg_stmt` (with periodicity) follows from the wide form. -/
theorem accSeg_of_wide (h : accSeg_stmt.{u}) : F34.accSeg_stmt.{u} := by
  intro τ _ k hk R N hN hwf D c _ hodd
  exact h hk hN hwf hodd

/-- The wide form is equivalent to the case where `D` is the set of all odd numbers (making `D` general does not make it stronger). -/
theorem accSeg_iff_odd : accSeg_stmt.{u} ↔ accSegOdd_stmt.{u} := by
  constructor
  · intro h τ _ k hk R N hN hwf
    exact h hk hN hwf (D := {m | m % 2 = 1}) (fun n hn => hn)
  · intro h τ _ k hk R N hN hwf D hodd hseg
    exact h hk hN hwf (F34.Sanity.segD_odd_of hodd hseg)

/-- The wide form of `windowCh` (without `1 ≤ r`). -/
theorem windowCh : windowCh_stmt.{u} := by
  intro τ _ k hk R N hN hwf B r
  exact F34.Sanity.windowCh_noR hk hN hwf B r

/-- The original `F34.windowCh_stmt` (with `1 ≤ r`) follows from the wide form. -/
theorem windowCh_of_wide (h : windowCh_stmt.{u}) : F34.windowCh_stmt.{u} := by
  intro τ _ k hk R N hN hwf B r _
  exact h hk hN hwf B r

/-- The wide form of `windowChExists` (without `1 ≤ r`). -/
theorem windowChExists : windowChExists_stmt.{u} := by
  intro τ _ k hk R N hN hwf B r
  exact F34.Sanity.windowChExists_noR hk hN hwf B r

/-- The original `F34.windowChExists_stmt` (with `1 ≤ r`) follows from the wide form. -/
theorem windowChExists_of_wide (h : windowChExists_stmt.{u}) : F34.windowChExists_stmt.{u} := by
  intro τ _ k hk R N hN hwf B r _
  exact h hk hN hwf B r

/-! ## F5 -/

/-- The wide form of the T0 form (`thm0_stmt`) (without `1 ≤ c` and `D.Nonempty`). -/
theorem thm0 : thm0_stmt.{u} := by
  intro τ _ k hk R N hN htrans hwf D c hper h0
  exact F56.Sanity.thm0_wide hk hN htrans hwf hper h0

/-- The original `F56.thm0_stmt` follows from the wide form. -/
theorem thm0_of_wide (h : thm0_stmt.{u}) : F56.thm0_stmt.{u} := by
  intro τ _ k hk R N hN htrans hwf D c _ hper _ h0
  exact h hk hN htrans hwf hper h0

/-- The wide form of `thm1_stmt` (without `1 ≤ c` and `d0 < 2^c`). -/
theorem thm1 : thm1_stmt.{u} := by
  intro τ _ k hk3 hko R N hN htrans hwf D c d0 hD
  exact F56.Sanity.thm1_wide hk3 hko hN htrans hwf hD

/-- The original `F56.thm1_stmt` follows from the wide form. -/
theorem thm1_of_wide (h : thm1_stmt.{u}) : F56.thm1_stmt.{u} := by
  intro τ _ k hk3 hko R N hN htrans hwf D c d0 _ _ hD
  exact h hk3 hko hN htrans hwf hD

/-- The wide form of `thm2_stmt` (without `1 ≤ c`). -/
theorem thm2 : thm2_stmt.{u} := by
  intro τ _ k e k' he hk' hko hkk R N hN htrans hwf D c hper hne hT
  exact F56.Sanity.thm2_wide he hk' hko hkk hN htrans hwf hper hne hT

/-- The original `F56.thm2_stmt` follows from the wide form. -/
theorem thm2_of_wide (h : thm2_stmt.{u}) : F56.thm2_stmt.{u} := by
  intro τ _ k e k' he hk' hko hkk R N hN htrans hwf D c _ hper hne hT
  exact h he hk' hko hkk hN htrans hwf hper hne hT

/-- The wide form of `thm3_stmt` (without `1 ≤ c`). -/
theorem thm3 : thm3_stmt.{u} := by
  intro τ _ e he R N hN htrans hwf D c hper hne h1
  exact F56.Sanity.thm3_wide_c he hN htrans hwf hper hne h1

/-- The original `F56.thm3_stmt` follows from the wide form. -/
theorem thm3_of_wide (h : thm3_stmt.{u}) : F56.thm3_stmt.{u} := by
  intro τ _ e he R N hN htrans hwf D c _ hper hne h1
  exact h he hN htrans hwf hper hne h1

/-! ## F6 -/

/-- The wide form of `F56.wtop` (without `1 ≤ r`). -/
theorem wtop : wtop_stmt.{u} := by
  intro σ _ k hk R A hA htrans hwf B r
  exact F56.Sanity.wtop_wide hk hA htrans hwf B r

/-- The original `F56.wtop_stmt` follows from the wide form. -/
theorem wtop_of_wide (h : wtop_stmt.{u}) : F56.wtop_stmt.{u} := by
  intro σ _ k hk R A hA htrans hwf B r _
  exact h hk hA htrans hwf B r

/-! ## The original statements (proofs through the wide forms) -/

example : F34.accSeg_stmt.{u} := accSeg_of_wide accSeg
example : F34.windowCh_stmt.{u} := windowCh_of_wide windowCh
example : F34.windowChExists_stmt.{u} := windowChExists_of_wide windowChExists
example : F56.thm0_stmt.{u} := thm0_of_wide thm0
example : F56.thm1_stmt.{u} := thm1_of_wide thm1
example : F56.thm2_stmt.{u} := thm2_of_wide thm2
example : F56.thm3_stmt.{u} := thm3_of_wide thm3
example : F56.wtop_stmt.{u} := wtop_of_wide wtop

/-- A check of the remark in the docstring of `F56.q4evenBdd_stmt` that "the part for bases that are not powers of 2 is contained in `q4even_stmt`":
for bases that are not powers of 2, the conclusion of `q4evenBdd` follows from `F56.q4even_stmt` without the additional hypothesis on the class. -/
example (h : F56.q4even_stmt.{u}) {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    (hk2 : ¬ ∃ e, k = 2 ^ e) {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hev : ∀ n, n % 2 = 0 → n ∈ D) (_hcl : F56.ContainsClass D c (2 ^ c - 1)) :
    ¬ F56.DescRet D R :=
  h hk hk2 hN htrans hwf hev

/-! Check of the axioms -/
#print axioms accSeg
#print axioms accSeg_of_wide
#print axioms accSeg_iff_odd
#print axioms windowCh
#print axioms windowCh_of_wide
#print axioms windowChExists
#print axioms windowChExists_of_wide
#print axioms thm0
#print axioms thm0_of_wide
#print axioms thm1
#print axioms thm1_of_wide
#print axioms thm2
#print axioms thm2_of_wide
#print axioms thm3
#print axioms thm3_of_wide
#print axioms wtop
#print axioms wtop_of_wide

end Collatz.Buchi.R3.Wide
