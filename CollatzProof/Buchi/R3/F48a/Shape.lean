/-
Proof `stage_shape_all` of `Z01b.pw3_stage_shape_stmt` (the stage shape of theorem `Z01b.pw3_*`).
That every row of the existing certificate table `certTable` (342 rows) has `maxLen = 2`, `cycInfo = (2, true)` and is not of the 1- or 2-state form (`shapeF`)
is checked by kernel evaluation on 9 ranges of 38 rows (`certShape_0`–`certShape_8`), and connected to `Sem.shape_of_code` and the existing `okAll`,
`okCode_spec`. The general lemma `all_of_chunks` joining evaluations on ranges is also here.
Written proof: the parenthetical remark in the opening sentence of theorem `Z01b.pw3_*` (the stage indices are as in the notes of the statement `pw3_stage_shape_stmt`).
Not generated (written by hand).
-/
import CollatzProof.Buchi.R3.F48a.Sem

set_option autoImplicit false
set_option Elab.async false

namespace Collatz.Buchi.R3.F48a

open Collatz.Buchi Collatz.Buchi.R3.Z01 Collatz.Buchi.R3.Z01b

section ShapeAll
attribute [local instance] lenPre

open Sem

/-- One row of the kernel evaluation: `maxLen = 2`, `cycInfo = (2, true)`, and not of the 1- or 2-state form. -/
def shapeF (r : Cert) : Bool := maxLen r.1 == 2 && cycInfo r.1 == (2, true) && !P1 r.1

lemma all_of_chunks {α : Type} (f : α → Bool) (n : ℕ) : ∀ (k : ℕ) (l : List α), l.length ≤ n * k →
    (∀ j, j < k → ((l.drop (n * j)).take n).all f = true) → l.all f = true := by
  intro k
  induction k with
  | zero =>
    intro l hl _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | succ k ih =>
    intro l hl h
    rw [← List.take_append_drop n l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (l.drop n) (by rw [List.length_drop]; rw [Nat.mul_succ] at hl; omega) ?_⟩
    intro j hj
    have := h (j + 1) (by omega)
    rw [List.drop_drop]
    rwa [show n * (j + 1) = n + n * j by ring] at this

set_option maxHeartbeats 0 in
theorem certShape_0 : ((certTable.drop (38 * 0)).take 38).all shapeF = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem certShape_1 : ((certTable.drop (38 * 1)).take 38).all shapeF = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem certShape_2 : ((certTable.drop (38 * 2)).take 38).all shapeF = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem certShape_3 : ((certTable.drop (38 * 3)).take 38).all shapeF = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem certShape_4 : ((certTable.drop (38 * 4)).take 38).all shapeF = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem certShape_5 : ((certTable.drop (38 * 5)).take 38).all shapeF = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem certShape_6 : ((certTable.drop (38 * 6)).take 38).all shapeF = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem certShape_7 : ((certTable.drop (38 * 7)).take 38).all shapeF = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem certShape_8 : ((certTable.drop (38 * 8)).take 38).all shapeF = true := by decide +kernel

/-- `shapeF` holds on all 342 rows of the certificate table (joining the kernel evaluations split into 9 ranges). -/
theorem certShape_true : certTable.all shapeF = true := by
  refine all_of_chunks shapeF 38 9 certTable (by decide +kernel) ?_
  intro j hj
  interval_cases j
  · exact certShape_0
  · exact certShape_1
  · exact certShape_2
  · exact certShape_3
  · exact certShape_4
  · exact certShape_5
  · exact certShape_6
  · exact certShape_7
  · exact certShape_8

lemma class4_mem (i : ℕ) (hi : i < 46656) (h4 : classify i = 4) : ∃ r ∈ certTable, r.1 = i := by
  have h := okAll i hi
  simp only [okCode, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    beq_iff_eq] at h
  rcases h.2 with h' | ⟨r, hr, hr1, -⟩
  · exact absurd h4 h'
  · exact ⟨r, hr, hr1⟩

lemma cert_facts (r : Cert) (hr : r ∈ certTable) :
    maxLen r.1 = 2 ∧ cycInfo r.1 = (2, true) ∧ P1 r.1 = false := by
  have h2 := List.all_eq_true.mp certShape_true r hr
  simp only [shapeF, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
  exact ⟨h2.1.1, h2.1.2, h2.2⟩

lemma stage_classify (i : ℕ) (hi : i < 46656) (hS : StageCase (codeOf i)) : classify i = 4 := by
  have hok := okCode_spec certTable i (okAll i hi)
  have hle := UPW3.classify_le i
  obtain ⟨⟨hRB, hMB⟩, hNA⟩ := hS
  rcases (show classify i = 0 ∨ classify i = 1 ∨ classify i = 2 ∨ classify i = 3 ∨ classify i = 4 by
      have := hok.1; omega) with h0 | h1 | h2 | h3 | h4
  · exact absurd hRB (classify_0 i h0)
  · exact absurd (allBdd_of_noVals _ (classify_1 i h1)) hNA
  · exact absurd hMB (classify_2 i h2)
  · exact absurd (classify_3 i h3) hNA
  · exact h4

lemma stage_extC {q : ℕ} (hq : q ≤ 2) (c : Code q) (hS : StageCase c) : StageCase (extC hq c) := by
  obtain ⟨hRB, hAB, hMB⟩ := transfer_F c.toL (extC hq c).toL (extC_F hq c)
  obtain ⟨⟨h1, h2⟩, h3⟩ := hS
  exact ⟨⟨hRB.mp h1, hMB.mp h2⟩, fun h => h3 (hAB.mpr h)⟩

theorem stage_shape_all : pw3_stage_shape_stmt := by
  intro q hq c hS
  rcases (show q ≤ 1 ∨ q = 2 by omega) with hq1 | rfl
  · exfalso
    have hS' := stage_extC hq c hS
    set d := extC hq c
    rw [← codeOf_encode d] at hS'
    have h4 := stage_classify _ (encode_lt d) hS'
    obtain ⟨r, hr, hr1⟩ := class4_mem _ (encode_lt d) h4
    have hP := (cert_facts r hr).2.2
    rw [hr1, P1_extC hq1 c] at hP
    exact absurd hP (by decide)
  · rw [← codeOf_encode c] at hS ⊢
    have h4 := stage_classify _ (encode_lt c) hS
    obtain ⟨r, hr, hr1⟩ := class4_mem _ (encode_lt c) h4
    obtain ⟨hL, hp, -⟩ := cert_facts r hr
    rw [hr1] at hL hp
    exact ⟨rfl, shape_of_code _ h4 hL hp⟩

end ShapeAll

end Collatz.Buchi.R3.F48a
