/-
Proof `counts_all` of `Z01b.pw3_counts_stmt` (the counts of theorem `Z01b.pw3_*`). From the exhaustive count `cntN_all`
(`CountAll.lean`) we get the numbers 2592, 784, 342 of classes 1, 3, 4 (`counts2`); codes with 1 or 2 states (`Code 0`, `Code 1`) are reduced
to the classes of codes with 3 states through the indices `decode0`, `decode1` and the embedding `Sem.extC` into 3 states (`extC_iff`, `small_class`).
Written proof: the counts in the opening sentence of theorem `Z01b.pw3_*` (in the corrected form recorded in the note of the statement `pw3_counts_stmt`).
Not generated (written by hand).
-/
import CollatzProof.Buchi.R3.F48a.CountAll

set_option autoImplicit false
set_option Elab.async false

namespace Collatz.Buchi.R3.F48a

open Collatz.Buchi Collatz.Buchi.R3.Z01 Collatz.Buchi.R3.Z01b

section CountsA
attribute [local instance] lenPre

open Sem

lemma counts2 : ((List.range 46656).filter (fun i => classify i == 1)).length = 2592 ∧
    ((List.range 46656).filter (fun i => classify i == 3)).length = 784 ∧
    ((List.range 46656).filter (fun i => classify i == 4)).length = 342 := by
  have h := cntN_all
  rw [cntN_spec] at h
  have b1 := List.length_filter_le (fun i => classify i == 1) (List.range 46656)
  have b3 := List.length_filter_le (fun i => classify i == 3) (List.range 46656)
  have b4 := List.length_filter_le (fun i => classify i == 4) (List.range 46656)
  rw [List.length_range] at b1 b3 b4
  omega

/-! ### Indices of the codes with 1 or 2 states -/

def decode1 (j : ℕ) : Code 1 :=
  (fun s b => ⟨j / 2 ^ (2 * s.val + b.toNat) % 2, Nat.mod_lt _ (by norm_num)⟩,
   fun s b => j / 16 / 2 ^ (2 * s.val + b.toNat) % 2 == 1)

def encode1 (c : Code 1) : ℕ :=
  ((c.1 0 false).val + 2 * (c.1 0 true).val + 4 * (c.1 1 false).val + 8 * (c.1 1 true).val) +
  16 * ((c.2 0 false).toNat + 2 * (c.2 0 true).toNat + 4 * (c.2 1 false).toNat + 8 * (c.2 1 true).toNat)

lemma encode1_lt (c : Code 1) : encode1 c < 256 := by
  unfold encode1
  have := (c.1 0 false).isLt; have := (c.1 0 true).isLt; have := (c.1 1 false).isLt
  have := (c.1 1 true).isLt
  have := Bool.toNat_le (c.2 0 false); have := Bool.toNat_le (c.2 0 true)
  have := Bool.toNat_le (c.2 1 false); have := Bool.toNat_le (c.2 1 true)
  omega

lemma decode1_encode1 (c : Code 1) : decode1 (encode1 c) = c := by
  obtain ⟨d, o⟩ := c
  have hd := fun s b => (d s b).isLt
  have ho := fun s b => Bool.toNat_le (o s b)
  have h00 := hd 0 false; have h01 := hd 0 true; have h10 := hd 1 false; have h11 := hd 1 true
  have g00 := ho 0 false; have g01 := ho 0 true; have g10 := ho 1 false; have g11 := ho 1 true
  refine Prod.ext (funext fun s => funext fun b => ?_) (funext fun s => funext fun b => ?_)
  · apply Fin.ext
    simp only [decode1, encode1]
    fin_cases s <;> cases b <;> simp <;> omega
  · show (encode1 (d, o) / 16 / 2 ^ (2 * s.val + b.toNat) % 2 == 1) = o s b
    have key : encode1 (d, o) / 16 / 2 ^ (2 * s.val + b.toNat) % 2 = (o s b).toNat := by
      simp only [encode1]
      fin_cases s <;> cases b <;> simp <;> omega
    rw [key]
    cases o s b <;> rfl

lemma encode1_decode1 (j : ℕ) (hj : j < 256) : encode1 (decode1 j) = j := by
  have key : ∀ k : ℕ, ((j / 16 / 2 ^ k % 2) == 1).toNat = j / 16 / 2 ^ k % 2 :=
    fun k => toNat_beq_one _ (Nat.mod_lt _ (by norm_num))
  simp only [encode1, decode1, key]
  simp
  omega

def decode0 (j : ℕ) : Code 0 := (fun _ _ => 0, fun _ b => j / 2 ^ b.toNat % 2 == 1)

def encode0 (c : Code 0) : ℕ := (c.2 0 false).toNat + 2 * (c.2 0 true).toNat

lemma encode0_lt (c : Code 0) : encode0 c < 4 := by
  unfold encode0
  have := Bool.toNat_le (c.2 0 false); have := Bool.toNat_le (c.2 0 true)
  omega

lemma decode0_encode0 (c : Code 0) : decode0 (encode0 c) = c := by
  obtain ⟨d, o⟩ := c
  refine Prod.ext (funext fun s => funext fun b => Fin.ext ?_) (funext fun s => funext fun b => ?_)
  · have := (d s b).isLt
    show 0 = (d s b).val
    omega
  have hs : s = 0 := Fin.ext (by have := s.isLt; show s.val = 0; omega)
  subst hs
  show (encode0 (d, o) / 2 ^ b.toNat % 2 == 1) = o 0 b
  unfold encode0
  cases b <;> cases h1 : o 0 false <;> cases h2 : o 0 true <;> simp [h1, h2]

lemma encode0_decode0 (j : ℕ) (hj : j < 4) : encode0 (decode0 j) = j := by
  interval_cases j <;> rfl

/-- The case split for a code with `q + 1 ≤ 3` states is determined by the class of the embedded code with 3 states. -/
lemma extC_iff {q : ℕ} (hq : q ≤ 2) (c : Code q) :
    (StageCase c ↔ StageCase (extC hq c)) ∧ (BddCase c ↔ BddCase (extC hq c)) ∧
      (NoValCase c ↔ NoValCase (extC hq c)) := by
  obtain ⟨hRB, hAB, hMB⟩ := transfer_F c.toL (extC hq c).toL (extC_F hq c)
  have hNV : NoVals c.toL ↔ NoVals (extC hq c).toL := by
    simp only [NoVals, extC_F hq c]
  refine ⟨?_, ?_, hNV⟩
  · simp only [StageCase, Remaining, hRB, hMB, hAB]
  · simp only [BddCase, Remaining, hRB, hMB, hAB, hNV]

lemma small_class {q : ℕ} (hq : q ≤ 2) (c : Code q) (k : ℕ) (P : Code 2 → Prop)
    (hP : ∀ i, i < 46656 → (P (codeOf i) ↔ classify i = k)) :
    P (extC hq c) ↔ classify (UP3R.encode (extC hq c)) = k := by
  rw [← hP _ (encode_lt _), codeOf_encode]

theorem counts_all : pw3_counts_stmt := by
  have hS0 : ∀ q, q ≤ 1 → ∀ c : Code q, ¬ StageCase c := by
    intro q hq c hS
    have := (stage_shape_all q (by omega) c hS).1
    omega
  have hc2 := counts2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show {c : Code 0 | StageCase c} = ∅ from Set.eq_empty_of_forall_notMem (hS0 0 (by norm_num))]
    exact Set.ncard_empty _
  · rw [show {c : Code 1 | StageCase c} = ∅ from Set.eq_empty_of_forall_notMem (hS0 1 (by norm_num))]
    exact Set.ncard_empty _
  · rw [ncard_via codeOf UP3R.encode 46656 encode_lt codeOf_encode encode_codeOf,
      show {j | j < 46656 ∧ StageCase (codeOf j)} = {j | j < 46656 ∧ classify j = 4} from
        Set.ext fun j => ⟨fun h => ⟨h.1, (stage_iff j h.1).mp h.2⟩, fun h => ⟨h.1, (stage_iff j h.1).mpr h.2⟩⟩,
      ncard_list]
    exact hc2.2.2
  · rw [ncard_via decode0 encode0 4 encode0_lt decode0_encode0 encode0_decode0,
      show {j | j < 4 ∧ BddCase (decode0 j)} =
        {j | j < 4 ∧ classify (UP3R.encode (extC (by norm_num) (decode0 j))) = 3} from
        Set.ext fun j => and_congr_right fun _ =>
          ((extC_iff (by norm_num) (decode0 j)).2.1).trans (small_class _ _ 3 BddCase bdd_iff),
      ncard_list]
    decide +kernel
  · rw [ncard_via decode1 encode1 256 encode1_lt decode1_encode1 encode1_decode1,
      show {j | j < 256 ∧ BddCase (decode1 j)} =
        {j | j < 256 ∧ classify (UP3R.encode (extC (by norm_num) (decode1 j))) = 3} from
        Set.ext fun j => and_congr_right fun _ =>
          ((extC_iff (by norm_num) (decode1 j)).2.1).trans (small_class _ _ 3 BddCase bdd_iff),
      ncard_list]
    decide +kernel
  · rw [ncard_via codeOf UP3R.encode 46656 encode_lt codeOf_encode encode_codeOf,
      show {j | j < 46656 ∧ BddCase (codeOf j)} = {j | j < 46656 ∧ classify j = 3} from
        Set.ext fun j => ⟨fun h => ⟨h.1, (bdd_iff j h.1).mp h.2⟩, fun h => ⟨h.1, (bdd_iff j h.1).mpr h.2⟩⟩,
      ncard_list]
    exact hc2.2.1
  · rw [ncard_via decode0 encode0 4 encode0_lt decode0_encode0 encode0_decode0,
      show {j | j < 4 ∧ NoValCase (decode0 j)} =
        {j | j < 4 ∧ classify (UP3R.encode (extC (by norm_num) (decode0 j))) = 1} from
        Set.ext fun j => and_congr_right fun _ =>
          ((extC_iff (by norm_num) (decode0 j)).2.2).trans (small_class _ _ 1 NoValCase noval_iff),
      ncard_list]
    decide +kernel
  · rw [ncard_via decode1 encode1 256 encode1_lt decode1_encode1 encode1_decode1,
      show {j | j < 256 ∧ NoValCase (decode1 j)} =
        {j | j < 256 ∧ classify (UP3R.encode (extC (by norm_num) (decode1 j))) = 1} from
        Set.ext fun j => and_congr_right fun _ =>
          ((extC_iff (by norm_num) (decode1 j)).2.2).trans (small_class _ _ 1 NoValCase noval_iff),
      ncard_list]
    decide +kernel
  · rw [ncard_via codeOf UP3R.encode 46656 encode_lt codeOf_encode encode_codeOf,
      show {j | j < 46656 ∧ NoValCase (codeOf j)} = {j | j < 46656 ∧ classify j = 1} from
        Set.ext fun j => ⟨fun h => ⟨h.1, (noval_iff j h.1).mp h.2⟩, fun h => ⟨h.1, (noval_iff j h.1).mpr h.2⟩⟩,
      ncard_list]
    exact hc2.1

end CountsA

end Collatz.Buchi.R3.F48a
