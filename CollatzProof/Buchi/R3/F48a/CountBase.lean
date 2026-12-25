/-
Foundation of the proof of `Z01b.pw3_counts_stmt` (the counts of theorem `Z01b.pw3_*`): rewriting `ncard` through a bijection between indices and a type
(`ncard_via`); the correspondence of the classes with `StageCase`, `BddCase`, `NoValCase` (`stage_iff`, `bdd_iff`, `noval_iff`);
the class weight `wtC` and its sum `cntN` over a range (`cntN_spec`); the splitting into ranges (`range'_chunks`, `cntN_append`, `cntN_flatten`).
Written proof: the counts in the opening sentence of theorem `Z01b.pw3_*`.
Not generated (written by hand). The values on the ranges are in `Count0.lean`–`Count7.lean` (generated).
-/
import CollatzProof.Buchi.R3.F48a.Shape

set_option autoImplicit false
set_option Elab.async false

namespace Collatz.Buchi.R3.F48a

open Collatz.Buchi Collatz.Buchi.R3.Z01 Collatz.Buchi.R3.Z01b

/-! ## The counts of theorem `Z01b.pw3_*` -/

section CountsA
attribute [local instance] lenPre

open Sem

lemma toNat_beq_one (x : ℕ) (h : x < 2) : (x == 1).toNat = x := by
  interval_cases x <;> rfl

lemma encode_codeOf (i : ℕ) (hi : i < 46656) : UP3R.encode (codeOf i) = i := by
  have key : ∀ k : ℕ, ((i / 729 / 2 ^ k % 2) == 1).toNat = i / 729 / 2 ^ k % 2 :=
    fun k => toNat_beq_one _ (Nat.mod_lt _ (by norm_num))
  simp only [UP3R.encode, codeOf, ndl, nol, key]
  simp
  omega

/-- The bijection for counting (indices `j < N` and the type `α`). -/
lemma ncard_via {α : Type} (dec : ℕ → α) (enc : α → ℕ) (N : ℕ) (h1 : ∀ a, enc a < N)
    (h2 : ∀ a, dec (enc a) = a) (h3 : ∀ j, j < N → enc (dec j) = j) (P : α → Prop) :
    {a | P a}.ncard = {j | j < N ∧ P (dec j)}.ncard := by
  have hset : {a | P a} = dec '' {j | j < N ∧ P (dec j)} := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro ha
      exact ⟨enc a, ⟨h1 a, by rw [h2]; exact ha⟩, h2 a⟩
    · rintro ⟨j, ⟨-, hj⟩, rfl⟩
      exact hj
  rw [hset]
  apply Set.InjOn.ncard_image
  intro a ha b hb hab
  have := congrArg enc hab
  rwa [h3 a ha.1, h3 b hb.1] at this

lemma ncard_list (N k : ℕ) (f : ℕ → ℕ) :
    {j | j < N ∧ f j = k}.ncard = ((List.range N).filter (fun j => f j == k)).length := by
  have : {j | j < N ∧ f j = k} = ↑((List.range N).filter (fun j => f j == k)).toFinset := by
    ext j
    simp
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]

lemma class3_cond (c : ℕ) (h : classify c = 3) :
    runsLe3 c = true ∧ eclosed c (ereach c) = true ∧ maxLen c ≠ 0 := by
  unfold classify at h
  dsimp only at h
  split_ifs at h with h0 h5 hL <;> simp_all

lemma noVals_lam {Q : Type} (M : LTrans Q Unit) (h : NoVals M) (n : ℕ) : lam M false n = 0 := by
  rw [lam_eq_sup, h n]; simp

lemma not_noVals_class3 (c : ℕ) (h : classify c = 3) : ¬ NoVals (codeOf c).toL := by
  obtain ⟨h3, hcl, h0⟩ := class3_cond c h
  obtain ⟨e, he, hre, hmod⟩ := maxLen_att c h0
  obtain ⟨e0, u, hu0, hu⟩ := iterU_eimg_reach c 12 1 e hre
  have he0 : e0 = 0 := by
    have h1 : mem (1 <<< 0) e0 = true := hu0
    rw [mem_one_shift] at h1; simp at h1; omega
  rw [he0] at hu
  intro hN
  have hm := UP3Sa.erun_mod c u
  rw [hu, hmod] at hm
  have hcur : 1 ≤ curLen c u := by omega
  unfold curLen at hcur
  cases hc : (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start u)).2 with
  | none => rw [hc] at hcur; simp at hcur
  | some p =>
    obtain ⟨g, l⟩ := p
    rw [hc] at hcur
    have := pre_cur_le (codeOf c).toL u g l hc
    rw [noVals_lam _ hN] at this
    simp only at hcur
    omega

lemma stage_of_class4 (i : ℕ) (hi : i < 46656) (h4 : classify i = 4) : StageCase (codeOf i) := by
  obtain ⟨r, hr, hr1⟩ := class4_mem i hi h4
  obtain ⟨hL, hp, -⟩ := cert_facts r hr
  rw [hr1] at hL hp
  obtain ⟨hV, hb2, hu1, -⟩ := shape_of_code i h4 hL hp
  obtain ⟨h3, -⟩ := classify4_cond i h4
  refine ⟨⟨⟨3, runsLe3_sound i h3⟩, ?_⟩, fun h => hu1 (h (val1 1))⟩
  intro v hv hmax
  rw [hV] at hv
  rcases hv with rfl | hv
  · exact absurd ((lt_iff_len _ _).mpr (by decide)) (hmax (val1 2) (by rw [hV]; exact Or.inr rfl))
  · rw [Set.mem_singleton_iff.mp hv]; exact hb2

lemma stage_iff (i : ℕ) (hi : i < 46656) : StageCase (codeOf i) ↔ classify i = 4 :=
  ⟨stage_classify i hi, stage_of_class4 i hi⟩

lemma bdd_iff (i : ℕ) (hi : i < 46656) : BddCase (codeOf i) ↔ classify i = 3 := by
  constructor
  · rintro ⟨⟨hRB, hMB⟩, hAB, hNV⟩
    have hok := okCode_spec certTable i (okAll i hi)
    have hle := UPW3.classify_le i
    rcases (show classify i = 0 ∨ classify i = 1 ∨ classify i = 2 ∨ classify i = 3 ∨ classify i = 4 by
        have := hok.1; omega) with h0 | h1 | h2 | h3 | h4
    · exact absurd hRB (classify_0 i h0)
    · exact absurd (classify_1 i h1) hNV
    · exact absurd hMB (classify_2 i h2)
    · exact h3
    · exact absurd hAB (stage_of_class4 i hi h4).2
  · intro h3
    have hAB := classify_3 i h3
    obtain ⟨hr3, -, -⟩ := class3_cond i h3
    exact ⟨⟨⟨3, runsLe3_sound i hr3⟩, fun v _ _ => hAB v⟩, hAB, not_noVals_class3 i h3⟩

lemma noval_iff (i : ℕ) (hi : i < 46656) : NoValCase (codeOf i) ↔ classify i = 1 := by
  constructor
  · intro hNV
    have hok := okCode_spec certTable i (okAll i hi)
    have hle := UPW3.classify_le i
    rcases (show classify i = 0 ∨ classify i = 1 ∨ classify i = 2 ∨ classify i = 3 ∨ classify i = 4 by
        have := hok.1; omega) with h0 | h1 | h2 | h3 | h4
    · exact absurd ⟨0, fun n => by rw [noVals_lam _ hNV n]⟩ (classify_0 i h0)
    · exact h1
    · exact absurd (fun v _ _ => allBdd_of_noVals _ hNV v) (classify_2 i h2)
    · exact absurd hNV (not_noVals_class3 i h3)
    · exact absurd (allBdd_of_noVals _ hNV) (stage_of_class4 i hi h4).2
  · intro h1
    exact classify_1 i h1

/-! ### Exhaustive count (kernel) -/

/-- The class weight (classes 1, 3, 4 as digits in base $65536$). -/
def wtC (x : ℕ) : ℕ := [0, 1, 0, 65536, 4294967296].getD x 0

def cntN (l : List ℕ) : ℕ := (l.map (fun i => wtC (classify i))).sum

lemma wtC_eq (x : ℕ) : wtC x = (if x = 1 then 1 else 0) + 65536 * (if x = 3 then 1 else 0) +
    4294967296 * (if x = 4 then 1 else 0) := by
  rcases x with _ | _ | _ | _ | _ | x <;> simp [wtC]

lemma cntN_spec (l : List ℕ) : cntN l = (l.filter (fun i => classify i == 1)).length +
    65536 * (l.filter (fun i => classify i == 3)).length +
    4294967296 * (l.filter (fun i => classify i == 4)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : cntN (a :: l) = wtC (classify a) + cntN l := by simp [cntN]
    rw [h1, ih, wtC_eq]
    simp only [List.filter_cons]
    split_ifs <;> simp_all <;> omega

lemma range'_chunks (a n : ℕ) : ∀ k, List.range' a (n * k) =
    ((List.range k).map (fun j => List.range' (a + n * j) n)).flatten := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ← ih, Nat.mul_succ]
    simp

lemma cntN_append (l₁ l₂ : List ℕ) : cntN (l₁ ++ l₂) = cntN l₁ + cntN l₂ := by
  simp [cntN]

lemma cntN_flatten (L : List (List ℕ)) : cntN L.flatten = (L.map cntN).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatten_cons, cntN_append, ih, List.map_cons, List.sum_cons]

end CountsA

end Collatz.Buchi.R3.F48a
