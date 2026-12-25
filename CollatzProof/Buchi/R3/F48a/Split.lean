/-
Proof `Asm.split_all` of `Z01b.pw3_split_stmt` (the breakdown of items 1 and 2 of theorem `Z01b.pw3_*`).
Since the counts equal the table lengths, the sets of codes of classes 3 and 4 are identified with the index lists `L3`, `T4` (`eq_of_card`, `eq_of_card_sup`);
for each code, infinite or finite is determined by the certificates in the tables (`InfCert`, `FinPot`, `FinPotB`), and we count 322, 8, 12, 541, 248.
Codes with 2 states (`Code 1`) are counted after embedding them into codes with 3 states by `Sem.extC`. The first term is `pw3_split1` of `SplitStage.lean`.
Written proof: items 1 and 2 of theorem `Z01b.pw3_*`, and the 248 in the note on finiteness.
Not generated (written by hand).
-/
import CollatzProof.Buchi.R3.F48a.SplitFact
import CollatzProof.Buchi.R3.F48a.SplitStage
import CollatzProof.Buchi.R3.F48a.Counts
import CollatzProof.Buchi.R3.F48a.InfCert
import CollatzProof.Buchi.R3.F48a.FinPot
import CollatzProof.Buchi.R3.F48a.FinPotB

set_option autoImplicit false
set_option Elab.async false

namespace Collatz.Buchi.R3.F48a

open Collatz.Buchi Collatz.Buchi.R3.Z01 Collatz.Buchi.R3.Z01b

namespace Asm

attribute [local instance] lenPre

open Sem (extC extC_F encode_lt codeOf_encode)

lemma ncard_mem_list (L : List ℕ) (hL : L.Nodup) (p : ℕ → Prop) [DecidablePred p] :
    {j | j ∈ L ∧ p j}.ncard = (L.filter (fun j => decide (p j))).length := by
  have : {j | j ∈ L ∧ p j} = ↑(L.filter (fun j => decide (p j))).toFinset := by
    ext j
    simp
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hL.filter _)]

lemma ncard_range (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    {j | j < N ∧ p j}.ncard = ((List.range N).filter (fun j => decide (p j))).length := by
  rw [show {j | j < N ∧ p j} = {j | j ∈ List.range N ∧ p j} by ext j; simp]
  exact ncard_mem_list _ List.nodup_range p

/-- If the exhaustive count equals the table length and the table side is contained in the counted side, the two sets are equal. -/
lemma eq_of_card (N k : ℕ) (f : ℕ → ℕ) (L : List ℕ) (hnd : L.Nodup) (hlen : L.length = ((List.range N).filter (fun i => f i == k)).length)
    (hsub : ∀ j ∈ L, j < N ∧ f j = k) : ∀ j, (j < N ∧ f j = k) ↔ j ∈ L := by
  have hsub' : L.toFinset ⊆ ((List.range N).filter (fun i => f i == k)).toFinset := by
    intro j hj
    rw [List.mem_toFinset] at hj
    obtain ⟨h1, h2⟩ := hsub j hj
    simp [h1, h2]
  have hcard : ((List.range N).filter (fun i => f i == k)).toFinset.card ≤ L.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup ((List.nodup_range).filter _), hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub' hcard
  intro j
  have := congrArg (fun s => j ∈ s) heq
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at this
  rw [this]

/-- Converse direction: if the counted side is contained in the table and the lengths are equal, the two sets are equal. -/
lemma eq_of_card_sup (N k : ℕ) (f : ℕ → ℕ) (L : List ℕ) (hnd : L.Nodup)
    (hlen : L.length = ((List.range N).filter (fun i => f i == k)).length)
    (hsup : ∀ j, j < N → f j = k → j ∈ L) : ∀ j, (j < N ∧ f j = k) ↔ j ∈ L := by
  have hsub' : ((List.range N).filter (fun i => f i == k)).toFinset ⊆ L.toFinset := by
    intro j hj
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hj
    rw [List.mem_toFinset]
    exact hsup j hj.1 hj.2
  have hcard : L.toFinset.card ≤ ((List.range N).filter (fun i => f i == k)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup ((List.nodup_range).filter _), hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub' hcard
  intro j
  have := congrArg (fun s => j ∈ s) heq
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at this
  rw [this]

lemma hT4 : ∀ j, (j < 46656 ∧ classify j = 4) ↔ j ∈ T4 :=
  eq_of_card_sup 46656 4 classify T4 T4_facts.1 (by rw [T4_facts.2.1, counts2.2.2])
    (fun j hj h4 => by
      obtain ⟨r, hr, hr1⟩ := class4_mem j hj h4
      exact List.mem_map.mpr ⟨r, hr, hr1⟩)

lemma hL3 : ∀ j, (j < 46656 ∧ classify j = 3) ↔ j ∈ L3 :=
  eq_of_card 46656 3 classify L3 L3_nodup.1 (by rw [L3_nodup.2, counts2.2.1])
    (fun j hj => by
      have h := List.all_eq_true.mp L3_class j hj
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact h)

lemma finA (j : ℕ) (hj : j ∈ LAf) : ¬ (setA (codeOf j).toL {val1 2}).Infinite := by
  unfold LAf at hj
  rw [List.mem_append] at hj
  rcases hj with hj | hj
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
    rw [FinPot.potA2_empty r hr]
    exact Set.not_infinite.mpr Set.finite_empty
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
    exact Set.not_infinite.mpr (FinPot.potA2S_fin r hr)

lemma finB (j : ℕ) (hj : j ∈ LBf) : ¬ (setB (codeOf j).toL {val1 2} (val1 1)).Infinite := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
  rw [FinPotB.potB_empty r hr]
  exact Set.not_infinite.mpr Set.finite_empty

lemma finAU (j : ℕ) (hj : j ∈ LAUf) : ¬ (setA (codeOf j).toL Set.univ).Infinite := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
  exact Set.not_infinite.mpr (FinPot.potAU_fin r hr)

lemma iffA (j : ℕ) (hj : j ∈ T4) : (setA (codeOf j).toL {val1 2}).Infinite ↔ j ∈ LA := by
  have h := List.all_eq_true.mp T4_facts.2.2.2 j hj
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  constructor
  · intro hinf
    rcases h.1 with h1 | h1
    · exact h1
    · exact absurd hinf (finA j h1)
  · intro h1
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
    exact InfCert.certA2_inf r hr

lemma iffB (j : ℕ) (hj : j ∈ T4) : (setB (codeOf j).toL {val1 2} (val1 1)).Infinite ↔ j ∈ LB := by
  have h := List.all_eq_true.mp T4_facts.2.2.2 j hj
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  constructor
  · intro hinf
    rcases h.2 with h1 | h1
    · exact h1
    · exact absurd hinf (finB j h1)
  · intro h1
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
    exact InfCert.certB_inf r hr

lemma iffAU (j : ℕ) (hj : j ∈ L3) : (setA (codeOf j).toL Set.univ).Infinite ↔ j ∈ LAU := by
  constructor
  · intro hinf
    unfold L3 at hj
    rw [List.mem_append] at hj
    rcases hj with h1 | h1
    · exact h1
    · exact absurd hinf (finAU j h1)
  · intro h1
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
    exact InfCert.certAU_inf r hr

lemma setA_extC {q : ℕ} (hq : q ≤ 2) (c : Code q) (U : Set (RunVal Unit)) :
    setA c.toL U = setA (extC hq c).toL U := by
  ext m
  simp only [setA, Set.mem_setOf_eq, extC_F hq c]

/-- Move the breakdown set for the case with a stage to a set over the table indices. -/
lemma stage_set (P : ℕ → Prop) :
    {j | j < 46656 ∧ (StageCase (codeOf j) ∧ P j)} = {j | j ∈ T4 ∧ P j} := by
  ext j
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hj, hS, hP⟩
    exact ⟨(hT4 j).mp ⟨hj, (stage_iff j hj).mp hS⟩, hP⟩
  · rintro ⟨hj, hP⟩
    obtain ⟨h1, h2⟩ := (hT4 j).mpr hj
    exact ⟨h1, (stage_iff j h1).mpr h2, hP⟩

lemma bdd_set (P : ℕ → Prop) :
    {j | j < 46656 ∧ (BddCase (codeOf j) ∧ P j)} = {j | j ∈ L3 ∧ P j} := by
  ext j
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hj, hS, hP⟩
    exact ⟨(hL3 j).mp ⟨hj, (bdd_iff j hj).mp hS⟩, hP⟩
  · rintro ⟨hj, hP⟩
    obtain ⟨h1, h2⟩ := (hL3 j).mpr hj
    exact ⟨h1, (bdd_iff j h1).mpr h2, hP⟩

lemma T4_nodup : T4.Nodup := T4_facts.1

/-- The 3-state index of a code with 2 states. -/
def e1 (j : ℕ) : ℕ := UP3R.encode (extC (by norm_num) (decode1 j))

set_option maxHeartbeats 0 in
theorem split_all : pw3_split_stmt := by
  refine ⟨pw3_split1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ncard_via codeOf UP3R.encode 46656 encode_lt codeOf_encode encode_codeOf,
      stage_set (fun j => (setA (codeOf j).toL {val1 2}).Infinite ∧ (setB (codeOf j).toL {val1 2} (val1 1)).Infinite)]
    rw [show {j | j ∈ T4 ∧ ((setA (codeOf j).toL {val1 2}).Infinite ∧ (setB (codeOf j).toL {val1 2} (val1 1)).Infinite)} =
        {j | j ∈ T4 ∧ (j ∈ LA ∧ j ∈ LB)} from Set.ext fun j => and_congr_right fun hj => by rw [iffA j hj, iffB j hj],
      ncard_mem_list T4 T4_nodup (fun j => j ∈ LA ∧ j ∈ LB)]
    decide +kernel
  · rw [ncard_via codeOf UP3R.encode 46656 encode_lt codeOf_encode encode_codeOf,
      stage_set (fun j => (setA (codeOf j).toL {val1 2}).Infinite ∧ ¬ (setB (codeOf j).toL {val1 2} (val1 1)).Infinite)]
    rw [show {j | j ∈ T4 ∧ ((setA (codeOf j).toL {val1 2}).Infinite ∧ ¬ (setB (codeOf j).toL {val1 2} (val1 1)).Infinite)} =
        {j | j ∈ T4 ∧ (j ∈ LA ∧ j ∉ LB)} from Set.ext fun j => and_congr_right fun hj => by rw [iffA j hj, iffB j hj],
      ncard_mem_list T4 T4_nodup (fun j => j ∈ LA ∧ j ∉ LB)]
    decide +kernel
  · rw [ncard_via codeOf UP3R.encode 46656 encode_lt codeOf_encode encode_codeOf,
      stage_set (fun j => ¬ (setA (codeOf j).toL {val1 2}).Infinite ∧ (setB (codeOf j).toL {val1 2} (val1 1)).Infinite)]
    rw [show {j | j ∈ T4 ∧ (¬ (setA (codeOf j).toL {val1 2}).Infinite ∧ (setB (codeOf j).toL {val1 2} (val1 1)).Infinite)} =
        {j | j ∈ T4 ∧ (j ∉ LA ∧ j ∈ LB)} from Set.ext fun j => and_congr_right fun hj => by rw [iffA j hj, iffB j hj],
      ncard_mem_list T4 T4_nodup (fun j => j ∉ LA ∧ j ∈ LB)]
    decide +kernel
  · rw [ncard_via decode1 encode1 256 encode1_lt decode1_encode1 encode1_decode1,
      ncard_via codeOf UP3R.encode 46656 encode_lt codeOf_encode encode_codeOf,
      bdd_set (fun j => (setA (codeOf j).toL Set.univ).Infinite)]
    rw [show {j | j < 256 ∧ (BddCase (decode1 j) ∧ (setA (decode1 j).toL Set.univ).Infinite)} =
        {j | j < 256 ∧ (e1 j ∈ L3 ∧ e1 j ∈ LAU)} from Set.ext fun j => and_congr_right fun _ => by
          rw [(extC_iff (by norm_num) (decode1 j)).2.1, setA_extC (by norm_num) (decode1 j),
            ← codeOf_encode (extC (by norm_num) (decode1 j)),
            bdd_iff _ (encode_lt _)]
          constructor
          · rintro ⟨h3, hinf⟩
            have hm := (hL3 _).mp ⟨encode_lt _, h3⟩
            exact ⟨hm, (iffAU _ hm).mp hinf⟩
          · rintro ⟨hm, hu⟩
            exact ⟨((hL3 _).mpr hm).2, (iffAU _ hm).mpr hu⟩,
      show {j | j ∈ L3 ∧ (setA (codeOf j).toL Set.univ).Infinite} = {j | j ∈ L3 ∧ j ∈ LAU} from
        Set.ext fun j => and_congr_right fun hj => iffAU j hj,
      ncard_range 256 (fun j => e1 j ∈ L3 ∧ e1 j ∈ LAU), ncard_mem_list L3 L3_nodup.1 (fun j => j ∈ LAU)]
    decide +kernel
  · rw [ncard_via decode1 encode1 256 encode1_lt decode1_encode1 encode1_decode1,
      ncard_via codeOf UP3R.encode 46656 encode_lt codeOf_encode encode_codeOf,
      bdd_set (fun j => ¬ (setA (codeOf j).toL Set.univ).Infinite)]
    rw [show {j | j < 256 ∧ (BddCase (decode1 j) ∧ ¬ (setA (decode1 j).toL Set.univ).Infinite)} =
        {j | j < 256 ∧ (e1 j ∈ L3 ∧ e1 j ∉ LAU)} from Set.ext fun j => and_congr_right fun _ => by
          rw [(extC_iff (by norm_num) (decode1 j)).2.1, setA_extC (by norm_num) (decode1 j),
            ← codeOf_encode (extC (by norm_num) (decode1 j)),
            bdd_iff _ (encode_lt _)]
          constructor
          · rintro ⟨h3, hinf⟩
            have hm := (hL3 _).mp ⟨encode_lt _, h3⟩
            exact ⟨hm, fun hu => hinf ((iffAU _ hm).mpr hu)⟩
          · rintro ⟨hm, hu⟩
            exact ⟨((hL3 _).mpr hm).2, fun hinf => hu ((iffAU _ hm).mp hinf)⟩,
      show {j | j ∈ L3 ∧ ¬ (setA (codeOf j).toL Set.univ).Infinite} = {j | j ∈ L3 ∧ j ∉ LAU} from
        Set.ext fun j => and_congr_right fun hj => by rw [iffAU j hj],
      ncard_range 256 (fun j => e1 j ∈ L3 ∧ e1 j ∉ LAU), ncard_mem_list L3 L3_nodup.1 (fun j => j ∉ LAU)]
    decide +kernel

end Asm

end Collatz.Buchi.R3.F48a
