/-
Proof `pw3_split1` of the first term of `Z01b.pw3_split_stmt` (for every code with a stage, (A) or $(\mathrm B_1)$ is infinite).
From the word certificates of the existing certificate table `certTable` (`stageOK_sound`), the stage shape (values in $\{1, 2\}$, `Shape.lean`),
and the restriction lemmas (`restr2_dmle`, `restr2_eq`, `dmle_12`).
Written proof: item 1 of theorem `Z01b.pw3_*`, with the restriction lemma.
Not generated (written by hand).
-/
import CollatzProof.Buchi.R3.F48a.Shape

set_option autoImplicit false
set_option Elab.async false

namespace Collatz.Buchi.R3.F48a

open Collatz.Buchi Collatz.Buchi.R3.Z01 Collatz.Buchi.R3.Z01b

/-! ## The first term of item 1 of the breakdown of theorem `Z01b.pw3_*` (for codes with a stage, (A) or (B_1) is infinite): from the existing certificate table -/

section SplitA
attribute [local instance] lenPre

open Sem

lemma restr2_dmle (N M : Multiset (RunVal Unit)) (h : DMle (restr {val1 2} N) (restr {val1 2} M)) :
    N.count (val1 2) ≤ M.count (val1 2) := by
  by_contra hlt
  push Not at hlt
  have h2N := (count_restr {val1 2} N (val1 2)).1 rfl
  have h2M := (count_restr {val1 2} M (val1 2)).1 rfl
  obtain ⟨x, hx, hcx⟩ := (dmle_iff_count _ _).mp h (val1 2) (by rw [h2N, h2M]; exact hlt)
  by_cases hxU : x ∈ ({val1 2} : Set (RunVal Unit))
  · rw [Set.mem_singleton_iff.mp hxU] at hx
    exact lt_irrefl _ hx
  · rw [(count_restr {val1 2} M x).2 hxU] at hcx
    omega

lemma restr2_eq (N M : Multiset (RunVal Unit)) (h : N.count (val1 2) = M.count (val1 2)) :
    restr {val1 2} N = restr {val1 2} M := by
  ext x
  by_cases hxU : x ∈ ({val1 2} : Set (RunVal Unit))
  · rw [(count_restr _ N x).1 hxU, (count_restr _ M x).1 hxU, Set.mem_singleton_iff.mp hxU, h]
  · rw [(count_restr _ N x).2 hxU, (count_restr _ M x).2 hxU]

lemma dmle_12 (N M : Multiset (RunVal Unit)) (hN : ∀ x ∈ N, x = val1 1 ∨ x = val1 2)
    (h : N.count (val1 2) < M.count (val1 2) ∨
      (N.count (val1 2) = M.count (val1 2) ∧ N.count (val1 1) ≤ M.count (val1 1))) :
    DMle N M := by
  rw [dmle_iff_count]
  intro y hy
  have hyN : y ∈ N := Multiset.count_pos.mp (by omega)
  rcases hN y hyN with rfl | rfl
  · rcases h with h | ⟨h1, h2⟩
    · exact ⟨val1 2, (lt_iff_len _ _).mpr (by decide), h⟩
    · omega
  · omega

theorem pw3_split1 : ∀ c : Code 2, StageCase c →
    (setA c.toL {val1 2}).Infinite ∨ (setB c.toL {val1 2} (val1 1)).Infinite := by
  intro c hS
  rw [← codeOf_encode c] at hS ⊢
  have hi := encode_lt c
  have h4 := stage_classify _ hi hS
  obtain ⟨x, y, z, hst⟩ := (okCode_spec certTable _ (okAll _ hi)).2 h4
  obtain ⟨r, hr, hr1⟩ := class4_mem _ hi h4
  obtain ⟨hL, hp, -⟩ := cert_facts r hr
  rw [hr1] at hL hp
  obtain ⟨hV, -⟩ := shape_of_code _ h4 hL hp
  have hsupp : ∀ n, ∀ v ∈ F (codeOf (UP3R.encode c)).toL false n, v = val1 1 ∨ v = val1 2 := by
    intro n v hv
    have hv' : v ∈ Vals (codeOf (UP3R.encode c)).toL := ⟨n, hv⟩
    rw [hV] at hv'
    simpa using hv'
  apply Set.infinite_union.mp
  apply Set.infinite_of_not_bddAbove
  rintro ⟨X0, hX0⟩
  obtain ⟨m, hm, hnot⟩ := stageOK_sound _ x y z hst X0
  have hm1 : 1 ≤ m := by omega
  have hmem : m ∈ setA (codeOf (UP3R.encode c)).toL {val1 2} ∪
      setB (codeOf (UP3R.encode c)).toL {val1 2} (val1 1) := by
    by_contra hmn
    rw [Set.mem_union, not_or] at hmn
    obtain ⟨hA, hB⟩ := hmn
    have hA' : DMle (restr {val1 2} (F (codeOf (UP3R.encode c)).toL false (T m)))
        (restr {val1 2} (F (codeOf (UP3R.encode c)).toL false m)) := by
      by_contra h0
      exact hA ⟨hm1, h0⟩
    have hc2 := restr2_dmle _ _ hA'
    apply hnot
    apply dmle_12 _ _ (hsupp (T m))
    rcases lt_or_eq_of_le hc2 with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      by_contra h1
      push Not at h1
      exact hB ⟨hm1, restr2_eq _ _ h, h1⟩
  have := hX0 hmem
  omega

end SplitA

end Collatz.Buchi.R3.F48a
