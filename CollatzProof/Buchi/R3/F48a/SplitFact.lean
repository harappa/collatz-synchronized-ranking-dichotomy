/-
The index lists used to assemble `Z01b.pw3_split_stmt` (namespace `Asm`), and their heavy kernel evaluations. Indices `T4` of the codes
with a stage (from `certTable`); indices of the infinite side `LA`, `LB`, `LAU` (`InfTab.lean`); indices of the finite side `LAf`, `LBf`, `LAUf`
(`PotTab.lean`, `PotBTab.lean`); indices of the bounded case `L3 = LAU ++ LAUf`. `T4_facts` (no duplicates, 342 entries, and for every code
with a stage each of (A) and $(\mathrm B_1)$ lies on the infinite side or on the finite side), `L3_nodup` (no duplicates, 784 entries; the check
`ndBits`, which looks at the entries one by one with a bit set, and its soundness `ndBits_sound`), `L3_class` (all of class 3; 8 ranges of 98).
Written proof: items 1 and 2 of theorem `Z01b.pw3_*`.
Not generated (written by hand; the indices are taken from the tables).
-/
import CollatzProof.Buchi.R3.F48a.Shape
import CollatzProof.Buchi.R3.F48a.InfTab
import CollatzProof.Buchi.R3.F48a.PotTab
import CollatzProof.Buchi.R3.F48a.PotBTab

set_option autoImplicit false
set_option Elab.async false

namespace Collatz.Buchi.R3.F48a

open Collatz.Buchi Collatz.Buchi.R3.Z01 Collatz.Buchi.R3.Z01b

namespace Asm

attribute [local instance] lenPre

/-- Indices of the codes with a stage (from the certificate table). -/
def T4 : List ℕ := certTable.map Prod.fst
def LA : List ℕ := InfCert.certA2.map Prod.fst
def LB : List ℕ := InfCert.certB.map Prod.fst
def LAU : List ℕ := InfCert.certAU.map Prod.fst
def LAf : List ℕ := FinPot.potA2.map Prod.fst ++ FinPot.potA2S.map Prod.fst
def LBf : List ℕ := FinPotB.potB.map Prod.fst
def LAUf : List ℕ := (FinPot.potAU0 ++ FinPot.potAU1 ++ FinPot.potAU2 ++ FinPot.potAU3 ++ FinPot.potAU4 ++
  FinPot.potAU5).map Prod.fst
def L3 : List ℕ := LAU ++ LAUf

set_option maxHeartbeats 0 in
theorem T4_facts : T4.Nodup ∧ T4.length = 342 ∧ T4.all (fun j => decide (j < 46656)) = true ∧
    T4.all (fun j => (LA.contains j || LAf.contains j) && (LB.contains j || LBf.contains j)) = true := by
  decide +kernel

/-- Check for no duplicates: set the bit of each index seen, checking one by one that the same bit is not already set. -/
def ndBits : List ℕ → ℕ → Bool
  | [], _ => true
  | j :: l, acc => !acc.testBit j && ndBits l (acc ||| 2 ^ j)

/-- Soundness of `ndBits`: if it passes, there are no duplicates and no index has its bit set in the initial set `acc`. -/
theorem ndBits_sound : ∀ (l : List ℕ) (acc : ℕ), ndBits l acc = true →
    l.Nodup ∧ ∀ k ∈ l, acc.testBit k = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | j :: l, acc, h => by
    simp only [ndBits, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hl, hk⟩ := ndBits_sound l _ h.2
    have hk' : ∀ k ∈ l, acc.testBit k = false ∧ j ≠ k := by
      intro k hkl
      have := hk k hkl
      rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
      exact this
    refine ⟨List.nodup_cons.mpr ⟨fun hj => (hk' j hj).2 rfl, hl⟩, ?_⟩
    intro k hkl
    rcases List.mem_cons.mp hkl with rfl | hkl
    · exact h.1
    · exact (hk' k hkl).1

set_option maxHeartbeats 0 in
theorem L3_nd : ndBits L3 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem L3_len : L3.length = 784 := by decide +kernel

/-- The indices of the bounded case have no duplicates and number 784. -/
theorem L3_nodup : L3.Nodup ∧ L3.length = 784 := ⟨(ndBits_sound L3 0 L3_nd).1, L3_len⟩

set_option maxHeartbeats 0 in
theorem L3_class_0 : ((L3.drop (98 * 0)).take 98).all
    (fun j => decide (j < 46656) && classify j == 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem L3_class_1 : ((L3.drop (98 * 1)).take 98).all
    (fun j => decide (j < 46656) && classify j == 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem L3_class_2 : ((L3.drop (98 * 2)).take 98).all
    (fun j => decide (j < 46656) && classify j == 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem L3_class_3 : ((L3.drop (98 * 3)).take 98).all
    (fun j => decide (j < 46656) && classify j == 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem L3_class_4 : ((L3.drop (98 * 4)).take 98).all
    (fun j => decide (j < 46656) && classify j == 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem L3_class_5 : ((L3.drop (98 * 5)).take 98).all
    (fun j => decide (j < 46656) && classify j == 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem L3_class_6 : ((L3.drop (98 * 6)).take 98).all
    (fun j => decide (j < 46656) && classify j == 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem L3_class_7 : ((L3.drop (98 * 7)).take 98).all
    (fun j => decide (j < 46656) && classify j == 3) = true := by decide +kernel

/-- All 784 indices of the bounded case are of class 3 (joining kernel evaluations on 8 ranges of 98). -/
theorem L3_class : L3.all (fun j => decide (j < 46656) && classify j == 3) = true := by
  refine all_of_chunks _ 98 8 L3 (by decide +kernel) ?_
  intro j hj
  interval_cases j
  · exact L3_class_0
  · exact L3_class_1
  · exact L3_class_2
  · exact L3_class_3
  · exact L3_class_4
  · exact L3_class_5
  · exact L3_class_6
  · exact L3_class_7

end Asm

end Collatz.Buchi.R3.F48a
