/-
The finite side of $(\mathrm B_1)$ in the breakdown of `Z01b.pw3_split_stmt` (namespace `FinPotB`, 8 codes).
On the extended states (state of the product machine, last letter, partial sum of the length-2 component): soundness of
`bPot`, which checks a potential on the live states (the length-1 component) and a closed set of dead states that cannot
reach acceptance (`bPot_sound`: the set is empty), and the kernel check of all rows of the table (`PotBTab.lean`).
Written proof: item 1 of theorem `Z01b.pw3_*`. The corresponding check in the written proof was done with Bellman–Ford.
Here the results are checked as certificates.
Not generated (written by hand). The table is `PotBTab.lean` (generated).
-/
import CollatzProof.Buchi.R3.F48a.PotBTab

set_option autoImplicit false
set_option Elab.async false

namespace Collatz.Buchi.R3.F48a

open Collatz.Buchi Collatz.Buchi.R3.Z01 Collatz.Buchi.R3.Z01b

namespace FinPotB

attribute [local instance] lenPre

/-- Extended state. -/
abbrev XSt : Type := PSt × Bool × ℤ

def potOf (t : List (XSt × ℤ)) (k : XSt) : Option ℤ :=
  (t.find? (fun e => decide (e.1 = k))).map Prod.snd

lemma potOf_mem (t : List (XSt × ℤ)) (k : XSt) (v : ℤ) (h : potOf t k = some v) : (k, v) ∈ t := by
  unfold potOf at h
  rcases hf : t.find? (fun e => decide (e.1 = k)) with _ | e
  · rw [hf] at h; simp at h
  · rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    simp only [decide_eq_true_eq] at hk
    have : e = (k, v) := Prod.ext hk h
    rw [← this]; exact hm

lemma bits_last (m : ℕ) (hm : 1 ≤ m) : (Nat.bits m).getLast? = some true := by
  induction m using Nat.binaryRec with
  | zero => omega
  | bit b n ih =>
    by_cases hn : n = 0
    · subst hn
      cases b
      · simp at hm
      · decide
    · rw [Nat.bits_append_bit n b (fun h => absurd h hn)]
      have := ih (Nat.pos_of_ne_zero hn)
      rcases hbn : Nat.bits n with _ | ⟨d, w⟩
      · rw [hbn] at this; simp at this
      · rw [hbn] at this; rw [List.getLast?_cons_cons]; exact this

/-- One step of the extended machine. -/
def xstep (c : ℕ) (s : XSt) (b : Bool) : XSt := ((pstep c s.1 b).1, b, s.2.2 + (pstep c s.1 b).2.2.1)

/-- Acceptance: the last letter is 1 and the total of the differences of the length-2 counts is 0. -/
def xacc (c : ℕ) (s : XSt) : Bool := s.2.1 && (s.2.2 + (pfin c s.1).2.1 == 0)

/-- Check of the certificate. `t` is the live states with their potentials, `D` the dead states. -/
def bPot (c : ℕ) (t : List (XSt × ℤ)) (D : List XSt) : Bool :=
  runsLe3 c &&
  t.all (fun e => [false, true].all (fun b =>
    D.contains (xstep c e.1 b) ||
    (match potOf t (xstep c e.1 b) with
     | some v' => decide (e.2 + (pstep c e.1.1 b).2.1 ≤ v')
     | none => false))) &&
  D.all (fun s => !xacc c s && [false, true].all (fun b => D.contains (xstep c s b))) &&
  t.all (fun e => !xacc c e.1 || decide (e.2 + (pfin c e.1.1).1 ≤ 0)) &&
  (match potOf t (pstart, false, 0) with
   | some v => decide (0 ≤ v)
   | none => false)

theorem dead_run (c : ℕ) (D : List XSt)
    (hD : D.all (fun s => !xacc c s && [false, true].all (fun b => D.contains (xstep c s b))) = true) :
    ∀ (w : List Bool) (s : XSt), s ∈ D →
      ((prun c s.1 w).1, w.getLast?.getD s.2.1, s.2.2 + (prun c s.1 w).2.2.1) ∈ D := by
  intro w
  induction w with
  | nil => intro s hs; simpa [prun] using hs
  | cons b w ih =>
    intro s hs
    have h1 := List.all_eq_true.mp hD s hs
    simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, List.contains_iff_mem] at h1
    have hb : xstep c s b ∈ D := by
      cases b
      · exact h1.2.1
      · exact h1.2.2
    have := ih _ hb
    have hl : (b :: w).getLast?.getD s.2.1 = w.getLast?.getD b := by
      cases w with
      | nil => rfl
      | cons d w =>
        rw [List.getLast?_cons_cons]
        rcases h : (d :: w).getLast? with _ | x
        · simp at h
        · rfl
    simp only [xstep] at this
    simp only [prun, hl]
    convert this using 3
    simp only [Prod.snd_add, Prod.fst_add]
    ring

theorem live_run (c : ℕ) (t : List (XSt × ℤ)) (D : List XSt)
    (he : t.all (fun e => [false, true].all (fun b =>
      D.contains (xstep c e.1 b) ||
      (match potOf t (xstep c e.1 b) with
       | some v' => decide (e.2 + (pstep c e.1.1 b).2.1 ≤ v')
       | none => false))) = true)
    (hD : D.all (fun s => !xacc c s && [false, true].all (fun b => D.contains (xstep c s b))) = true) :
    ∀ (w : List Bool) (s : XSt) (v a : ℤ), potOf t s = some v → a ≤ v →
      ((prun c s.1 w).1, w.getLast?.getD s.2.1, s.2.2 + (prun c s.1 w).2.2.1) ∈ D ∨
      ∃ v', potOf t ((prun c s.1 w).1, w.getLast?.getD s.2.1, s.2.2 + (prun c s.1 w).2.2.1) = some v' ∧
        a + (prun c s.1 w).2.1 ≤ v' := by
  intro w
  induction w with
  | nil =>
    intro s v a hv ha
    right
    refine ⟨v, by simpa [prun] using hv, by simpa [prun] using ha⟩
  | cons b w ih =>
    intro s v a hv ha
    have hmem := potOf_mem t _ _ hv
    have hE := List.all_eq_true.mp he _ hmem
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hE
    have hb : (D.contains (xstep c s b) ||
        (match potOf t (xstep c s b) with
         | some v' => decide (v + (pstep c s.1 b).2.1 ≤ v')
         | none => false)) = true := by
      cases b
      · exact hE.1
      · exact hE.2
    have hl : (b :: w).getLast?.getD s.2.1 = w.getLast?.getD b := by
      cases w with
      | nil => rfl
      | cons d w =>
        rw [List.getLast?_cons_cons]
        rcases h : (d :: w).getLast? with _ | x
        · simp at h
        · rfl
    have hst : ∀ q : XSt, q = ((prun c (xstep c s b).1 w).1, w.getLast?.getD (xstep c s b).2.1,
        (xstep c s b).2.2 + (prun c (xstep c s b).1 w).2.2.1) →
        q = ((prun c s.1 (b :: w)).1, (b :: w).getLast?.getD s.2.1, s.2.2 + (prun c s.1 (b :: w)).2.2.1) := by
      intro q hq
      rw [hq, hl]
      simp only [xstep, prun, Prod.snd_add, Prod.fst_add]
      congr 2
      ring
    rw [Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · left
      rw [List.contains_iff_mem] at hb
      have := dead_run c D hD w _ hb
      rw [← hst _ rfl]; exact this
    · rcases h1 : potOf t (xstep c s b) with _ | v1
      · rw [h1] at hb; simp at hb
      · rw [h1] at hb
        simp only [decide_eq_true_eq] at hb
        rcases ih _ v1 (a + (pstep c s.1 b).2.1) h1 (by omega) with h2 | ⟨v', hv', hle⟩
        · left; rw [← hst _ rfl]; exact h2
        · right
          refine ⟨v', by rw [← hst _ rfl]; exact hv', ?_⟩
          simp only [xstep] at hle
          simp only [prun, Prod.fst_add]
          omega

theorem bPot_sound (c : ℕ) (t : List (XSt × ℤ)) (D : List XSt) (h : bPot c t D = true) :
    setB (codeOf c).toL {val1 2} (val1 1) = ∅ := by
  unfold bPot at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hr3, he⟩, hD⟩, hf⟩, hs⟩ := h
  rcases h0 : potOf t (pstart, false, 0) with _ | v0
  · rw [h0] at hs; simp at hs
  rw [h0] at hs
  simp only [decide_eq_true_eq] at hs
  apply Set.eq_empty_of_forall_notMem
  rintro m ⟨hm1, hres, hlt⟩
  have h2 : (F (codeOf c).toL false (T m)).count (val1 2) = (F (codeOf c).toL false m).count (val1 2) := by
    have := congrArg (fun N => N.count (val1 2)) hres
    rwa [(count_restr {val1 2} _ (val1 2)).1 rfl, (count_restr {val1 2} _ (val1 2)).1 rfl] at this
  have htot := ptotal_eq c hr3 m hm1
  unfold ptotal at htot
  have e1 := congrArg Prod.fst htot
  have e2 := congrArg (fun p : W3 => p.2.1) htot
  simp only [Prod.fst_add, Prod.snd_add] at e1 e2
  rcases live_run c t D he hD (Nat.bits m) (pstart, false, 0) v0 0 h0 hs with hd | ⟨v', hv', hle⟩
  · have hnacc := List.all_eq_true.mp hD _ hd
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnacc
    have h3 := hnacc.1
    simp only [xacc, bits_last m hm1, Option.getD_some, Bool.true_and, beq_eq_false_iff_ne, ne_eq] at h3
    apply h3
    omega
  · have hF := List.all_eq_true.mp hf _ (potOf_mem t _ _ hv')
    simp only [xacc, bits_last m hm1, Option.getD_some, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq] at hF
    try dsimp only at hF hle
    rcases hF with hF | hF
    · exact hF (by omega)
    · omega

theorem potB_ok : potB.all (fun r => bPot r.1 r.2.1 r.2.2) = true := by decide +kernel

theorem potB_empty : ∀ r ∈ potB, setB (codeOf r.1).toL {val1 2} (val1 1) = ∅ := fun r hr =>
  bPot_sound _ _ _ (List.all_eq_true.mp potB_ok r hr)

end FinPotB

end Collatz.Buchi.R3.F48a
