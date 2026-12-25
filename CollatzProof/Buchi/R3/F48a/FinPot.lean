/-
Potential certificates for the finite side of the breakdown in `Z01b.pw3_split_stmt` (namespace `FinPot`).
General soundness of potentials on pairs (state of the product machine, last letter) (`edgesOK`, `finOK`, `pot_run`, `pot_total`, `pot_total2`);
the checks for (A) ($U = \{2\}$), `a2Pot` (the set is empty) and `a2PotS` (contained in $\{1\}$); the check `auPot` for (A) ($U = V$) in the bounded case
(from the lexicographic order `lexLe` to the DM order: `dmle_of_lexLe`; contained in $\{1\}$); and the kernel check of all rows of the table (`PotTab.lean`).
Written proof: the finite side of items 1 and 2 of theorem `Z01b.pw3_*`. Finiteness was determined there with Bellman–Ford.
Here the results are checked as potential certificates.
Not generated (written by hand). The table is `PotTab.lean` (generated).
-/
import CollatzProof.Buchi.R3.F48a.PotTab

set_option autoImplicit false
set_option Elab.async false

namespace Collatz.Buchi.R3.F48a

open Collatz.Buchi Collatz.Buchi.R3.Z01 Collatz.Buchi.R3.Z01b

namespace FinPot

attribute [local instance] lenPre

/-- Table lookup. -/
def potOf {S V : Type} [DecidableEq S] (t : List (S × V)) (k : S) : Option V :=
  (t.find? (fun e => decide (e.1 = k))).map Prod.snd

lemma potOf_mem {S V : Type} [DecidableEq S] (t : List (S × V)) (k : S) (v : V)
    (h : potOf t k = some v) : (k, v) ∈ t := by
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

section Gen

variable {V : Type} [AddCommMonoid V]

/-- Edge condition: for each row `((p, l), v)` of the table and each digit `b`, the target `((pstep c p b).1, b)` is in the table and `v + weight ≤ v'`. -/
def edgesOK (c : ℕ) (pr : W3 → V) (le : V → V → Bool) (t : List ((PSt × Bool) × V)) : Bool :=
  t.all (fun e => [false, true].all (fun b =>
    match potOf t ((pstep c e.1.1 b).1, b) with
    | some v' => le (e.2 + pr (pstep c e.1.1 b).2) v'
    | none => false))

/-- Final condition: on the rows whose last digit is 1, `v + final weight ≤ 0`. -/
def finOK (c : ℕ) (pr : W3 → V) (le : V → V → Bool) (t : List ((PSt × Bool) × V)) : Bool :=
  t.all (fun e => !e.1.2 || le (e.2 + pr (pfin c e.1.1)) 0)

theorem pot_run (c : ℕ) (pr : W3 → V) (le : V → V → Bool)
    (hpr : ∀ x y, pr (x + y) = pr x + pr y) (hpr0 : pr (0, 0, 0) = 0)
    (htr : ∀ a b d, le a b = true → le b d = true → le a d = true)
    (hadd : ∀ a b d, le a b = true → le (a + d) (b + d) = true)
    (t : List ((PSt × Bool) × V)) (he : edgesOK c pr le t = true) :
    ∀ (w : List Bool) (p : PSt) (l : Bool) (v a : V), potOf t (p, l) = some v → le a v = true →
      ∃ v', potOf t ((prun c p w).1, w.getLast?.getD l) = some v' ∧
        le (a + pr (prun c p w).2) v' = true := by
  intro w
  induction w with
  | nil =>
    intro p l v a hv ha
    refine ⟨v, hv, ?_⟩
    simp only [prun, hpr0, add_zero]
    exact ha
  | cons b w ih =>
    intro p l v a hv ha
    have hmem := potOf_mem t _ _ hv
    have hE := List.all_eq_true.mp he _ hmem
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hE
    have hb : (match potOf t ((pstep c p b).1, b) with
        | some v' => le (v + pr (pstep c p b).2) v'
        | none => false) = true := by
      cases b
      · exact hE.1
      · exact hE.2
    rcases h1 : potOf t ((pstep c p b).1, b) with _ | v1
    · rw [h1] at hb; simp at hb
    · rw [h1] at hb
      have ha1 : le (a + pr (pstep c p b).2) v1 = true := htr _ _ _ (hadd _ _ _ ha) hb
      obtain ⟨v', hv', hle⟩ := ih _ b v1 _ h1 ha1
      refine ⟨v', ?_, ?_⟩
      · have hl : (b :: w).getLast?.getD l = w.getLast?.getD b := by
          cases w with
          | nil => rfl
          | cons d w =>
            rw [List.getLast?_cons_cons]
            rcases h : (d :: w).getLast? with _ | x
            · simp at h
            · rfl
        rw [hl]; exact hv'
      · simp only [prun, hpr, ← add_assoc]
        exact hle

/-- If the word is the digit sequence of `m`, the projection of the total weight is at most `0` (when the value of the start row is at least `0`). -/
theorem pot_total (c : ℕ) (pr : W3 → V) (le : V → V → Bool)
    (hpr : ∀ x y, pr (x + y) = pr x + pr y) (hpr0 : pr (0, 0, 0) = 0)
    (htr : ∀ a b d, le a b = true → le b d = true → le a d = true)
    (hadd : ∀ a b d, le a b = true → le (a + d) (b + d) = true)
    (t : List ((PSt × Bool) × V)) (he : edgesOK c pr le t = true) (hf : finOK c pr le t = true)
    (v0 : V) (hs : potOf t (pstart, false) = some v0) (hs0 : le 0 v0 = true)
    (m : ℕ) (hm : 1 ≤ m) : le (pr (ptotal c (Nat.bits m))) 0 = true := by
  obtain ⟨v', hv', hle⟩ := pot_run c pr le hpr hpr0 htr hadd t he (Nat.bits m) pstart false v0 0 hs hs0
  rw [bits_last m hm] at hv'
  have hmem := potOf_mem t _ _ hv'
  have hF := List.all_eq_true.mp hf _ hmem
  simp only [Option.getD_some, Bool.not_true, Bool.false_or] at hF
  rw [zero_add] at hle
  unfold ptotal
  rw [hpr]
  exact htr _ _ _ (hadd _ _ _ hle) hF

end Gen

/-! ### (A) with U = {2} (only the count for length 2) -/

lemma dmle_restr2_of_le (N M : Multiset (RunVal Unit)) (h : N.count (val1 2) ≤ M.count (val1 2)) :
    DMle (restr {val1 2} N) (restr {val1 2} M) := by
  rw [dmle_iff_count]
  intro y hy
  exfalso
  by_cases hyU : y ∈ ({val1 2} : Set (RunVal Unit))
  · rw [(count_restr _ N y).1 hyU, (count_restr _ M y).1 hyU, Set.mem_singleton_iff.mp hyU] at hy
    omega
  · rw [(count_restr _ N y).2 hyU, (count_restr _ M y).2 hyU] at hy
    omega

/-- The potential certificate for (A) with U = {2}. -/
def a2Pot (c : ℕ) (t : List ((PSt × Bool) × ℤ)) : Bool :=
  runsLe3 c && edgesOK c (fun x => x.2.1) (fun a b => decide (a ≤ b)) t &&
    finOK c (fun x => x.2.1) (fun a b => decide (a ≤ b)) t &&
    (match potOf t (pstart, false) with
     | some v => decide (0 ≤ v)
     | none => false)

theorem a2Pot_sound (c : ℕ) (t : List ((PSt × Bool) × ℤ)) (h : a2Pot c t = true) :
    setA (codeOf c).toL {val1 2} = ∅ := by
  unfold a2Pot at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hr3, he⟩, hf⟩, hs⟩ := h
  rcases h0 : potOf t (pstart, false) with _ | v0
  · rw [h0] at hs; simp at hs
  rw [h0] at hs
  simp only [decide_eq_true_eq] at hs
  apply Set.eq_empty_of_forall_notMem
  rintro m ⟨hm1, hnot⟩
  apply hnot
  have := pot_total c (fun x : W3 => x.2.1) (fun a b => decide (a ≤ b))
    (fun x y => rfl) rfl
    (fun a b d h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
    (fun a b d h1 => by simp only [decide_eq_true_eq] at h1 ⊢; omega)
    t he hf v0 h0 (by simpa using hs) m hm1
  simp only [decide_eq_true_eq] at this
  rw [ptotal_eq c hr3 m hm1] at this
  simp only at this
  exact dmle_restr2_of_le _ _ (by omega)

lemma restr_univ' (N : Multiset (RunVal Unit)) : restr Set.univ N = N := by
  unfold restr
  convert Multiset.filter_eq_self.mpr (fun x _ => Set.mem_univ x)

/-! ### The form excluding words of length 1 (nonpositive using only `m ≥ 2`) -/

theorem pot_total2 {V : Type} [AddCommMonoid V] (c : ℕ) (pr : W3 → V) (le : V → V → Bool)
    (hpr : ∀ x y, pr (x + y) = pr x + pr y) (hpr0 : pr (0, 0, 0) = 0)
    (htr : ∀ a b d, le a b = true → le b d = true → le a d = true)
    (hadd : ∀ a b d, le a b = true → le (a + d) (b + d) = true)
    (t : List ((PSt × Bool) × V)) (he : edgesOK c pr le t = true) (hf : finOK c pr le t = true)
    (hs : ∀ b : Bool, ∃ v, potOf t ((pstep c pstart b).1, false) = some v ∧
      le (pr (pstep c pstart b).2) v = true)
    (m : ℕ) (hm : 2 ≤ m) : le (pr (ptotal c (Nat.bits m))) 0 = true := by
  have hd : m.div2 ≠ 0 := by rw [Nat.div2_val]; omega
  have hb : Nat.bits m = m.bodd :: Nat.bits m.div2 := by
    conv_lhs => rw [← Nat.bit_bodd_div2 m]
    exact Nat.bits_append_bit _ _ (fun h => absurd h hd)
  obtain ⟨v, hv, hle0⟩ := hs m.bodd
  obtain ⟨v', hv', hle⟩ := pot_run c pr le hpr hpr0 htr hadd t he (Nat.bits m.div2)
    (pstep c pstart m.bodd).1 false v _ hv hle0
  rw [bits_last _ (Nat.pos_of_ne_zero hd)] at hv'
  have hmem := potOf_mem t _ _ hv'
  have hF := List.all_eq_true.mp hf _ hmem
  simp only [Option.getD_some, Bool.not_true, Bool.false_or] at hF
  unfold ptotal
  rw [hb]
  simp only [prun, hpr]
  exact htr _ _ _ (hadd _ _ _ hle) hF

/-! ### (A) with U = everything (lexicographic, starting from the length-3 component) -/

/-- The lexicographic `≤` on triples (starting from the length-3 component). -/
def lexLe (a b : W3) : Bool :=
  decide (a.2.2 < b.2.2 ∨ (a.2.2 = b.2.2 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.1 ≤ b.1))))

lemma lexLe_trans (a b d : W3) (h1 : lexLe a b = true) (h2 : lexLe b d = true) : lexLe a d = true := by
  simp only [lexLe, decide_eq_true_eq] at h1 h2 ⊢
  omega

lemma lexLe_add (a b d : W3) (h : lexLe a b = true) : lexLe (a + d) (b + d) = true := by
  simp only [lexLe, decide_eq_true_eq, Prod.fst_add, Prod.snd_add] at h ⊢
  omega

lemma F_len (c : ℕ) (hr3 : runsLe3 c = true) (n : ℕ) (v : RunVal Unit)
    (hv : v ∈ F (codeOf c).toL false n) : 1 ≤ v.len ∧ v.len ≤ 3 := by
  refine ⟨?_, ?_⟩
  · unfold F at hv
    exact Z01.runs_len_pos _ v (Multiset.mem_coe.mp hv)
  · have := runsLe3_sound c hr3 n
    rw [lam_eq_sup] at this
    exact (Multiset.le_sup (Multiset.mem_map_of_mem _ hv)).trans this

/-- If the tuple of count differences is lexicographically at most `0`, then $F(Tm) \le_{\mathrm{mul}} F(m)$ (ordered by length). -/
lemma dmle_of_lexLe (c : ℕ) (hr3 : runsLe3 c = true) (m : ℕ) (hm1 : 1 ≤ m)
    (h : lexLe (ptotal c (Nat.bits m)) (0, 0, 0) = true) :
    DMle (F (codeOf c).toL false (T m)) (F (codeOf c).toL false m) := by
  rw [ptotal_eq c hr3 m hm1] at h
  simp only [lexLe, decide_eq_true_eq] at h
  rw [dmle_iff_count]
  intro y hy
  have hyN : y ∈ F (codeOf c).toL false (T m) := Multiset.count_pos.mp (by omega)
  obtain ⟨hl1, hl3⟩ := F_len c hr3 (T m) y hyN
  have hy' : y = val1 y.len := (UP3Sb.val1_len y).symm
  rcases (show y.len = 1 ∨ y.len = 2 ∨ y.len = 3 by omega) with hl | hl | hl
  · rw [hy', hl] at hy
    rcases h with h | ⟨h3, h | ⟨h2, h1⟩⟩
    · exact ⟨val1 3, show y.len < 3 by omega, by omega⟩
    · exact ⟨val1 2, show y.len < 2 by omega, by omega⟩
    · omega
  · rw [hy', hl] at hy
    rcases h with h | ⟨h3, h | ⟨h2, h1⟩⟩
    · exact ⟨val1 3, show y.len < 3 by omega, by omega⟩
    · omega
    · omega
  · rw [hy', hl] at hy
    omega

/-- The potential certificate for (A) with U = everything (if `skip = true`, words of length 1 are excluded). -/
def auPot (c : ℕ) (skip : Bool) (t : List ((PSt × Bool) × W3)) : Bool :=
  runsLe3 c && edgesOK c id lexLe t && finOK c id lexLe t &&
    (if skip then
      [false, true].all (fun b => match potOf t ((pstep c pstart b).1, false) with
        | some v => lexLe (pstep c pstart b).2 v
        | none => false)
    else
      (match potOf t (pstart, false) with
       | some v => lexLe (0, 0, 0) v
       | none => false))

theorem auPot_sound (c : ℕ) (skip : Bool) (t : List ((PSt × Bool) × W3)) (h : auPot c skip t = true) :
    setA (codeOf c).toL Set.univ ⊆ {1} := by
  unfold auPot at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hr3, he⟩, hf⟩, hs⟩ := h
  rintro m ⟨hm1, hnot⟩
  rw [Set.mem_singleton_iff]
  by_contra hm
  apply hnot
  rw [restr_univ', restr_univ']
  apply dmle_of_lexLe c hr3 m hm1
  have key : lexLe (id (ptotal c (Nat.bits m))) 0 = true := by
    cases skip
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs
      rcases h0 : potOf t (pstart, false) with _ | v0
      · rw [h0] at hs; simp at hs
      rw [h0] at hs
      exact pot_total c id lexLe (fun _ _ => rfl) rfl lexLe_trans lexLe_add t he hf v0 h0 hs m hm1
    · simp only [↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hs
      refine pot_total2 c id lexLe (fun _ _ => rfl) rfl lexLe_trans lexLe_add t he hf ?_ m (by omega)
      intro b
      have hb := (show _ from (by cases b; exact hs.1; exact hs.2) :
        (match potOf t ((pstep c pstart b).1, false) with
          | some v => lexLe (pstep c pstart b).2 v
          | none => false) = true)
      rcases h1 : potOf t ((pstep c pstart b).1, false) with _ | v
      · rw [h1] at hb; simp at hb
      · rw [h1] at hb; exact ⟨v, rfl, hb⟩
  exact key

theorem potA2_ok : potA2.all (fun r => a2Pot r.1 r.2) = true := by decide +kernel

theorem potA2_empty : ∀ r ∈ potA2, setA (codeOf r.1).toL {val1 2} = ∅ := fun r hr =>
  a2Pot_sound _ _ (List.all_eq_true.mp potA2_ok r hr)

/-- The potential certificate for (A) with U = {2}, excluding words of length 1. -/
def a2PotS (c : ℕ) (t : List ((PSt × Bool) × ℤ)) : Bool :=
  runsLe3 c && edgesOK c (fun x => x.2.1) (fun a b => decide (a ≤ b)) t &&
    finOK c (fun x => x.2.1) (fun a b => decide (a ≤ b)) t &&
    [false, true].all (fun b => match potOf t ((pstep c pstart b).1, false) with
      | some v => decide ((pstep c pstart b).2.2.1 ≤ v)
      | none => false)

theorem a2PotS_sound (c : ℕ) (t : List ((PSt × Bool) × ℤ)) (h : a2PotS c t = true) :
    setA (codeOf c).toL {val1 2} ⊆ {1} := by
  unfold a2PotS at h
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨⟨⟨hr3, he⟩, hf⟩, hs0, hs1⟩ := h
  have hs : ∀ b : Bool, ∃ v, potOf t ((pstep c pstart b).1, false) = some v ∧
      (fun a b => decide (a ≤ b)) ((fun x : W3 => x.2.1) (pstep c pstart b).2) v = true := by
    intro b
    have hb : (match potOf t ((pstep c pstart b).1, false) with
        | some v => decide ((pstep c pstart b).2.2.1 ≤ v)
        | none => false) = true := by
      cases b
      · exact hs0
      · exact hs1
    rcases h1 : potOf t ((pstep c pstart b).1, false) with _ | v
    · rw [h1] at hb; simp at hb
    · rw [h1] at hb; exact ⟨v, rfl, hb⟩
  rintro m ⟨hm1, hnot⟩
  rw [Set.mem_singleton_iff]
  by_contra hm
  apply hnot
  have := pot_total2 c (fun x : W3 => x.2.1) (fun a b => decide (a ≤ b)) (fun x y => rfl) rfl
    (fun a b d h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
    (fun a b d h1 => by simp only [decide_eq_true_eq] at h1 ⊢; omega)
    t he hf hs m (by omega)
  simp only [decide_eq_true_eq] at this
  rw [ptotal_eq c hr3 m hm1] at this
  simp only at this
  exact dmle_restr2_of_le _ _ (by omega)

set_option maxHeartbeats 0 in
theorem potAU0_ok : potAU0.all (fun r => auPot r.1 r.2.1 r.2.2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem potAU1_ok : potAU1.all (fun r => auPot r.1 r.2.1 r.2.2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem potAU2_ok : potAU2.all (fun r => auPot r.1 r.2.1 r.2.2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem potAU3_ok : potAU3.all (fun r => auPot r.1 r.2.1 r.2.2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem potAU4_ok : potAU4.all (fun r => auPot r.1 r.2.1 r.2.2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem potAU5_ok : potAU5.all (fun r => auPot r.1 r.2.1 r.2.2) = true := by decide +kernel

theorem potA2S_ok : potA2S.all (fun r => a2PotS r.1 r.2) = true := by decide +kernel

theorem potAU_fin : ∀ r ∈ potAU0 ++ potAU1 ++ potAU2 ++ potAU3 ++ potAU4 ++ potAU5, (setA (codeOf r.1).toL Set.univ).Finite := by
  intro r hr
  simp only [List.mem_append] at hr
  refine (Set.finite_singleton 1).subset (auPot_sound _ r.2.1 r.2.2 ?_)
  rcases hr with ((((h | h) | h) | h) | h) | h
  · exact List.all_eq_true.mp potAU0_ok r h
  · exact List.all_eq_true.mp potAU1_ok r h
  · exact List.all_eq_true.mp potAU2_ok r h
  · exact List.all_eq_true.mp potAU3_ok r h
  · exact List.all_eq_true.mp potAU4_ok r h
  · exact List.all_eq_true.mp potAU5_ok r h

theorem potA2S_fin : ∀ r ∈ potA2S, (setA (codeOf r.1).toL {val1 2}).Finite := fun r hr =>
  (Set.finite_singleton 1).subset (a2PotS_sound _ _ (List.all_eq_true.mp potA2S_ok r hr))

end FinPot

end Collatz.Buchi.R3.F48a
