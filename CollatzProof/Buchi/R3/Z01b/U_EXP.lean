/-
An implementation of module `U_EXP`.
-/
import CollatzProof.Buchi.R3.Z01b.Defs
import CollatzProof.Buchi.R3.Z01b.U_RUNS

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

/-! ## Module `U_EXP` -/

namespace UEXP

lemma mem_eq_testBit (S e : ℕ) : mem S e = S.testBit e := by
  unfold mem
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : S / 2 ^ e % 2 = 1 <;> simp [h]

end UEXP

open UEXP in
theorem mem_or (a b e : ℕ) : mem (a ||| b) e = (mem a e || mem b e) := by
  rw [mem_eq_testBit, mem_eq_testBit, mem_eq_testBit, Nat.testBit_or]

open UEXP in
theorem mem_one_shift (t e : ℕ) : mem (1 <<< t) e = (t == e) := by
  rw [mem_eq_testBit, Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : t = e <;> simp [h]

theorem mem_iterU_of_mem (f : ℕ → ℕ) (k S e : ℕ) (h : mem S e = true) : mem (iterU f k S) e = true := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih =>
    apply ih
    rw [mem_or, h, Bool.true_or]

namespace UEXP

lemma mem_zero (e : ℕ) : mem 0 e = false := by rw [mem_eq_testBit, Nat.zero_testBit]

lemma simg_fold (c S e : ℕ) (l : List ℕ) (acc : ℕ) :
    mem (l.foldl (fun acc s =>
      if mem S s then acc ||| (1 <<< ndl c s false) ||| (1 <<< ndl c s true) else acc) acc) e =
    (mem acc e || l.any (fun s => mem S s && (ndl c s false == e || ndl c s true == e))) := by
  induction l generalizing acc with
  | nil => simp
  | cons s l ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    by_cases hs : mem S s = true
    · rw [if_pos hs, mem_or, mem_or, mem_one_shift, mem_one_shift, hs]
      cases mem acc e <;> cases (ndl c s false == e) <;> cases (ndl c s true == e) <;> simp
    · rw [if_neg hs]
      simp at hs
      simp [hs]

lemma gimg_fold (c S e : ℕ) (l : List ℕ) (acc : ℕ) :
    mem (l.foldl (fun acc s =>
      if mem S s then
        (if nol c s false then acc ||| (1 <<< ndl c s false) else acc) |||
        (if nol c s true then (1 <<< ndl c s true) else 0)
      else acc) acc) e =
    (mem acc e || l.any (fun s => mem S s &&
      ((nol c s false && ndl c s false == e) || (nol c s true && ndl c s true == e)))) := by
  induction l generalizing acc with
  | nil => simp
  | cons s l ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    by_cases hs : mem S s = true
    · rw [if_pos hs, hs]
      cases h0 : nol c s false <;> cases h1 : nol c s true <;>
        simp only [if_true, if_false, Bool.false_eq_true, mem_or, mem_one_shift, mem_zero] <;>
        cases mem acc e <;> cases (ndl c s false == e) <;> cases (ndl c s true == e) <;> simp
    · rw [if_neg hs]
      simp at hs
      simp [hs]

lemma eimg_fold (c S e' : ℕ) (l : List ℕ) (acc : ℕ) :
    mem (l.foldl (fun acc e =>
      if mem S e then acc ||| (1 <<< estep c e false) ||| (1 <<< estep c e true) else acc) acc) e' =
    (mem acc e' || l.any (fun e => mem S e && (estep c e false == e' || estep c e true == e'))) := by
  induction l generalizing acc with
  | nil => simp
  | cons s l ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    by_cases hs : mem S s = true
    · rw [if_pos hs, mem_or, mem_or, mem_one_shift, mem_one_shift, hs]
      cases mem acc e' <;> cases (estep c s false == e') <;> cases (estep c s true == e') <;> simp
    · rw [if_neg hs]
      simp at hs
      simp [hs]

end UEXP

open UEXP in
theorem simg_spec (c S s' : ℕ) :
    mem (simg c S) s' = true ↔ ∃ s, s < 3 ∧ mem S s = true ∧ (ndl c s false = s' ∨ ndl c s true = s') := by
  unfold simg
  rw [simg_fold, mem_zero, Bool.false_or, List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]

open UEXP in
theorem gimg_spec (c S s' : ℕ) :
    mem (gimg c S) s' = true ↔ ∃ s b, s < 3 ∧ mem S s = true ∧ nol c s b = true ∧ ndl c s b = s' := by
  unfold gimg
  rw [gimg_fold, mem_zero, Bool.false_or, List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨s, hs, hm, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact ⟨s, false, hs, hm, h1, h2⟩
    · exact ⟨s, true, hs, hm, h1, h2⟩
  · rintro ⟨s, b, hs, hm, h1, h2⟩
    cases b
    · exact ⟨s, hs, hm, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨s, hs, hm, Or.inr ⟨h1, h2⟩⟩

theorem sclosed_spec (c R : ℕ) :
    sclosed c R = true ↔ ∀ s, s < 3 → mem R s = true →
      mem R (ndl c s false) = true ∧ mem R (ndl c s true) = true := by
  unfold sclosed
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true]
  constructor
  · intro h s hs hm
    rcases h s hs with h' | h'
    · rw [hm] at h'; exact absurd h' (by decide)
    · exact h'
  · intro h s hs
    by_cases hm : mem R s = true
    · exact Or.inr (h s hs hm)
    · exact Or.inl (by simpa using hm)

open UEXP in
theorem eimg_spec (c S e' : ℕ) :
    mem (eimg c S) e' = true ↔ ∃ e, e < 12 ∧ mem S e = true ∧ (estep c e false = e' ∨ estep c e true = e') := by
  unfold eimg
  rw [eimg_fold, mem_zero, Bool.false_or, List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]

theorem eclosed_spec (c R : ℕ) :
    eclosed c R = true ↔ ∀ e, e < 12 → mem R e = true →
      mem R (estep c e false) = true ∧ mem R (estep c e true) = true := by
  unfold eclosed
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true]
  constructor
  · intro h e he hm
    rcases h e he with h' | h'
    · rw [hm] at h'; exact absurd h' (by decide)
    · exact h'
  · intro h e he
    by_cases hm : mem R e = true
    · exact Or.inr (h e he hm)
    · exact Or.inl (by simpa using hm)

theorem estep_lt (c e : ℕ) (b : Bool) : estep c e b < 12 := by
  unfold estep
  have := ndl_lt c (e / 4) b
  split_ifs <;> omega

/-- Read a word on expanded states. -/
def erunFrom (c e : ℕ) (w : List Bool) : ℕ := w.foldl (estep c) e

theorem erunFrom_append (c e : ℕ) (a b : List Bool) :
    erunFrom c e (a ++ b) = erunFrom c (erunFrom c e a) b := by
  unfold erunFrom
  rw [List.foldl_append]

/-- One does not leave a closed set. -/
theorem erunFrom_mem_of_closed (c R e : ℕ) (w : List Bool) (hR : eclosed c R = true) (he : e < 12)
    (hm : mem R e = true) : mem R (erunFrom c e w) = true := by
  induction w generalizing e with
  | nil => exact hm
  | cons b w ih =>
    show mem R (erunFrom c (estep c e b) w) = true
    have hc := (eclosed_spec c R).mp hR e he hm
    apply ih (estep c e b) (estep_lt c e b)
    cases b
    · exact hc.1
    · exact hc.2

/-- The elements of `iterU (eimg c)` are reachable by words from elements of the original set. -/
theorem iterU_eimg_reach (c k S e' : ℕ) (h : mem (iterU (eimg c) k S) e' = true) :
    ∃ e w, mem S e = true ∧ erunFrom c e w = e' := by
  induction k generalizing S with
  | zero => exact ⟨e', [], h, rfl⟩
  | succ k ih =>
    obtain ⟨e₀, w, hm, hw⟩ := ih (S ||| eimg c S) h
    rw [mem_or, Bool.or_eq_true] at hm
    rcases hm with hm | hm
    · exact ⟨e₀, w, hm, hw⟩
    · obtain ⟨e, -, hme, hst | hst⟩ := (eimg_spec c S e₀).mp hm
      · exact ⟨e, false :: w, hme, by rw [← hw, ← hst]; rfl⟩
      · exact ⟨e, true :: w, hme, by rw [← hw, ← hst]; rfl⟩

/-- Reachability of states of the transducer (the `simg` version). -/
theorem iterU_simg_reach (c k S s' : ℕ) (hS : ∀ s, mem S s = true → s < 3)
    (h : mem (iterU (simg c) k S) s' = true) :
    ∃ (s : Fin 3) (w : List Bool), mem S s.val = true ∧ ((codeOf c).toL.runFrom s w).val = s' := by
  induction k generalizing S with
  | zero => exact ⟨⟨s', hS s' h⟩, [], h, rfl⟩
  | succ k ih =>
    have hS' : ∀ s, mem (S ||| simg c S) s = true → s < 3 := by
      intro s hs
      rw [mem_or, Bool.or_eq_true] at hs
      rcases hs with hs | hs
      · exact hS s hs
      · obtain ⟨t, -, -, h1 | h1⟩ := (simg_spec c S s).mp hs
        · rw [← h1]; exact ndl_lt _ _ _
        · rw [← h1]; exact ndl_lt _ _ _
    obtain ⟨s₀, w, hm, hw⟩ := ih (S ||| simg c S) hS' h
    rw [mem_or, Bool.or_eq_true] at hm
    rcases hm with hm | hm
    · exact ⟨s₀, w, hm, hw⟩
    · obtain ⟨t, ht, hmt, hst⟩ := (simg_spec c S s₀.val).mp hm
      have key : ∀ b, ndl c t b = s₀.val → ∃ (s : Fin 3) (w : List Bool), mem S s.val = true ∧
          ((codeOf c).toL.runFrom s w).val = s' := by
        intro b hb
        refine ⟨⟨t, ht⟩, b :: w, hmt, ?_⟩
        have hstep : (codeOf c).toL.step ⟨t, ht⟩ b = s₀ := Fin.ext hb
        show ((codeOf c).toL.runFrom ((codeOf c).toL.step ⟨t, ht⟩ b) w).val = s'
        rw [hstep]; exact hw
      rcases hst with hst | hst
      · exact key false hst
      · exact key true hst

/-- The length of the current run (reading from the least significant digit, the number of counted letters continuing at the end). -/
def curLen (c : ℕ) (w : List Bool) : ℕ :=
  match (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start w)).2 with
  | none => 0
  | some (_, l) => l

namespace UEXP

lemma runFrom_append' {Q : Type u} {Γ : Type v} (M : LTrans Q Γ) (q : Q) (a b : List Bool) :
    M.runFrom q (a ++ b) = M.runFrom (M.runFrom q a) b := by
  induction a generalizing q with
  | nil => rfl
  | cons x a ih => exact ih (M.step q x)

lemma outFrom_append' {Q : Type u} {Γ : Type v} (M : LTrans Q Γ) (q : Q) (a b : List Bool) :
    M.outFrom q (a ++ b) = M.outFrom q a ++ M.outFrom (M.runFrom q a) b := by
  induction a generalizing q with
  | nil => rfl
  | cons x a ih => simp [LTrans.outFrom, LTrans.runFrom, ih]

/-- One step of the length of the current run. -/
lemma curLen_snoc (c : ℕ) (w : List Bool) (b : Bool) :
    curLen c (w ++ [b]) =
      if nol c ((codeOf c).toL.runFrom (codeOf c).toL.start w).val b then curLen c w + 1 else 0 := by
  unfold curLen
  rw [outFrom_append', runsPre_append]
  generalize (codeOf c).toL.runFrom (codeOf c).toL.start w = s
  generalize (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start w)).2 = cur
  have hout : (codeOf c).toL.outFrom s [b] = [if nol c s.val b then some () else none] := rfl
  rw [hout]
  rcases cur with _ | ⟨⟨⟩, l⟩ <;> by_cases hn : nol c s.val b = true <;>
    simp [hn, runsPre]

end UEXP

open UEXP in
/-- The meaning of expanded states: the state of the transducer, and the length of the current run truncated at 3. -/
theorem erun_spec (c : ℕ) (w : List Bool) :
    erunFrom c 0 w = 4 * ((codeOf c).toL.runFrom (codeOf c).toL.start w).val + min (curLen c w) 3 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [erunFrom_append, ih, curLen_snoc, runFrom_append']
    set s := (codeOf c).toL.runFrom (codeOf c).toL.start w with hs
    set l := curLen c w
    have hstep : ((codeOf c).toL.runFrom s [b]).val = ndl c s.val b := rfl
    rw [hstep]
    show estep c (4 * s.val + min l 3) b = _
    unfold estep
    have h1 : (4 * s.val + min l 3) / 4 = s.val := by omega
    have h2 : (4 * s.val + min l 3) % 4 = min l 3 := by omega
    rw [h1, h2]
    split_ifs <;> omega

end Collatz.Buchi.R3.Z01b
