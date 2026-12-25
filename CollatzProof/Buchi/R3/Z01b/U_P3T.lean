/-
An implementation of module `U_P3T`.
-/
import CollatzProof.Buchi.R3.Z01b.Defs
import CollatzProof.Buchi.R3.Z01b.U_EXP
import CollatzProof.Buchi.R3.Z01b.U_TAUT
import CollatzProof.Buchi.R3.Z01b.U_RUNS
import CollatzProof.Buchi.R3.Z01.U_Runs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

/-! ## Module `U_P3T` -/

namespace UP3T

lemma runFrom_app {Q : Type u} {Γ : Type v} (M : LTrans Q Γ) (q : Q) (a b : List Bool) :
    M.runFrom q (a ++ b) = M.runFrom (M.runFrom q a) b := by
  induction a generalizing q with
  | nil => rfl
  | cons x a ih => exact ih (M.step q x)

/-- If all outputs are counted letters, then `allG`. -/
lemma allG_of_out (c : ℕ) (q : Fin 3) (z : List Bool)
    (h : ∀ j, j < z.length → ((codeOf c).toL.outFrom q z)[j]? = some (some ())) :
    allG c q.val z = true := by
  induction z generalizing q with
  | nil => rfl
  | cons b z ih =>
    have hn : nol c q.val b = true := by
      have h0 : (codeOf c).toL.out q b = some () := Option.some.inj (h 0 (by simp))
      by_contra hn
      have h2 : (codeOf c).toL.out q b = none := by
        show (if nol c q.val b = true then some () else none) = none
        rw [if_neg hn]
      rw [h2] at h0
      exact absurd h0 (by simp)
    show (nol c q.val b && allG c (ndl c q.val b) z) = true
    rw [hn, Bool.true_and]
    exact ih ((codeOf c).toL.step q b) (fun j hj => by
      have h1 := h (j + 1) (by simp; omega)
      simpa [LTrans.outFrom] using h1)

/-- One does not leave a closed `sreach`. -/
lemma reach_sreach (c : ℕ) (hcl : sclosed c (sreach c) = true) (u : List Bool) :
    mem (sreach c) ((codeOf c).toL.runFrom (codeOf c).toL.start u).val = true := by
  induction u using List.reverseRecOn with
  | nil =>
    show mem (iterU (simg c) 3 1) 0 = true
    exact mem_iterU_of_mem _ _ _ _ rfl
  | append_singleton u b ih =>
    rw [runFrom_app]
    have h := (sclosed_spec c (sreach c)).mp hcl _
      ((codeOf c).toL.runFrom (codeOf c).toL.start u).isLt ih
    cases b
    · exact h.1
    · exact h.2

lemma mem_words4 (w : List Bool) (h : w.length = 4) : w ∈ words4 := by
  match w, h with
  | [a, b, d, e], _ => cases a <;> cases b <;> cases d <;> cases e <;> decide

end UP3T

open UP3T in
/-- If runs have length at most 3 (`runsLe3`), every separator has length at most 3. -/
theorem runsLe3_sound (c : ℕ) (h : runsLe3 c = true) (n : ℕ) : lam (codeOf c).toL false n ≤ 3 := by
  unfold runsLe3 at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hcl, hall⟩ := h
  rw [List.all_eq_true] at hall
  by_contra hlt
  have h4 : 4 ≤ lam (codeOf c).toL false n := by omega
  unfold lam at h4
  rw [Z01.lam_ge_iff] at h4
  rcases h4 with h4 | ⟨a, γ, hlen, hblk⟩
  · omega
  · have hw : outWord (codeOf c).toL false n =
        (codeOf c).toL.outFrom (codeOf c).toL.start (wordOf false n) := rfl
    rw [hw] at hlen hblk
    generalize wordOf false n = bits at hlen hblk
    rw [Z01.outFrom_length] at hlen
    have hsplit := Z01.outFrom_append (codeOf c).toL (codeOf c).toL.start (bits.take a) (bits.drop a)
    rw [List.take_append_drop] at hsplit
    have hta : ((codeOf c).toL.outFrom (codeOf c).toL.start (bits.take a)).length = a := by
      rw [Z01.outFrom_length, List.length_take]; omega
    generalize hq : (codeOf c).toL.runFrom (codeOf c).toL.start (bits.take a) = q at hsplit
    have hz : ((bits.drop a).take 4).length = 4 := by
      rw [List.length_take, List.length_drop]; omega
    have hG : allG c q.val ((bits.drop a).take 4) = true := by
      apply allG_of_out
      intro j hj
      rw [hz] at hj
      have e1 : (codeOf c).toL.outFrom q (bits.drop a) =
          (codeOf c).toL.outFrom q ((bits.drop a).take 4) ++
            (codeOf c).toL.outFrom ((codeOf c).toL.runFrom q ((bits.drop a).take 4)) ((bits.drop a).drop 4) := by
        rw [← Z01.outFrom_append, List.take_append_drop]
      have hlz : ((codeOf c).toL.outFrom q ((bits.drop a).take 4)).length = 4 := by
        rw [Z01.outFrom_length, hz]
      have hX : ((codeOf c).toL.outFrom (codeOf c).toL.start (bits.take a)).length ≤ a + j := by omega
      have hY : j < ((codeOf c).toL.outFrom q ((bits.drop a).take 4)).length := by omega
      have h1 := hblk (a + j) (by omega) (by omega)
      rw [hsplit, List.getElem?_append_right hX, hta, show a + j - a = j by omega, e1,
        List.getElem?_append_left hY] at h1
      cases γ
      exact h1
    have hreach : mem (sreach c) q.val = true := by rw [← hq]; exact reach_sreach c hcl _
    have hq3 : (!mem (sreach c) q.val || words4.all (fun w => !allG c q.val w)) = true :=
      hall q.val (List.mem_range.mpr q.isLt)
    rw [hreach, Bool.not_true, Bool.false_or, List.all_eq_true] at hq3
    have h5 := hq3 _ (mem_words4 _ hz)
    rw [hG] at h5
    exact absurd h5 (by decide)

namespace UP3T

lemma curLen_snoc (c : ℕ) (w : List Bool) (b : Bool) :
    curLen c (w ++ [b]) =
      if nol c ((codeOf c).toL.runFrom (codeOf c).toL.start w).val b then curLen c w + 1 else 0 := by
  unfold curLen
  rw [Z01.outFrom_append, runsPre_append]
  generalize (codeOf c).toL.runFrom (codeOf c).toL.start w = s
  generalize (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start w)).2 = cur
  have hout : (codeOf c).toL.outFrom s [b] = [if nol c s.val b then some () else none] := rfl
  rw [hout]
  rcases cur with _ | ⟨⟨⟩, l⟩ <;> by_cases hn : nol c s.val b = true <;>
    simp [hn, runsPre]

lemma pre_len_pos (c : ℕ) (w : List Bool) :
    ∀ (g : Unit) (l : ℕ),
      (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start w)).2 = some (g, l) → 1 ≤ l := by
  intro g l h
  have h1 := runsAux_eq_pre (none : Option (Unit × ℕ)) ((codeOf c).toL.outFrom (codeOf c).toL.start w)
  have h2 := Z01.runs_len_pos ((codeOf c).toL.outFrom (codeOf c).toL.start w) (RunVal.mk g l)
  unfold runs at h2
  rw [h1, h, List.mem_append] at h2
  exact h2 (Or.inr (by simp [closeCur]))

lemma erun_mod (c : ℕ) (w : List Bool) : erunFrom c 0 w % 4 = min (curLen c w) 3 := by
  rw [erun_spec]; omega

lemma erun_div (c : ℕ) (w : List Bool) :
    erunFrom c 0 w / 4 = ((codeOf c).toL.runFrom (codeOf c).toL.start w).val := by
  rw [erun_spec]; omega

lemma pre1_snoc (c : ℕ) (w : List Bool) (b : Bool) :
    (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start (w ++ [b]))).1 =
      (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start w)).1 ++
        (if closes c (erunFrom c 0 w) b then [val1 (curLen c w)] else []) := by
  have hpos := pre_len_pos c w
  have hc : closes c (erunFrom c 0 w) b =
      (min (curLen c w) 3 != 0 && !nol c ((codeOf c).toL.runFrom (codeOf c).toL.start w).val b) := by
    unfold closes; rw [erun_mod, erun_div]
  rw [hc]
  unfold curLen
  rw [Z01.outFrom_append, runsPre_append]
  revert hpos
  generalize (codeOf c).toL.runFrom (codeOf c).toL.start w = s
  generalize (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start w)).2 = cur
  intro hpos
  have hout : (codeOf c).toL.outFrom s [b] = [if nol c s.val b then some () else none] := rfl
  rw [hout]
  rcases cur with _ | ⟨⟨⟩, l⟩
  · by_cases hn : nol c s.val b = true <;> simp [hn, runsPre]
  · have hl := hpos () l rfl
    by_cases hn : nol c s.val b = true
    · simp [hn, runsPre]
    · have hm : (min l 3 != 0) = true := by simp; omega
      simp [hn, runsPre, hm, val1, RunVal.mk]

lemma curLen_le3 (c : ℕ) (h3 : runsLe3 c = true) (w : List Bool) : curLen c w ≤ 3 := by
  unfold curLen
  cases hcur : (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start w)).2 with
  | none => simp
  | some p =>
    obtain ⟨g, l⟩ := p
    have h1 := pre_cur_le (codeOf c).toL w g l hcur
    have h2 := runsLe3_sound c h3 (numOf (w ++ [true]))
    simp only
    omega

/-- The list of closing transitions on a word. -/
def closingsFrom (c : ℕ) : ℕ → List Bool → List (ℕ × Bool)
  | _, [] => []
  | e, b :: w => (if closes c e b then [(e, b)] else []) ++ closingsFrom c (estep c e b) w

lemma closingsFrom_snoc (c e : ℕ) (w : List Bool) (b : Bool) :
    closingsFrom c e (w ++ [b]) = closingsFrom c e w ++
      (if closes c (erunFrom c e w) b then [(erunFrom c e w, b)] else []) := by
  induction w generalizing e with
  | nil =>
    show (if closes c e b then [(e, b)] else []) ++ [] = [] ++ _
    simp only [List.append_nil, List.nil_append]
    rfl
  | cons x w ih =>
    show (if closes c e x then [(e, x)] else []) ++ closingsFrom c (estep c e x) (w ++ [b]) = _
    rw [ih]
    show _ = ((if closes c e x then [(e, x)] else []) ++ closingsFrom c (estep c e x) w) ++ _
    rw [List.append_assoc]
    rfl

lemma closingsFrom_append (c e : ℕ) (a b : List Bool) :
    closingsFrom c e (a ++ b) = closingsFrom c e a ++ closingsFrom c (erunFrom c e a) b := by
  induction a generalizing e with
  | nil => rfl
  | cons x a ih =>
    show (if closes c e x then [(e, x)] else []) ++ closingsFrom c (estep c e x) (a ++ b) = _
    rw [ih]
    show _ = ((if closes c e x then [(e, x)] else []) ++ closingsFrom c (estep c e x) a) ++ _
    rw [List.append_assoc]
    rfl

/-- The sum of the weights of the closed separators. -/
def cw (c : ℕ) (sg : ℤ) (e : ℕ) (w : List Bool) : W3 :=
  ((closingsFrom c e w).map (fun p => unitW (p.1 % 4) sg)).sum

lemma W3_zero : ((0, 0, 0) : W3) = 0 := rfl

lemma cw_cons (c : ℕ) (sg : ℤ) (e : ℕ) (b : Bool) (w : List Bool) :
    cw c sg e (b :: w) = (if closes c e b then unitW (e % 4) sg else (0, 0, 0)) + cw c sg (estep c e b) w := by
  unfold cw
  show ((((if closes c e b then [(e, b)] else []) ++ closingsFrom c (estep c e b) w)).map _).sum = _
  rw [List.map_append, List.sum_append]
  split_ifs <;> simp [W3_zero]

lemma cw_append (c : ℕ) (sg : ℤ) (e : ℕ) (a b : List Bool) :
    cw c sg e (a ++ b) = cw c sg e a + cw c sg (erunFrom c e a) b := by
  unfold cw
  rw [closingsFrom_append, List.map_append, List.sum_append]

lemma trackL_eq (c : ℕ) (sg : ℤ) (e : ℕ) (l : List Bool) :
    trackL c sg e l = (erunFrom c e l, cw c sg e l) := by
  induction l generalizing e with
  | nil => rfl
  | cons t l ih =>
    show ((trackL c sg (track c sg e t).1 l).1, (track c sg e t).2 + (trackL c sg (track c sg e t).1 l).2) = _
    rw [ih]
    refine Prod.ext rfl ?_
    show (track c sg e t).2 + cw c sg (estep c e t) l = cw c sg e (t :: l)
    rw [cw_cons]
    rfl

lemma prun_eq (c : ℕ) (w : List Bool) : ∀ (ph e1 e2 : ℕ),
    prun c (ph, e1, e2) w = (((trun ph w).1, erunFrom c e1 w, erunFrom c e2 (trun ph w).2),
      cw c (-1) e1 w + cw c 1 e2 (trun ph w).2) := by
  induction w with
  | nil => intro ph e1 e2; rfl
  | cons b w ih =>
    intro ph e1 e2
    have hp : pstep c (ph, e1, e2) b = (((tstep ph b).1, estep c e1 b, erunFrom c e2 (tstep ph b).2),
        (if closes c e1 b then unitW (e1 % 4) (-1) else (0, 0, 0)) + cw c 1 e2 (tstep ph b).2) := by
      unfold pstep; rw [trackL_eq]; rfl
    show ((prun c (pstep c (ph, e1, e2) b).1 w).1,
      (pstep c (ph, e1, e2) b).2 + (prun c (pstep c (ph, e1, e2) b).1 w).2) = _
    rw [hp]
    dsimp only
    rw [ih]
    have ht : trun ph (b :: w) = ((trun (tstep ph b).1 w).1, (tstep ph b).2 ++ (trun (tstep ph b).1 w).2) := rfl
    rw [ht]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [erunFrom_append]
      rfl
    · dsimp only
      rw [cw_cons, cw_append]
      abel

/-- The whole weight of one stream (the closed separators and the last run). -/
def fw (c : ℕ) (sg : ℤ) (v : List Bool) : W3 :=
  cw c sg 0 v + (if erunFrom c 0 v % 4 != 0 then unitW (erunFrom c 0 v % 4) sg else (0, 0, 0))

lemma closings_mod (c e : ℕ) (w : List Bool) : ∀ p ∈ closingsFrom c e w, 1 ≤ p.1 % 4 := by
  induction w generalizing e with
  | nil => intro p hp; simp [closingsFrom] at hp
  | cons b w ih =>
    intro p hp
    have hp' : p ∈ (if closes c e b then [(e, b)] else []) ++ closingsFrom c (estep c e b) w := hp
    rw [List.mem_append] at hp'
    rcases hp' with hp' | hp'
    · split_ifs at hp' with hc
      · rw [List.mem_singleton] at hp'
        subst hp'
        unfold closes at hc
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
        have hc1 := hc.1
        show 1 ≤ e % 4
        omega
      · simp at hp'
    · exact ih _ p hp'

/-- The list of values of separators (`runsAux`) is the list of lengths of the closing transitions followed by the last run. -/
lemma runs_eq (c : ℕ) (h3 : runsLe3 c = true) (v : List Bool) :
    runsAux none ((codeOf c).toL.outFrom (codeOf c).toL.start v) =
      ((closingsFrom c 0 v).map (fun p : ℕ × Bool => p.1 % 4) ++
        (if erunFrom c 0 v % 4 != 0 then [erunFrom c 0 v % 4] else [])).map val1 := by
  rw [runsAux_eq_pre, List.map_append, List.map_map]
  congr 1
  · induction v using List.reverseRecOn with
    | nil => rfl
    | append_singleton w b ih =>
      rw [pre1_snoc, closingsFrom_snoc, ih, List.map_append]
      split_ifs with hc
      · have hcl : curLen c w = erunFrom c 0 w % 4 := by
          rw [erun_mod]; have := curLen_le3 c h3 w; omega
        simp [hcl]
      · simp
  · have hm := erun_mod c v
    have hle := curLen_le3 c h3 v
    have hpos := pre_len_pos c v
    unfold curLen at hm hle
    cases hcur : (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start v)).2 with
    | none =>
      rw [hcur] at hm
      have hm' : erunFrom c 0 v % 4 = 0 := by simpa using hm
      simp [closeCur, hm']
    | some p =>
      obtain ⟨g, l⟩ := p
      cases g
      rw [hcur] at hm hle
      have hl := hpos () l hcur
      dsimp only at hm hle
      have hm' : erunFrom c 0 v % 4 = l := by omega
      have hl0 : l ≠ 0 := by omega
      simp [closeCur, hm', hl0, val1]

lemma sum_unitW (sg : ℤ) (K : List ℕ) (hK : ∀ l ∈ K, 1 ≤ l ∧ l ≤ 3) :
    (K.map (fun l => unitW l sg)).sum =
      (sg * (List.count (val1 1) (K.map val1) : ℤ), sg * (List.count (val1 2) (K.map val1) : ℤ),
        sg * (List.count (val1 3) (K.map val1) : ℤ)) := by
  induction K with
  | nil => ext <;> simp
  | cons l K ih =>
    have hl := hK l (by simp)
    rw [List.map_cons, List.sum_cons, ih (fun x hx => hK x (by simp [hx])), List.map_cons]
    have e1 : ∀ j, List.count (val1 j) (val1 l :: K.map val1) =
        List.count (val1 j) (K.map val1) + (if l = j then 1 else 0) := by
      intro j
      rw [List.count_cons]
      by_cases h : l = j
      · subst h; simp
      · have : (val1 l == val1 j) = false := by
          rw [beq_eq_false_iff_ne]
          intro h'
          exact h (congrArg RunVal.len h')
        rw [this]; simp [h]
    rw [e1 1, e1 2, e1 3]
    obtain ⟨hl1, hl3⟩ := hl
    interval_cases l <;> (ext <;> simp [unitW] <;> ring)

end UP3T

open UP3T in
/-- The weight of the product machine is the difference $c_\ell(Tm) - c_\ell(m)$ of the numbers of separators of lengths 1, 2, 3. -/
theorem ptotal_eq (c : ℕ) (h : runsLe3 c = true) (m : ℕ) (hm : 1 ≤ m) :
    ptotal c (Nat.bits m) =
      (((F (codeOf c).toL false (T m)).count (val1 1) : ℤ) - (F (codeOf c).toL false m).count (val1 1),
       ((F (codeOf c).toL false (T m)).count (val1 2) : ℤ) - (F (codeOf c).toL false m).count (val1 2),
       ((F (codeOf c).toL false (T m)).count (val1 3) : ℤ) - (F (codeOf c).toL false m).count (val1 3)) := by
  -- split into the two streams
  have hsplit : ptotal c (Nat.bits m) = fw c (-1) (Nat.bits m) + fw c 1 (Nat.bits (T m)) := by
    unfold ptotal pstart
    rw [prun_eq]
    unfold pfin
    rw [trackL_eq]
    dsimp only
    rw [← trun_bits m hm]
    unfold fw
    rw [cw_append, erunFrom_append]
    abel
  -- the weight of one stream is a count
  have hfw : ∀ (sg : ℤ) (v : List Bool), fw c sg v =
      (sg * (List.count (val1 1) (runsAux none ((codeOf c).toL.outFrom (codeOf c).toL.start v)) : ℤ),
       sg * (List.count (val1 2) (runsAux none ((codeOf c).toL.outFrom (codeOf c).toL.start v)) : ℤ),
       sg * (List.count (val1 3) (runsAux none ((codeOf c).toL.outFrom (codeOf c).toL.start v)) : ℤ)) := by
    intro sg v
    rw [runs_eq c h v, ← sum_unitW sg]
    · unfold fw cw
      rw [List.map_append, List.sum_append, List.map_map]
      refine congrArg₂ (· + ·) rfl ?_
      split_ifs <;> simp [W3_zero]
    · intro l hl
      rw [List.mem_append] at hl
      rcases hl with hl | hl
      · rw [List.mem_map] at hl
        obtain ⟨p, hp, rfl⟩ := hl
        exact ⟨closings_mod c 0 _ p hp, Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))⟩
      · split_ifs at hl with hne
        · rw [List.mem_singleton] at hl
          subst hl
          simp only [bne_iff_ne, ne_eq] at hne
          exact ⟨by omega, Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))⟩
        · simp at hl
  have hF : ∀ n, F (codeOf c).toL false n =
      ((runsAux none ((codeOf c).toL.outFrom (codeOf c).toL.start (Nat.bits n)) : List (RunVal Unit)) :
        Multiset (RunVal Unit)) := fun n => rfl
  rw [hsplit, hfw, hfw, hF, hF]
  simp only [Multiset.coe_count]
  ext <;> simp <;> ring

/-- Concatenation of words for the product machine (`prun` splits). -/
theorem prun_append (c : ℕ) (p : PSt) (a b : List Bool) :
    prun c p (a ++ b) = ((prun c (prun c p a).1 b).1, (prun c p a).2 + (prun c (prun c p a).1 b).2) := by
  induction a generalizing p with
  | nil =>
    show prun c p b = ((prun c p b).1, ((0, 0, 0) : W3) + (prun c p b).2)
    simp [show ((0, 0, 0) : W3) = 0 from rfl]
  | cons x a ih =>
    show ((prun c (pstep c p x).1 (a ++ b)).1, (pstep c p x).2 + (prun c (pstep c p x).1 (a ++ b)).2) =
      ((prun c (prun c (pstep c p x).1 a).1 b).1,
        ((pstep c p x).2 + (prun c (pstep c p x).1 a).2) + (prun c (prun c (pstep c p x).1 a).1 b).2)
    rw [ih, add_assoc]

end Collatz.Buchi.R3.Z01b
