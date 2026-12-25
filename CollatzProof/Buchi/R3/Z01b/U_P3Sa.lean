/-
An implementation of module `U_P3Sa`.
-/
import CollatzProof.Buchi.R3.Z01b.Defs
import CollatzProof.Buchi.R3.Z01b.U_EXP
import CollatzProof.Buchi.R3.Z01b.U_RUNS
import CollatzProof.Buchi.R3.Z01b.U_P3T
import CollatzProof.Buchi.R3.Z01.U_Runs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

/-! ## Module `U_P3Sa` -/

namespace UP3Sa

lemma runFrom_app {Q : Type u} {Γ : Type v} (M : LTrans Q Γ) (q : Q) (a b : List Bool) :
    M.runFrom q (a ++ b) = M.runFrom (M.runFrom q a) b := by
  induction a generalizing q with
  | nil => rfl
  | cons x a ih => exact ih (M.step q x)

/-- One step of the current run (a copy of an auxiliary lemma of module `U_EXP`). -/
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

lemma runFrom_val (c : ℕ) (q : Fin 3) (z : List Bool) :
    ((codeOf c).toL.runFrom q z).val = z.foldl (ndl c) q.val := by
  induction z generalizing q with
  | nil => rfl
  | cons b z ih => exact ih _

/-! ### Classification 1 -/

lemma maxLen_fold (c : ℕ) (l : List ℕ) (acc : ℕ) :
    acc ≤ l.foldl (fun acc e => if mem (ereach c) e then max acc (e % 4) else acc) acc ∧
    ∀ e ∈ l, mem (ereach c) e = true →
      e % 4 ≤ l.foldl (fun acc e => if mem (ereach c) e then max acc (e % 4) else acc) acc := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    by_cases hx : mem (ereach c) x = true
    · rw [if_pos hx]
      obtain ⟨h1, h2⟩ := ih (max acc (x % 4))
      refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
      rintro e (rfl | he) hm
      · exact le_trans (le_max_right _ _) h1
      · exact h2 e he hm
    · rw [if_neg hx]
      obtain ⟨h1, h2⟩ := ih acc
      refine ⟨h1, ?_⟩
      rintro e (rfl | he) hm
      · exact absurd hm hx
      · exact h2 e he hm

lemma le_maxLen (c e : ℕ) (he : e < 12) (hm : mem (ereach c) e = true) : e % 4 ≤ maxLen c := by
  unfold maxLen
  exact (maxLen_fold c (List.range 12) 0).2 e (List.mem_range.mpr he) hm

lemma mem_ereach_zero (c : ℕ) : mem (ereach c) 0 = true :=
  mem_iterU_of_mem _ _ _ _ (by decide)

lemma erun_lt (c : ℕ) (w : List Bool) : erunFrom c 0 w < 12 := by
  rw [erun_spec]
  have := ((codeOf c).toL.runFrom (codeOf c).toL.start w).isLt
  omega

lemma erun_mem (c : ℕ) (hcl : eclosed c (ereach c) = true) (w : List Bool) :
    mem (ereach c) (erunFrom c 0 w) = true :=
  erunFrom_mem_of_closed c (ereach c) 0 w hcl (by norm_num) (mem_ereach_zero c)

lemma runsAux_none_of_all (w : List (Option Unit)) (h : ∀ x ∈ w, x = none) :
    runsAux none w = [] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx : x = none := h x (by simp)
    subst hx
    exact ih (fun y hy => h y (by simp [hy]))

lemma out_none (c : ℕ) (hcl : eclosed c (ereach c) = true) (hL : maxLen c = 0) (w : List Bool) :
    ∀ x ∈ (codeOf c).toL.outFrom (codeOf c).toL.start w, x = none := by
  induction w using List.reverseRecOn with
  | nil => simp [LTrans.outFrom]
  | append_singleton w b ih =>
    rw [Z01.outFrom_append]
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · have hout : (codeOf c).toL.outFrom ((codeOf c).toL.runFrom (codeOf c).toL.start w) [b] =
          [if nol c ((codeOf c).toL.runFrom (codeOf c).toL.start w).val b then some () else none] := rfl
      rw [hout, List.mem_singleton] at hx
      subst hx
      by_cases hn : nol c ((codeOf c).toL.runFrom (codeOf c).toL.start w).val b = true
      · exfalso
        have h1 := curLen_snoc c w b
        rw [if_pos hn] at h1
        have h2 := erun_spec c (w ++ [b])
        have h3 := le_maxLen c _ (erun_lt c (w ++ [b])) (erun_mem c hcl (w ++ [b]))
        rw [hL] at h3
        omega
      · rw [if_neg hn]

/-! ### Classification 0 -/

lemma iterU_gimg_reach (c k S s' : ℕ) (h : mem (iterU (gimg c) k S) s' = true) :
    ∃ s z, mem S s = true ∧ allG c s z = true ∧ z.foldl (ndl c) s = s' := by
  induction k generalizing S with
  | zero => exact ⟨s', [], h, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨s₀, z, hm, hz, hw⟩ := ih (S ||| gimg c S) h
    rw [mem_or, Bool.or_eq_true] at hm
    rcases hm with hm | hm
    · exact ⟨s₀, z, hm, hz, hw⟩
    · obtain ⟨t, b, -, hmt, hn, hst⟩ := (gimg_spec c S s₀).mp hm
      refine ⟨t, b :: z, hmt, ?_, ?_⟩
      · show (nol c t b && allG c (ndl c t b) z) = true
        rw [hn, hst, hz]; rfl
      · show z.foldl (ndl c) (ndl c t b) = s'
        rw [hst]; exact hw

lemma curLen_allG (c : ℕ) (z : List Bool) : ∀ (w : List Bool),
    allG c ((codeOf c).toL.runFrom (codeOf c).toL.start w).val z = true →
    curLen c (w ++ z) = curLen c w + z.length := by
  induction z with
  | nil => intro w _; simp
  | cons b z ih =>
    intro w h
    have h' : (nol c ((codeOf c).toL.runFrom (codeOf c).toL.start w).val b &&
        allG c (ndl c ((codeOf c).toL.runFrom (codeOf c).toL.start w).val b) z) = true := h
    rw [Bool.and_eq_true] at h'
    have e1 : w ++ b :: z = (w ++ [b]) ++ z := by simp
    have hrun : ((codeOf c).toL.runFrom (codeOf c).toL.start (w ++ [b])).val =
        ndl c ((codeOf c).toL.runFrom (codeOf c).toL.start w).val b := by
      rw [runFrom_app]; rfl
    rw [e1, ih (w ++ [b]) (by rw [hrun]; exact h'.2), curLen_snoc, if_pos h'.1]
    simp only [List.length_cons]
    omega

/-- The word going around a cycle `k` times. -/
def pump (u z : List Bool) : ℕ → List Bool
  | 0 => u
  | k + 1 => pump u z k ++ z

lemma pump_spec (c : ℕ) (u z : List Bool) (s : ℕ)
    (hu : ((codeOf c).toL.runFrom (codeOf c).toL.start u).val = s)
    (hG : allG c s z = true) (hE : z.foldl (ndl c) s = s) (hz : z ≠ []) :
    ∀ k, ((codeOf c).toL.runFrom (codeOf c).toL.start (pump u z k)).val = s ∧
      k ≤ curLen c (pump u z k) := by
  intro k
  induction k with
  | zero => exact ⟨hu, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hlen : 1 ≤ z.length := by
      rcases z with _ | ⟨x, z⟩
      · exact absurd rfl hz
      · simp
    refine ⟨?_, ?_⟩
    · show ((codeOf c).toL.runFrom (codeOf c).toL.start (pump u z k ++ z)).val = s
      rw [runFrom_app, runFrom_val, h1, hE]
    · show k + 1 ≤ curLen c (pump u z k ++ z)
      rw [curLen_allG c z (pump u z k) (by rw [h1]; exact hG)]
      omega

/-! ### Auxiliary lemmas for classification 2 -/

lemma mem_zero' (e : ℕ) : mem 0 e = false := by simp [mem]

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

/-- One step of the list of closed separators. -/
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

/-- The length of the value of a closed separator is the length of the current run of some prefix. -/
lemma pre1_curLen (c : ℕ) (w : List Bool) :
    ∀ x ∈ (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start w)).1, ∃ u, curLen c u = x.len := by
  induction w using List.reverseRecOn with
  | nil => intro x hx; simp [LTrans.outFrom, runsPre] at hx
  | append_singleton w b ih =>
    intro x hx
    rw [pre1_snoc, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · split_ifs at hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨w, rfl⟩
      · simp at hx

lemma runs_curLen (c : ℕ) (w : List Bool) :
    ∀ x ∈ runsAux none ((codeOf c).toL.outFrom (codeOf c).toL.start w), ∃ u, curLen c u = x.len := by
  intro x hx
  rw [runsAux_eq_pre, List.mem_append] at hx
  rcases hx with hx | hx
  · exact pre1_curLen c w x hx
  · cases hcur : (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start w)).2 with
    | none => rw [hcur] at hx; simp [closeCur] at hx
    | some p =>
      obtain ⟨g, l⟩ := p
      rw [hcur] at hx
      simp only [closeCur, List.mem_singleton] at hx
      subst hx
      refine ⟨w, ?_⟩
      unfold curLen
      rw [hcur]
      rfl

/-- An invariant of the fold (the first component of `cycInfo`). -/
lemma foldl_mem_inv {α : Type} (f : ℕ × Bool → α → ℕ × Bool) (P : α → Prop) (L : ℕ)
    (hf : ∀ acc a, mem (f acc a).1 L = true → mem acc.1 L = true ∨ P a) :
    ∀ (l : List α) (acc : ℕ × Bool), mem (l.foldl f acc).1 L = true → mem acc.1 L = true ∨ ∃ a ∈ l, P a := by
  intro l
  induction l with
  | nil => intro acc h; exact Or.inl h
  | cons a l ih =>
    intro acc h
    rcases ih (f acc a) h with h1 | ⟨a', ha', hp⟩
    · rcases hf acc a h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨a, by simp, h2⟩
    · exact Or.inr ⟨a', by simp [ha'], hp⟩

lemma cyc_mem (c L : ℕ) (h : mem (cycInfo c).1 L = true) :
    ∃ e, mem (ereach c) e = true ∧ ∃ b, closes c e b = true ∧ mem (efrom c (estep c e b)) e = true ∧ e % 4 = L := by
  unfold cycInfo at h
  have H := foldl_mem_inv _ (fun e => mem (ereach c) e = true ∧ ∃ b, closes c e b = true ∧
      mem (efrom c (estep c e b)) e = true ∧ e % 4 = L) L (fun acc e h1 => by
        try dsimp only at h1
        split_ifs at h1 with he
        · have H2 := foldl_mem_inv _ (fun b => closes c e b = true ∧ mem (efrom c (estep c e b)) e = true ∧
              e % 4 = L) L (fun acc2 b h2 => by
                try dsimp only at h2
                split_ifs at h2 with hcb hm
                · try dsimp only at h2
                  rw [mem_or, Bool.or_eq_true, mem_one_shift] at h2
                  rcases h2 with h2 | h2
                  · exact Or.inl h2
                  · exact Or.inr ⟨hcb, hm, by simpa using h2⟩
                · exact Or.inl h2
                · exact Or.inl h2) _ _ h1
          rcases H2 with h2 | ⟨b, -, hb⟩
          · exact Or.inl h2
          · exact Or.inr ⟨he, b, hb⟩
        · exact Or.inl h1) _ _ h
  rcases H with h0 | ⟨e, -, he⟩
  · rw [mem_zero'] at h0; exact absurd h0 (by decide)
  · exact ⟨e, he⟩

/-! ### Auxiliary lemmas for classification 3 -/

lemma foldl_good {α : Type} (f : ℕ × Bool → α → ℕ × Bool) (R : α → Prop)
    (hf : ∀ acc a, (f acc a).1 = 0 → (f acc a).2 = true → (acc.1 = 0 ∧ acc.2 = true) ∧ R a) :
    ∀ (l : List α) (acc : ℕ × Bool), (l.foldl f acc).1 = 0 → (l.foldl f acc).2 = true →
      (acc.1 = 0 ∧ acc.2 = true) ∧ ∀ a ∈ l, R a := by
  intro l
  induction l with
  | nil => intro acc h1 h2; exact ⟨⟨h1, h2⟩, by simp⟩
  | cons a l ih =>
    intro acc h1 h2
    obtain ⟨⟨h3, h4⟩, h5⟩ := ih (f acc a) h1 h2
    obtain ⟨h6, h7⟩ := hf acc a h3 h4
    refine ⟨h6, ?_⟩
    intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact h7
    · exact h5 a' ha'

lemma cyc_good (c : ℕ) (h1 : (cycInfo c).1 = 0) (h2 : (cycInfo c).2 = true) :
    ∀ e, e < 12 → mem (ereach c) e = true → ∀ b, closes c e b = true →
      mem (efrom c (estep c e b)) e = false ∧ eclosed c (efrom c (estep c e b)) = true := by
  unfold cycInfo at h1 h2
  have H := foldl_good _ (fun e => mem (ereach c) e = true → ∀ b, closes c e b = true →
      mem (efrom c (estep c e b)) e = false ∧ eclosed c (efrom c (estep c e b)) = true) (fun acc e g1 g2 => by
        try dsimp only at g1 g2
        split_ifs at g1 g2 with he
        · have H2 := foldl_good _ (fun b => closes c e b = true →
              mem (efrom c (estep c e b)) e = false ∧ eclosed c (efrom c (estep c e b)) = true)
              (fun acc2 b k1 k2 => by
                try dsimp only at k1 k2
                split_ifs at k1 k2 with hcb hm
                · exfalso
                  have k1' : (acc2.1 ||| 1 <<< (e % 4)) = 0 := k1
                  have k3 := mem_or acc2.1 (1 <<< (e % 4)) (e % 4)
                  rw [k1', mem_zero', mem_one_shift] at k3
                  simp at k3
                · have k2' : (acc2.2 && eclosed c (efrom c (estep c e b))) = true := k2
                  rw [Bool.and_eq_true] at k2'
                  exact ⟨⟨k1, k2'.1⟩, fun _ => ⟨by simpa using hm, k2'.2⟩⟩
                · exact ⟨⟨k1, k2⟩, fun h => absurd h hcb⟩) _ _ g1 g2
          obtain ⟨hacc, hb⟩ := H2
          exact ⟨hacc, fun _ b hcb => hb b (by cases b <;> simp) hcb⟩
        · exact ⟨⟨g1, g2⟩, fun h => absurd h he⟩) _ _ h1 h2
  intro e he hre b hcb
  exact H.2 e (List.mem_range.mpr he) hre b hcb

/-- The list of closing transitions on a word (expanded states and digits). -/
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

lemma pre1_length (c : ℕ) (w : List Bool) :
    (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start w)).1.length = (closingsFrom c 0 w).length := by
  induction w using List.reverseRecOn with
  | nil => simp [LTrans.outFrom, runsPre, closingsFrom]
  | append_singleton w b ih =>
    rw [pre1_snoc, closingsFrom_snoc, List.length_append, List.length_append, ih]
    split_ifs <;> simp

lemma closings_inv (c : ℕ) (hcl : eclosed c (ereach c) = true)
    (hgood : ∀ e, e < 12 → mem (ereach c) e = true → ∀ b, closes c e b = true →
      mem (efrom c (estep c e b)) e = false ∧ eclosed c (efrom c (estep c e b)) = true) (w : List Bool) :
    (closingsFrom c 0 w).Nodup ∧ ∀ p ∈ closingsFrom c 0 w, p.1 < 12 ∧
      mem (efrom c (estep c p.1 p.2)) (erunFrom c 0 w) = true ∧ mem (ereach c) p.1 = true ∧
        closes c p.1 p.2 = true := by
  induction w using List.reverseRecOn with
  | nil => simp [closingsFrom]
  | append_singleton w b ih =>
    obtain ⟨hnd, hall⟩ := ih
    rw [closingsFrom_snoc]
    have hlt := erun_lt c w
    have hre := erun_mem c hcl w
    have hold : ∀ p ∈ closingsFrom c 0 w, mem (efrom c (estep c p.1 p.2)) (erunFrom c 0 (w ++ [b])) = true := by
      intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := hall p hp
      rw [erunFrom_append]
      have hcl2 := (hgood p.1 h1 h3 p.2 h4).2
      have h5 := (eclosed_spec c _).mp hcl2 _ hlt h2
      cases b
      · exact h5.1
      · exact h5.2
    by_cases hc : closes c (erunFrom c 0 w) b = true
    · rw [if_pos hc]
      have hg := hgood _ hlt hre b hc
      refine ⟨?_, ?_⟩
      · refine hnd.append (List.nodup_singleton _) ?_
        intro p hp hq
        rw [List.mem_singleton] at hq
        subst hq
        have h5 : mem (efrom c (estep c (erunFrom c 0 w) b)) (erunFrom c 0 w) = true := (hall _ hp).2.1
        rw [hg.1] at h5
        exact absurd h5 (by decide)
      · intro p hp
        rw [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · obtain ⟨h1, -, h3, h4⟩ := hall p hp
          exact ⟨h1, hold p hp, h3, h4⟩
        · refine ⟨hlt, ?_, hre, hc⟩
          rw [erunFrom_append]
          show mem (efrom c (estep c (erunFrom c 0 w) b)) (estep c (erunFrom c 0 w) b) = true
          exact mem_iterU_of_mem (eimg c) 12 (1 <<< estep c (erunFrom c 0 w) b) _ (by rw [mem_one_shift]; simp)
    · rw [if_neg hc, List.append_nil]
      refine ⟨hnd, ?_⟩
      intro p hp
      obtain ⟨h1, -, h3, h4⟩ := hall p hp
      exact ⟨h1, hold p hp, h3, h4⟩

lemma closings_length_le (c : ℕ) (hcl : eclosed c (ereach c) = true)
    (hgood : ∀ e, e < 12 → mem (ereach c) e = true → ∀ b, closes c e b = true →
      mem (efrom c (estep c e b)) e = false ∧ eclosed c (efrom c (estep c e b)) = true) (w : List Bool) :
    (closingsFrom c 0 w).length ≤ 24 := by
  obtain ⟨hnd, hall⟩ := closings_inv c hcl hgood w
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : (closingsFrom c 0 w).toFinset ⊆ Finset.range 12 ×ˢ (Finset.univ : Finset Bool) := by
    intro p hp
    rw [List.mem_toFinset] at hp
    rw [Finset.mem_product, Finset.mem_range]
    exact ⟨(hall p hp).1, Finset.mem_univ _⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool] at h1
  omega

end UP3Sa

open UP3Sa in
theorem classify_0 (c : ℕ) (h : classify c = 0) : ¬ RunsBounded (codeOf c).toL := by
  have hu : runsUnb c = true := by
    unfold classify at h
    dsimp only at h
    split_ifs at h with h0 <;> simp_all
  unfold runsUnb at hu
  rw [List.any_eq_true] at hu
  obtain ⟨s, -, hsu⟩ := hu
  rw [Bool.and_eq_true] at hsu
  obtain ⟨hreach, hcyc⟩ := hsu
  have hS1 : ∀ t, mem 1 t = true → t < 3 := by
    intro t ht
    have h1 : mem (1 <<< 0) t = true := ht
    rw [mem_one_shift] at h1
    simp at h1
    omega
  obtain ⟨s0, u, hs0, hu⟩ := iterU_simg_reach c 3 1 s hS1 hreach
  have hs0' : s0 = (codeOf c).toL.start := by
    apply Fin.ext
    have h1 : mem (1 <<< 0) s0.val = true := hs0
    rw [mem_one_shift] at h1
    simp at h1
    show s0.val = 0
    omega
  rw [hs0'] at hu
  obtain ⟨s1, z, hm1, hz, hz'⟩ := iterU_gimg_reach c 3 (gimg c (1 <<< s)) s hcyc
  obtain ⟨t, b, -, hmt, hn, hts⟩ := (gimg_spec c (1 <<< s) s1).mp hm1
  rw [mem_one_shift] at hmt
  have hts' : t = s := by simp at hmt; omega
  rw [hts'] at hn hts
  have hcycG : allG c s (b :: z) = true := by
    show (nol c s b && allG c (ndl c s b) z) = true
    rw [hn, hts, hz]; rfl
  have hcycE : (b :: z).foldl (ndl c) s = s := by
    show z.foldl (ndl c) (ndl c s b) = s
    rw [hts]; exact hz'
  rintro ⟨L, hL⟩
  obtain ⟨-, hk⟩ := pump_spec c u (b :: z) s hu hcycG hcycE (by simp) (L + 1)
  generalize pump u (b :: z) (L + 1) = w at hk
  cases hcur : (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start w)).2 with
  | none =>
    have h0 : curLen c w = 0 := by unfold curLen; rw [hcur]
    omega
  | some p =>
    obtain ⟨g, l⟩ := p
    have hl : curLen c w = l := by unfold curLen; rw [hcur]
    have h1 := pre_cur_le (codeOf c).toL w g l hcur
    have h2 := hL (numOf (w ++ [true]))
    omega

open UP3Sa in
theorem classify_1 (c : ℕ) (h : classify c = 1) : NoVals (codeOf c).toL := by
  have hcl : eclosed c (ereach c) = true ∧ maxLen c = 0 := by
    unfold classify at h
    dsimp only at h
    split_ifs at h with h0 h5 hL <;> simp_all
  intro n
  have hw : wordOf false n = Nat.bits n := rfl
  have hr := runsAux_none_of_all _ (out_none c hcl.1 hcl.2 (Nat.bits n))
  unfold F outWord runs
  rw [hw, hr]
  rfl

theorem allBdd_of_noVals {Q : Type u} {Γ : Type v} [DecidableEq Γ] (M : LTrans Q Γ) (h : NoVals M) :
    AllBdd M := fun v => ⟨0, fun n => by rw [h n]; simp⟩

open UP3Sa in
theorem classify_2 (c : ℕ) (h : classify c = 2) : ¬ @MaxBdd _ _ _ (lenPre Unit) (codeOf c).toL := by
  have hcond : runsLe3 c = true ∧ eclosed c (ereach c) = true ∧ mem (cycInfo c).1 (maxLen c) = true := by
    unfold classify at h
    dsimp only at h
    split_ifs at h with h0 h5 hL hm <;> simp_all
  obtain ⟨h3, hcl, hm⟩ := hcond
  obtain ⟨e, he, b, hcb, hef, hmod⟩ := cyc_mem c (maxLen c) hm
  -- the word reaching the state and the word returning to it
  obtain ⟨e0, u, hu0, hu⟩ := iterU_eimg_reach c 12 1 e he
  have he0 : e0 = 0 := by
    have h1 : mem (1 <<< 0) e0 = true := hu0
    rw [mem_one_shift] at h1; simp at h1; omega
  rw [he0] at hu
  obtain ⟨e1, r, hr0, hr⟩ := iterU_eimg_reach c 12 (1 <<< estep c e b) e hef
  have he1 : e1 = estep c e b := by
    rw [mem_one_shift] at hr0; simp at hr0; omega
  rw [he1] at hr
  -- going around the cycle k times closes at least k separators of length maxLen
  have key : ∀ k, erunFrom c 0 (pump u (b :: r) k) = e ∧
      k ≤ List.count (val1 (maxLen c))
        (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start (pump u (b :: r) k))).1 := by
    intro k
    induction k with
    | zero => exact ⟨hu, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hw : pump u (b :: r) (k + 1) = (pump u (b :: r) k ++ [b]) ++ r := by
        show pump u (b :: r) k ++ (b :: r) = _
        simp
      have hcl' : closes c (erunFrom c 0 (pump u (b :: r) k)) b = true := by rw [h1]; exact hcb
      have hlen : curLen c (pump u (b :: r) k) = maxLen c := by
        have m1 := erun_mod c (pump u (b :: r) k)
        have m2 := curLen_le3 c h3 (pump u (b :: r) k)
        rw [h1, hmod] at m1
        omega
      refine ⟨?_, ?_⟩
      · rw [hw, erunFrom_append, erunFrom_append, h1]
        exact hr
      · rw [hw, Z01.outFrom_append, runsPre_append]
        dsimp only
        rw [pre1_snoc, if_pos hcl', hlen, List.count_append, List.count_append, List.count_singleton_self]
        omega
  intro hMB
  have hv : val1 (maxLen c) ∈ Vals (codeOf c).toL := by
    obtain ⟨-, hk⟩ := key 1
    show ∃ n, val1 (maxLen c) ∈ F (codeOf c).toL false n
    refine ⟨numOf (pump u (b :: r) 1 ++ [true]), ?_⟩
    have h1 := pre_count_le (codeOf c).toL (pump u (b :: r) 1) (val1 (maxLen c))
    rw [Multiset.coe_count] at h1
    exact Multiset.count_pos.mp (by omega)
  have hcb2 := hMB (val1 (maxLen c)) hv (by
    intro w hw hlt
    change (val1 (maxLen c)).len < w.len at hlt
    obtain ⟨n, hn⟩ := hw
    have hx : w ∈ runsAux none ((codeOf c).toL.outFrom (codeOf c).toL.start (wordOf false n)) := by
      unfold F outWord runs at hn
      exact Multiset.mem_coe.mp hn
    obtain ⟨u', hu'⟩ := runs_curLen c _ w hx
    have m1 := erun_mod c u'
    have m2 := curLen_le3 c h3 u'
    have m3 := le_maxLen c _ (erun_lt c u') (erun_mem c hcl u')
    have m4 : (val1 (maxLen c)).len = maxLen c := rfl
    omega)
  obtain ⟨B, hB⟩ := hcb2
  obtain ⟨-, hk⟩ := key (B + 1)
  have h1 := pre_count_le (codeOf c).toL (pump u (b :: r) (B + 1)) (val1 (maxLen c))
  rw [Multiset.coe_count] at h1
  have h2 := hB (numOf (pump u (b :: r) (B + 1) ++ [true]))
  omega

open UP3Sa in
theorem classify_3 (c : ℕ) (h : classify c = 3) : AllBdd (codeOf c).toL := by
  have hcond : eclosed c (ereach c) = true ∧ (cycInfo c).1 = 0 ∧ (cycInfo c).2 = true := by
    unfold classify at h
    dsimp only at h
    split_ifs at h with h0 h5 hL hm hp hq <;> simp_all
  obtain ⟨hcl, hp1, hp2⟩ := hcond
  have hgood := cyc_good c hp1 hp2
  intro v
  refine ⟨25, fun n => ?_⟩
  have hx : F (codeOf c).toL false n =
      ((runsAux none ((codeOf c).toL.outFrom (codeOf c).toL.start (wordOf false n)) : List (RunVal Unit)) :
        Multiset (RunVal Unit)) := rfl
  rw [hx, Multiset.coe_count, runsAux_eq_pre, List.count_append]
  have h1 : List.count v (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start (wordOf false n))).1 ≤
      (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start (wordOf false n))).1.length :=
    List.count_le_length
  have h2 : List.count v (closeCur (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start (wordOf false n))).2) ≤ 1 := by
    cases (runsPre none ((codeOf c).toL.outFrom (codeOf c).toL.start (wordOf false n))).2 with
    | none => simp [closeCur]
    | some p =>
      obtain ⟨g, l⟩ := p
      simp only [closeCur]
      exact le_trans List.count_le_length (by simp)
  have h3 := pre1_length c (wordOf false n)
  have h4 := closings_length_le c hcl hgood (wordOf false n)
  omega

end Collatz.Buchi.R3.Z01b
