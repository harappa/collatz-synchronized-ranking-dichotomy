/-
Semantic lemmas (namespace `Sem`) for the proofs of the three statements of theorem `Z01b.pw3_*` (`Z01b.pw3_counts_stmt`, `Z01b.pw3_stage_shape_stmt`,
`Z01b.pw3_split_stmt`): closing transitions on a cycle, and the boundedness or unboundedness of the number of values of that length
(`unbdd_of_cyc`, `bdd_of_noCyc`); the values and the stage shape of the codes of class 4 with `maxLen = 2`, `cycInfo = (2, true)`
(`shape_of_code`); the inverse of the code index (`encode_lt`, `codeOf_encode`); the embedding `extC` of codes with 1 or 2 states into codes with 3 states
(it does not change $F$: `extC_F`), and the check `P1` of the index form of the embedded codes.
Written proof: the opening sentence of theorem `Z01b.pw3_*` and its parenthetical remark, and the pointwise checks.
Not generated (written by hand).
-/
import CollatzProof.Buchi.R3.Z01b.U_PW3

set_option autoImplicit false
set_option Elab.async false

namespace Collatz.Buchi.R3.F48a

open Collatz.Buchi Collatz.Buchi.R3.Z01 Collatz.Buchi.R3.Z01b

namespace Sem

/-! ## General lemmas -/

lemma val1_inj : Function.Injective val1 := by
  intro a b h
  exact (Prod.mk.inj h).2

/-- $F$ written by the sequence of closed transitions and the last run (a reformulation of `runs_eq`). -/
lemma F_eq (c : ℕ) (h3 : runsLe3 c = true) (n : ℕ) :
    F (codeOf c).toL false n =
      (((((UP3T.closingsFrom c 0 (Nat.bits n)).map (fun p : ℕ × Bool => p.1 % 4) ++
        (if (erunFrom c 0 (Nat.bits n) % 4 != 0) = true then [erunFrom c 0 (Nat.bits n) % 4] else [])).map val1 :
          List (RunVal Unit))) : Multiset (RunVal Unit)) := by
  unfold F outWord runs
  rw [show wordOf false n = Nat.bits n from rfl, UP3T.runs_eq c h3]

lemma count_F (c : ℕ) (h3 : runsLe3 c = true) (n l : ℕ) :
    (F (codeOf c).toL false n).count (val1 l) =
      List.count l (((UP3T.closingsFrom c 0 (Nat.bits n)).map (fun p : ℕ × Bool => p.1 % 4) ++
        (if (erunFrom c 0 (Nat.bits n) % 4 != 0) = true then [erunFrom c 0 (Nat.bits n) % 4] else []))) := by
  rw [F_eq c h3, Multiset.coe_count, List.count_map_of_injective _ _ val1_inj]

lemma mem_ereach_zero (c : ℕ) : mem (ereach c) 0 = true :=
  mem_iterU_of_mem _ _ _ _ (by decide)

/-- The state of a closed transition is reachable by some word. -/
lemma closings_reach (c : ℕ) (w : List Bool) :
    ∀ p ∈ UP3T.closingsFrom c 0 w, ∃ u, erunFrom c 0 u = p.1 ∧ closes c p.1 p.2 = true := by
  induction w using List.reverseRecOn with
  | nil => intro p hp; simp [UP3T.closingsFrom] at hp
  | append_singleton w b ih =>
    intro p hp
    rw [UP3T.closingsFrom_snoc, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ih p hp
    · split_ifs at hp with hc
      · rw [List.mem_singleton] at hp
        subst hp
        exact ⟨w, rfl, hc⟩
      · simp at hp

/-! ## If there is a closing transition on a cycle, the number of values of that length is unbounded (a generalization of the proof for class 2) -/

theorem unbdd_of_cyc (c l : ℕ) (h3 : runsLe3 c = true) (hm : mem (cycInfo c).1 l = true) :
    ¬ CountBdd (codeOf c).toL (val1 l) := by
  obtain ⟨e, he, b, hcb, hef, hmod⟩ := UP3Sa.cyc_mem c l hm
  obtain ⟨e0, u, hu0, hu⟩ := iterU_eimg_reach c 12 1 e he
  have he0 : e0 = 0 := by
    have h1 : mem (1 <<< 0) e0 = true := hu0
    rw [mem_one_shift] at h1; simp at h1; omega
  rw [he0] at hu
  obtain ⟨e1, r, hr0, hr⟩ := iterU_eimg_reach c 12 (1 <<< estep c e b) e hef
  have he1 : e1 = estep c e b := by
    rw [mem_one_shift] at hr0; simp at hr0; omega
  rw [he1] at hr
  have hy : erunFrom c e (b :: r) = e := hr
  have hcy : 1 ≤ List.count (e, b) (UP3T.closingsFrom c e (b :: r)) := by
    have : UP3T.closingsFrom c e (b :: r) =
        (if closes c e b then [(e, b)] else []) ++ UP3T.closingsFrom c (estep c e b) r := rfl
    rw [this, if_pos hcb, List.count_append]
    simp
  have key : ∀ k, erunFrom c 0 (UP3Sa.pump u (b :: r) k) = e ∧
      k ≤ List.count (e, b) (UP3T.closingsFrom c 0 (UP3Sa.pump u (b :: r) k)) := by
    intro k
    induction k with
    | zero => exact ⟨hu, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hw : UP3Sa.pump u (b :: r) (k + 1) = UP3Sa.pump u (b :: r) k ++ (b :: r) := rfl
      rw [hw, erunFrom_append, UP3T.closingsFrom_append, h1, hy, List.count_append]
      exact ⟨rfl, by omega⟩
  rintro ⟨B, hB⟩
  obtain ⟨-, hk⟩ := key (B + 1)
  set w := UP3Sa.pump u (b :: r) (B + 1)
  have hbits : Nat.bits (numOf (w ++ [true])) = w ++ [true] := bits_numOf _ (by simp)
  have hle := hB (numOf (w ++ [true]))
  rw [count_F c h3, hbits, UP3T.closingsFrom_append, List.map_append, List.append_assoc,
    List.count_append] at hle
  have h1 := @List.count_le_count_map (ℕ × Bool) _ _ ℕ _ _ (UP3T.closingsFrom c 0 w)
    (fun p : ℕ × Bool => p.1 % 4) (e, b)
  simp only at h1
  rw [hmod] at h1
  omega

/-! ## If there is no closing transition of length `l` on a cycle, the number of values of that length is bounded -/

lemma foldl_inv {α : Type} (f : ℕ × Bool → α → ℕ × Bool) (G : ℕ × Bool → Prop) (R : α → Prop)
    (hf : ∀ acc a, G (f acc a) → G acc ∧ R a) :
    ∀ (l : List α) (acc : ℕ × Bool), G (l.foldl f acc) → G acc ∧ ∀ a ∈ l, R a := by
  intro l
  induction l with
  | nil => intro acc h; exact ⟨h, by simp⟩
  | cons a l ih =>
    intro acc h
    obtain ⟨h1, h2⟩ := ih (f acc a) h
    obtain ⟨h3, h4⟩ := hf acc a h1
    refine ⟨h3, ?_⟩
    intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact h4
    · exact h2 a' ha'

lemma cyc_good_l (c l : ℕ) (h2 : (cycInfo c).2 = true) (hl : mem (cycInfo c).1 l = false) :
    ∀ e, e < 12 → mem (ereach c) e = true → ∀ b, closes c e b = true → e % 4 = l →
      mem (efrom c (estep c e b)) e = false ∧ eclosed c (efrom c (estep c e b)) = true := by
  unfold cycInfo at h2 hl
  have H := foldl_inv _ (fun acc : ℕ × Bool => mem acc.1 l = false ∧ acc.2 = true)
      (fun e => mem (ereach c) e = true → ∀ b, closes c e b = true → e % 4 = l →
        mem (efrom c (estep c e b)) e = false ∧ eclosed c (efrom c (estep c e b)) = true)
      (fun acc e g => by
        obtain ⟨g1, g2⟩ := g
        try dsimp only at g1 g2
        split_ifs at g1 g2 with he
        · have H2 := foldl_inv _ (fun acc : ℕ × Bool => mem acc.1 l = false ∧ acc.2 = true)
              (fun b => closes c e b = true → e % 4 = l →
                mem (efrom c (estep c e b)) e = false ∧ eclosed c (efrom c (estep c e b)) = true)
              (fun acc2 b k => by
                obtain ⟨k1, k2⟩ := k
                try dsimp only at k1 k2
                split_ifs at k1 k2 with hcb hm
                · have k1' : mem (acc2.1 ||| 1 <<< (e % 4)) l = false := k1
                  rw [mem_or, Bool.or_eq_false_iff, mem_one_shift] at k1'
                  refine ⟨⟨k1'.1, k2⟩, fun _ hel => ?_⟩
                  exfalso
                  have := k1'.2
                  rw [hel] at this
                  simp at this
                · have k2' : (acc2.2 && eclosed c (efrom c (estep c e b))) = true := k2
                  rw [Bool.and_eq_true] at k2'
                  exact ⟨⟨k1, k2'.1⟩, fun _ _ => ⟨by simpa using hm, k2'.2⟩⟩
                · exact ⟨⟨k1, k2⟩, fun h => absurd h hcb⟩) _ _ ⟨g1, g2⟩
          obtain ⟨hacc, hb⟩ := H2
          exact ⟨hacc, fun _ b hcb hel => hb b (by cases b <;> simp) hcb hel⟩
        · exact ⟨⟨g1, g2⟩, fun h => absurd h he⟩) _ _ ⟨hl, h2⟩
  intro e he hre b hcb hel
  exact H.2 e (List.mem_range.mpr he) hre b hcb hel

lemma closings_inv_l (c l : ℕ) (hcl : eclosed c (ereach c) = true)
    (hgood : ∀ e, e < 12 → mem (ereach c) e = true → ∀ b, closes c e b = true → e % 4 = l →
      mem (efrom c (estep c e b)) e = false ∧ eclosed c (efrom c (estep c e b)) = true) (w : List Bool) :
    ((UP3T.closingsFrom c 0 w).filter (fun p : ℕ × Bool => p.1 % 4 == l)).Nodup ∧
      ∀ p ∈ (UP3T.closingsFrom c 0 w).filter (fun p : ℕ × Bool => p.1 % 4 == l), p.1 < 12 ∧
        mem (efrom c (estep c p.1 p.2)) (erunFrom c 0 w) = true ∧ mem (ereach c) p.1 = true ∧
          closes c p.1 p.2 = true ∧ p.1 % 4 = l := by
  induction w using List.reverseRecOn with
  | nil => simp [UP3T.closingsFrom]
  | append_singleton w b ih =>
    obtain ⟨hnd, hall⟩ := ih
    rw [UP3T.closingsFrom_snoc, List.filter_append]
    have hlt := UP3Sa.erun_lt c w
    have hre := UP3Sa.erun_mem c hcl w
    have hold : ∀ p ∈ (UP3T.closingsFrom c 0 w).filter (fun p : ℕ × Bool => p.1 % 4 == l),
        mem (efrom c (estep c p.1 p.2)) (erunFrom c 0 (w ++ [b])) = true := by
      intro p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hall p hp
      rw [erunFrom_append]
      have hcl2 := (hgood p.1 h1 h3 p.2 h4 h5).2
      have h6 := (eclosed_spec c _).mp hcl2 _ hlt h2
      cases b
      · exact h6.1
      · exact h6.2
    by_cases hc : closes c (erunFrom c 0 w) b = true ∧ erunFrom c 0 w % 4 = l
    · rw [if_pos hc.1]
      have hfl : [(erunFrom c 0 w, b)].filter (fun p : ℕ × Bool => p.1 % 4 == l) = [(erunFrom c 0 w, b)] := by
        simp [hc.2]
      rw [hfl]
      have hg := hgood _ hlt hre b hc.1 hc.2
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
        · obtain ⟨h1, -, h3, h4, h5⟩ := hall p hp
          exact ⟨h1, hold p hp, h3, h4, h5⟩
        · refine ⟨hlt, ?_, hre, hc.1, hc.2⟩
          rw [erunFrom_append]
          show mem (efrom c (estep c (erunFrom c 0 w) b)) (estep c (erunFrom c 0 w) b) = true
          exact mem_iterU_of_mem (eimg c) 12 (1 <<< estep c (erunFrom c 0 w) b) _ (by rw [mem_one_shift]; simp)
    · have hfl : (if closes c (erunFrom c 0 w) b = true then [(erunFrom c 0 w, b)] else []).filter
          (fun p : ℕ × Bool => p.1 % 4 == l) = [] := by
        split_ifs with h
        · have : ¬ erunFrom c 0 w % 4 = l := fun h' => hc ⟨h, h'⟩
          simp [this]
        · rfl
      rw [hfl, List.append_nil]
      refine ⟨hnd, ?_⟩
      intro p hp
      obtain ⟨h1, -, h3, h4, h5⟩ := hall p hp
      exact ⟨h1, hold p hp, h3, h4, h5⟩

theorem bdd_of_noCyc (c l : ℕ) (h3 : runsLe3 c = true) (hcl : eclosed c (ereach c) = true)
    (hp2 : (cycInfo c).2 = true) (hl : mem (cycInfo c).1 l = false) :
    CountBdd (codeOf c).toL (val1 l) := by
  have hgood := cyc_good_l c l hp2 hl
  refine ⟨25, fun n => ?_⟩
  rw [count_F c h3, List.count_append]
  obtain ⟨hnd, hall⟩ := closings_inv_l c l hcl hgood (Nat.bits n)
  have hlen : ((UP3T.closingsFrom c 0 (Nat.bits n)).filter (fun p : ℕ × Bool => p.1 % 4 == l)).length ≤ 24 := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hsub : ((UP3T.closingsFrom c 0 (Nat.bits n)).filter (fun p : ℕ × Bool => p.1 % 4 == l)).toFinset ⊆
        Finset.range 12 ×ˢ (Finset.univ : Finset Bool) := by
      intro p hp
      rw [List.mem_toFinset] at hp
      rw [Finset.mem_product, Finset.mem_range]
      exact ⟨(hall p hp).1, Finset.mem_univ _⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool] at h1
    omega
  have hc1 : List.count l ((UP3T.closingsFrom c 0 (Nat.bits n)).map (fun p : ℕ × Bool => p.1 % 4)) =
      ((UP3T.closingsFrom c 0 (Nat.bits n)).filter (fun p : ℕ × Bool => p.1 % 4 == l)).length := by
    rw [List.count, List.countP_map, List.countP_eq_length_filter]
    rfl
  have hc2 : List.count l (if (erunFrom c 0 (Nat.bits n) % 4 != 0) = true then
      [erunFrom c 0 (Nat.bits n) % 4] else []) ≤ 1 := by
    split_ifs <;> simp [List.count_singleton]
    split_ifs <;> simp
  omega

/-! ## Values and stages of class 4 -/

lemma classify4_cond (c : ℕ) (h : classify c = 4) :
    runsLe3 c = true ∧ eclosed c (ereach c) = true := by
  unfold classify at h
  dsimp only at h
  split_ifs at h with h0 h5 <;> simp_all

lemma maxLen_fold_att (c : ℕ) (l : List ℕ) (acc : ℕ) :
    l.foldl (fun acc e => if mem (ereach c) e then max acc (e % 4) else acc) acc = acc ∨
      ∃ e ∈ l, mem (ereach c) e = true ∧
        l.foldl (fun acc e => if mem (ereach c) e then max acc (e % 4) else acc) acc = e % 4 := by
  induction l generalizing acc with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    rcases ih (if mem (ereach c) x then max acc (x % 4) else acc) with h | ⟨e, he, hm, h⟩
    · rw [h]
      by_cases hx : mem (ereach c) x = true
      · rw [if_pos hx]
        rcases le_total acc (x % 4) with hle | hle
        · exact Or.inr ⟨x, by simp, hx, max_eq_right hle⟩
        · exact Or.inl (max_eq_left hle)
      · rw [if_neg hx]; exact Or.inl rfl
    · exact Or.inr ⟨e, by simp [he], hm, h⟩

lemma maxLen_att (c : ℕ) (h : maxLen c ≠ 0) :
    ∃ e, e < 12 ∧ mem (ereach c) e = true ∧ e % 4 = maxLen c := by
  unfold maxLen at h ⊢
  rcases maxLen_fold_att c (List.range 12) 0 with h1 | ⟨e, he, hm, h1⟩
  · exact absurd h1 h
  · exact ⟨e, List.mem_range.mp he, hm, h1.symm⟩

/-- A closed transition leaves a value of its length in $F$ of the number obtained by appending `1`. -/
lemma mem_F_of_closing (c : ℕ) (h3 : runsLe3 c = true) (w : List Bool) (p : ℕ × Bool)
    (hp : p ∈ UP3T.closingsFrom c 0 w) :
    val1 (p.1 % 4) ∈ F (codeOf c).toL false (numOf (w ++ [true])) := by
  apply Multiset.count_pos.mp
  have hbits : Nat.bits (numOf (w ++ [true])) = w ++ [true] := bits_numOf _ (by simp)
  rw [count_F c h3, hbits, UP3T.closingsFrom_append, List.map_append, List.append_assoc,
    List.count_append]
  have h1 := @List.count_le_count_map (ℕ × Bool) _ _ ℕ _ _ (UP3T.closingsFrom c 0 w)
    (fun p : ℕ × Bool => p.1 % 4) p
  have h2 : 0 < List.count p (UP3T.closingsFrom c 0 w) := List.count_pos_iff.mpr hp
  omega

lemma mem_vals_of_unbdd {Q : Type} (M : LTrans Q Unit) (v : RunVal Unit) (h : ¬ CountBdd M v) :
    v ∈ Vals M := by
  by_contra hv
  apply h
  refine ⟨0, fun n => ?_⟩
  have : v ∉ F M false n := fun hn => hv ⟨n, hn⟩
  rw [Multiset.count_eq_zero.mpr this]

/-- The lengths of the values that occur are at least 1 and at most `maxLen`. -/
lemma vals_len (c : ℕ) (h3 : runsLe3 c = true) (hcl : eclosed c (ereach c) = true)
    (v : RunVal Unit) (hv : v ∈ Vals (codeOf c).toL) : 1 ≤ v.len ∧ v.len ≤ maxLen c := by
  obtain ⟨n, hn⟩ := hv
  rw [F_eq c h3, Multiset.mem_coe, List.mem_map] at hn
  obtain ⟨k, hk, rfl⟩ := hn
  show 1 ≤ k ∧ k ≤ maxLen c
  rw [List.mem_append] at hk
  rcases hk with hk | hk
  · rw [List.mem_map] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    refine ⟨UP3T.closings_mod c 0 _ p hp, ?_⟩
    obtain ⟨u, hu, -⟩ := closings_reach c _ p hp
    rw [← hu]
    exact UP3Sa.le_maxLen c _ (UP3Sa.erun_lt c u) (UP3Sa.erun_mem c hcl u)
  · split_ifs at hk with hne
    · rw [List.mem_singleton] at hk
      subst hk
      refine ⟨?_, UP3Sa.le_maxLen c _ (UP3Sa.erun_lt c _) (UP3Sa.erun_mem c hcl _)⟩
      simp only [bne_iff_ne, ne_eq] at hne
      omega
    · simp at hk

/-- If `maxLen` is at least 1 and less than 3, a value of that length occurs. -/
lemma maxLen_mem_vals (c : ℕ) (h3 : runsLe3 c = true) (hcl : eclosed c (ereach c) = true)
    (h0 : maxLen c ≠ 0) (hlt : maxLen c < 3) : val1 (maxLen c) ∈ Vals (codeOf c).toL := by
  obtain ⟨e, he, hre, hmod⟩ := maxLen_att c h0
  obtain ⟨e0, u, hu0, hu⟩ := iterU_eimg_reach c 12 1 e hre
  have he0 : e0 = 0 := by
    have h1 : mem (1 <<< 0) e0 = true := hu0
    rw [mem_one_shift] at h1; simp at h1; omega
  rw [he0] at hu
  have hn : nol c (e / 4) false = false := by
    by_contra hn
    simp only [Bool.not_eq_false] at hn
    have h1 := UP3Sa.le_maxLen c _ (UP3Sa.erun_lt c (u ++ [false])) (UP3Sa.erun_mem c hcl (u ++ [false]))
    rw [erunFrom_append, hu] at h1
    have h2 : erunFrom c e [false] = estep c e false := rfl
    rw [h2] at h1
    unfold estep at h1
    rw [if_pos hn] at h1
    omega
  have hcl' : closes c e false = true := by
    unfold closes
    rw [hn]
    simp only [bne_iff_ne, ne_eq, Bool.not_false, Bool.and_true]
    omega
  have hp : (e, false) ∈ UP3T.closingsFrom c 0 (u ++ [false]) := by
    rw [UP3T.closingsFrom_snoc, hu, if_pos hcl']
    simp
  have := mem_F_of_closing c h3 (u ++ [false]) (e, false) hp
  rw [show (e, false).1 % 4 = maxLen c from hmod] at this
  exact ⟨_, this⟩

section Shape
attribute [local instance] lenPre

lemma lt_iff_len (x y : RunVal Unit) : x < y ↔ x.len < y.len := Iff.rfl

lemma val1_len' (x : RunVal Unit) : val1 x.len = x := UP3Sb.val1_len x

/-- The stage shape of the codes of class 4 with `maxLen = 2`, `cycInfo = (2, true)`. -/
theorem shape_of_code (c : ℕ) (h4 : classify c = 4) (hL : maxLen c = 2) (hp : cycInfo c = (2, true)) :
    Vals (codeOf c).toL = {val1 1, val1 2} ∧ CountBdd (codeOf c).toL (val1 2) ∧
      ¬ CountBdd (codeOf c).toL (val1 1) ∧ IsStage (codeOf c).toL 2 ∧
      layerU (codeOf c).toL 1 = {val1 2} ∧ layerV (codeOf c).toL 2 = {val1 1} := by
  obtain ⟨h3, hcl⟩ := classify4_cond c h4
  have hb2 : CountBdd (codeOf c).toL (val1 2) :=
    bdd_of_noCyc c 2 h3 hcl (by rw [hp]) (by rw [hp]; decide)
  have hu1 : ¬ CountBdd (codeOf c).toL (val1 1) := unbdd_of_cyc c 1 h3 (by rw [hp]; decide)
  have hv1 : val1 1 ∈ Vals (codeOf c).toL := mem_vals_of_unbdd _ _ hu1
  have hv2 : val1 2 ∈ Vals (codeOf c).toL := by
    have := maxLen_mem_vals c h3 hcl (by omega) (by omega)
    rwa [hL] at this
  have hV : Vals (codeOf c).toL = {val1 1, val1 2} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h := vals_len c h3 hcl x hx
      rw [hL] at h
      rw [← val1_len' x]
      rcases (show x.len = 1 ∨ x.len = 2 by omega) with h1 | h1
      · left; rw [h1]
      · right; rw [h1]
    · rintro (rfl | rfl)
      · exact hv1
      · exact hv2
  have hU1 : layerU (codeOf c).toL 1 = {val1 2} := by
    ext x
    simp only [layerU, hV, Set.empty_union, Set.mem_setOf_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, not_false_eq_true, true_and, forall_const]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · exact absurd ((lt_iff_len _ _).mpr (by decide)) (h (val1 2) (Or.inr rfl))
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, ?_⟩
      rintro y (rfl | rfl) <;> rw [lt_iff_len] <;> decide
  have hU2 : layerU (codeOf c).toL 2 = {val1 1, val1 2} := by
    have e2 : layerU (codeOf c).toL 2 = layerU (codeOf c).toL 1 ∪
        {x | x ∈ Vals (codeOf c).toL ∧ x ∉ layerU (codeOf c).toL 1 ∧
          ∀ y, y ∈ Vals (codeOf c).toL → y ∉ layerU (codeOf c).toL 1 → ¬ x < y} := rfl
    rw [e2, hU1, hV]
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact Or.inr h
      · exact h
    · rintro (rfl | rfl)
      · refine Or.inr ⟨Or.inl rfl, by decide, ?_⟩
        rintro y (rfl | rfl) hy
        · rw [lt_iff_len]; decide
        · exact absurd rfl hy
      · exact Or.inl rfl
  have hV2 : layerV (codeOf c).toL 2 = {val1 1} := by
    unfold layerV
    rw [show (2 : ℕ) - 1 = 1 from rfl, hU2, hU1]
    ext x
    simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact absurd rfl h
    · rintro rfl
      exact ⟨Or.inl rfl, by decide⟩
  refine ⟨hV, hb2, hu1, ⟨by norm_num, ?_, ⟨val1 1, by rw [hV2]; rfl, hu1⟩⟩, hU1, hV2⟩
  intro x hx
  rw [show (2 : ℕ) - 1 = 1 from rfl, hU1] at hx
  rw [Set.mem_singleton_iff.mp hx]
  exact hb2

end Shape

/-! ## The inverse of the code index, and the embedding of 1 or 2 states -/

lemma encode_lt (d : Code 2) : UP3R.encode d < 46656 := by
  unfold UP3R.encode
  have := (d.1 0 false).isLt; have := (d.1 0 true).isLt; have := (d.1 1 false).isLt
  have := (d.1 1 true).isLt; have := (d.1 2 false).isLt; have := (d.1 2 true).isLt
  have := Bool.toNat_le (d.2 0 false); have := Bool.toNat_le (d.2 0 true)
  have := Bool.toNat_le (d.2 1 false); have := Bool.toNat_le (d.2 1 true)
  have := Bool.toNat_le (d.2 2 false); have := Bool.toNat_le (d.2 2 true)
  omega

lemma codeOf_encode (c : Code 2) : codeOf (UP3R.encode c) = c := by
  obtain ⟨d, o⟩ := c
  have hd := fun s b => (d s b).isLt
  have ho := fun s b => Bool.toNat_le (o s b)
  refine Prod.ext (funext fun s => funext fun b => ?_) (funext fun s => funext fun b => ?_)
  · apply Fin.ext
    have h00 := hd 0 false; have h01 := hd 0 true; have h10 := hd 1 false
    have h11 := hd 1 true; have h20 := hd 2 false; have h21 := hd 2 true
    have g00 := ho 0 false; have g01 := ho 0 true; have g10 := ho 1 false
    have g11 := ho 1 true; have g20 := ho 2 false; have g21 := ho 2 true
    simp only [codeOf, ndl, UP3R.encode]
    fin_cases s <;> cases b <;> simp <;> omega
  · show nol (UP3R.encode (d, o)) s.val b = o s b
    have g00 := ho 0 false; have g01 := ho 0 true; have g10 := ho 1 false
    have g11 := ho 1 true; have g20 := ho 2 false; have g21 := ho 2 true
    have h00 := hd 0 false; have h01 := hd 0 true; have h10 := hd 1 false
    have h11 := hd 1 true; have h20 := hd 2 false; have h21 := hd 2 true
    have key : UP3R.encode (d, o) / 729 / 2 ^ (2 * s.val + b.toNat) % 2 = (o s b).toNat := by
      simp only [UP3R.encode]
      fin_cases s <;> cases b <;> simp <;> omega
    unfold nol
    rw [key]
    cases o s b <;> rfl

/-- Embed a code with `q + 1 ≤ 3` states into a code with 3 states (the added states are unreachable, and their output is a letter that is not counted). -/
def extC {q : ℕ} (hq : q ≤ 2) (c : Code q) : Code 2 :=
  (fun s b => if h : s.val ≤ q then Fin.castLE (by omega) (c.1 ⟨s.val, by omega⟩ b) else 0,
   fun s b => if h : s.val ≤ q then c.2 ⟨s.val, by omega⟩ b else false)

lemma extC_outFrom {q : ℕ} (hq : q ≤ 2) (c : Code q) (w : List Bool) :
    ∀ s : Fin (q + 1), (extC hq c).toL.outFrom (Fin.castLE (by omega) s) w = c.toL.outFrom s w := by
  induction w with
  | nil => intro s; rfl
  | cons b w ih =>
    intro s
    have hs : (Fin.castLE (by omega : q + 1 ≤ 3) s).val ≤ q := by
      have := s.isLt; simp only [Fin.coe_castLE]; omega
    have h1 : (extC hq c).1 (Fin.castLE (by omega) s) b = Fin.castLE (by omega) (c.1 s b) := by
      simp only [extC, dif_pos hs]
      rfl
    have h2 : (extC hq c).2 (Fin.castLE (by omega) s) b = c.2 s b := by
      simp only [extC, dif_pos hs]
      rfl
    simp only [LTrans.outFrom]
    refine congrArg₂ _ ?_ ?_
    · show (if (extC hq c).2 (Fin.castLE _ s) b then some () else none) =
        (if c.2 s b then some () else none)
      rw [h2]
    · show (extC hq c).toL.outFrom ((extC hq c).1 (Fin.castLE _ s) b) w = c.toL.outFrom (c.1 s b) w
      rw [h1]; exact ih _

lemma extC_F {q : ℕ} (hq : q ≤ 2) (c : Code q) (n : ℕ) : F c.toL false n = F (extC hq c).toL false n := by
  unfold F outWord
  have : (extC hq c).toL.start = Fin.castLE (by omega) c.toL.start := rfl
  rw [this, extC_outFrom]

/-- The index form of the codes with 1 or 2 states: the digits of the added states are 0, and the transition digits of the original states are at most 1. -/
def P1 (i : ℕ) : Bool :=
  decide (i % 729 < 81) && decide (i / 729 < 16) && decide (i % 729 % 3 ≤ 1) &&
    decide (i % 729 / 3 % 3 ≤ 1) && decide (i % 729 / 9 % 3 ≤ 1) && decide (i % 729 / 27 % 3 ≤ 1)

lemma P1_extC {q : ℕ} (hq : q ≤ 1) (c : Code q) : P1 (UP3R.encode (extC (by omega) c)) = true := by
  have hv : ∀ (s : Fin 3) (b : Bool), ((extC (by omega : q ≤ 2) c).1 s b).val ≤ 1 ∧
      (2 ≤ s.val → ((extC (by omega : q ≤ 2) c).1 s b).val = 0 ∧ (extC (by omega : q ≤ 2) c).2 s b = false) := by
    intro s b
    unfold extC
    by_cases h : s.val ≤ q
    · simp only [dif_pos h, Fin.coe_castLE]
      have := (c.1 ⟨s.val, by omega⟩ b).isLt
      exact ⟨by omega, fun h2 => by omega⟩
    · simp only [dif_neg h]
      exact ⟨by simp, fun _ => by simp⟩
  have a00 := hv 0 false; have a01 := hv 0 true; have a10 := hv 1 false; have a11 := hv 1 true
  have a20 := (hv 2 false).2 (by decide); have a21 := (hv 2 true).2 (by decide)
  have g00 := Bool.toNat_le ((extC (by omega : q ≤ 2) c).2 0 false)
  have g01 := Bool.toNat_le ((extC (by omega : q ≤ 2) c).2 0 true)
  have g10 := Bool.toNat_le ((extC (by omega : q ≤ 2) c).2 1 false)
  have g11 := Bool.toNat_le ((extC (by omega : q ≤ 2) c).2 1 true)
  unfold P1 UP3R.encode
  rw [a20.1, a21.1, a20.2, a21.2]
  simp only [Bool.toNat_false, Bool.and_eq_true, decide_eq_true_eq]
  omega

end Sem

end Collatz.Buchi.R3.F48a
