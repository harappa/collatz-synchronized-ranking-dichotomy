import CollatzProof.Buchi.R3.H3.Defs

/-!
# Module `U_L1` of `R3/H3`: implementation of the basics of λ (the conventions of the written proof and the classes $(\mu)$).

The lemmas are proved without `sorry`. The auxiliary lemmas are in the namespace
`Collatz.Buchi.R3.H3.UL1`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3

open Collatz.Buchi

namespace UL1

/-! ## One stage of 10-elimination and unfolding the number of runs -/

theorem E_nil : elimStep [] = ([], 0) := by simp [elimStep]
theorem E_t : elimStep [true] = ([], 1) := by simp [elimStep]
theorem E_false (t : List Bool) :
    elimStep (false :: t) = (false :: (elimStep t).1, (elimStep t).2) := by simp [elimStep]
theorem E_tt (t : List Bool) :
    elimStep (true :: true :: t) = (true :: (elimStep (true :: t)).1, (elimStep (true :: t)).2) := by
  simp [elimStep]
theorem E_tf (t : List Bool) :
    elimStep (true :: false :: t) = ((elimStep t).1, (elimStep t).2 + 1) := by simp [elimStep]

theorem rc_nil : runCount [] = 0 := rfl
theorem rc_t : runCount [true] = 1 := rfl
theorem rc_false (t : List Bool) : runCount (false :: t) = runCount t := by simp [runCount]
theorem rc_tt (t : List Bool) : runCount (true :: true :: t) = runCount (true :: t) := by
  simp [runCount]
theorem rc_tf (t : List Bool) : runCount (true :: false :: t) = runCount t + 1 := by
  simp [runCount]

theorem rc_true_le (x : List Bool) : runCount (true :: x) ≤ runCount x + 1 := by
  match x with
  | [] => simp [runCount]
  | false :: y => rw [rc_tf, rc_false]
  | true :: y => rw [rc_tt]; omega

/-- In one stage the number of runs does not increase. -/
theorem rc_E_le : ∀ l : List Bool, runCount (elimStep l).1 ≤ runCount l
  | [] => by simp [elimStep, runCount]
  | [true] => by simp [elimStep, runCount]
  | false :: t => by rw [E_false, rc_false, rc_false]; exact rc_E_le t
  | true :: false :: t => by
      rw [E_tf, rc_tf]; have := rc_E_le t; simp only at this ⊢; omega
  | [true, true] => by simp [elimStep, runCount]
  | true :: true :: false :: y => by
      have h1 := rc_E_le y
      have h2 := rc_true_le (elimStep y).1
      simp only [E_tt, E_tf, rc_tt, rc_tf] at h1 h2 ⊢
      omega
  | true :: true :: true :: z => by
      have h := rc_E_le (true :: true :: z)
      simp only [E_tt, rc_tt] at h ⊢
      exact h
termination_by l => l.length

/-! ## Unfolding `stages` -/

theorem stages_mem (l : List Bool) (h : true ∈ l) :
    stages l = (elimStep l).2 :: stages (elimStep l).1 := by
  rw [stages.eq_1]; simp [h]

theorem stages_not (l : List Bool) (h : true ∉ l) : stages l = [] := by
  rw [stages.eq_1]; simp [h]

theorem E_snd_of_not (l : List Bool) (h : true ∉ l) : (elimStep l).2 = 0 := by
  have := elimStep_count l
  have h0 : l.count true = 0 := List.count_eq_zero.mpr h
  omega

theorem stages_aux (l : List Bool) :
    (∀ x ∈ stages l, x ≤ runCount l) ∧ (stages l).Pairwise (· ≥ ·) := by
  by_cases h : true ∈ l
  · rw [stages_mem l h]
    have ih := stages_aux (elimStep l).1
    have hr := rc_E_le l
    have he := runCount_eq_elimStep l
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := ih.1 x hx; omega
    · refine List.pairwise_cons.mpr ⟨?_, ih.2⟩
      intro x hx; have := ih.1 x hx; omega
  · rw [stages_not l h]; simp
termination_by l.count true
decreasing_by
  have := elimStep_count l
  have := elimStep_pos l h
  omega

theorem stages_false (l : List Bool) : stages (false :: l) = stages l := by
  by_cases h : true ∈ l
  · have h' : true ∈ false :: l := List.mem_cons_of_mem _ h
    rw [stages_mem _ h', stages_mem _ h, E_false]
    simp only
    rw [stages_false (elimStep l).1]
  · have h' : true ∉ false :: l := by simp [h]
    rw [stages_not _ h', stages_not _ h]
termination_by l.count true
decreasing_by
  have := elimStep_count l
  have := elimStep_pos l h
  omega

theorem stages_sum (l : List Bool) : (stages l).sum = l.count true := by
  by_cases h : true ∈ l
  · rw [stages_mem l h, List.sum_cons, stages_sum (elimStep l).1]
    have := elimStep_count l
    omega
  · rw [stages_not l h, List.count_eq_zero.mpr h]; rfl
termination_by l.count true
decreasing_by
  have := elimStep_count l
  have := elimStep_pos l h
  omega

/-! ## Binary digits -/

theorem bitsL_zero : bitsL 0 = [] := by simp [bitsL]

theorem bitsL_odd (m : ℕ) : bitsL (2 * m + 1) = true :: bitsL m := by
  unfold bitsL
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]; simp

theorem bitsL_even (m : ℕ) (hm : 0 < m) : bitsL (2 * m) = false :: bitsL m := by
  unfold bitsL
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  rw [h1, h2]; simp

theorem true_mem_bitsL (m : ℕ) (hm : 0 < m) : true ∈ bitsL m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk : 0 < k := by omega
      rw [bitsL_even k hk]
      exact List.mem_cons_of_mem _ (ih k (by omega) hk)
    · rw [bitsL_odd]; exact List.mem_cons_self

theorem runs_pos_of (m : ℕ) (hm : 0 < m) : 0 < runCount (bitsL m) := by
  rw [runCount_eq_elimStep]; exact elimStep_pos _ (true_mem_bitsL m hm)

/-! ## The conjugate `conjP` -/

theorem le_foldr_max (p : List ℕ) : ∀ c ∈ p, c ≤ p.foldr max 0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp
    · have := ih c hc; simp only [List.foldr_cons]; omega

theorem exists_of_lt_foldr_max (p : List ℕ) (i : ℕ) (h : i < p.foldr max 0) : ∃ c ∈ p, i < c := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    simp only [List.foldr_cons] at h
    by_cases ha : i < a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨c, hc, hic⟩ := ih (by omega)
      exact ⟨c, List.mem_cons_of_mem _ hc, hic⟩

theorem foldr_max_of_pairwise (a : ℕ) (p : List ℕ) (h : (a :: p).Pairwise (· ≥ ·)) :
    (a :: p).foldr max 0 = a := by
  have h1 := (List.pairwise_cons.mp h).1
  have h2 : p.foldr max 0 ≤ a := by
    clear h
    induction p with
    | nil => simp
    | cons b p ih =>
      simp only [List.foldr_cons]
      have hb := h1 b List.mem_cons_self
      have := ih (fun c hc => h1 c (List.mem_cons_of_mem _ hc))
      omega
  simp only [List.foldr_cons]; omega

theorem conjP_pos (p : List ℕ) : ∀ a ∈ conjP p, 0 < a := by
  intro a ha
  unfold conjP at ha
  rw [Multiset.mem_coe, List.mem_map] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  rw [List.mem_range] at hi
  obtain ⟨c, hc, hic⟩ := exists_of_lt_foldr_max p i hi
  apply List.length_pos_of_mem (a := c)
  rw [List.mem_filter]; exact ⟨hc, by simp; omega⟩

theorem getD_le_head (a : ℕ) (p : List ℕ) (h : ∀ c ∈ p, c ≤ a) (r : ℕ) : p.getD r 0 ≤ a := by
  induction p generalizing r with
  | nil => simp
  | cons b p ih =>
    cases r with
    | zero => simpa using h b List.mem_cons_self
    | succ r =>
      rw [List.getD_cons_succ]
      exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) r

theorem getD_succ_le (p : List ℕ) (hp : p.Pairwise (· ≥ ·)) (r : ℕ) :
    p.getD (r + 1) 0 ≤ p.getD r 0 := by
  induction p generalizing r with
  | nil => simp
  | cons a p ih =>
    have h1 := (List.pairwise_cons.mp hp).1
    have h2 := (List.pairwise_cons.mp hp).2
    cases r with
    | zero =>
      rw [List.getD_cons_succ]
      simp only [List.getD_cons_zero]
      exact getD_le_head a p h1 0
    | succ r =>
      rw [List.getD_cons_succ, List.getD_cons_succ]
      exact ih h2 r

theorem getD_le_foldr (p : List ℕ) (r : ℕ) : p.getD r 0 ≤ p.foldr max 0 := by
  induction p generalizing r with
  | nil => simp
  | cons a p ih =>
    cases r with
    | zero => simp
    | succ r => rw [List.getD_cons_succ, List.foldr_cons]; have := ih r; omega

/-- For a monotone list: there are at least `r + 1` terms that are at least `i + 1` exactly when term `r` is at least `i + 1`. -/
theorem filter_len_iff (p : List ℕ) (hp : p.Pairwise (· ≥ ·)) (i r : ℕ) :
    r + 1 ≤ (p.filter (fun c => decide (i + 1 ≤ c))).length ↔ i + 1 ≤ p.getD r 0 := by
  induction p generalizing r with
  | nil => simp
  | cons a p ih =>
    have h1 := (List.pairwise_cons.mp hp).1
    have h2 := (List.pairwise_cons.mp hp).2
    by_cases ha : i + 1 ≤ a
    · rw [List.filter_cons_of_pos (by simpa using ha), List.length_cons]
      cases r with
      | zero => simp [ha]
      | succ r =>
        rw [List.getD_cons_succ, ← ih h2 r]; omega
    · rw [List.filter_cons_of_neg (by simpa using ha)]
      have hnil : p.filter (fun c => decide (i + 1 ≤ c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc; have := h1 c hc; simp; omega
      rw [hnil]
      have : (a :: p).getD r 0 ≤ a := by
        cases r with
        | zero => simp
        | succ r => rw [List.getD_cons_succ]; exact getD_le_head a p h1 r
      simp only [List.length_nil]
      omega

theorem len_filter_range (m c : ℕ) :
    ((List.range m).filter (fun i => decide (i + 1 ≤ c))).length = min c m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : m + 1 ≤ c
    · rw [List.filter_cons_of_pos (by simpa using h)]; simp; omega
    · rw [List.filter_cons_of_neg (by simpa using h)]; simp; omega

/-- **The key to `conjP`**: for monotone `p`, the number of parts that are at least `r + 1` is term `r` of `p` (indices from 0). -/
theorem conjP_ge (p : List ℕ) (hp : p.Pairwise (· ≥ ·)) (r : ℕ) :
    Multiset.card ((conjP p).filter (fun a => r + 1 ≤ a)) = p.getD r 0 := by
  unfold conjP
  rw [Multiset.filter_coe, Multiset.coe_card, List.filter_map, List.length_map]
  have hle : p.getD r 0 ≤ p.foldr max 0 := getD_le_foldr p r
  have hfun : ((fun b => decide (r + 1 ≤ b)) ∘
      (fun i => (p.filter (fun c => decide (i + 1 ≤ c))).length)) =
      (fun i => decide (i + 1 ≤ p.getD r 0)) := by
    funext i
    simp only [Function.comp]
    exact Bool.decide_congr (filter_len_iff p hp i r)
  rw [hfun, len_filter_range]
  omega

theorem count_succ_eq (s : Multiset ℕ) (a : ℕ) :
    Multiset.count (a + 1) s =
      Multiset.card (s.filter (fun x => a + 1 ≤ x)) - Multiset.card (s.filter (fun x => a + 2 ≤ x)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hle : Multiset.card (s.filter (fun x => a + 2 ≤ x)) ≤
        Multiset.card (s.filter (fun x => a + 1 ≤ x)) :=
      Multiset.card_le_card (Multiset.monotone_filter_right s (fun y (hy : a + 2 ≤ y) => by omega))
    by_cases h1 : a + 2 ≤ x
    · have h2 : a + 1 ≤ x := by omega
      have h3 : a + 1 ≠ x := by omega
      rw [Multiset.filter_cons_of_pos (p := fun x => a + 1 ≤ x) _ h2, Multiset.filter_cons_of_pos (p := fun x => a + 2 ≤ x) _ h1, Multiset.card_cons,
        Multiset.card_cons, Multiset.count_cons_of_ne h3, ih]
      omega
    · by_cases h2 : a + 1 ≤ x
      · have h3 : a + 1 = x := by omega
        rw [Multiset.filter_cons_of_pos (p := fun x => a + 1 ≤ x) _ h2, Multiset.filter_cons_of_neg (p := fun x => a + 2 ≤ x) _ h1, Multiset.card_cons,
          ← h3, Multiset.count_cons_self, ih]
        omega
      · have h3 : a + 1 ≠ x := by omega
        rw [Multiset.filter_cons_of_neg (p := fun x => a + 1 ≤ x) _ h2, Multiset.filter_cons_of_neg (p := fun x => a + 2 ≤ x) _ h1,
          Multiset.count_cons_of_ne h3, ih]

/-! ## `addL` -/

theorem addL_nil_right (p : List ℕ) : addL p [] = p := by
  cases p <;> simp [addL]

theorem getD_addL (p q : List ℕ) (r : ℕ) :
    (addL p q).getD r 0 = p.getD r 0 + q.getD r 0 := by
  induction p generalizing q r with
  | nil => simp [addL]
  | cons a p ih =>
    cases q with
    | nil => simp [addL_nil_right]
    | cons b q =>
      cases r with
      | zero => simp [addL]
      | succ r => simp only [addL, List.getD_cons_succ]; exact ih q r

theorem mem_addL_le (p q : List ℕ) (A B : ℕ) (hp : ∀ c ∈ p, c ≤ A) (hq : ∀ d ∈ q, d ≤ B) :
    ∀ x ∈ addL p q, x ≤ A + B := by
  induction p generalizing q with
  | nil => intro x hx; simp [addL] at hx; have := hq x hx; omega
  | cons a p ih =>
    cases q with
    | nil => intro x hx; rw [addL_nil_right] at hx; have := hp x hx; omega
    | cons b q =>
      intro x hx
      simp only [addL] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · have := hp a List.mem_cons_self; have := hq b List.mem_cons_self; omega
      · exact ih q (fun c hc => hp c (List.mem_cons_of_mem _ hc))
          (fun d hd => hq d (List.mem_cons_of_mem _ hd)) x hx

theorem addL_pairwise (p q : List ℕ) (hp : p.Pairwise (· ≥ ·)) (hq : q.Pairwise (· ≥ ·)) :
    (addL p q).Pairwise (· ≥ ·) := by
  induction p generalizing q with
  | nil => simpa [addL] using hq
  | cons a p ih =>
    cases q with
    | nil => rw [addL_nil_right]; exact hp
    | cons b q =>
      simp only [addL]
      have hp1 := (List.pairwise_cons.mp hp)
      have hq1 := (List.pairwise_cons.mp hq)
      refine List.pairwise_cons.mpr ⟨?_, ih q hp1.2 hq1.2⟩
      intro x hx
      exact mem_addL_le p q a b hp1.1 hq1.1 x hx

/-! ## Sums -/

theorem sum_range_ind (m c : ℕ) :
    ((List.range m).map (fun i => if i + 1 ≤ c then 1 else 0)).sum = min c m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.sum_range_succ, ih]
    split_ifs <;> omega

theorem conjP_sum_aux (p : List ℕ) (m : ℕ) (h : ∀ c ∈ p, c ≤ m) :
    ((List.range m).map (fun i => (p.filter (fun c => decide (i + 1 ≤ c))).length)).sum = p.sum := by
  induction p with
  | nil => simp
  | cons c p ih =>
    have hfun : (fun i => ((c :: p).filter (fun c => decide (i + 1 ≤ c))).length) =
        (fun i => (if i + 1 ≤ c then 1 else 0) + (p.filter (fun c => decide (i + 1 ≤ c))).length) := by
      funext i
      by_cases hc : i + 1 ≤ c
      · rw [List.filter_cons_of_pos (by simpa using hc)]; simp [hc]; omega
      · rw [List.filter_cons_of_neg (by simpa using hc)]; simp [hc]
    rw [hfun, List.sum_map_add, sum_range_ind, ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')),
      List.sum_cons]
    have := h c List.mem_cons_self
    omega

theorem conjP_sum (p : List ℕ) : (conjP p).sum = p.sum := by
  unfold conjP
  rw [Multiset.sum_coe]
  exact conjP_sum_aux p _ (le_foldr_max p)

/-! ## Mersenne numbers and isolated 1s -/

theorem E_rep (a : ℕ) : elimStep (List.replicate (a + 1) true) = (List.replicate a true, 1) := by
  induction a with
  | zero => simp [elimStep]
  | succ a ih =>
    rw [List.replicate_succ, List.replicate_succ, E_tt, ← List.replicate_succ, ih]
    simp [List.replicate_succ]

theorem stages_rep (a : ℕ) : stages (List.replicate a true) = List.replicate a 1 := by
  induction a with
  | zero => simp [stages_not]
  | succ a ih =>
    rw [stages_mem _ (by simp), E_rep, ih]; simp [List.replicate_succ]

theorem bitsL_mersenne (a : ℕ) : bitsL (2 ^ a - 1) = List.replicate a true := by
  induction a with
  | zero => simp [bitsL]
  | succ a ih =>
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h2 : 2 ^ (a + 1) - 1 = 2 * (2 ^ a - 1) + 1 := by rw [pow_succ]; omega
    rw [h2, bitsL_odd, ih, List.replicate_succ]

theorem foldr_max_rep (b : ℕ) : (List.replicate (b + 1) 1).foldr max 0 = 1 := by
  induction b with
  | zero => simp
  | succ b ih => rw [List.replicate_succ, List.foldr_cons, ih]; rfl

theorem lam_zero : lam 0 = 0 := by
  unfold lam pseq; rw [bitsL_zero, stages_not _ (by simp)]; rfl

theorem four_pow (c : ℕ) : 3 * ((4 ^ c - 1) / 3) + 1 = 4 ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ]
    generalize 4 ^ c = y at ih ⊢
    omega

theorem alt_succ (c : ℕ) : (4 ^ (c + 1) - 1) / 3 = 2 * (2 * ((4 ^ c - 1) / 3)) + 1 := by
  have h1 := four_pow c
  rw [pow_succ]
  generalize 4 ^ c = y at h1 ⊢
  omega

theorem E_alt (c : ℕ) : elimStep (bitsL ((4 ^ (c + 1) - 1) / 3)) = ([], c + 1) := by
  induction c with
  | zero => simp [bitsL, elimStep]
  | succ c ih =>
    have hpos : 0 < (4 ^ (c + 1) - 1) / 3 := by
      have := four_pow (c + 1)
      have : 4 ≤ 4 ^ (c + 1) := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [alt_succ (c + 1), bitsL_odd, bitsL_even _ (by omega), E_tf, ih]

theorem rc_one (m : ℕ) (h : runCount (true :: bitsL m) = 1) : ∃ k, m = 2 ^ k - 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, rfl⟩
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk : 0 < k := by omega
      rw [bitsL_even k hk, rc_tf] at h
      have := runs_pos_of k hk
      omega
    · rw [bitsL_odd, rc_tt] at h
      obtain ⟨j, hj⟩ := ih k (by omega) h
      refine ⟨j + 1, ?_⟩
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      rw [pow_succ]; omega

end UL1

open UL1

/-- L1-8: the stage sequence `p` does not increase (the number of runs of 1s does not increase at any stage). -/
theorem pseq_antitone (n : ℕ) : (pseq n).Pairwise (· ≥ ·) := (stages_aux (bitsL n)).2

/-- L1-9: additivity of conjugates (the pointwise sum of `p` gives the sum of λ). The monotonicity hypothesis is needed (it fails for `[1,2] + [2,1]`). -/
theorem conjP_addL (p q : List ℕ) (hp : p.Pairwise (· ≥ ·)) (hq : q.Pairwise (· ≥ ·)) :
    conjP (addL p q) = conjP p + conjP q := by
  have hpq := addL_pairwise p q hp hq
  ext a
  cases a with
  | zero =>
    have h0 : ∀ s : List ℕ, Multiset.count 0 (conjP s) = 0 := fun s =>
      Multiset.count_eq_zero.mpr (fun h => by have := conjP_pos s 0 h; omega)
    rw [Multiset.count_add, h0, h0, h0]
  | succ a =>
    rw [Multiset.count_add, count_succ_eq, count_succ_eq, count_succ_eq,
      conjP_ge _ hpq a, conjP_ge _ hpq (a + 1), conjP_ge _ hp a, conjP_ge _ hp (a + 1),
      conjP_ge _ hq a, conjP_ge _ hq (a + 1), getD_addL, getD_addL]
    have := getD_succ_le p hp a
    have := getD_succ_le q hq a
    omega

/-- Doubling does not change the soliton content: $\lambda(2n) = \lambda(n)$. -/
theorem lam_two_mul (n : ℕ) : lam (2 * n) = lam n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · unfold lam pseq; rw [bitsL_even n hn, stages_false]

/-- $\lambda(n)$ is a partition (all its parts are positive). -/
theorem lam_isPart (n : ℕ) : IsPart (lam n) := conjP_pos _

/-- L1-3: $\lvert\lambda(n)\rvert = s_2(n)$. -/
theorem lam_sum (n : ℕ) : (lam n).sum = (bitsL n).count true := by
  unfold lam pseq; rw [conjP_sum, stages_sum]

/-- L1-4: the number of parts is the number of blocks. -/
theorem lam_card (n : ℕ) : Multiset.card (lam n) = runs n := by
  unfold lam pseq runs conjP
  rw [Multiset.coe_card, List.length_map, List.length_range, runCount_eq_elimStep]
  by_cases h : true ∈ bitsL n
  · have hp := (stages_aux (bitsL n)).2
    rw [stages_mem _ h] at hp ⊢
    exact foldr_max_of_pairwise _ _ hp
  · rw [stages_not _ h, E_snd_of_not _ h]; rfl

/-- L1-5: $\lambda(B_a) = (a)$. -/
theorem lam_mersenne (a : ℕ) (ha : 1 ≤ a) : lam (2 ^ a - 1) = {a} := by
  unfold lam pseq
  rw [bitsL_mersenne, stages_rep]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  unfold conjP
  have hmax : (List.replicate (b + 1) 1).foldr max 0 = 1 := foldr_max_rep b
  rw [hmax]
  simp [List.filter_replicate]

/-- L1-6: the chain $(4^c - 1)/3$ of isolated 1s (spacing 2). -/
theorem lam_alt (c : ℕ) : lam ((4 ^ c - 1) / 3) = Multiset.replicate c 1 := by
  cases c with
  | zero => simpa using lam_zero
  | succ c =>
    unfold lam pseq
    have hne : (bitsL ((4 ^ (c + 1) - 1) / 3)) ≠ [] := by
      intro h; have := E_alt c; rw [h, E_nil] at this; simp at this
    have hmem : true ∈ bitsL ((4 ^ (c + 1) - 1) / 3) := by
      by_contra h; have := E_snd_of_not _ h; rw [E_alt] at this; simp at this
    rw [stages_mem _ hmem, E_alt, stages_not _ (by simp)]
    unfold conjP
    rw [← Multiset.coe_replicate]
    congr 1
    rw [List.eq_replicate_iff]
    refine ⟨by simp, ?_⟩
    intro b hb
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    simp only [List.foldr_cons, List.foldr_nil] at hi
    have : i < c + 1 := by omega
    simp [this]

/-- L1-7: the elements of the class $(\mu)$ are $B_\mu 2^j$. -/
theorem eq_of_lam_singleton (n μ : ℕ) (h : lam n = {μ}) : ∃ j, n = 2 ^ j * (2 ^ μ - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso
      rw [lam_zero] at h; simp at h
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 0 < k := by omega
      rw [lam_two_mul] at h
      obtain ⟨j, hj⟩ := ih k (by omega) h
      exact ⟨j + 1, by rw [hj, pow_succ]; ring⟩
    · have hc := lam_card (2 * k + 1)
      rw [h] at hc
      simp only [Multiset.card_singleton] at hc
      unfold runs at hc
      rw [bitsL_odd] at hc
      obtain ⟨j, hj⟩ := rc_one k hc.symm
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hn' : 2 * k + 1 = 2 ^ (j + 1) - 1 := by rw [hj, pow_succ]; omega
      rw [hn', lam_mersenne _ (by omega), Multiset.singleton_inj] at h
      exact ⟨0, by rw [hn', ← h]; simp⟩

end Collatz.Buchi.R3.H3
