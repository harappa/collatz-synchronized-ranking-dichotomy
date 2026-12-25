import CollatzProof.Buchi.R3.F7.U2
import CollatzProof.Buchi.R3.F7.U5

/-!
# Module `F7.U8` of `R3/F7`

Proofs of the lemmas of module `F7.U8`.

The statements `z44_B1_stmt`, `z44_B2_stmt`, `z44_B3_stmt` of proposition `F7.z44_B*` are also proved here, as `z44_B1`, `z44_B2`, `z44_B3`.

* Splitting a cycle, `cycle_split`: cut at the first two coinciding vertices `p a = p (a + l)` (no multisets are used).
* `tight_potential`: the maximum weight `u8_f n` of tight walks of length `≤ n` is defined by recursion (of Bellman–Ford type);
  the realization lemma and the lemma removing one cycle from a walk of length `M + 1` (the weight of a tight cycle is 0) give `u8_f (M+1) ≤ u8_f M`.
  The weak potential inequality `hh` is not used (a tight edge from a vertex with `h_s = 0` goes to `h_t = 0`, with weight 0).
* (c) in ⇒ of `F7.z44_B2` and ⇐ of `F7.z44_B3` go through `g_σ`: `sel_path`, the existing `FMap.condB_to_condC`, the splitting, `simple_cycle_sel`.
* ⇐ of `F7.z44_B2`: from `weak_potential` of `F7.U5` and `tight_potential`, paths are bounded with $\Phi(n) = h_s n + c_s$ (rational).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F7

open Collatz.SyncDicho Collatz.Buchi

variable {M : ℕ}

namespace NDMap

variable (G : NDMap M)

/-! ## `F7.U8` `F7.z44_B*` -/

/-! ### Auxiliary: unfolding `toFMap` -/

private lemma u8_br_act (hcop : G.CopF1) (σ : Fin M → Branch) (hσ : G.IsSel σ) {s : Fin M}
    (hs : G.ActiveClass s) : (G.toFMap hcop σ hσ).br s = some (σ s) := by
  simp [toFMap, hs]

private lemma u8_br_inact (hcop : G.CopF1) (σ : Fin M → Branch) (hσ : G.IsSel σ) {s : Fin M}
    (hs : ¬ G.ActiveClass s) : (G.toFMap hcop σ hσ).br s = none := by
  simp [toFMap, hs]

private lemma u8_cls (hcop : G.CopF1) (σ : Fin M → Branch) (hσ : G.IsSel σ) (x : ℕ) :
    (G.toFMap hcop σ hσ).cls x = G.cls x := rfl

private lemma u8_activeClass (hcop : G.CopF1) (σ : Fin M → Branch) (hσ : G.IsSel σ) (s : Fin M) :
    (G.toFMap hcop σ hσ).ActiveClass s ↔ G.ActiveClass s := by
  by_cases hs : G.ActiveClass s
  · simp [FMap.ActiveClass, u8_br_act G hcop σ hσ hs, hs]
  · simp [FMap.ActiveClass, u8_br_inact G hcop σ hσ hs, hs]

private lemma u8_active (hcop : G.CopF1) (σ : Fin M → Branch) (hσ : G.IsSel σ) (x : ℕ) :
    (G.toFMap hcop σ hσ).Active x ↔ G.Active x := by
  simp only [FMap.Active, Active, u8_cls, u8_activeClass]

private lemma u8_step (hcop : G.CopF1) (σ : Fin M → Branch) (hσ : G.IsSel σ) {x : ℕ}
    (hx : G.ActiveClass (G.cls x)) : (G.toFMap hcop σ hσ).step x = brApp (σ (G.cls x)) x := by
  simp only [FMap.step, u8_cls, u8_br_act G hcop σ hσ hx, brApp]

/-- [`F7.U8`] An orbit of `g_σ` is a branch path of `G` (⇒ of `F7.z44_B3`). -/
lemma sel_path (hcop : G.CopF1) (σ : Fin M → Branch) (hσ : G.IsSel σ) (n j : ℕ)
    (hact : ∀ i < j, (G.toFMap hcop σ hσ).Active ((G.toFMap hcop σ hσ).step^[i] n)) :
    G.Path n j (fun i => (G.toFMap hcop σ hσ).step^[i] n) := by
  refine ⟨rfl, fun i hi => ?_⟩
  have ha := (u8_active G hcop σ hσ _).mp (hact i hi)
  refine ⟨ha, σ (G.cls _), hσ _ ha.2, ?_⟩
  simp only [Function.iterate_succ_apply']
  exact u8_step G hcop σ hσ ha.2

/-- The choice given by a simple cycle (`σ (p i) = q i`). -/
private lemma u8_sel_of_simple {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch}
    (hc : G.ClosedWalk L p q) (hs : ∀ i < L, ∀ j < L, p i = p j → i = j) :
    ∃ (σ : Fin M → Branch), G.IsSel σ ∧ ∀ i < L, σ (p i) = q i := by
  classical
  let σ : Fin M → Branch := fun s =>
    if h : ∃ i, i < L ∧ p i = s then q (Classical.choose h)
    else if hs : (G.br s).Nonempty then hs.choose else ⟨1, 0, 1⟩
  have key : ∀ i < L, σ (p i) = q i := by
    intro i hi
    have hex : ∃ i', i' < L ∧ p i' = p i := ⟨i, hi, rfl⟩
    have e : σ (p i) = q (Classical.choose hex) := dite_eq_left_of_eq_true (eq_true hex)
    rw [e, hs _ (Classical.choose_spec hex).1 _ hi (Classical.choose_spec hex).2]
  refine ⟨σ, ?_, key⟩
  intro s hsa
  by_cases h : ∃ i, i < L ∧ p i = s
  · obtain ⟨i, hi, rfl⟩ := h
    rw [key i hi]
    exact (hc.2.2 i hi).1
  · simp only [σ]
    split_ifs
    · exact hsa.choose_spec
    · exact absurd hsa ‹_›

/-- [`F7.U8`] A simple cycle is a cycle (`FMap.ClosedWalk`) of the single-valued map `g_σ` for some choice `σ`, with the same coefficients. -/
lemma simple_cycle_sel (hcop : G.CopF1) {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch}
    (hc : G.ClosedWalk L p q) (hs : ∀ i < L, ∀ j < L, p i = p j → i = j) :
    ∃ (σ : Fin M → Branch) (hσ : G.IsSel σ), (G.toFMap hcop σ hσ).ClosedWalk L p ∧
      (G.toFMap hcop σ hσ).prodA L p = lprodA L q ∧ (G.toFMap hcop σ hσ).prodD L p = lprodD L q ∧
      ∀ i < L, (G.toFMap hcop σ hσ).coefB (p i) = (q i).b := by
  obtain ⟨σ, hσ, hkey⟩ := G.u8_sel_of_simple hc hs
  have hbr : ∀ i < L, (G.toFMap hcop σ hσ).br (p i) = some (q i) := by
    intro i hi
    have ha : G.ActiveClass (p i) := ⟨q i, (hc.2.2 i hi).1⟩
    rw [u8_br_act G hcop σ hσ ha, hkey i hi]
  refine ⟨σ, hσ, ⟨hc.1, hc.2.1, fun i hi => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨-, hta, hmod⟩ := hc.2.2 i hi
    exact ⟨q i, hbr i hi, (u8_activeClass G hcop σ hσ _).mpr hta, hmod⟩
  · unfold FMap.prodA lprodA
    exact Finset.prod_congr rfl fun i hi =>
      FMap.coefA_of _ (hbr i (Finset.mem_range.mp hi))
  · unfold FMap.prodD lprodD
    exact Finset.prod_congr rfl fun i hi =>
      FMap.coefD_of _ (hbr i (Finset.mem_range.mp hi))
  · intro i hi
    exact FMap.coefB_of _ (hbr i hi)

/-! ### Splitting a cycle -/

private lemma u8_prod_splice {α : Type*} [CommMonoid α] (f : ℕ → α) (a l r : ℕ) :
    ∏ i ∈ Finset.range (a + l + r), f i =
      (∏ i ∈ Finset.range l, f (a + i)) *
        ∏ i ∈ Finset.range (a + r), (if i < a then f i else f (i + l)) := by
  rw [Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add]
  have h1 : ∏ i ∈ Finset.range a, (if i < a then f i else f (i + l)) = ∏ i ∈ Finset.range a, f i :=
    Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  have h2 : ∏ i ∈ Finset.range r, (if a + i < a then f (a + i) else f (a + i + l)) =
      ∏ i ∈ Finset.range r, f (a + l + i) :=
    Finset.prod_congr rfl fun i _ => by
      rw [ite_eq_right (by omega)]; congr 1; omega
  rw [h1, h2, mul_left_comm, mul_assoc]

private lemma u8_sum_splice {α : Type*} [AddCommMonoid α] (f : ℕ → α) (a l r : ℕ) :
    ∑ i ∈ Finset.range (a + l + r), f i =
      (∑ i ∈ Finset.range l, f (a + i)) +
        ∑ i ∈ Finset.range (a + r), (if i < a then f i else f (i + l)) := by
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ i ∈ Finset.range a, (if i < a then f i else f (i + l)) = ∑ i ∈ Finset.range a, f i :=
    Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  have h2 : ∑ i ∈ Finset.range r, (if a + i < a then f (a + i) else f (a + i + l)) =
      ∑ i ∈ Finset.range r, f (a + l + i) :=
    Finset.sum_congr rfl fun i _ => by
      rw [ite_eq_right (by omega)]; congr 1; omega
  rw [h1, h2]; abel

/-- The spliced label sequence (unchanged before `a`, shifted by `l` after it). -/
private def u8_cutq (q : ℕ → Branch) (a l : ℕ) : ℕ → Branch := fun i => if i < a then q i else q (i + l)

/-- The spliced vertex sequence. -/
private def u8_cutp (p : ℕ → Fin M) (a l : ℕ) : ℕ → Fin M := fun i => if i ≤ a then p i else p (i + l)

private lemma u8_cut_prod {α : Type*} [CommMonoid α] (g : Branch → α) (q : ℕ → Branch) (a l r : ℕ) :
    ∏ i ∈ Finset.range (a + l + r), g (q i) =
      (∏ i ∈ Finset.range l, g (q (a + i))) *
        ∏ i ∈ Finset.range (a + r), g (u8_cutq q a l i) := by
  rw [u8_prod_splice (fun i => g (q i)) a l r]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by unfold u8_cutq; split_ifs <;> rfl

private lemma u8_cut_sum {α : Type*} [AddCommMonoid α] (g : Branch → α) (q : ℕ → Branch) (a l r : ℕ) :
    ∑ i ∈ Finset.range (a + l + r), g (q i) =
      (∑ i ∈ Finset.range l, g (q (a + i))) +
        ∑ i ∈ Finset.range (a + r), g (u8_cutq q a l i) := by
  rw [u8_sum_splice (fun i => g (q i)) a l r]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by unfold u8_cutq; split_ifs <;> rfl

/-- Removing the cycle `p a = p (a + l)` from a walk gives a walk. The predicate `E` is the property of the edges (`Edge` or tight edge). -/
private lemma u8_cut_walk (E : Fin M → Branch → Fin M → Prop) {a l r : ℕ} {p : ℕ → Fin M}
    {q : ℕ → Branch} (hw : ∀ i < a + l + r, E (p i) (q i) (p (i + 1))) (hab : p a = p (a + l)) :
    ∀ i < a + r, E (u8_cutp p a l i) (u8_cutq q a l i) (u8_cutp p a l (i + 1)) := by
  intro i hi
  unfold u8_cutp u8_cutq
  rcases lt_trichotomy i a with h | rfl | h
  · rw [ite_eq_left h.le, ite_eq_left h, ite_eq_left (by omega)]
    exact hw i (by omega)
  · rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _), ite_eq_right (by omega), hab,
      show i + 1 + l = i + l + 1 by omega]
    exact hw (i + l) (by omega)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show i + 1 + l = i + l + 1 by omega]
    exact hw (i + l) (by omega)

private lemma u8_mod_lt {L : ℕ} (hL : 1 ≤ L) (i : ℕ) : i % L < L := Nat.mod_lt _ (by omega)

/-- [`F7.U8`] Splitting a cycle into simple cycles (the core of a proposition of the written proof): a cycle is either simple (the vertices `p 0, …, p (L-1)` are
pairwise distinct) or splits into two strictly shorter cycles, with `A`, `D` multiplied and `T` added. -/
lemma cycle_split {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch} (hc : G.ClosedWalk L p q) :
    (∀ i < L, ∀ j < L, p i = p j → i = j) ∨
      ∃ L₁ p₁ q₁ L₂ p₂ q₂, G.ClosedWalk L₁ p₁ q₁ ∧ G.ClosedWalk L₂ p₂ q₂ ∧
        L₁ < L ∧ L₂ < L ∧
        lprodA L q = lprodA L₁ q₁ * lprodA L₂ q₂ ∧ lprodD L q = lprodD L₁ q₁ * lprodD L₂ q₂ ∧
        lsumB L q = lsumB L₁ q₁ + lsumB L₂ q₂ := by
  by_cases hs : ∀ i < L, ∀ j < L, p i = p j → i = j
  · exact Or.inl hs
  right
  push Not at hs
  obtain ⟨i, hi, j, hj, hpij, hne⟩ := hs
  have : ∃ a b, a < b ∧ b < L ∧ p a = p b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, hj, hpij⟩
    · exact ⟨j, i, h, hi, hpij.symm⟩
  obtain ⟨a, b, hab, hbL, hpab⟩ := this
  obtain ⟨l, rfl⟩ : ∃ l, b = a + l := ⟨b - a, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, L = a + l + r := ⟨L - (a + l), by omega⟩
  obtain ⟨-, hL0, hw⟩ := hc
  refine ⟨l, fun i => p (a + i), fun i => q (a + i), a + r, u8_cutp p a l, u8_cutq q a l,
    ⟨by omega, by simpa using hpab.symm, fun i hi => hw (a + i) (by omega)⟩,
    ⟨by omega, ?_, u8_cut_walk G.Edge hw hpab⟩, by omega, by omega, ?_, ?_, ?_⟩
  · unfold u8_cutp
    rw [ite_eq_right (by omega), ite_eq_left (Nat.zero_le _), show a + r + l = a + l + r by omega, hL0]
  · exact u8_cut_prod (fun β => β.A) q a l r
  · exact u8_cut_prod (fun β => β.d) q a l r
  · exact u8_cut_sum (fun β => β.b) q a l r

/-! ### Following a neutral cycle -/

private lemma u8_modEq_of_cls {y : ℕ} {s : Fin M} (h : G.cls y = s) :
    (y : ℤ) ≡ ((s : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
  have h' : y % M = s := congrArg Fin.val h
  apply Int.natCast_modEq_iff.mpr
  unfold Nat.ModEq
  rw [h', Nat.mod_eq_of_lt s.2]

/-- `K` rounds of a neutral cycle: a positive integer `x` of the class `p 0` follows them, and the value is `x + Σ b`. -/
private lemma u8_neutral_follow (hcop : G.CopF1) {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch}
    (hc : G.ClosedWalk L p q) (heq : lprodA L q = lprodD L q) {x : ℕ} (hx : 1 ≤ x)
    (hxs : G.cls x = p 0) (K : ℕ) :
    G.Path x (K * L) (lorb (fun i => q (i % L)) x) ∧
      (∀ i ≤ K * L, G.cls (lorb (fun i => q (i % L)) x i) = p (i % L)) ∧
      (lorb (fun i => q (i % L)) x (K * L) : ℤ) = x + K * lsumB L q := by
  have hL := hc.1
  have hone := fun i (hi : i < L) => G.coef_one_of_neutral hcop hc heq hi
  have hD1 : lprodD L q = 1 := Finset.prod_eq_one fun i hi => (hone i (Finset.mem_range.mp hi)).2
  have hw := G.walk_rep hc K
  obtain ⟨hAr, hDr, hBr⟩ := lprod_rep L q K
  obtain ⟨r, hr0, hr⟩ := G.cyl hcop (K * L) (fun i => p (i % L)) (fun i => q (i % L)) hw
  rw [hDr, hD1, one_pow, mul_one] at hr
  have hxr : (x : ℤ) ≡ r [ZMOD (M : ℤ)] := by
    refine (G.u8_modEq_of_cls hxs).trans ?_
    simpa using hr0.symm
  have hf := hr x hx hxr
  obtain ⟨hpath, hpos⟩ := G.follow_path hw hx hf
  refine ⟨hpath, hf, ?_⟩
  rw [← hBr]
  have key : ∀ n ≤ K * L, (lorb (fun i => q (i % L)) x n : ℤ) =
      x + ∑ i ∈ Finset.range n, (q (i % L)).b := by
    intro n
    induction n with
    | zero => intro _; simp [lorb]
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ← add_assoc, ← ih (by omega)]
      have hmem : q (n % L) ∈ G.br (p (n % L)) := (hw n (by omega)).1
      obtain ⟨hspec, -⟩ := G.brApp_spec hmem _ (hpos n (by omega)) (hf n (by omega))
      obtain ⟨hA1, hd1⟩ := hone (n % L) (u8_mod_lt hL n)
      rw [hA1, hd1] at hspec
      show ((brApp (q (n % L)) (lorb (fun i => q (i % L)) x n) : ℕ) : ℤ) = _
      push_cast at hspec
      linarith
  exact key _ le_rfl

/-- [`F7.U8`] Following a neutral cycle for `K` rounds increases the value by `T(w)` per round (`CopF1`; `x` is a positive integer of the class `p 0`). -/
lemma neutral_shift (hcop : G.CopF1) {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch}
    (hc : G.ClosedWalk L p q) (heq : lprodA L q = lprodD L q) {x : ℕ} (hx : 1 ≤ x)
    (hxs : G.cls x = p 0) (K : ℕ) :
    G.Path x (K * L) (lorb (fun i => q (i % L)) x) ∧
      (lorb (fun i => q (i % L)) x (K * L) : ℤ) = x + K * lsumB L q := by
  obtain ⟨h1, -, h3⟩ := G.u8_neutral_follow hcop hc heq hx hxs K
  exact ⟨h1, h3⟩

/-! ### The potential on tight edges (of Bellman–Ford type) -/

/-- A tight edge: `Edge s β t` with `A h_t = d h_s`. -/
private def u8_Tight (h : Fin M → ℕ) (s : Fin M) (β : Branch) (t : Fin M) : Prop :=
  G.Edge s β t ∧ β.A * h t = β.d * h s

/-- The weight `h_t b / d` of a tight edge. -/
private noncomputable def u8_wt (h : Fin M → ℕ) (β : Branch) (t : Fin M) : ℚ :=
  (h t : ℚ) * (β.b : ℚ) / (β.d : ℚ)

/-- The sum of the weights of a walk. -/
private noncomputable def u8_W (h : Fin M → ℕ) (L : ℕ) (p : ℕ → Fin M) (q : ℕ → Branch) : ℚ :=
  ∑ i ∈ Finset.range L, u8_wt h (q i) (p (i + 1))

open Classical in
/-- All tight edges starting at the class `s` (finite). -/
private noncomputable def u8_tedges (h : Fin M → ℕ) (s : Fin M) : Finset (Branch × Fin M) :=
  ((G.br s) ×ˢ (Finset.univ : Finset (Fin M))).filter (fun e => G.u8_Tight h s e.1 e.2)

/-- The maximum weight of the tight walks of length `≤ n` (`≥ 0` by the walk of length 0). -/
private noncomputable def u8_f (h : Fin M → ℕ) : ℕ → Fin M → ℚ
  | 0 => fun _ => 0
  | n + 1 => fun s =>
    (insert 0 ((G.u8_tedges h s).image (fun e => u8_wt h e.1 e.2 + u8_f h n e.2))).max'
      (Finset.insert_nonempty _ _)

private lemma u8_f_succ (h : Fin M → ℕ) (n : ℕ) (s : Fin M) :
    G.u8_f h (n + 1) s =
      (insert 0 ((G.u8_tedges h s).image (fun e => u8_wt h e.1 e.2 + G.u8_f h n e.2))).max'
        (Finset.insert_nonempty _ _) := rfl

private lemma u8_f_nonneg (h : Fin M → ℕ) (n : ℕ) (s : Fin M) : 0 ≤ G.u8_f h n s := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [u8_f_succ]
    exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private lemma u8_mem_tedges {h : Fin M → ℕ} {s t : Fin M} {β : Branch} (ht : G.u8_Tight h s β t) :
    (β, t) ∈ G.u8_tedges h s := by
  classical
  unfold u8_tedges
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_product.mpr ⟨ht.1.1, Finset.mem_univ _⟩, ht⟩

private lemma u8_le_f_succ {h : Fin M → ℕ} {s t : Fin M} {β : Branch} (ht : G.u8_Tight h s β t)
    (n : ℕ) : u8_wt h β t + G.u8_f h n t ≤ G.u8_f h (n + 1) s := by
  classical
  rw [u8_f_succ]
  apply Finset.le_max'
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨(β, t), G.u8_mem_tedges ht, rfl⟩

/-- Upper bound: the weight of a tight walk of length `≤ n` is at most `f n`. -/
private lemma u8_W_le_f (h : Fin M → ℕ) :
    ∀ n (L : ℕ) (p : ℕ → Fin M) (q : ℕ → Branch), L ≤ n →
      (∀ i < L, G.u8_Tight h (p i) (q i) (p (i + 1))) → u8_W h L p q ≤ G.u8_f h n (p 0) := by
  intro n
  induction n with
  | zero =>
    intro L p q hL _
    obtain rfl : L = 0 := by omega
    simp [u8_W, u8_f]
  | succ n ih =>
    intro L p q hL hw
    cases L with
    | zero => simpa [u8_W] using G.u8_f_nonneg h (n + 1) (p 0)
    | succ L =>
      have h1 := ih L (fun i => p (i + 1)) (fun i => q (i + 1)) (by omega)
        (fun i hi => hw (i + 1) (by omega))
      have h2 := G.u8_le_f_succ (hw 0 (by omega)) n
      have e : u8_W h (L + 1) p q = u8_W h L (fun i => p (i + 1)) (fun i => q (i + 1)) +
          u8_wt h (q 0) (p 1) := Finset.sum_range_succ' _ _
      rw [e]
      linarith

/-- Realization: `f n s` is the weight of a tight walk of length `≤ n`. -/
private lemma u8_f_real (h : Fin M → ℕ) :
    ∀ n (s : Fin M), ∃ (L : ℕ) (p : ℕ → Fin M) (q : ℕ → Branch), L ≤ n ∧
      (∀ i < L, G.u8_Tight h (p i) (q i) (p (i + 1))) ∧ p 0 = s ∧ u8_W h L p q = G.u8_f h n s := by
  intro n
  induction n with
  | zero =>
    intro s
    exact ⟨0, fun _ => s, fun _ => ⟨1, 0, 1⟩, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      rfl, by simp [u8_W, u8_f]⟩
  | succ n ih =>
    intro s
    classical
    have hmem := Finset.max'_mem (insert 0 ((G.u8_tedges h s).image
      (fun e => u8_wt h e.1 e.2 + G.u8_f h n e.2))) (Finset.insert_nonempty _ _)
    rw [← u8_f_succ] at hmem
    rcases Finset.mem_insert.mp hmem with h0 | h0
    · exact ⟨0, fun _ => s, fun _ => ⟨1, 0, 1⟩, Nat.zero_le _,
        fun i hi => absurd hi (Nat.not_lt_zero _), rfl, by simp [u8_W, h0]⟩
    · obtain ⟨⟨β, t⟩, he, hv⟩ := Finset.mem_image.mp h0
      have het : G.u8_Tight h s β t := by
        unfold u8_tedges at he
        exact (Finset.mem_filter.mp he).2
      obtain ⟨L, p, q, hL, hw, hp0, hW⟩ := ih t
      refine ⟨L + 1, fun i => match i with | 0 => s | i + 1 => p i,
        fun i => match i with | 0 => β | i + 1 => q i, by omega, ?_, rfl, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa [hp0] using het
        | succ i => exact hw i (by omega)
      · rw [← hv]
        have e : u8_W h (L + 1) (fun i => match i with | 0 => s | i + 1 => p i)
            (fun i => match i with | 0 => β | i + 1 => q i) = u8_W h L p q + u8_wt h β (p 0) :=
          Finset.sum_range_succ' _ _
        rw [e, hW, hp0]
        ring

/-- The weight of a tight cycle is 0 (`CopF1`, and `T = 0` for neutral cycles). -/
private lemma u8_tight_cycle_W (hcop : G.CopF1) (h : Fin M → ℕ)
    (hT : ∀ L p q, G.ClosedWalk L p q → lprodA L q = lprodD L q → lsumB L q = 0)
    {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch} (hL : 1 ≤ L) (hcl : p L = p 0)
    (hw : ∀ i < L, G.u8_Tight h (p i) (q i) (p (i + 1))) : u8_W h L p q = 0 := by
  have hc : G.ClosedWalk L p q := ⟨hL, hcl, fun i hi => (hw i hi).1⟩
  have hA : ∀ i < L, 1 ≤ (q i).A := fun i hi => G.F1 _ _ (hw i hi).1.1
  have hd : ∀ i < L, 1 ≤ (q i).d := fun i hi => (G.F2 _ _ (hw i hi).1.1).1
  by_cases h0 : h (p 0) = 0
  · have hz : ∀ i ≤ L, h (p i) = 0 := by
      intro i
      induction i with
      | zero => intro _; exact h0
      | succ i ih =>
        intro hi
        have := (hw i (by omega)).2
        rw [ih (by omega), mul_zero] at this
        rcases Nat.mul_eq_zero.mp this with h1 | h1
        · have := hA i (by omega); omega
        · exact h1
    unfold u8_W u8_wt
    exact Finset.sum_eq_zero fun i hi => by
      rw [hz (i + 1) (by have := Finset.mem_range.mp hi; omega)]; simp
  · have hpos : ∀ i ≤ L, 0 < h (p i) := by
      intro i
      induction i with
      | zero => intro _; omega
      | succ i ih =>
        intro hi
        have e := (hw i (by omega)).2
        have : 0 < (q i).d * h (p i) := Nat.mul_pos (hd i (by omega)) (ih (by omega))
        rw [← e] at this
        exact Nat.pos_of_mul_pos_left this
    -- neutral: A(w) ∏ h(p(i+1)) = D(w) ∏ h(p i)
    have hprod : lprodA L q * ∏ i ∈ Finset.range L, h (p (i + 1)) =
        lprodD L q * ∏ i ∈ Finset.range L, h (p i) := by
      unfold lprodA lprodD
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi => (hw i (Finset.mem_range.mp hi)).2
    have hshift : ∏ i ∈ Finset.range L, h (p (i + 1)) = ∏ i ∈ Finset.range L, h (p i) := by
      have e1 := Finset.prod_range_succ' (fun i => h (p i)) L
      have e2 := Finset.prod_range_succ (fun i => h (p i)) L
      rw [e2, hcl] at e1
      exact (mul_right_cancel₀ (Nat.pos_iff_ne_zero.mp (Nat.pos_of_ne_zero h0)) e1).symm
    rw [hshift] at hprod
    have hPpos : 0 < ∏ i ∈ Finset.range L, h (p i) :=
      Finset.prod_pos fun i hi => hpos i (by have := Finset.mem_range.mp hi; omega)
    have heq : lprodA L q = lprodD L q := Nat.eq_of_mul_eq_mul_right hPpos hprod
    have hone := fun i (hi : i < L) => G.coef_one_of_neutral hcop hc heq hi
    have hconst : ∀ i ≤ L, h (p i) = h (p 0) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have e := (hw i (by omega)).2
        rw [(hone i (by omega)).1, (hone i (by omega)).2, one_mul, one_mul] at e
        rw [e, ih (by omega)]
    have hT0 := hT L p q hc heq
    unfold u8_W u8_wt
    have : ∀ i ∈ Finset.range L, (h (p (i + 1)) : ℚ) * ((q i).b : ℚ) / ((q i).d : ℚ) =
        (h (p 0) : ℚ) * ((q i).b : ℚ) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [hconst (i + 1) (by omega), (hone i hi').2]
      simp
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    have : (∑ i ∈ Finset.range L, ((q i).b : ℚ)) = ((lsumB L q : ℤ) : ℚ) := by
      unfold lsumB; push_cast; rfl
    rw [this, hT0]
    simp

/-- Removing one cycle does not change the weight. -/
private lemma u8_W_cut (hcop : G.CopF1) (h : Fin M → ℕ)
    (hT : ∀ L p q, G.ClosedWalk L p q → lprodA L q = lprodD L q → lsumB L q = 0)
    {a l r : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch} (hl : 1 ≤ l)
    (hw : ∀ i < a + l + r, G.u8_Tight h (p i) (q i) (p (i + 1))) (hab : p a = p (a + l)) :
    u8_W h (a + l + r) p q = u8_W h (a + r) (u8_cutp p a l) (u8_cutq q a l) := by
  have hcyc : u8_W h l (fun i => p (a + i)) (fun i => q (a + i)) = 0 :=
    G.u8_tight_cycle_W hcop h hT hl (by simpa using hab.symm) (fun i hi => hw (a + i) (by omega))
  unfold u8_W at hcyc ⊢
  rw [u8_sum_splice (fun i => u8_wt h (q i) (p (i + 1))) a l r]
  rw [show (∑ i ∈ Finset.range l, u8_wt h (q (a + i)) (p (a + i + 1))) = 0 from hcyc, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold u8_cutp u8_cutq
  by_cases hi : i < a
  · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left (show i + 1 ≤ a by omega)]
  · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right (show ¬ i + 1 ≤ a by omega),
      show i + 1 + l = i + l + 1 by omega]

private lemma u8_f_stable (hcop : G.CopF1) (h : Fin M → ℕ)
    (hT : ∀ L p q, G.ClosedWalk L p q → lprodA L q = lprodD L q → lsumB L q = 0) (s : Fin M) :
    G.u8_f h (M + 1) s ≤ G.u8_f h M s := by
  obtain ⟨L, p, q, hL, hw, hp0, hW⟩ := G.u8_f_real h (M + 1) s
  rw [← hW, ← hp0]
  by_cases hLM : L ≤ M
  · exact G.u8_W_le_f h M L p q hLM hw
  obtain rfl : L = M + 1 := by omega
  obtain ⟨i, j, hij, hpij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (M + 1) => p i) (by simp)
  have : ∃ a b, a < b ∧ b ≤ M ∧ p a = p b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h' | h'
    · exact ⟨i, j, h', by omega, hpij⟩
    · exact ⟨j, i, h', by omega, hpij.symm⟩
  obtain ⟨a, b, hab, hbM, hpab⟩ := this
  obtain ⟨l, rfl⟩ : ∃ l, b = a + l := ⟨b - a, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, M + 1 = a + l + r := ⟨M + 1 - (a + l), by omega⟩
  rw [hr] at hw ⊢
  rw [G.u8_W_cut hcop h hT (by omega) hw hpab]
  have h0 : u8_cutp p a l 0 = p 0 := by unfold u8_cutp; rw [ite_eq_left (Nat.zero_le _)]
  rw [← h0]
  exact G.u8_W_le_f h M (a + r) _ _ (by omega) (u8_cut_walk (G.u8_Tight h) hw hpab)

set_option linter.unusedVariables false in
/-- [`F7.U8`] The potential on tight edges ((ii) of `F7.z44_B*`): from `CopF1` (used so that the labels of a tight cycle have `A = d = 1` and `h` is constant on the cycle), a weak potential `h`, and `T = 0` for neutral cycles,
there are rationals `c_s ≥ 0` with `h_t b / d + c_t ≤ c_s` on every tight edge `A h_t = d h_s`. -/
lemma tight_potential (hcop : G.CopF1) (h : Fin M → ℕ) (hh : ∀ s β t, G.Edge s β t → β.A * h t ≤ β.d * h s)
    (hT : ∀ L p q, G.ClosedWalk L p q → lprodA L q = lprodD L q → lsumB L q = 0) :
    ∃ c : Fin M → ℚ, (∀ s, 0 ≤ c s) ∧ ∀ s β t, G.Edge s β t → β.A * h t = β.d * h s →
      (h t : ℚ) * (β.b : ℚ) / (β.d : ℚ) + c t ≤ c s := by
  -- The weak potential inequality `hh` is not used (tight edges from a vertex with `h_s = 0` are also handled, with weight 0).
  refine ⟨G.u8_f h M, G.u8_f_nonneg h M, fun s β t he heq => ?_⟩
  have h1 := G.u8_le_f_succ (show G.u8_Tight h s β t from ⟨he, heq⟩) M
  have h2 := G.u8_f_stable hcop h hT s
  unfold u8_wt at h1
  linarith

/-! ### Parts of `F7.z44_B*` -/

/-- The main part of `F7.z44_B1`. -/
private lemma u8_B1 (hcop : G.CopF1) {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch}
    (hc : G.ClosedWalk L p q) (heq : lprodA L q = lprodD L q) :
    0 ≤ lsumB L q ∧ (M : ℤ) ∣ lsumB L q := by
  have hM := G.two_le
  set x : ℕ := (p 0 : ℕ) + M with hxdef
  have hx : 1 ≤ x := by omega
  have hxs : G.cls x = p 0 := by
    apply Fin.ext
    show ((p 0 : ℕ) + M) % M = p 0
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (p 0).2]
  constructor
  · by_contra hneg
    have hlt : lsumB L q ≤ -1 := by omega
    obtain ⟨-, hv⟩ := G.neutral_shift hcop hc heq hx hxs (x + 1)
    have h0 : (0 : ℤ) ≤ (lorb (fun i => q (i % L)) x ((x + 1) * L) : ℤ) := Int.natCast_nonneg _
    rw [hv] at h0
    push_cast at h0
    nlinarith
  · obtain ⟨-, hf, hv⟩ := G.u8_neutral_follow hcop hc heq hx hxs 1
    have hcl := hf (1 * L) le_rfl
    rw [one_mul, Nat.mod_self] at hcl
    rw [one_mul] at hv
    have h1 := G.u8_modEq_of_cls hcl
    have h2 := G.u8_modEq_of_cls hxs
    have h3 := (h2.trans h1.symm).dvd
    rw [hv] at h3
    simpa using h3

/-- (b)$_G$ ⇒ (b)$_{g_\sigma}$. -/
private lemma u8_condB_sel (hcop : G.CopF1) (hB : G.CondB) (σ : Fin M → Branch) (hσ : G.IsSel σ) :
    (G.toFMap hcop σ hσ).CondB := by
  obtain ⟨C, hC⟩ := hB
  exact ⟨C, fun n j hn hact => hC n j _ hn (G.sel_path hcop σ hσ n j hact)⟩

/-- Reduction to simple cycles: if a property `P(A, D, T)` of cycles passes to one of the two parts of a splitting, it holds for a simple cycle. -/
private lemma u8_reduce (P : ℕ → ℕ → ℤ → Prop)
    (hP : ∀ A₁ D₁ T₁ A₂ D₂ T₂, P (A₁ * A₂) (D₁ * D₂) (T₁ + T₂) → P A₁ D₁ T₁ ∨ P A₂ D₂ T₂) :
    ∀ L (p : ℕ → Fin M) (q : ℕ → Branch), G.ClosedWalk L p q →
      P (lprodA L q) (lprodD L q) (lsumB L q) →
      ∃ L' p' q', G.ClosedWalk L' p' q' ∧ (∀ i < L', ∀ j < L', p' i = p' j → i = j) ∧
        P (lprodA L' q') (lprodD L' q') (lsumB L' q') := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro p q hc hp
    rcases G.cycle_split hc with hs | ⟨L₁, p₁, q₁, L₂, p₂, q₂, h₁, h₂, hl₁, hl₂, eA, eD, eT⟩
    · exact ⟨L, p, q, hc, hs, hp⟩
    · rw [eA, eD, eT] at hp
      rcases hP _ _ _ _ _ _ hp with h | h
      · exact ih L₁ hl₁ p₁ q₁ h₁ h
      · exact ih L₂ hl₂ p₂ q₂ h₂ h

/-- If (b) holds for every $g_\sigma$, then $G$ has no expanding cycle. -/
private lemma u8_noExp_of_sel (hcop : G.CopF1)
    (hs : ∀ (σ : Fin M → Branch) (hσ : G.IsSel σ), (G.toFMap hcop σ hσ).CondB) : G.NoExpanding := by
  intro L p q hc
  by_contra hlt
  push Not at hlt
  obtain ⟨L', p', q', hc', hsimp, hP⟩ := G.u8_reduce (fun A D _ => D < A)
    (fun A₁ D₁ _ A₂ D₂ _ h => by
      by_contra hn
      push Not at hn
      exact absurd h (not_lt.mpr (Nat.mul_le_mul hn.1 hn.2))) L p q hc hlt
  obtain ⟨σ, hσ, hcw, eA, eD, -⟩ := G.simple_cycle_sel hcop hc' hsimp
  have := FMap.condB_to_condC _ (hs σ hσ) L' p' hcw
  rw [eA, eD] at this
  omega

private lemma u8_lprod_one (hcop : G.CopF1) {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch}
    (hc : G.ClosedWalk L p q) (heq : lprodA L q = lprodD L q) :
    lprodA L q = 1 ∧ lprodD L q = 1 := by
  have hone := fun i (hi : i < L) => G.coef_one_of_neutral hcop hc heq hi
  exact ⟨Finset.prod_eq_one fun i hi => (hone i (Finset.mem_range.mp hi)).1,
    Finset.prod_eq_one fun i hi => (hone i (Finset.mem_range.mp hi)).2⟩

/-- If there is a neutral cycle with `T ≠ 0`, there is a simple neutral cycle with `T > 0`. -/
private lemma u8_simple_neutral (hcop : G.CopF1) {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch}
    (hc : G.ClosedWalk L p q) (heq : lprodA L q = lprodD L q) (hT : lsumB L q ≠ 0) :
    ∃ L' p' q', G.ClosedWalk L' p' q' ∧ (∀ i < L', ∀ j < L', p' i = p' j → i = j) ∧
      lprodA L' q' = lprodD L' q' ∧ 0 < lsumB L' q' := by
  obtain ⟨hA1, hD1⟩ := G.u8_lprod_one hcop hc heq
  obtain ⟨L', p', q', hc', hsimp, hA', hD', hT'⟩ := G.u8_reduce
    (fun A D T => A = 1 ∧ D = 1 ∧ T ≠ 0)
    (fun A₁ D₁ T₁ A₂ D₂ T₂ h => by
      obtain ⟨hA, hD, hT⟩ := h
      obtain ⟨hA₁, hA₂⟩ := mul_eq_one.mp hA
      obtain ⟨hD₁, hD₂⟩ := mul_eq_one.mp hD
      by_cases h₁ : T₁ = 0
      · exact Or.inr ⟨hA₂, hD₂, by rw [h₁, zero_add] at hT; exact hT⟩
      · exact Or.inl ⟨hA₁, hD₁, h₁⟩) L p q hc ⟨hA1, hD1, hT⟩
  have heq' : lprodA L' q' = lprodD L' q' := by rw [hA', hD']
  have h0 := (G.u8_B1 hcop hc' heq').1
  exact ⟨L', p', q', hc', hsimp, heq', lt_of_le_of_ne h0 (Ne.symm hT')⟩

/-- Under (b)$_G$, `T` of every neutral cycle is 0. -/
private lemma u8_neutralT_of_condB (hcop : G.CopF1) (hB : G.CondB) :
    ∀ L p q, G.ClosedWalk L p q → lprodA L q = lprodD L q → lsumB L q = 0 := by
  intro L p q hc heq
  by_contra hT
  obtain ⟨C, hC⟩ := hB
  have hTpos : 0 < lsumB L q := lt_of_le_of_ne (G.u8_B1 hcop hc heq).1 (Ne.symm hT)
  have hM := G.two_le
  set x : ℕ := (p 0 : ℕ) + M with hxdef
  have hx : 1 ≤ x := by omega
  have hxs : G.cls x = p 0 := by
    apply Fin.ext
    show ((p 0 : ℕ) + M) % M = p 0
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (p 0).2]
  obtain ⟨hpath, hv⟩ := G.neutral_shift hcop hc heq hx hxs (C * x + C + 1)
  have hb := hC x _ _ hx hpath
  have hb' : (lorb (fun i => q (i % L)) x ((C * x + C + 1) * L) : ℤ) ≤ C * x + C := by
    exact_mod_cast hb
  rw [hv] at hb'
  push_cast at hb'
  nlinarith

/-- If (b) holds for every $g_\sigma$, then `T` of every neutral cycle is 0. -/
private lemma u8_neutralT_of_sel (hcop : G.CopF1)
    (hs : ∀ (σ : Fin M → Branch) (hσ : G.IsSel σ), (G.toFMap hcop σ hσ).CondB) :
    ∀ L p q, G.ClosedWalk L p q → lprodA L q = lprodD L q → lsumB L q = 0 := by
  intro L₀ p₀ q₀ hc₀ heq₀
  by_contra hT₀
  obtain ⟨L, p, q, hc, hsimp, heq, hTpos⟩ := G.u8_simple_neutral hcop hc₀ heq₀ hT₀
  obtain ⟨σ, hσ, hkey⟩ := G.u8_sel_of_simple hc hsimp
  obtain ⟨C, hC⟩ := hs σ hσ
  have hM := G.two_le
  have hL := hc.1
  set x : ℕ := (p 0 : ℕ) + M with hxdef
  have hx : 1 ≤ x := by omega
  have hxs : G.cls x = p 0 := by
    apply Fin.ext
    show ((p 0 : ℕ) + M) % M = p 0
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (p 0).2]
  set K := C * x + C + 1
  obtain ⟨hpath, hf, hv⟩ := G.u8_neutral_follow hcop hc heq hx hxs K
  -- the orbit of `g_σ` agrees with `lorb`
  have horb : ∀ n ≤ K * L, (G.toFMap hcop σ hσ).step^[n] x = lorb (fun i => q (i % L)) x n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [Function.iterate_succ_apply', ih (by omega)]
      have ha := (hpath.2 n (by omega)).1
      rw [u8_step G hcop σ hσ ha.2, hf n (by omega), hkey _ (u8_mod_lt hL n)]
      rfl
  have hb := hC x (K * L) hx (fun i hi => by
    rw [horb i (by omega)]
    exact (u8_active G hcop σ hσ _).mpr (hpath.2 i hi).1)
  rw [horb _ le_rfl] at hb
  have hb' : (lorb (fun i => q (i % L)) x (K * L) : ℤ) ≤ C * x + C := by exact_mod_cast hb
  rw [hv] at hb'
  simp only [K] at hb'
  push_cast at hb'
  nlinarith

/-- ⇐ of `F7.z44_B2` ((iii) a weakly decreasing function and (iv) the bound on paths). -/
private lemma u8_condB_of (hcop : G.CopF1) (hne : G.NoExpanding)
    (hT : ∀ L p q, G.ClosedWalk L p q → lprodA L q = lprodD L q → lsumB L q = 0) : G.CondB := by
  obtain ⟨h, h1, hh⟩ := G.weak_potential hne
  obtain ⟨c, c0, hc⟩ := G.tight_potential hcop h hh hT
  classical
  have hM := G.two_le
  set H : ℚ := ∑ s, (h s : ℚ) with hHdef
  set Cc : ℚ := ∑ s, c s with hCcdef
  set Bb : ℚ := ∑ β ∈ G.allBr, |(β.b : ℚ)| with hBbdef
  set Am : ℚ := ∑ β ∈ G.allBr, (β.A : ℚ) with hAmdef
  have hHs : ∀ s, (h s : ℚ) ≤ H := fun s =>
    Finset.single_le_sum (f := fun s => (h s : ℚ)) (fun _ _ => by positivity) (Finset.mem_univ s)
  have hCs : ∀ s, c s ≤ Cc := fun s =>
    Finset.single_le_sum (f := c) (fun s _ => c0 s) (Finset.mem_univ s)
  have hall : ∀ s, ∀ β ∈ G.br s, β ∈ G.allBr := fun s β hβ => by
    unfold allBr
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hβ⟩
  have hBb : ∀ s, ∀ β ∈ G.br s, |(β.b : ℚ)| ≤ Bb := fun s β hβ =>
    Finset.single_le_sum (f := fun β : Branch => |(β.b : ℚ)|) (fun _ _ => abs_nonneg _) (hall s β hβ)
  have hAm : ∀ s, ∀ β ∈ G.br s, (β.A : ℚ) ≤ Am := fun s β hβ =>
    Finset.single_le_sum (f := fun β : Branch => (β.A : ℚ)) (fun _ _ => by positivity) (hall s β hβ)
  have H0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
  have Cc0 : 0 ≤ Cc := Finset.sum_nonneg fun s _ => c0 s
  have Bb0 : 0 ≤ Bb := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have Am0 : 0 ≤ Am := Finset.sum_nonneg fun _ _ => by positivity
  set Φ : ℕ → ℚ := fun y => (h (G.cls y) : ℚ) * y + c (G.cls y) with hΦdef
  set n0 : ℚ := H * Bb + M * Cc with hn0def
  set B' : ℚ := H * (Am * n0 + Bb) + Cc with hB'def
  have n00 : 0 ≤ n0 := by positivity
  -- the formula for one step
  have hspec : ∀ x β, 1 ≤ x → β ∈ G.br (G.cls x) →
      ((brApp β x : ℕ) : ℚ) * β.d = β.A * x + β.b ∧ (1 : ℚ) ≤ β.d := by
    intro x β hx hβ
    obtain ⟨e, -⟩ := G.brApp_spec hβ x hx rfl
    have hd := (G.F2 _ _ hβ).1
    refine ⟨?_, by exact_mod_cast hd⟩
    have e' : ((β.d : ℤ) : ℚ) * ((brApp β x : ℤ) : ℚ) = ((β.A : ℤ) : ℚ) * ((x : ℤ) : ℚ) + ((β.b : ℤ) : ℚ) := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) e
    push_cast at e'
    linarith
  have hup : ∀ x β, 1 ≤ x → β ∈ G.br (G.cls x) → ((brApp β x : ℕ) : ℚ) ≤ Am * x + Bb := by
    intro x β hx hβ
    obtain ⟨e, hd⟩ := hspec x β hx hβ
    have hy0 : (0 : ℚ) ≤ (brApp β x : ℕ) := by positivity
    have h1' : ((brApp β x : ℕ) : ℚ) ≤ ((brApp β x : ℕ) : ℚ) * β.d := le_mul_of_one_le_right hy0 hd
    have h2' : (β.A : ℚ) * x ≤ Am * x := mul_le_mul_of_nonneg_right (hAm _ β hβ) (by positivity)
    have h3' : (β.b : ℚ) ≤ Bb := (le_abs_self _).trans (hBb _ β hβ)
    linarith
  have hΦle : ∀ y : ℕ, Φ y ≤ H * y + Cc := by
    intro y
    have := mul_le_mul_of_nonneg_right (hHs (G.cls y)) (show (0 : ℚ) ≤ y by positivity)
    have := hCs (G.cls y)
    simp only [Φ]; linarith
  have hleΦ : ∀ y : ℕ, (y : ℚ) ≤ Φ y := by
    intro y
    have hh1 : (1 : ℚ) ≤ h (G.cls y) := by exact_mod_cast h1 (G.cls y)
    have := mul_le_mul_of_nonneg_right hh1 (show (0 : ℚ) ≤ y by positivity)
    have := c0 (G.cls y)
    simp only [Φ]; linarith
  -- (iii) weakly decreasing
  have hdesc : ∀ x β, G.Active x → β ∈ G.br (G.cls x) → G.ActiveClass (G.cls (brApp β x)) →
      n0 ≤ x → Φ (brApp β x) ≤ Φ x := by
    intro x β hx hβ ht hn0
    have he := G.edge_of_next hx hβ ht
    set y := brApp β x with hy
    set s := G.cls x with hs
    set t := G.cls y with ht'
    obtain ⟨e, hd⟩ := hspec x β hx.1 hβ
    have hd0 : (0 : ℚ) < β.d := by linarith
    have hx0 : (0 : ℚ) ≤ x := by positivity
    suffices hsuf : (β.d : ℚ) * Φ y ≤ (β.d : ℚ) * Φ x from le_of_mul_le_mul_left hsuf hd0
    have hlhs : (β.d : ℚ) * Φ y = (β.A : ℚ) * h t * x + (h t : ℚ) * β.b + β.d * c t := by
      simp only [Φ, ← ht']
      linear_combination (h t : ℚ) * e
    rw [hlhs]
    have hrhs : (β.d : ℚ) * Φ x = (β.d : ℚ) * h s * x + β.d * c s := by
      simp only [Φ, ← hs]; ring
    rw [hrhs]
    by_cases htight : β.A * h t = β.d * h s
    · have hct := hc s β t he htight
      have htq : (β.A : ℚ) * h t = β.d * h s := by exact_mod_cast htight
      have : (β.d : ℚ) * ((h t : ℚ) * (β.b : ℚ) / (β.d : ℚ)) = (h t : ℚ) * β.b := by
        field_simp
      have := mul_le_mul_of_nonneg_left hct hd0.le
      rw [mul_add, ‹(β.d : ℚ) * ((h t : ℚ) * (β.b : ℚ) / (β.d : ℚ)) = (h t : ℚ) * β.b›] at this
      rw [htq]; linarith
    · have hlt : β.A * h t + 1 ≤ β.d * h s := by have := hh s β t he; omega
      have hltq : (β.A : ℚ) * h t + 1 ≤ β.d * h s := by exact_mod_cast hlt
      have hb1 : (h t : ℚ) * β.b ≤ H * Bb := by
        have := mul_le_mul_of_nonneg_left (le_abs_self (β.b : ℚ)) (show (0 : ℚ) ≤ h t by positivity)
        have := mul_le_mul (hHs t) (hBb s β hβ) (abs_nonneg _) H0
        linarith
      have hdM : (β.d : ℚ) ≤ M := by
        exact_mod_cast Nat.le_of_dvd (by omega) (G.F2 _ _ hβ).2
      have hb2 : (β.d : ℚ) * c t ≤ M * Cc := mul_le_mul hdM (hCs t) (c0 t) (by positivity)
      have hb3 : (β.d : ℚ) * c s ≥ 0 := by have := c0 s; positivity
      have := mul_le_mul_of_nonneg_right hltq hx0
      nlinarith
  -- one step from a small point
  have hsmall : ∀ x β, 1 ≤ x → β ∈ G.br (G.cls x) → (x : ℚ) < n0 → Φ (brApp β x) ≤ B' := by
    intro x β hx hβ hlt
    have h1' := hup x β hx hβ
    have h2' : Am * x ≤ Am * n0 := mul_le_mul_of_nonneg_left hlt.le Am0
    have h3' := hΦle (brApp β x)
    have h4' : H * ((brApp β x : ℕ) : ℚ) ≤ H * (Am * n0 + Bb) :=
      mul_le_mul_of_nonneg_left (by linarith) H0
    simp only [B']; linarith
  refine ⟨⌈Am * H⌉₊ + ⌈Am * (Cc + B') + Bb⌉₊ + 1, ?_⟩
  rintro n j x hn ⟨hx0, hx⟩
  -- (iv) the bound on paths
  have hinv : ∀ i < j, Φ (x i) ≤ max (Φ n) B' := by
    intro i
    induction i with
    | zero => intro _; rw [hx0]; exact le_max_left _ _
    | succ i ih =>
      intro hi
      obtain ⟨ha, β, hβ, hxi⟩ := hx i (by omega)
      have ha' := (hx (i + 1) hi).1
      rw [hxi] at ha' ⊢
      by_cases hbig : n0 ≤ x i
      · exact (hdesc _ β ha hβ ha'.2 hbig).trans (ih (by omega))
      · exact (hsmall _ β ha.1 hβ (lt_of_not_ge hbig)).trans (le_max_right _ _)
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hB'0 : 0 ≤ B' := by positivity
  set C : ℕ := ⌈Am * H⌉₊ + ⌈Am * (Cc + B') + Bb⌉₊ + 1 with hCdef
  have hC1 : (⌈Am * H⌉₊ : ℚ) + ⌈Am * (Cc + B') + Bb⌉₊ + 1 = (C : ℚ) := by
    simp only [C]; push_cast; ring
  have hc1 : Am * H ≤ (⌈Am * H⌉₊ : ℚ) := Nat.le_ceil _
  have hc2 : Am * (Cc + B') + Bb ≤ (⌈Am * (Cc + B') + Bb⌉₊ : ℚ) := Nat.le_ceil _
  have hc3 : (0 : ℚ) ≤ (⌈Am * (Cc + B') + Bb⌉₊ : ℚ) := by positivity
  have hc4 : (0 : ℚ) ≤ (⌈Am * H⌉₊ : ℚ) := by positivity
  suffices hq : ((x j : ℕ) : ℚ) ≤ (C : ℚ) * n + C by exact_mod_cast hq
  cases j with
  | zero =>
    rw [hx0]
    nlinarith
  | succ j =>
    obtain ⟨ha, β, hβ, hxj⟩ := hx j (by omega)
    rw [hxj]
    have h1' := hup _ β ha.1 hβ
    have h2' : ((x j : ℕ) : ℚ) ≤ H * n + Cc + B' := by
      have := hleΦ (x j)
      have := hinv j (by omega)
      have := hΦle n
      have : max (Φ n) B' ≤ Φ n + B' := max_le (by linarith) (by
        have : 0 ≤ Φ n := le_trans (Nat.cast_nonneg n) (hleΦ n)
        linarith)
      linarith
    have h3' : Am * ((x j : ℕ) : ℚ) ≤ Am * (H * n + Cc + B') := mul_le_mul_of_nonneg_left h2' Am0
    have h4' : Am * H * n ≤ (⌈Am * H⌉₊ : ℚ) * n := mul_le_mul_of_nonneg_right hc1 (by positivity)
    rw [← hC1]
    nlinarith

end NDMap

/-! ## Proposition `F7.z44_B*` -/

/-- Proposition `F7.z44_B1`. -/
theorem z44_B1 : z44_B1_stmt := by
  intro M G hcop L p q hc heq
  exact G.u8_B1 hcop hc heq

/-- Proposition `F7.z44_B2`. -/
theorem z44_B2 : z44_B2_stmt := by
  intro M G hcop
  constructor
  · intro hB
    exact ⟨G.u8_noExp_of_sel hcop (G.u8_condB_sel hcop hB), G.u8_neutralT_of_condB hcop hB⟩
  · rintro ⟨hne, hT⟩
    exact G.u8_condB_of hcop hne hT

/-- Proposition `F7.z44_B3`. -/
theorem z44_B3 : z44_B3_stmt := by
  intro M G hcop
  constructor
  · intro hB σ hσ
    exact G.u8_condB_sel hcop hB σ hσ
  · intro hs
    exact G.u8_condB_of hcop (G.u8_noExp_of_sel hcop hs) (G.u8_neutralT_of_sel hcop hs)

end Collatz.Buchi.R3.F7
