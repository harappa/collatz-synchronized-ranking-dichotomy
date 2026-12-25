import CollatzProof.Buchi.R3.F7.Defs

/-!
# Module `F7.U9` of `R3/F7`

Proofs of the lemmas of module `F7.U9`.

Agreement in the single-valued case: `bridge` (`bridge_stmt`) and `bridge_onto` (`bridge_onto_stmt`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F7

open Collatz.SyncDicho Collatz.Buchi

variable {M : ℕ}

/-! ## Basic quantities of the embedding `toND g` -/

section Basic

variable (g : FMap M)

lemma u9_br (s : Fin M) : (toND g).br s = (g.br s).toFinset := rfl

lemma u9_cls (x : ℕ) : (toND g).cls x = g.cls x := rfl

lemma u9_activeClass (s : Fin M) : (toND g).ActiveClass s ↔ g.ActiveClass s := by
  unfold NDMap.ActiveClass FMap.ActiveClass
  rw [u9_br]
  cases g.br s <;> simp

lemma u9_active (x : ℕ) : (toND g).Active x ↔ g.Active x := by
  unfold NDMap.Active FMap.Active
  rw [u9_cls, u9_activeClass]

lemma u9_step_of {x : ℕ} {β : Branch} (h : g.br (g.cls x) = some β) :
    g.step x = brApp β x := by
  simp only [FMap.step, h, brApp]

lemma u9_next (x y : ℕ) : (toND g).Next x y ↔ g.Active x ∧ y = g.step x := by
  unfold NDMap.Next
  rw [u9_active]
  constructor
  · rintro ⟨ha, β, hβ, rfl⟩
    refine ⟨ha, ?_⟩
    rw [u9_br, u9_cls, Option.mem_toFinset] at hβ
    exact (u9_step_of g (Option.mem_def.mp hβ)).symm
  · rintro ⟨ha, rfl⟩
    refine ⟨ha, ?_⟩
    obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp ha.2
    refine ⟨β, ?_, u9_step_of g hβ⟩
    rw [u9_br, u9_cls, Option.mem_toFinset]
    exact hβ

lemma u9_edge (s t : Fin M) (β : Branch) :
    (toND g).Edge s β t ↔ g.br s = some β ∧ g.ActiveClass t ∧
      ((t : ℕ) : ℤ) ≡ ((β.A : ℤ) * ((s : ℕ) : ℤ) + β.b) / (β.d : ℤ) [ZMOD ((M / β.d : ℕ) : ℤ)] := by
  unfold NDMap.Edge
  rw [u9_br, Option.mem_toFinset, u9_activeClass, Option.mem_def]

/-- The branch at each vertex of a walk (at halting classes, filled with a value that is not used). -/
def u9_q (p : ℕ → Fin M) (i : ℕ) : Branch := (g.br (p i)).getD ⟨1, 0, 1⟩

lemma u9_walk_of_nd {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch} (h : (toND g).Walk L p q) :
    g.Walk L p ∧ ∀ i < L, g.br (p i) = some (q i) := by
  refine ⟨fun i hi => ?_, fun i hi => ((u9_edge g _ _ _).mp (h i hi)).1⟩
  obtain ⟨h1, h2, h3⟩ := (u9_edge g _ _ _).mp (h i hi)
  exact ⟨q i, h1, h2, h3⟩

lemma u9_nd_of_walk {L : ℕ} {p : ℕ → Fin M} (h : g.Walk L p) :
    (toND g).Walk L p (u9_q g p) ∧ ∀ i < L, g.br (p i) = some (u9_q g p i) := by
  have hb : ∀ i < L, g.br (p i) = some (u9_q g p i) := by
    intro i hi
    obtain ⟨β, hβ, -⟩ := h i hi
    simp [u9_q, hβ]
  refine ⟨fun i hi => ?_, hb⟩
  obtain ⟨β, hβ, h2, h3⟩ := h i hi
  have e : u9_q g p i = β := by simp [u9_q, hβ]
  rw [u9_edge, e]
  exact ⟨hβ, h2, h3⟩

lemma u9_prodA {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch}
    (h : ∀ i < L, g.br (p i) = some (q i)) : lprodA L q = g.prodA L p :=
  Finset.prod_congr rfl fun i hi => (g.coefA_of (h i (Finset.mem_range.mp hi))).symm

lemma u9_prodD {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch}
    (h : ∀ i < L, g.br (p i) = some (q i)) : lprodD L q = g.prodD L p :=
  Finset.prod_congr rfl fun i hi => (g.coefD_of (h i (Finset.mem_range.mp hi))).symm

/-- Comparison of cycles (used for both `NoExpanding` and `NoNeutral`). -/
lemma u9_cycles (R : ℕ → ℕ → Prop) :
    (∀ L p q, (toND g).ClosedWalk L p q → R (lprodA L q) (lprodD L q)) ↔
      (∀ L p, g.ClosedWalk L p → R (g.prodA L p) (g.prodD L p)) := by
  constructor
  · rintro h L p ⟨hL, hp, hw⟩
    obtain ⟨hw', hb⟩ := u9_nd_of_walk g hw
    have := h L p (u9_q g p) ⟨hL, hp, hw'⟩
    rwa [u9_prodA g hb, u9_prodD g hb] at this
  · rintro h L p q ⟨hL, hp, hw⟩
    obtain ⟨hw', hb⟩ := u9_walk_of_nd g hw
    rw [u9_prodA g hb, u9_prodD g hb]
    exact h L p ⟨hL, hp, hw'⟩

lemma u9_syncRank (k : ℕ) : (toND g).SyncRank k ↔ g.SyncRank k := by
  unfold NDMap.SyncRank FMap.SyncRank
  constructor
  · rintro ⟨Φ, h1, h2, F, hF⟩
    exact ⟨Φ, h1, h2, F, fun n ha hn => hF n _ hn ((u9_next g _ _).mpr ⟨ha, rfl⟩)⟩
  · rintro ⟨Φ, h1, h2, F, hF⟩
    refine ⟨Φ, h1, h2, F, fun n y hn hy => ?_⟩
    obtain ⟨ha, rfl⟩ := (u9_next g _ _).mp hy
    exact hF n ha hn

lemma u9_condA'' : (toND g).CondA'' ↔ g.CondA'' := by
  unfold NDMap.CondA'' FMap.CondA''
  constructor
  · rintro ⟨a, c, h1, F, hF⟩
    exact ⟨a, c, h1, F, fun n ha hn => hF n _ hn ((u9_next g _ _).mpr ⟨ha, rfl⟩)⟩
  · rintro ⟨a, c, h1, F, hF⟩
    refine ⟨a, c, h1, F, fun n y hn hy => ?_⟩
    obtain ⟨ha, rfl⟩ := (u9_next g _ _).mp hy
    exact hF n ha hn

/-- A branch path agrees with the iterates of `g.step`, and its intermediate points are active. -/
lemma u9_path_eq {n j : ℕ} {x : ℕ → ℕ} (h : (toND g).Path n j x) :
    ∀ i ≤ j, x i = g.step^[i] n := by
  intro i
  induction i with
  | zero => intro _; exact h.1
  | succ i ih =>
    intro hi
    obtain ⟨-, e⟩ := (u9_next g _ _).mp (h.2 i (by omega))
    rw [e, ih (by omega), Function.iterate_succ_apply']

lemma u9_condB : (toND g).CondB ↔ g.CondB := by
  unfold NDMap.CondB FMap.CondB
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n j hn ha => ?_⟩
    exact hC n j (fun i => g.step^[i] n) hn
      ⟨rfl, fun i hi => (u9_next g _ _).mpr ⟨ha i hi, Function.iterate_succ_apply' _ _ _⟩⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n j x hn hp => ?_⟩
    rw [u9_path_eq g hp j le_rfl]
    refine hC n j hn (fun i hi => ?_)
    rw [← u9_path_eq g hp i hi.le]
    exact ((u9_next g _ _).mp (hp.2 i hi)).1

/-- The image of an active point is positive. -/
lemma u9_step_pos {y : ℕ} (hy : g.Active y) : 1 ≤ g.step y := by
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hy.2
  exact (g.step_spec y hy.1 hβ).2

lemma u9_halts : (toND g).HaltsAll ↔ g.AllHalt := by
  unfold NDMap.HaltsAll FMap.AllHalt
  constructor
  · intro hH x0 hx0
    by_contra hnot
    -- all iterates are active
    have hall : ∀ i, ∀ i' < i, g.Active (g.step^[i'] x0) := by
      intro i
      induction i with
      | zero => intro i' hi'; omega
      | succ i ih =>
        intro i' hi'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
        · exact ih i' hlt
        · have hpos : 1 ≤ g.step^[i'] x0 := by
            rcases i' with _ | m
            · simpa using hx0
            · rw [Function.iterate_succ_apply']
              exact u9_step_pos g (ih m (by omega))
          refine ⟨hpos, ?_⟩
          by_contra hn
          rw [FMap.ActiveClass, Option.not_isSome_iff_eq_none] at hn
          exact hnot ⟨i', ih, hn⟩
    apply hH
    refine ⟨fun i => g.step^[i] x0, by simpa using hx0, fun i => ?_⟩
    exact (u9_next g _ _).mpr ⟨hall (i + 1) i (by omega), Function.iterate_succ_apply' _ _ _⟩
  · rintro hA ⟨x, hx0, hx⟩
    have heq : ∀ i, x i = g.step^[i] (x 0) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        obtain ⟨-, e⟩ := (u9_next g _ _).mp (hx i)
        rw [e, ih, Function.iterate_succ_apply']
    obtain ⟨j, -, hj⟩ := hA (x 0) hx0
    have ha := ((u9_next g _ _).mp (hx j)).1
    rw [heq j] at ha
    have := ha.2
    rw [FMap.ActiveClass, hj] at this
    exact absurd this (by simp)

end Basic

/-! ## Agreement in the single-valued case -/

theorem bridge : bridge_stmt := by
  intro M g
  refine ⟨?_, ?_, ?_, ?_, u9_condA'' g, u9_condB g, ?_, ?_, u9_halts g⟩
  · intro s
    rw [u9_br]
    cases g.br s <;> simp
  · intro s β hβ
    rw [u9_br, Option.mem_toFinset] at hβ
    exact (g.F1 s β (Option.mem_def.mp hβ)).2
  · unfold NDMap.CondA FMap.CondA
    simp only [u9_syncRank]
  · unfold NDMap.CondA' FMap.CondA'
    simp only [u9_syncRank]
  · exact u9_cycles g (· ≤ ·)
  · exact u9_cycles g (· ≠ ·)

/-- Extensionality of `NDMap` (equal if the sets of branches agree). -/
lemma u9_ndmap_ext {G H : NDMap M} (h : ∀ s, G.br s = H.br s) : G = H := by
  obtain ⟨b1, _, _, _, _, _⟩ := G
  obtain ⟨b2, _, _, _, _, _⟩ := H
  have e : b1 = b2 := funext h
  subst e
  rfl

open Classical in
/-- The `FMap` built from a single-valued `NDMap` satisfying the gcd condition. -/
noncomputable def u9_ofND (G : NDMap M) (hcop : G.CopF1) : FMap M where
  br s := if h : (G.br s).Nonempty then some h.choose else none
  two_le := G.two_le
  F1 s β hb := by
    split_ifs at hb with h
    · cases hb; exact ⟨G.F1 s _ h.choose_spec, hcop s _ h.choose_spec⟩
  F2 s β hb := by
    split_ifs at hb with h
    · cases hb; exact G.F2 s _ h.choose_spec
  F3 s β hb := by
    split_ifs at hb with h
    · cases hb; exact G.F3 s _ h.choose_spec
  F4 s β hb := by
    split_ifs at hb with h
    · cases hb; exact G.F4 s _ h.choose_spec

theorem bridge_onto : bridge_onto_stmt := by
  intro M G hdet hcop
  refine ⟨u9_ofND G hcop, u9_ndmap_ext fun s => ?_⟩
  rw [u9_br]
  simp only [u9_ofND]
  split_ifs with h
  · rw [Option.toFinset_some]
    have hm := h.choose_spec
    ext b
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact hm
    · rintro hb
      exact Finset.card_le_one.mp (hdet s) _ hb _ hm
  · rw [Option.toFinset_none]
    exact (Finset.not_nonempty_iff_eq_empty.mp h).symm

end Collatz.Buchi.R3.F7
