/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_GRAPH`. Proves
`lemE_holds` and `exists_setup`.
Written proof: the lemma whose part (b) is `LevL.lemE_stmt`, and the walk used in the proof of theorem `LevL.thmL_stmt`.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_CONG

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UGRAPH

theorem reach_walk {M : ℕ} (g : FMap M) {s t : Fin M} (h : Reach g s t) :
    ∃ (ℓ : ℕ) (ϖ : ℕ → Fin M), g.Walk ℓ ϖ ∧ ϖ 0 = s ∧ ϖ ℓ = t := by
  induction h with
  | refl => exact ⟨0, fun _ => s, fun i hi => absurd hi (Nat.not_lt_zero _), rfl, rfl⟩
  | tail _ he ih =>
    obtain ⟨ℓ, ϖ, hw, h0, hℓ⟩ := ih
    rename_i u v _
    refine ⟨ℓ + 1, fun i => if i ≤ ℓ then ϖ i else v, ?_, by simp [h0], by simp⟩
    intro i hi
    by_cases h : i < ℓ
    · simp only [h.le, show i + 1 ≤ ℓ by omega, ↓reduceIte]
      exact hw i h
    · have : i = ℓ := by omega
      subst this
      simp only [le_refl, show ¬ (i + 1 ≤ i) by omega, ↓reduceIte]
      rw [hℓ]; exact he

theorem walk_reach {M : ℕ} (g : FMap M) {L : ℕ} {p : ℕ → Fin M} (hw : g.Walk L p) :
    ∀ j, j ≤ L → Reach g (p 0) (p j)
  | 0, _ => Relation.ReflTransGen.refl
  | j + 1, hj => (walk_reach g hw j (by omega)).tail (hw j (by omega))

end UGRAPH

open UGRAPH

theorem lemE_holds : lemE_stmt := by
  intro m g _
  classical
  have hM : 2 ≤ 2 ^ m := g.two_le
  constructor
  · intro h2
    obtain ⟨c, hc, hch⟩ : ChainEXP1 g (eStar g) :=
      Nat.findGreatest_of_ne_zero (P := ChainEXP1 g) (n := 2 ^ m) rfl (by omega)
    have hlt : (⟨0, by omega⟩ : Fin (eStar g)) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
    exact ⟨c ⟨0, by omega⟩, c ⟨1, by omega⟩, hc _, hc _, (hch _ _ hlt).1, (hch _ _ hlt).2⟩
  · rintro ⟨c₁, c₂, h₁, h₂, hr, hn⟩
    unfold eStar
    apply Nat.le_findGreatest hM
    refine ⟨![c₁, c₂], fun i => by fin_cases i <;> simpa, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

theorem exists_setup {m : ℕ} (g : FMap (2 ^ m)) (c₁ c₂ : Fin (2 ^ m)) (h₁ : ExpComp g c₁) (h₂ : ExpComp g c₂)
    (hr : Reach g c₁ c₂) (hn : ¬ SameComp g c₁ c₂) :
    ∃ (L₁ : ℕ) (p₁ : ℕ → Fin (2 ^ m)) (ℓ : ℕ) (ϖ : ℕ → Fin (2 ^ m)) (L₂ : ℕ) (p₂ : ℕ → Fin (2 ^ m)),
      ExpandingWalk g L₁ p₁ ∧ ExpandingWalk g L₂ p₂ ∧ g.Walk ℓ ϖ ∧ ϖ 0 = p₁ 0 ∧ ϖ ℓ = p₂ 0 ∧
      ∀ i, i < L₁ → p₂ 0 ≠ p₁ i := by
  obtain ⟨L₁, p₁, hp₁, hs₁⟩ := h₁
  obtain ⟨L₂, p₂, hp₂, hs₂⟩ := h₂
  have hr' : Reach g (p₁ 0) (p₂ 0) := (hs₁.2.trans hr).trans hs₂.1
  obtain ⟨ℓ, ϖ, hw, h0, hℓ⟩ := reach_walk g hr'
  refine ⟨L₁, p₁, ℓ, ϖ, L₂, p₂, hp₁, hp₂, hw, h0, hℓ, fun i hi heq => hn ?_⟩
  obtain ⟨hL, hcl, hwk⟩ := hp₁.1
  have hfw : Reach g (p₁ 0) (p₁ i) := walk_reach g hwk i hi.le
  have hbw : Reach g (p₁ i) (p₁ 0) := by
    have hrel : ∀ j, i ≤ j → j ≤ L₁ → Reach g (p₁ i) (p₁ j) := by
      intro j hij hj
      induction j, hij using Nat.le_induction with
      | base => exact Relation.ReflTransGen.refl
      | succ j hij ih => exact (ih (by omega)).tail (hwk j (by omega))
    have := hrel L₁ hi.le le_rfl
    rwa [hcl] at this
  refine ⟨hr, ?_⟩
  rw [heq] at hs₂
  exact (hs₂.1.trans hbw).trans hs₁.2

end Collatz.Buchi.R3.LevL
