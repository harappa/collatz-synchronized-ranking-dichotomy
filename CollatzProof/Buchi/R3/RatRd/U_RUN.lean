/-
# The module `U_RUN` of the theorem on rational readers

The proofs on runs (paths) of readers.

-/
import CollatzProof.Buchi.R3.RatRd.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.RatRd

open Collatz.Buchi (T)

universe u v

-- ===== Run =====

theorem RatReader.Run.append {σ : Type v} {Q : Type u} {D : RatReader σ Q} {p s q : Q}
    {u w u' w' : List σ} (h₁ : D.Run p u w s) (h₂ : D.Run s u' w' q) :
    D.Run p (u ++ u') (w ++ w') q := by
  induction h₁ with
  | refl p => simpa using h₂
  | cons hst _ ih =>
    rw [List.append_assoc, List.append_assoc]
    exact RatReader.Run.cons hst (ih h₂)

/-- Cutting on the first tape. -/
theorem RatReader.Run.cut1 {σ : Type v} {Q : Type u} {D : RatReader σ Q} {p q : Q}
    {u₁ u₂ w : List σ} (h : D.Run p (u₁ ++ u₂) w q) :
    ∃ (w₁ w₂ : List σ) (s : Q), w = w₁ ++ w₂ ∧ D.Run p u₁ w₁ s ∧ D.Run s u₂ w₂ q := by
  generalize hU : u₁ ++ u₂ = U at h
  induction h generalizing u₁ with
  | refl p =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hU
    exact ⟨[], [], p, rfl, RatReader.Run.refl p, RatReader.Run.refl p⟩
  | @cons p p' q α β u w hst hrun ih =>
    cases u₁ with
    | nil =>
      refine ⟨[], β.toList ++ w, p, rfl, RatReader.Run.refl p, ?_⟩
      simp only [List.nil_append] at hU
      rw [hU]
      exact RatReader.Run.cons hst hrun
    | cons c u₁' =>
      cases α with
      | none =>
        simp only [Option.toList_none, List.nil_append] at hU
        obtain ⟨w₁, w₂, s, hw, h1, h2⟩ := ih hU
        refine ⟨β.toList ++ w₁, w₂, s, by rw [hw, List.append_assoc], ?_, h2⟩
        have := RatReader.Run.cons (u := c :: u₁') (w := w₁) hst h1
        simpa using this
      | some a =>
        simp only [Option.toList_some, List.cons_append, List.nil_append, List.cons.injEq] at hU
        obtain ⟨rfl, hU'⟩ := hU
        obtain ⟨w₁, w₂, s, hw, h1, h2⟩ := ih hU'
        refine ⟨β.toList ++ w₁, w₂, s, by rw [hw, List.append_assoc], ?_, h2⟩
        have := RatReader.Run.cons (α := some c) (u := u₁') (w := w₁) hst h1
        simpa using this

/-- Cutting on the second tape (symmetric to `cut1`). -/
theorem RatReader.Run.cut2 {σ : Type v} {Q : Type u} {D : RatReader σ Q} {p q : Q}
    {u w₁ w₂ : List σ} (h : D.Run p u (w₁ ++ w₂) q) :
    ∃ (u₁ u₂ : List σ) (s : Q), u = u₁ ++ u₂ ∧ D.Run p u₁ w₁ s ∧ D.Run s u₂ w₂ q := by
  generalize hW : w₁ ++ w₂ = W at h
  induction h generalizing w₁ with
  | refl p =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hW
    exact ⟨[], [], p, rfl, RatReader.Run.refl p, RatReader.Run.refl p⟩
  | @cons p p' q α β u w hst hrun ih =>
    cases w₁ with
    | nil =>
      refine ⟨[], α.toList ++ u, p, rfl, RatReader.Run.refl p, ?_⟩
      simp only [List.nil_append] at hW
      rw [hW]
      exact RatReader.Run.cons hst hrun
    | cons c w₁' =>
      cases β with
      | none =>
        simp only [Option.toList_none, List.nil_append] at hW
        obtain ⟨u₁, u₂, s, hu, h1, h2⟩ := ih hW
        refine ⟨α.toList ++ u₁, u₂, s, by rw [hu, List.append_assoc], ?_, h2⟩
        have := RatReader.Run.cons (u := u₁) (w := c :: w₁') hst h1
        simpa using this
      | some b =>
        simp only [Option.toList_some, List.cons_append, List.nil_append, List.cons.injEq] at hW
        obtain ⟨rfl, hW'⟩ := hW
        obtain ⟨u₁, u₂, s, hu, h1, h2⟩ := ih hW'
        refine ⟨α.toList ++ u₁, u₂, s, by rw [hu, List.append_assoc], ?_, h2⟩
        have := RatReader.Run.cons (β := some c) (u := u₁) (w := w₁') hst h1
        simpa using this

/-- Gluing paths of runs of a single letter. -/
theorem RatReader.drun_append {σ : Type v} {Q : Type u} {D : RatReader σ Q} {d : σ} {s t f : Q}
    {x y x' y' : ℕ} (h₁ : D.DRun d s x y t) (h₂ : D.DRun d t x' y' f) :
    D.DRun d s (x + x') (y + y') f := by
  unfold RatReader.DRun at *
  rw [List.replicate_add, List.replicate_add]
  exact RatReader.Run.append h₁ h₂

/-- The first part of a word consisting only of `d` consists only of `d`. -/
theorem URUN.append_eq_replicate {σ : Type v} {d : σ} {w₁ w₂ : List σ} {n : ℕ}
    (h : List.replicate n d = w₁ ++ w₂) :
    w₁ = List.replicate w₁.length d ∧ w₂ = List.replicate w₂.length d ∧
      w₁.length + w₂.length = n := by
  have hl : w₁.length + w₂.length = n := by
    have := congrArg List.length h
    simp at this
    omega
  refine ⟨?_, ?_, hl⟩
  · rw [List.eq_replicate_iff]
    refine ⟨rfl, fun c hc => ?_⟩
    have : c ∈ List.replicate n d := by rw [h]; exact List.mem_append_left _ hc
    exact List.eq_of_mem_replicate this
  · rw [List.eq_replicate_iff]
    refine ⟨rfl, fun c hc => ?_⟩
    have : c ∈ List.replicate n d := by rw [h]; exact List.mem_append_right _ hc
    exact List.eq_of_mem_replicate this

/-- Cutting a path of a run of a single letter on the first tape. -/
theorem RatReader.drun_cut1 {σ : Type v} {Q : Type u} {D : RatReader σ Q} {d : σ} {s f : Q}
    {x₁ x₂ y : ℕ} (h : D.DRun d s (x₁ + x₂) y f) :
    ∃ (y₁ : ℕ) (t : Q), y₁ ≤ y ∧ D.DRun d s x₁ y₁ t ∧ D.DRun d t x₂ (y - y₁) f := by
  unfold RatReader.DRun at *
  rw [List.replicate_add] at h
  obtain ⟨w₁, w₂, t, hw, h1, h2⟩ := RatReader.Run.cut1 h
  obtain ⟨e1, e2, hl⟩ := URUN.append_eq_replicate hw
  refine ⟨w₁.length, t, by omega, ?_, ?_⟩
  · rw [← e1]; exact h1
  · have : y - w₁.length = w₂.length := by omega
    rw [this, ← e2]; exact h2

/-- Cutting a path of a run of a single letter on the second tape. -/
theorem RatReader.drun_cut2 {σ : Type v} {Q : Type u} {D : RatReader σ Q} {d : σ} {s f : Q}
    {x y₁ y₂ : ℕ} (h : D.DRun d s x (y₁ + y₂) f) :
    ∃ (x₁ : ℕ) (t : Q), x₁ ≤ x ∧ D.DRun d s x₁ y₁ t ∧ D.DRun d t (x - x₁) y₂ f := by
  unfold RatReader.DRun at *
  rw [List.replicate_add] at h
  obtain ⟨u₁, u₂, t, hu, h1, h2⟩ := RatReader.Run.cut2 h
  obtain ⟨e1, e2, hl⟩ := URUN.append_eq_replicate hu
  refine ⟨u₁.length, t, by omega, ?_, ?_⟩
  · rw [← e1]; exact h1
  · have : x - u₁.length = u₂.length := by omega
    rw [this, ← e2]; exact h2

/-- The converse of cutting. -/
theorem RatReader.glueP {σ : Type v} {Q : Type u} {D : RatReader σ Q} {P : List σ} {d : σ}
    {p s f : Q} {i j x y : ℕ}
    (h₁ : D.Run p (P ++ List.replicate i d) (P ++ List.replicate j d) s) (h₂ : D.DRun d s x y f) :
    D.Run p (P ++ List.replicate (i + x) d) (P ++ List.replicate (j + y) d) f := by
  have := RatReader.Run.append h₁ h₂
  rwa [List.append_assoc, List.append_assoc, ← List.replicate_add, ← List.replicate_add] at this

/-- **Cutting** (cutting an accepting path when both heads have read `P`, as in the written proof). -/
theorem RatReader.cutP {σ : Type v} {Q : Type u} {D : RatReader σ Q} {P : List σ} {d : σ} {p f : Q}
    {α β : ℕ} (h : D.Run p (P ++ List.replicate α d) (P ++ List.replicate β d) f) :
    ∃ (s : Q) (i j : ℕ), (i = 0 ∨ j = 0) ∧ (P = [] → i = 0 ∧ j = 0) ∧ i ≤ α ∧ j ≤ β ∧
      D.Run p (P ++ List.replicate i d) (P ++ List.replicate j d) s ∧ D.DRun d s (α - i) (β - j) f := by
  by_cases hP : P = []
  · subst hP
    refine ⟨p, 0, 0, Or.inl rfl, fun _ => ⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
    · simpa using RatReader.Run.refl (D := D) p
    · simpa [RatReader.DRun] using h
  · obtain ⟨U₁, U₂, s₁, hU, h1, h2⟩ := RatReader.Run.cut2 (w₁ := P) h
    rcases List.append_eq_append_iff.mp hU with ⟨a', hU₁, hrep⟩ | ⟨c', hPc, hU₂⟩
    · -- The second tape finishes reading `P` later: `j = 0`
      obtain ⟨e1, e2, hl⟩ := URUN.append_eq_replicate hrep
      refine ⟨s₁, a'.length, 0, Or.inr rfl, fun h' => absurd h' hP, by omega, Nat.zero_le _, ?_, ?_⟩
      · rw [List.replicate_zero, List.append_nil, ← e1, ← hU₁]; exact h1
      · unfold RatReader.DRun
        rw [Nat.sub_zero, show α - a'.length = U₂.length by omega, ← e2]; exact h2
    · -- The first tape finishes reading `P` later: `i = 0`
      rw [hU₂] at h2
      obtain ⟨w₁, w₂, s, hw, h3, h4⟩ := RatReader.Run.cut1 h2
      obtain ⟨e1, e2, hl⟩ := URUN.append_eq_replicate hw
      refine ⟨s, 0, w₁.length, Or.inl rfl, fun h' => absurd h' hP, Nat.zero_le _, by omega, ?_, ?_⟩
      · have := RatReader.Run.append h1 h3
        rw [← hPc] at this
        rw [List.replicate_zero, List.append_nil, ← e1]; exact this
      · unfold RatReader.DRun
        rw [Nat.sub_zero, show β - w₁.length = w₂.length by omega, ← e2]; exact h4

end Collatz.Buchi.R3.RatRd
