import CollatzProof.Buchi.R3.CFPump.Defs

/-!
# Implementation module `U_GEN`: basics of the forest derivation `Gen`

* `Gen.refl`, `Gen.append`, `Gen.cast`: placing forests side by side.
* `Gen.subst`: replace one leaf `X` by a forest rooted at `X` (grafting a tree; the sizes add).
* `Gen.derives`: from `Gen` to Mathlib's `Derives`.
* `Gen.of_derives`: from Mathlib's `Derives` to `Gen` of some size (for each step of `Produces`, the rewritten leaf is expanded by `subst`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.CFPump

variable {T : Type*} {g : ContextFreeGrammar T}

namespace Gen

/-- Rewriting the size. -/
theorem cast {s t : ℕ} {α β : List (Symbol T g.NT)} (h : Gen g s α β) (e : s = t) : Gen g t α β :=
  e ▸ h

/-- The forest that expands nothing. -/
theorem refl : ∀ α : List (Symbol T g.NT), Gen g 0 α α
  | [] => nil
  | X :: α => keep X (refl α)

/-- Placing forests side by side. -/
theorem append {s₁ s₂ : ℕ} {α₁ β₁ α₂ β₂ : List (Symbol T g.NT)} (h₁ : Gen g s₁ α₁ β₁)
    (h₂ : Gen g s₂ α₂ β₂) : Gen g (s₁ + s₂) (α₁ ++ α₂) (β₁ ++ β₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | keep X _ ih => exact keep X ih
  | @expand r hr a₁ a₂ α γ β _ _ _ ih₂ =>
    have := expand r hr ‹Gen g a₁ r.output γ› ih₂
    simpa [List.append_assoc, Nat.add_right_comm, Nat.add_assoc] using
      this.cast (by omega : a₁ + (a₂ + s₂) + 1 = a₁ + a₂ + 1 + s₂)

/-- **Grafting**: replace a leaf `X` by a forest rooted at `X`. -/
theorem subst {s₁ s₂ : ℕ} {α β₁ β₂ γ : List (Symbol T g.NT)} {X : Symbol T g.NT}
    (h₁ : Gen g s₁ α (β₁ ++ [X] ++ β₂)) (h₂ : Gen g s₂ [X] γ) : Gen g (s₁ + s₂) α (β₁ ++ γ ++ β₂) := by
  generalize hβ : β₁ ++ [X] ++ β₂ = β at h₁
  induction h₁ generalizing β₁ β₂ with
  | nil => simp at hβ
  | @keep Y s α β h ih =>
    cases β₁ with
    | nil =>
      simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hβ
      obtain ⟨rfl, rfl⟩ := hβ
      have := append h₂ h
      simpa [Nat.add_comm] using this
    | cons Z β₁' =>
      simp only [List.cons_append, List.cons.injEq] at hβ
      obtain ⟨rfl, hβ'⟩ := hβ
      have := keep Z (ih (β₁ := β₁') (β₂ := β₂) hβ')
      simpa using this
  | @expand r hr a₁ a₂ α γ' β hA hB ih₁ ih₂ =>
    rw [List.append_assoc, List.append_eq_append_iff] at hβ
    rcases hβ with ⟨as, hγ', has⟩ | ⟨bs, hβ₁, hβ'⟩
    · cases as with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hγ' has
        subst hγ'
        have := expand r hr hA (ih₂ (β₁ := []) (β₂ := β₂) (by simpa using has))
        simpa [List.append_assoc] using this.cast (by omega : a₁ + (a₂ + s₂) + 1 = a₁ + a₂ + 1 + s₂)
      | cons Z as' =>
        simp only [List.cons_append, List.cons.injEq] at has
        obtain ⟨rfl, rfl⟩ := has
        have := expand r hr (ih₁ (β₁ := β₁) (β₂ := as') (by simpa using hγ'.symm)) hB
        simpa [List.append_assoc] using this.cast (by omega : a₁ + s₂ + a₂ + 1 = a₁ + a₂ + 1 + s₂)
    · subst hβ₁
      have := expand r hr hA (ih₂ (β₁ := bs) (β₂ := β₂) (by simpa using hβ'.symm))
      simpa [List.append_assoc] using this.cast (by omega : a₁ + (a₂ + s₂) + 1 = a₁ + a₂ + 1 + s₂)

/-- From `Gen` to Mathlib's `Derives`. -/
theorem derives {s : ℕ} {α β : List (Symbol T g.NT)} (h : Gen g s α β) : g.Derives α β := by
  induction h with
  | nil => exact ContextFreeGrammar.Derives.refl _
  | keep X _ ih => simpa using ih.append_left [X]
  | @expand r hr a₁ a₂ α γ β _ _ ih₁ ih₂ =>
    have h0 : g.Produces (Symbol.nonterminal r.input :: α) (r.output ++ α) :=
      ⟨r, hr, ContextFreeRule.Rewrites.head _⟩
    exact h0.single.trans ((ih₁.append_right _).trans (ih₂.append_left _))

/-- From Mathlib's `Derives` to `Gen` of some size. -/
theorem of_derives {α β : List (Symbol T g.NT)} (h : g.Derives α β) : ∃ s, Gen g s α β := by
  induction h with
  | refl => exact ⟨0, refl _⟩
  | tail _ hp ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    have h1 : Gen g (0 + 0 + 1) [Symbol.nonterminal r.input] (r.output ++ []) := expand r hr (refl _) nil
    exact ⟨_, by simpa using subst hs h1⟩

end Gen

end Collatz.Buchi.R3.CFPump
