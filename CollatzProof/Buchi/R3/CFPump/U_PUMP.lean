import CollatzProof.Buchi.R3.CFPump.U_DICH
import CollatzProof.Buchi.R3.CFPump.Statements
import CollatzProof.Buchi.R3.R5N.HYP
import CollatzProof.Buchi.R3.R5N.U_O2

/-!
# Implementation module `U_PUMP`: assembling the pumping lemma, and the unconditional form of `r5O_cf`

* `pump_iter`: grafting $B \Rightarrow uBv$ $k$ times gives $B \Rightarrow u^kBv^k$.
* `pumpGrammar`: apply `low` to a forest of minimal size (`Nat.find`); if $\lvert uv\rvert = 0$, removing the repetition gives a smaller forest, contradicting minimality.
* `cfPump : cfPump_stmt` (`CFPumpHyp` of `R5N`).
* `r5O_cf_uncond : r5O_cf_uncond_stmt` (from `R5N.parikhHull_of_pump` and `R5N.r5O_cf`), `r5O_cf_of_uncond : r5O_cf_of_uncond_stmt`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.CFPump

open Collatz.Buchi.R3

variable {T : Type*} {g : ContextFreeGrammar T}

/-! ## §1 Powers of words -/

theorem wpow_succ {α : Type*} (u : List α) (k : ℕ) : R5N.wpow u (k + 1) = u ++ R5N.wpow u k := by
  simp [R5N.wpow, List.replicate_succ]

theorem wpow_succ' {α : Type*} (u : List α) (k : ℕ) : R5N.wpow u (k + 1) = R5N.wpow u k ++ u := by
  simp [R5N.wpow, List.replicate_succ', List.flatten_append]

theorem map_wpow {α β : Type*} (f : α → β) (u : List α) (k : ℕ) :
    (R5N.wpow u k).map f = R5N.wpow (u.map f) k := by
  simp [R5N.wpow, List.map_flatten, List.map_replicate]

/-- Splitting the image of a word into five pieces. -/
theorem map_eq_append5 {α β : Type*} {f : α → β} {l : List α} {a₁ a₂ a₃ a₄ a₅ : List β}
    (h : l.map f = a₁ ++ a₂ ++ a₃ ++ a₄ ++ a₅) :
    ∃ l₁ l₂ l₃ l₄ l₅ : List α, l = l₁ ++ l₂ ++ l₃ ++ l₄ ++ l₅ ∧ l₁.map f = a₁ ∧ l₂.map f = a₂ ∧
      l₃.map f = a₃ ∧ l₄.map f = a₄ ∧ l₅.map f = a₅ := by
  obtain ⟨m₄, l₅, rfl, h4, rfl⟩ := List.map_eq_append_iff.mp h
  obtain ⟨m₃, l₄, rfl, h3, rfl⟩ := List.map_eq_append_iff.mp h4
  obtain ⟨m₂, l₃, rfl, h2, rfl⟩ := List.map_eq_append_iff.mp h3
  obtain ⟨l₁, l₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp h2
  exact ⟨l₁, l₂, l₃, l₄, l₅, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## §2 Iterating the pump -/

/-- From $B \Rightarrow uBv$, $B \Rightarrow u^kBv^k$ for every $k$. -/
theorem pump_iter {B : g.NT} {s : ℕ} {u v : List (Symbol T g.NT)}
    (h : Gen g s [Symbol.nonterminal B] (u ++ [Symbol.nonterminal B] ++ v)) :
    ∀ k : ℕ, ∃ t, Gen g t [Symbol.nonterminal B] (R5N.wpow u k ++ [Symbol.nonterminal B] ++ R5N.wpow v k)
  | 0 => ⟨0, by simpa [R5N.wpow] using Gen.refl (g := g) [Symbol.nonterminal B]⟩
  | k + 1 => by
    obtain ⟨t, ht⟩ := pump_iter h k
    refine ⟨s + t, ?_⟩
    have := Gen.subst h ht
    rw [wpow_succ u, wpow_succ' v]
    simpa [List.append_assoc] using this

/-! ## §3 The pumping lemma -/

/-- **Pumping lemma (grammar form)**. -/
theorem pumpGrammar : pumpGrammar_stmt := by
  intro T g
  classical
  refine ⟨bnd g ^ ((ntSet g).card + 1), ?_⟩
  intro w hw hlen
  have hex : ∃ s, Gen g s [Symbol.nonterminal g.initial] (w.map Symbol.terminal) := Gen.of_derives hw
  have hs₀ := Nat.find_spec hex
  rcases low hs₀ with hb | hl
  · exfalso
    simp only [List.length_map, List.length_singleton, Nat.one_mul] at hb
    have : bnd g ^ (ntSet g).card < bnd g ^ ((ntSet g).card + 1) :=
      Nat.pow_lt_pow_right (by have := @two_le_bnd T g; omega) (Nat.lt_succ_self _)
    omega
  · obtain ⟨B, s₁, t, β₁, β₂, y, hctx, ⟨⟨s₂, s₃, y₁, y₂, y', hp, hs₂, hy', rfl, rfl⟩, hylen⟩, hw', hs⟩ := hl
    rw [show β₁ ++ (y₁ ++ y' ++ y₂) ++ β₂ = β₁ ++ y₁ ++ y' ++ y₂ ++ β₂ by simp] at hw'
    obtain ⟨x, u, y0, v, z, rfl, rfl, rfl, rfl, rfl, rfl⟩ := map_eq_append5 hw'
    refine ⟨x, u, y0, v, z, rfl, ?_, ?_, ?_⟩
    · -- $\lvert uv\rvert \ge 1$: by minimality
      by_contra hcon
      have hu : u = [] := by
        rw [← List.length_eq_zero_iff]; simp only [List.length_append] at hcon; omega
      have hv : v = [] := by
        rw [← List.length_eq_zero_iff]; simp only [List.length_append] at hcon; omega
      subst hu hv
      have h2 := Gen.subst hctx hy'
      have hlt : s₁ + s₃ < Nat.find hex := by omega
      exact Nat.find_min hex hlt (by simpa using h2)
    · simp only [List.length_append, List.length_map] at hylen ⊢
      omega
    · intro k
      obtain ⟨t', ht'⟩ := pump_iter hp k
      have h3 := Gen.subst hctx (Gen.subst ht' hy')
      rw [ContextFreeGrammar.mem_language_iff]
      have h4 := h3.derives
      simpa [map_wpow, List.append_assoc] using h4

/-- **`CFPumpHyp`** (the statement of `R5N` as it is). -/
theorem cfPump : cfPump_stmt := by
  intro n L hL
  obtain ⟨g, rfl⟩ := hL
  exact pumpGrammar g

/-! ## §4 Unconditional form of the "in particular" clause of `R5N.r5O_cf_stmt` -/

theorem r5O_cf_uncond : r5O_cf_uncond_stmt := fun p K M' G hcf =>
  R5N.r5O_cf p K M' G (R5N.parikhHull_of_pump cfPump) hcf

theorem r5O_cf_of_uncond : r5O_cf_of_uncond_stmt := fun h p K M' G _ hcf => h p K M' G hcf

end Collatz.Buchi.R3.CFPump
