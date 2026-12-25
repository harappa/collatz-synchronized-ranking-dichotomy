/-
Implementation of module `U_Mir` (a proof from the lemmas of the other modules only, with no `sorry`).
Upstream are the implementations `U_…`.
-/
import CollatzProof.Buchi.R3.ChainDio.Statements
import CollatzProof.Buchi.R3.ChainDio.U_3T
import CollatzProof.Buchi.R3.ChainDio.U_23
import CollatzProof.Buchi.R3.ChainDio.U_DioC
import CollatzProof.Buchi.R3.TransCh.U_TransCh

set_option autoImplicit false

namespace Collatz.Buchi.R3.ChainDio

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

theorem transChMirror : transChMirror_stmt := by
  intro hM R hB D hD ιG ιH ιM iG iH iM G E K hG H φ hH Mc hMc S hS X0 hcov
  have hMs : ∀ j, ∃ ψ : ℕ → ℝ, ChainSparse D ψ (Mc j) := by
    intro j
    rcases hMc j with ⟨a, b, γ, c', ha, hb0, hb, hγ, hc', hcond⟩ |
        ⟨a, b, c, α, β, ha, hb0, hb, hc, hα, hβ, hcond⟩ | ⟨a, b, c, α, β, ha, hb0, hb, hc, hα, hβ, hcond⟩
    · exact ⟨_, chainDioInhP_cell hM D a b γ c' hD ha hb0 hb hγ hc' _ hcond⟩
    · exact ⟨_, chain3TP hM D a b c α β hD ha hb0 hb hc hα hβ _ hcond⟩
    · exact ⟨_, chain23P hM D a b c α β hD ha hb0 hb hc hα hβ _ hcond⟩
  choose ψ hψ using hMs
  let H' : ιH ⊕ ιM → ℕ → ℕ → Prop := fun s => Sum.elim H Mc s
  let φ' : ιH ⊕ ιM → ℕ → ℝ := fun s => Sum.elim φ ψ s
  have hH' : ∀ s, ChainSparse D (φ' s) (H' s) := by
    intro s
    cases s with
    | inl i => exact hH i
    | inr j => exact hψ j
  apply transCh hB D hD G E K hG H' φ' hH' S hS X0
  intro y x hR hF
  rcases hcov y x hR hF with h | ⟨i, hi⟩ | ⟨j, hj⟩ | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨Sum.inl i, hi⟩)
  · exact Or.inr (Or.inl ⟨Sum.inr j, hj⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end Collatz.Buchi.R3.ChainDio
