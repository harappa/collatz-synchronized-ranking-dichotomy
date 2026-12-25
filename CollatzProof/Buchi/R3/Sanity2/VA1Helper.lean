import CollatzProof.Buchi.R3.Paper2

/-! # Statement checks: an auxiliary lemma for H1 with an unused hypothesis dropped

The declaration is in the namespace `Collatz.Buchi.R3.H1`.

These are finite checks and counterexamples, not proofs of the main theorems. -/
set_option autoImplicit false
namespace Collatz.Buchi.R3.H1
open Collatz.SyncDicho
/-- A copy of the lemma `condB_to_condC_R` with `hall` removed (the hypothesis that the linter reported as not referenced by name). -/
lemma VA1_condB_to_condC_R_noall {p K : ℕ} (G : PMap p K) (gR : FMap (p ^ K)) (hR : G.IsReturnMap gR) :
    G.CondB → gR.CondC := by
  rintro ⟨C, hC⟩
  apply FMap.condB_to_condC
  refine ⟨C, fun n j hn _ => ?_⟩
  obtain ⟨t, ht⟩ := G.return_iterate gR hR n j hn
  rw [ht]
  exact hC n t hn
end Collatz.Buchi.R3.H1
