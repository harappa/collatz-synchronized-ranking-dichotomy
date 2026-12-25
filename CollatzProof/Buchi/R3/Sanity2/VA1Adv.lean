import CollatzProof.Buchi.R3.Paper2

/-! # Statement checks for H1–H4: adversarial readings

The declarations are in the namespace `Collatz.Buchi.R3.Sanity2.VA1Adv`.

These are finite checks and counterexamples, not proofs of the main theorems. -/

/-! Attempts at short proofs (`fail_if_success` records that an automatic tactic does not close the goal). -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Collatz.Buchi.R3.Sanity2.VA1Adv

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3

-- H1
example : H1.lemma1_stmt := by
  fail_if_success (aesop; done)
  exact H1.lemma1
example : H1.return_unique_stmt := by
  fail_if_success (intro p K G g₁ g₂ h₁ h₂; funext c; aesop; done)
  exact H1.return_unique
example : H1.y5_1_1_stmt := by
  fail_if_success (unfold H1.y5_1_1_stmt H1.PMap.SigmaFin H1.PMap.NonnegLoop; aesop; done)
  exact H1.y5_1_1
example : H1.pow2_rel_stmt := by
  fail_if_success (aesop; done)
  exact H1.pow2_rel
-- H2
example : H2.prop71b_stmt := by
  fail_if_success (intro n hn; unfold H2.precF H2.fMap H2.tau H2.V2; omega; done)
  exact H2.prop71b
example : H2.prop71c_stmt := by
  fail_if_success (aesop; done)
  exact H2.prop71c
example : H2.rem45b_stmt := by
  fail_if_success (unfold H2.rem45b_stmt; aesop; done)
  exact H2.rem45b
example : H2.text71_stmt := by
  fail_if_success (decide; done)
  exact H2.text71
-- H3
example : H3.r6g_stmt := by
  fail_if_success (aesop; done)
  exact H3.r6g
-- Short proof: `H3.r6blk_stmt` follows from `AutoWFWindow.autoWF_X0_all` only when F is constant (a general F needs `runs_const`)
example {τ : Type} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}
    (hN : RelRecognizedBy k R N) (htr : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    (X0 : ℕ) : ¬ ∀ x, X0 < x → ((fun _ => (0 : ℕ)) (H3.runs (T x)) < (fun _ => (0 : ℕ)) (H3.runs x) ∨
      ((fun _ => (0 : ℕ)) (H3.runs (T x)) = (fun _ => (0 : ℕ)) (H3.runs x) ∧ R (T x) x)) := by
  intro h
  exact AutoWFWindow.autoWF_X0_all hk hN htr hwf (X0 + 1) fun n hn =>
    ((h n (by omega)).resolve_left (lt_irrefl 0)).2
-- H4: the quantitative form `densSUp_quant_paper_stmt` (leading-digit alignment) follows in 7 lines from the explicit form and the machine bound
example : H4.densSUp_quant_paper_stmt.{0} := by
  refine ⟨fun k N => k ^ (2 * H4.fUp k N + 2), ?_⟩
  intro σ _ k hk R A hA htr hwf
  obtain ⟨n, D, -, hD⟩ := H4.eprec_machine_up hk hA
  refine ⟨⟨n, D, hD⟩, Nat.one_le_pow _ _ (by omega), ?_⟩
  obtain ⟨X0, hX⟩ := H4.densSUp_explicit hk hA htr hwf
  exact ⟨X0, fun X hX' => (Nat.mul_le_mul_right X (show 1 ≤ k - 1 by omega)).trans (hX X hX')⟩
example : H4.lemma1_density_stmt.{0} := by
  fail_if_success (aesop; done)
  exact H4.lemma1_density
example : H4.eprec_machine_low_stmt.{0} := by
  fail_if_success (aesop; done)
  exact H4.eprec_machine_low

end Collatz.Buchi.R3.Sanity2.VA1Adv
