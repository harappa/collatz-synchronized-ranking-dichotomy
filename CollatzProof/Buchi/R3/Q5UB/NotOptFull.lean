import CollatzProof.Buchi.R3.Q5UB.U_EXFb

/-!
# `R3/Q5UB`: for the example $f$ the whole formula is not optimal, in the form equivalent to the written proof

`exF_notopt_stmt` does not include in its conclusion the written proof's "descends at every step" nor that the relation is an order
(irreflexive, trichotomous). The earlier statement is kept, and the form equivalent to the written proof is added here.

* Before (`exF_notopt_stmt`): $h_{\mathrm{walk}}(g) > 0$, and there are a 2-automatic, transitive, well-founded $R$ and $B$ such that for every $B' \ge B$
  the number of falling seeds `Fcount g R B' n` is 0.
* After (`exF_notopt_full_stmt`): the same conclusion with irreflexivity and trichotomy of $R$ and the descent at every step `∀ x, B < x → R (g.step x) x` added
  (exactly the conclusion of `q5ord_F_stmt` of `R3/Q5ORD`).
* Reason: to make it equivalent to the written proof's statement "$f$ has a 2-automatic well-founded order that descends at every step, and there are no falling seeds". As before, the proof
  only applies `q5ord_F` of `R3/Q5ORD`; there is no further proof work.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

/-- **For the example $f$ the whole formula is not optimal** (written proof; the form equivalent to the written proof). The written proof's statement: "The value of the whole formula is
$h_{\mathrm{walk}}(f) = 0.36907 > 0$. However, $f$ has a 2-automatic well-founded order that descends at every step, and there are no falling seeds."
The order is the order of the construction of theorem `Q5ORD.q5ord` of `R3/Q5ORD` (not necessarily the $\prec_f$ of the accompanying paper itself; this form suffices for the point of the written proof).
The value 0.36907 of $h_{\mathrm{walk}}$ is not in the statement (only $> 0$). -/
def exF_notopt_full_stmt : Prop :=
  ∀ g : FMap (2 ^ 3), (∀ s, g.br s = some (fBr s)) → (0 : EReal) < hWalk g ∧
    ∃ R : ℕ → ℕ → Prop, R3.F34.l4_Rec 2 R ∧
      (∀ x, ¬ R x x) ∧ (∀ x y z, R x y → R y z → R x z) ∧ (∀ x y, R x y ∨ x = y ∨ R y x) ∧
      WellFounded R ∧
      ∃ B : ℕ, (∀ x, B < x → R (g.step x) x) ∧ ∀ B' n : ℕ, B ≤ B' → Fcount g R B' n = 0

theorem exF_notopt_full : exF_notopt_full_stmt := by
  intro g hg
  refine ⟨exF_hwalk g hg, ?_⟩
  obtain rfl := exF_eq g hg
  exact q5ord_F 3 UEXF.gF (fun s => ⟨fBr s, rfl, UEXF.d2 s⟩) UEXF.noINF

/-- `exF_notopt_stmt` follows from `exF_notopt_full_stmt` (the latter is stronger). -/
theorem exF_notopt_of_full (h : exF_notopt_full_stmt) : exF_notopt_stmt := by
  intro g hg
  obtain ⟨h0, R, hR, -, htr, -, hwf, B, -, hF⟩ := h g hg
  exact ⟨h0, R, hR, htr, hwf, B, hF⟩

end Collatz.Buchi.R3.Q5UB
