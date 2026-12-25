import CollatzProof.Buchi.R3.H8.Main

/-!
# `R3/H8`: (H$_D$) in even bases without transitivity

The row "without transitivity, even bases" (including type T3) of the table of corollaries of the written proof follows from `evenGuard` in a few lines.
It is stated as a single statement so that the rows of the table correspond one-to-one to Lean names. In strength
the statement is on the same side as `evenGuard_stmt`, and it adds no further claim. The proof is `evenHD_of`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H8

open Collatz.Buchi
open Collatz.Buchi.R3.F56 (HD ClassUnion)

universe u

/-- **Even bases, without transitivity**: a relation `R` that is automatic in an even base `k` with least-significant-digit alignment
and well-founded does not satisfy (H$_D$), descent **at every later visit** to `D`, on a non-empty union `D` of classes modulo `2^c`
(not the form `DescRet`, which imposes only the first return). -/
def evenHD_stmt.{v} : Prop :=
  ∀ {τ : Type v} [Fintype τ] {k : ℕ}, 2 ≤ k → k % 2 = 0 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, ClassUnion D c → D.Nonempty → ¬ HD D R

theorem evenHD_of (hE : evenGuard_stmt.{u}) : evenHD_stmt.{u} := by
  intro τ _ k hk hev R N hN hwf D c hDc hne
  obtain ⟨d, hd⟩ := hne
  exact fun hH => hE hk hev hN hwf (Nat.mod_lt _ (by positivity))
    (containsClass_of_classUnion hDc hd) 2 (hdb_of_hd hH)

theorem evenHD : evenHD_stmt.{u} := evenHD_of evenGuard

end Collatz.Buchi.R3.H8
