import CollatzProof.Buchi.R3.ClassAll.Statements

/-!
# The main theorem of the accompanying paper, and the earlier forms as its corollaries

The main theorem is the base-by-base form `classHD_base` (transitivity is assumed only for odd bases). The earlier main theorem `classHD_all`
(transitivity at every base) is its corollary; the corollaries below go through the earlier main theorem (because the type conditions include transitivity).

The statements are in `ClassAll/Statements.lean`. The proof is a case split between `H8.evenHD` (even bases) and `Wide.thm1`
(odd bases).

Corollaries:
- `wideThm0_of`, `wideThm2_of`, `wideThm3_of`: the wide forms (`Wide.thm0_stmt` and the others) follow from the main theorem without
  using the type conditions (`TypeT0` in `Wide.thm0_stmt` is used only to get nonemptiness: `0 ∈ D`).
- `f56Thm0_of`, `f56Thm2_of`, `f56Thm3_of`: the earlier statements (`F56.thm0_stmt` and the others) follow via the wide forms.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.ClassAll

open Collatz.Buchi
open Collatz.Buchi.R3.F56 (HD ClassUnion)

universe u

/-- Main theorem (base-by-base form). Transitivity is not used for even bases. -/
theorem classHD_base : classHD_base_stmt.{u} := by
  intro τ _ k hk R N hN htrans hwf D c hDc hne
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · exact H8.evenHD hk hev hN hwf hDc hne
  · obtain ⟨d, hd⟩ := hne
    exact Wide.thm1 (by omega) hodd hN (htrans hodd) hwf (H8.containsClass_of_classUnion hDc hd)

/-- The earlier main theorem (transitivity assumed at every base) is a corollary of the base-by-base form. -/
theorem classHD_all_of_base (h : classHD_base_stmt.{u}) : classHD_all_stmt.{u} := by
  intro τ _ k hk R N hN htrans hwf D c hDc hne
  exact h hk hN (fun _ => htrans) hwf hDc hne

/-- The earlier main theorem (transitivity assumed at every base). -/
theorem classHD_all : classHD_all_stmt.{u} := classHD_all_of_base classHD_base

/-- Corollary: the wide form `Wide.thm0_stmt` (every base `k ≥ 2`, with `TypeT0`). `TypeT0` is used only to get `0 ∈ D`. -/
theorem wideThm0_of (h : classHD_all_stmt.{u}) : Wide.thm0_stmt.{u} := by
  intro τ _ k hk R N hN htrans hwf D c hDc h0
  exact h hk hN htrans hwf hDc ⟨0, F56.Sanity.typeT0_zero_mem h0⟩

/-- Corollary: the wide form `Wide.thm2_stmt` (`k = 2^e k'`). The type condition `TypeT012` is not used. -/
theorem wideThm2_of (h : classHD_all_stmt.{u}) : Wide.thm2_stmt.{u} := by
  intro τ _ k e k' he hk' _ hkk R N hN htrans hwf D c hDc hne _
  have hk : 2 ≤ k := by
    rw [hkk]
    calc 2 = 2 * 1 := by norm_num
      _ ≤ 2 ^ e * k' :=
        Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)) (by omega)
  exact h hk hN htrans hwf hDc hne

/-- Corollary: the wide form `Wide.thm3_stmt` (`k = 2^e`). The type condition `TypeT1` is not used. -/
theorem wideThm3_of (h : classHD_all_stmt.{u}) : Wide.thm3_stmt.{u} := by
  intro τ _ e he R N hN htrans hwf D c hDc hne _
  have hk : 2 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
  exact h hk hN htrans hwf hDc hne

/-- Corollary: the earlier statement `F56.thm0_stmt`. -/
theorem f56Thm0_of (h : classHD_all_stmt.{u}) : F56.thm0_stmt.{u} :=
  Wide.thm0_of_wide (wideThm0_of h)

/-- Corollary: the earlier statement `F56.thm2_stmt`. -/
theorem f56Thm2_of (h : classHD_all_stmt.{u}) : F56.thm2_stmt.{u} :=
  Wide.thm2_of_wide (wideThm2_of h)

/-- Corollary: the earlier statement `F56.thm3_stmt`. -/
theorem f56Thm3_of (h : classHD_all_stmt.{u}) : F56.thm3_stmt.{u} :=
  Wide.thm3_of_wide (wideThm3_of h)

end Collatz.Buchi.R3.ClassAll
