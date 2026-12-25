/-
Implementation of the module `U_COR` of `SRUp` and `SRUp.rho*_eq`.
The shared definitions are in `Defs.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Defs
import CollatzProof.Buchi.R3.SRUp.U_MM
import CollatzProof.Buchi.R3.SRUp.U_FD
import CollatzProof.Buchi.R3.SRUp.U_K2b
import CollatzProof.Buchi.R3.SRUp.U_K3
import CollatzProof.Buchi.R3.LexMax.U_B3
import CollatzProof.Buchi.R3.LexMax.U_A3b
import CollatzProof.Buchi.R3.LexMax.AffPos

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## U_COR -/

theorem windowBound_cStar : WindowBound (cStar 2) := by
  intro N m δ D hm hδ hδ' hD hN
  exact cStar_le 2 N _ (OClass_mono 2 _ N _ hN (sr_inO m δ D hm)) _ (sr_fail m δ D hm hδ hδ' hD)

theorem windowBound_cStarAffPos : WindowBound (cStarAffPos 2) := by
  intro N m δ D hm hδ hδ' hD hN
  have hD1 : 1 ≤ D := by
    have h0 : (0 : ℝ) < 1 / δ := by positivity
    have : (0 : ℝ) < D := lt_of_lt_of_le h0 hD
    exact_mod_cast this
  obtain ⟨m', α, β, τ, hpos, hiff⟩ := sr_inAff m δ D hD1
  have hA : InAffPos (srRel m δ D) := ⟨m', α, β, τ, hpos, fun y x _ _ => hiff y x⟩
  exact UA3b.cStarAffPos_le 2 N _ (OClass_mono 2 _ N _ hN (sr_inO m δ D hm)) hA _ (sr_fail m δ D hm hδ hδ' hD)

theorem sr_cor1 : sr_cor1_stmt := fun δ hδ hδ' ε hε => assembly1 (cStar 2) windowBound_cStar δ hδ hδ' ε hε

theorem sr_cor2 : sr_cor2_stmt := fun ε hε => assembly2 (cStar 2) windowBound_cStar ε hε

theorem sr_cor3_explicit : sr_cor3_explicit_stmt := assembly3 (cStar 2) windowBound_cStar

theorem sr_cor3 : sr_cor3_stmt := ⟨srC, srC_pos, hatN 11, sr_cor3_explicit⟩

theorem sr_aff_cor : sr_aff_cor_stmt := fun ε hε => assembly2 (cStarAffPos 2) windowBound_cStarAffPos ε hε

end Collatz.Buchi.R3.SRUp
