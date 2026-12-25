/-
Proposition `LevL.lev_stmt` and theorem `LevL.thmL_stmt`: implementation of the module `U_BANDM`. Proves `band_holds`, `min_holds`, `min_ge3_holds`,
without `sorry`. Written proof: the end of the part on proposition `LevL.band_stmt` and corollary `LevL.min_stmt`. Upstream, only the declarations of the modules
`U_RANK`, `U_GRAPH`, `U_MAINL`, `U_BEDGE`, `U_BORD`, `U_BAUT`, `U_BDESC` are used (namely
`exists_bandData`, `BandData.rel_wf`, `BandData.rel_rec`, `BandData.rel_trans`, `BandData.rel_irrefl`, `thmL_eStar_holds`).
There are no auxiliary lemmas.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK
import CollatzProof.Buchi.R3.LevL.U_GRAPH
import CollatzProof.Buchi.R3.LevL.U_MAINL
import CollatzProof.Buchi.R3.LevL.U_BEDGE
import CollatzProof.Buchi.R3.LevL.U_BORD
import CollatzProof.Buchi.R3.LevL.U_BAUT
import CollatzProof.Buchi.R3.LevL.U_BDESC

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

/-- Proposition `LevL.band_stmt`. -/
theorem band_holds : band_stmt := by
  intro m g hd hI
  obtain ⟨D, hDM, hbd, B, hB⟩ := exists_bandData g hd hI
  obtain ⟨hwf, hht⟩ := D.rel_wf (eStar g) hbd
  exact ⟨D.rel, ⟨D.rel_rec (by rw [hDM]; exact Nat.one_le_two_pow), fun x y z h1 h2 => D.rel_trans x y z h1 h2,
    B, hB⟩, D.rel_irrefl, hwf, hht⟩

/-- Corollary `LevL.min_stmt` (no INF, $e^* = 2$). -/
theorem min_holds : min_stmt := by
  intro m g hd hI he
  obtain ⟨R, hR, -, hwf, hht⟩ := band_holds m g hd hI
  refine ⟨⟨R, hR, hwf, le_antisymm ?_ ?_⟩, fun R' hR' hwf' => thmL_eStar_holds m g hd (by omega) R' hR' hwf'⟩
  · rw [he] at hht; simpa using hht
  · exact thmL_eStar_holds m g hd (by omega) R hR hwf

/-- The $e^* \ge 3$ part of corollary `LevL.min_stmt`. -/
theorem min_ge3_holds : min_ge3_stmt := by
  intro m g hd hI he
  let S : Set Ordinal.{0} := {β | ∃ R : ℕ → ℕ → Prop, DescOrd g R ∧ ∃ hwf : WellFounded R, ht R hwf = β}
  obtain ⟨R, hR, -, hwf, hht⟩ := band_holds m g hd hI
  have hne : S.Nonempty := ⟨ht R hwf, R, hR, hwf, rfl⟩
  have hmem : sInf S ∈ S := csInf_mem hne
  refine ⟨sInf S, ⟨hmem, fun R' hR' hwf' => csInf_le' ⟨R', hR', hwf', rfl⟩⟩, ?_, ?_⟩
  · obtain ⟨R0, hR0, hwf0, h0⟩ := hmem
    rw [← h0]; exact thmL_eStar_holds m g hd (by omega) R0 hR0 hwf0
  · have h5 : sInf S ≤ ht R hwf := csInf_le' ⟨R, hR, hwf, rfl⟩
    exact h5.trans hht

end Collatz.Buchi.R3.LevL
