/-
Implementation of the module `U_MainL` (no provisional proofs (markers of gaps in the proofs)).
Assembly of the theorem `Z01L_stmt` (the end of the argument reading from the bottom in the written proof):

* The strong form `z01_strong_lsb`: if there is no climb at $X_0$ (`¬ Climbs`), that is exactly (MON) (`MonLam`)
  (`monLam_of_not_climbs`). By the trapping lemma (`trap_of_mon`) there is a reachable bottom class all of whose outputs are $\gamma$, and
  by the climbing lemma (`climb_of_trap`) there is a climb. Contradiction.
* The order form `z01_order_lsb`: (MON) from descent, transitivity and (C) (`monLam_of_desc`; (D) and (MON) of the written proof).
  Again by the trapping and climbing lemmas there is a climb, contradicting (MON) (`not_climbs_of_monLam`).

Upstream lemmas come from `U_DM`, `U_Lam`, `U_Trap` and `U_Climb`.
Auxiliary lemmas are in the namespace `…Z01.UMainL`.
-/
import CollatzProof.Buchi.R3.Z01.Defs
import CollatzProof.Buchi.R3.Z01.U_DM
import CollatzProof.Buchi.R3.Z01.U_Lam
import CollatzProof.Buchi.R3.Z01.U_Trap
import CollatzProof.Buchi.R3.Z01.U_Climb

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UMainL

variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

/-- (MON) and a climb are incompatible. -/
theorem not_climbs_of_monLam (M : LTrans Q Γ) (msb : Bool) {X0 : ℕ} (hM : MonLam M msb X0) :
    ¬ Climbs M msb X0 := by
  rintro ⟨n, J, hn, hJ, hi, hlt⟩
  exact absurd (hM n J hn hJ hi) (not_le.mpr hlt)

/-- If there is no climb, then (MON). -/
theorem monLam_of_not_climbs (M : LTrans Q Γ) (msb : Bool) {X0 : ℕ} (h : ¬ Climbs M msb X0) :
    MonLam M msb X0 := by
  intro n J hn hJ hi
  by_contra hc
  exact h ⟨n, J, hn, hJ, hi, not_le.mp hc⟩

end UMainL

theorem z01_strong_lsb : Z01_strong_stmt.{u, v} false := by
  intro Q Γ _ _ M hU X0
  by_contra h
  have hM : MonLam M false X0 := UMainL.monLam_of_not_climbs M false h
  exact h (climb_of_trap M (trap_of_mon M hM hU) X0)

theorem z01_order_lsb : Z01_order_stmt.{u, v} false := by
  intro Q Γ _ _ M _ hL hU R hR hC X0 _ hD
  have hM : MonLam M false X0 := monLam_of_desc M false hL hR hC hD
  exact UMainL.not_climbs_of_monLam M false hM (climb_of_trap M (trap_of_mon M hM hU) X0)

end Collatz.Buchi.R3.Z01
