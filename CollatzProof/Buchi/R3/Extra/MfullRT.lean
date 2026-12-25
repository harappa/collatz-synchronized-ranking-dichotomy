/-
  Auxiliary declaration: the inclusion $M_{\mathrm{full}} \subseteq R_C^+$, used by the remark of the accompanying paper on the
  Collatz program $P_C$ and the ``if'' direction.
  Outside the root module.
-/
import CollatzProof.Buchi.R3.F12.Statements
import CollatzProof.Buchi.R3.F34.Statements

namespace Collatz.Buchi.R3.Extra

open Collatz.Buchi.R3

/-- If `Mfull y x` ($y = T^m(x)$, $m \ge 1$, $T^i(x) \ge 3$ for $i < m$), then `y` is reached from `x`
in the transitive closure of `F34.RT` ($y = T(x)$ for $x > 2$). -/
theorem mfull_transGen_RT {y x : ℕ} (h : F12.Mfull y x) : Relation.TransGen F34.RT y x := by
  obtain ⟨m, hm, rfl, hi⟩ := h
  induction m with
  | zero => omega
  | succ k ih =>
    have hstep : F34.RT (T^[k + 1] x) (T^[k] x) := by
      refine ⟨by have := hi k (by omega); omega, ?_⟩
      rw [Function.iterate_succ_apply']
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      exact Relation.TransGen.single hstep
    · exact Relation.TransGen.head hstep (ih hk (fun i hi' => hi i (by omega)))

end Collatz.Buchi.R3.Extra
