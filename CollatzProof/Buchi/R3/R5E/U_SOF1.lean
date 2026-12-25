/-
The module `U_SOF1` of `R3/R5E`.
(⇒) lists the states at time $n$ of positive integers following heads of length $n+1$ (`stOf_congr`, `trans_sound`); (⇐) is `path_realize`.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_ST
import CollatzProof.Buchi.R3.R5E.U_TC

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace USOF1

variable {p K M' : ℕ}

/-- The modulus $p^KM'$ is positive. -/
theorem mod_pos (G : P2Map p K M') : 0 < p ^ K * M' :=
  Nat.mul_pos (pow_pos G.prime.pos K) (by have := G.two_le_M'; omega)

end USOF1

/-- $\Sigma_g$ is the set of class sequences of the state sequences that follow the successor rule from an initial state. -/
theorem sigma_iff_states {p K M' : ℕ} (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) :
    InSigma G ω ↔ ∃ ξs : ℕ → ℕ × ℕ, (∃ c, c < p ^ K * M' ∧ ξs 0 = (0, c)) ∧
      ∀ n, ξs (n + 1) ∈ succ G (ξs n) ∧ stCls G (ξs n) = ω n := by
  have hN := USOF1.mod_pos G
  constructor
  · -- (⇒): list the states at time $n$ of positive integers following heads of length $n + 1$ (a state is determined by the word).
    intro h
    choose x hx1 hx using h
    refine ⟨fun n => stOf G (x (n + 1)) n, ⟨x 1 % (p ^ K * M'), Nat.mod_lt _ hN, stOf_zero G (x 1)⟩,
      fun n => ⟨?_, ?_⟩⟩
    · have hc : stOf G (x (n + 1 + 1)) n = stOf G (x (n + 1)) n :=
        stOf_congr G _ _ n (hx1 _) (hx1 _) (fun j hj => by
          rw [hx (n + 1 + 1) j (by omega), hx (n + 1) j (by omega)])
      show stOf G (x (n + 1 + 1)) (n + 1) ∈ succ G (stOf G (x (n + 1)) n)
      rw [← hc]
      exact trans_sound G _ n (hx1 _)
    · show stCls G (stOf G (x (n + 1)) n) = ω n
      rw [stCls_stOf]
      exact hx (n + 1) n (by omega)
  · -- (⇐): for each finite head, realize the path of states by a positive integer.
    rintro ⟨ξs, ⟨c, hc, h0⟩, hs⟩ n
    have hx0 : 1 ≤ c + p ^ K * M' := by omega
    have h0' : ξs 0 = stOf G (c + p ^ K * M') 0 := by
      rw [stOf_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hc, h0]
    obtain ⟨x', hx', -, hst⟩ := path_realize G (c + p ^ K * M') 0 n hx0 ξs h0' (fun i _ => (hs i).1)
    refine ⟨x', hx', fun l hl => ?_⟩
    have hl' := hst l hl.le
    rw [zero_add] at hl'
    rw [← stCls_stOf, hl', (hs l).2]

end Collatz.Buchi.R3.R5E
