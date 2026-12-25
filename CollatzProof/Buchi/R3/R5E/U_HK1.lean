/-
The module `U_HK1` of `R3/R5E`.
The counterparts in the written proof are a step of `e2_1_stmt` (the heights of choice points are at most $\max(k, K-1)$) and `e2_2_stmt` (soundness of the two finite
checks). `hkIn_sound` is induction on reachability: a state of a positive integer is in the certificate set $C$, or lies on the deterministic segment followed
from a state in $C$ that has a certificate of the deterministic-segment lemma (the latter is never again a choice point, by `e0_2`).
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_ST
import CollatzProof.Buchi.R3.R5E.U_E0

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UHK1

variable {p K M' : ℕ}

/-- The reachability invariant under a certificate $C$ of `HkIn`: the state of a positive integer $x$ at time $l$ is in $C$, or lies on a
deterministic segment with no choice point ever after. -/
lemma reach_inv (G : P2Map p K M') (T : ℕ) (C : Finset (ℕ × ℕ))
    (hCval : ∀ ξ ∈ C, ξ.1 ≤ T ∧ ξ.2 < p ^ (K + ξ.1) * M')
    (hCinit : ∀ c, c < p ^ K * M' → ((0 : ℕ), c) ∈ C)
    (hCstep : ∀ ξ ∈ C, succ G ξ ⊆ C ∨ (¬ isChoice G ξ ∧ segCert G ξ T))
    (x : ℕ) (hx : 1 ≤ x) (l : ℕ) :
    stOf G x l ∈ C ∨ ∃ ξ0 : ℕ × ℕ, (∀ j, ¬ isChoice G ((detNext G)^[j] ξ0)) ∧
      ∃ j, stOf G x l = (detNext G)^[j] ξ0 := by
  induction l with
  | zero =>
    left
    rw [stOf_zero]
    exact hCinit _ (Nat.mod_lt _ (UU0.M_pos_of G))
  | succ l ih =>
    rcases ih with hC | ⟨ξ0, hnc0, j, hj⟩
    · rcases hCstep _ hC with hsub | ⟨hnc, l1, l2, h12, -, hncs, hcls, hht⟩
      · left
        exact hsub (trans_sound G x l hx)
      · right
        refine ⟨stOf G x l, fun j => (e0_2 G _ (hCval _ hC).2 l1 l2 h12 hncs hcls hht j).1, 1, ?_⟩
        rw [Function.iterate_one]
        exact detNext_stOf G x l hx hnc
    · right
      refine ⟨ξ0, hnc0, j + 1, ?_⟩
      have hnc : ¬ isChoice G (stOf G x l) := by rw [hj]; exact hnc0 j
      rw [Function.iterate_succ_apply', ← hj]
      exact detNext_stOf G x l hx hnc

end UHK1

/-- The check for "in" is correct. -/
theorem hkIn_sound {p K M' : ℕ} (G : P2Map p K M') (k T : ℕ) (h : HkIn G k T) : InHk G k := by
  obtain ⟨C, hCval, hCinit, hCk, hCstep⟩ := h
  intro x hx l hd
  rcases UHK1.reach_inv G T C hCval hCinit hCstep x hx l with hC | ⟨ξ0, hnc0, j, hj⟩
  · have hd' : 1 < G.dq (stCls G (stOf G x l)) := by rw [stCls_stOf]; exact hd
    exact hCk _ hC hd'
  · exfalso
    apply hnc0 j
    rw [← hj]
    left
    rw [stCls_stOf]
    exact hd

/-- The check for "not in" is correct. -/
theorem hkOut_sound {p K M' : ℕ} (G : P2Map p K M') (k T : ℕ) (h : HkOut G k T) : ¬ InHk G k := by
  obtain ⟨x, hx, -, l, -, hd, hlt⟩ := h
  intro hk
  exact absurd (hk x hx l hd) (by omega)

/-- In $\mathcal H_k$, there are finitely many reachable choice-point states (of height $\le \max(k, K - 1)$). -/
theorem choiceStates_finite {p K M' : ℕ} (G : P2Map p K M') (k : ℕ) (hk : InHk G k) :
    {ξ : ℕ × ℕ | ∃ x l, 1 ≤ x ∧ stOf G x l = ξ ∧ isChoice G ξ}.Finite := by
  apply Set.Finite.subset
    ((Finset.range (max k K + 1) ×ˢ Finset.range (p ^ (K + max k K) * M')).finite_toSet)
  rintro ξ ⟨x, l, hx, rfl, hch⟩
  have hb : (stOf G x l).1 ≤ max k K := by
    rcases hch with hd | hneg
    · rw [stCls_stOf] at hd
      have : ht G x l ≤ k := hk x hx l hd
      show ht G x l ≤ max k K
      omega
    · have := choice_height G _ hneg
      omega
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨by omega, lt_of_lt_of_le (stOf_lt G x l) ?_⟩
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right G.prime.pos (by omega)

end Collatz.Buchi.R3.R5E
