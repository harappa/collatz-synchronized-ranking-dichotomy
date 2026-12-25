/-
The module `U_HK2` of `R3/R5E`: the termination of the breadth-first search for `e2_2_stmt` (the counterpart in the written proof).
$C$ = the states reached from segment starts (the initial states and the successors of reachable choice-point states) along deterministic segments up to the next choice point (an
infinite segment contributes only its start, with the certificate of part 3 of the deterministic-segment lemma); $T$ = the maximum of the heights in $C$ and the certificate lengths.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_HK1
import CollatzProof.Buchi.R3.R5E.U_TC
import CollatzProof.Buchi.R3.R5E.U_E0

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UHK2

variable {p K M' : ℕ}

/-- The modulus $p^KM'$ is positive. -/
theorem mod_pos (G : P2Map p K M') : 0 < p ^ K * M' :=
  Nat.mul_pos (pow_pos G.prime.pos K) (by have := G.two_le_M'; omega)

/-- Reachable states (the state of a positive integer at some time). -/
def Reach (G : P2Map p K M') (ξ : ℕ × ℕ) : Prop := ∃ x l, 1 ≤ x ∧ stOf G x l = ξ

/-- The initial states are reachable. -/
theorem reach_init (G : P2Map p K M') (c : ℕ) (hc : c < p ^ K * M') : Reach G ((0 : ℕ), c) := by
  have hN := mod_pos G
  refine ⟨c + p ^ K * M', 0, by omega, ?_⟩
  rw [stOf_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

/-- Successors of reachable states are reachable. -/
theorem reach_succ (G : P2Map p K M') {ξ η : ℕ × ℕ} (hξ : Reach G ξ) (hη : η ∈ succ G ξ) : Reach G η := by
  obtain ⟨x, l, hx, rfl⟩ := hξ
  obtain ⟨x', hx', -, h⟩ := trans_complete G x l hx η hη
  exact ⟨x', l + 1, hx', h⟩

/-- The residue of a reachable state is in range. -/
theorem reach_lt (G : P2Map p K M') {ξ : ℕ × ℕ} (hξ : Reach G ξ) : ξ.2 < p ^ (K + ξ.1) * M' := by
  obtain ⟨x, l, -, rfl⟩ := hξ
  exact stOf_lt G x l

/-- A deterministic walk not passing through a choice point follows the states of the path of a positive integer. -/
theorem det_iter_stOf (G : P2Map p K M') (x l : ℕ) (hx : 1 ≤ x) :
    ∀ j, (∀ i < j, ¬ isChoice G ((detNext G)^[i] (stOf G x l))) →
      (detNext G)^[j] (stOf G x l) = stOf G x (l + j)
  | 0, _ => rfl
  | j + 1, h => by
    have ih := det_iter_stOf G x l hx j (fun i hi => h i (by omega))
    have hnc : ¬ isChoice G (stOf G x (l + j)) := by
      rw [← ih]; exact h j (by omega)
    rw [Function.iterate_succ_apply', ih, ← detNext_stOf G x (l + j) hx hnc]
    rfl

/-- The endpoint of a walk from a reachable state not passing through a choice point is reachable. -/
theorem reach_det (G : P2Map p K M') {σ : ℕ × ℕ} (hσ : Reach G σ) (j : ℕ)
    (h : ∀ i < j, ¬ isChoice G ((detNext G)^[i] σ)) : Reach G ((detNext G)^[j] σ) := by
  obtain ⟨x, l, hx, rfl⟩ := hσ
  exact ⟨x, l + j, hx, (det_iter_stOf G x l hx j h).symm⟩

/-- The bound on the lengths of certificates may be enlarged. -/
theorem segCert_mono (G : P2Map p K M') {ξ : ℕ × ℕ} {T T' : ℕ} (h : segCert G ξ T) (hT : T ≤ T') :
    segCert G ξ T' := by
  obtain ⟨l1, l2, h12, hl2, hrest⟩ := h
  exact ⟨l1, l2, h12, hl2.trans hT, hrest⟩

open Classical in
/-- The states of the deterministic segment starting at a state $\sigma$: up to the next choice point if it reaches one (including
the choice point); otherwise $\sigma$ alone (then the certificate of part 3 of the deterministic-segment lemma is used). -/
noncomputable def seg (G : P2Map p K M') (σ : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  if h : ∃ j, isChoice G ((detNext G)^[j] σ) then
    (Finset.range (Nat.find h + 1)).image (fun j => (detNext G)^[j] σ)
  else {σ}

theorem mem_seg_self (G : P2Map p K M') (σ : ℕ × ℕ) : σ ∈ seg G σ := by
  classical
  unfold seg
  split_ifs with h
  · exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩
  · exact Finset.mem_singleton_self σ

end UHK2

/-- In $\mathcal H_k$, there is a finite certificate for "in" (the breadth-first search of the written proof terminates). -/
theorem hk_complete {p K M' : ℕ} (G : P2Map p K M') (k : ℕ) (hk : InHk G k) : ∃ T, HkIn G k T := by
  classical
  have hfin := choiceStates_finite G k hk
  -- The reachable choice-point states (finitely many).
  set Ξ : Finset (ℕ × ℕ) := hfin.toFinset with hΞ
  -- The segment-start states: the initial states and the successors of the reachable choice-point states.
  set S : Finset (ℕ × ℕ) := (Finset.range (p ^ K * M')).image (fun c => ((0 : ℕ), c)) ∪ Ξ.biUnion (succ G)
    with hS
  set C : Finset (ℕ × ℕ) := S.biUnion (UHK2.seg G) with hC
  have hSreach : ∀ σ ∈ S, UHK2.Reach G σ := by
    intro σ hσ
    rcases Finset.mem_union.1 hσ with h | h
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
      exact UHK2.reach_init G c (Finset.mem_range.1 hc)
    · obtain ⟨ξ, hξ, hη⟩ := Finset.mem_biUnion.1 h
      obtain ⟨x, l, hx, hxl, -⟩ := (Set.Finite.mem_toFinset hfin).1 hξ
      exact UHK2.reach_succ G ⟨x, l, hx, hxl⟩ hη
  have hSC : ∀ σ ∈ S, σ ∈ C := fun σ hσ => Finset.mem_biUnion.2 ⟨σ, hσ, UHK2.mem_seg_self G σ⟩
  have hCreach : ∀ ξ ∈ C, UHK2.Reach G ξ := by
    intro ξ hξ
    obtain ⟨σ, hσ, hξσ⟩ := Finset.mem_biUnion.1 hξ
    unfold UHK2.seg at hξσ
    split_ifs at hξσ with h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hξσ
      exact UHK2.reach_det G (hSreach σ hσ) j (fun i hi => Nat.find_min h (by
        have := Finset.mem_range.1 hj; omega))
    · rw [Finset.mem_singleton.1 hξσ]; exact hSreach σ hσ
  -- The lengths of the certificates of infinite segments.
  have hTc : ∀ σ ∈ S, ∃ T, (∀ j, ¬ isChoice G ((detNext G)^[j] σ)) → segCert G σ T := by
    intro σ hσ
    by_cases hinf : ∀ j, ¬ isChoice G ((detNext G)^[j] σ)
    · obtain ⟨T, hT⟩ := e0_3 G σ (UHK2.reach_lt G (hSreach σ hσ)) hinf
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => absurd h hinf⟩
  choose! tc htc using hTc
  refine ⟨max (C.sup Prod.fst) (S.sup tc), C, ?_, ?_, ?_, ?_⟩
  · intro ξ hξ
    exact ⟨le_max_of_le_left (Finset.le_sup (f := Prod.fst) hξ), UHK2.reach_lt G (hCreach ξ hξ)⟩
  · intro c hc
    exact hSC _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨c, Finset.mem_range.2 hc, rfl⟩))
  · intro ξ hξ hd
    obtain ⟨x, l, hx, rfl⟩ := hCreach ξ hξ
    rw [stCls_stOf] at hd
    exact hk x hx l hd
  · intro ξ hξ
    obtain ⟨σ, hσ, hξσ⟩ := Finset.mem_biUnion.1 hξ
    unfold UHK2.seg at hξσ
    split_ifs at hξσ with h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hξσ
      have hj' := Finset.mem_range.1 hj
      by_cases hjl : j < Nat.find h
      · -- Inside a segment: the successor is unique and is the next state of the segment.
        left
        have hnc : ¬ isChoice G ((detNext G)^[j] σ) := Nat.find_min h hjl
        rw [succ_nonchoice G _ hnc]
        intro η hη
        rw [Finset.mem_singleton.1 hη, ← Function.iterate_succ_apply' (detNext G) j σ]
        refine Finset.mem_biUnion.2 ⟨σ, hσ, ?_⟩
        unfold UHK2.seg
        rw [dite_eq_left h]
        exact Finset.mem_image.2 ⟨j + 1, Finset.mem_range.2 (by omega), rfl⟩
      · -- The end of a segment: a reachable choice-point state, whose successors are segment-start states.
        left
        have hjeq : j = Nat.find h := by omega
        have hch : isChoice G ((detNext G)^[j] σ) := by rw [hjeq]; exact Nat.find_spec h
        have hre : UHK2.Reach G ((detNext G)^[j] σ) := hCreach _ hξ
        obtain ⟨x, l, hx, hxl⟩ := hre
        have hmem : (detNext G)^[j] σ ∈ Ξ := (Set.Finite.mem_toFinset hfin).2 ⟨x, l, hx, hxl, hch⟩
        intro η hη
        exact hSC η (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hmem, hη⟩))
    · -- An infinite segment: the certificate of part 3 of the deterministic-segment lemma.
      rw [Finset.mem_singleton.1 hξσ]
      have hinf : ∀ j, ¬ isChoice G ((detNext G)^[j] σ) := fun j hj => h ⟨j, hj⟩
      right
      refine ⟨hinf 0, UHK2.segCert_mono G (htc σ hσ hinf) ?_⟩
      exact le_max_of_le_right (Finset.le_sup (f := tc) hσ)

/-- The statement `e2_2_stmt`. -/
theorem e2_2_thm : e2_2_stmt := by
  intro p K M' G k
  refine ⟨?_, fun T h => hkIn_sound G k T h, fun T h => hkOut_sound G k T h⟩
  by_cases hk : InHk G k
  · obtain ⟨T, hT⟩ := hk_complete G k hk
    exact ⟨T, Or.inl hT⟩
  · simp only [InHk, not_forall, not_le] at hk
    obtain ⟨x, hx, l, hd, hlt⟩ := hk
    exact ⟨max x l, Or.inr ⟨x, hx, le_max_left _ _, l, le_max_right _ _, hd, hlt⟩⟩

end Collatz.Buchi.R3.R5E
