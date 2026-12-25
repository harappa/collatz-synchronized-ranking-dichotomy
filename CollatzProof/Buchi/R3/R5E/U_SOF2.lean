/-
The module `U_SOF2` of `R3/R5E` (without measures).
Proves `sofic_of_InHk` without placeholders.

The counterpart in the written proof is the sofic part of `e2_1_stmt`. Written in the form where **the label of an edge is the class of its start state**.
The presenting graph (with the states themselves as vertices, rather than the sets of followers as in the written proof):

* Segment starts $\sigma$ (`Starts`): the initial states $(0, c)$ ($c < p^KM'$) and the successors of the reachable choice-point states. In $\mathcal H_k$
  there are finitely many reachable choice-point states (`choiceStates_finite` of `U_HK1.lean`), so finitely many segment starts.
* Vertices $(\sigma, j)$ (`Vtx`): represent the state $\eta_j = \mathrm{detNext}^j\sigma$ reached from $\sigma$ by $j$ deterministic steps. No choice point
  occurs before $j$, and if the segment is infinite, $j < l_2$ ($(l_1, l_2)$ is the period certificate `cert` of parts 2, 3 of the deterministic-segment lemma).
* The label of an edge $(\sigma, j) \to w$ (`Edge`) is **the class of the start** $s(\eta_j)$. If $\eta_j$ is a choice point, $w = (\sigma', 0)$ with $\sigma'$
  some successor of $\eta_j$. Otherwise $w = (\sigma, j + 1)$, except that if the segment is infinite and $j + 1 = l_2$, then $w = (\sigma, l_1)$
  (a cycle of auxiliary vertices).

$\Sigma_g \subseteq$ labels (`complete`): map the state sequence of `U_SOF1.lean` to vertices segment by segment (fold back by the period if the segment is
infinite). Labels $\subseteq \Sigma_g$ (`sound`): each vertex represents a state realized by a positive integer, and at each edge one following the same head
is re-chosen by `trans_complete` (choice point) or `detNext_stOf` (not a choice point). At a fold-back edge, the actual state is $\eta_{j + m(l_2 - l_1)}$,
and its class equals the class of the vertex by periodicity (`e0_2`) (`Match`). Finally shift by `orb_iterate` (the form of the $S$-invariance of $\Sigma_g$).
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_SOF1
import CollatzProof.Buchi.R3.R5E.U_HK1
import CollatzProof.Buchi.R3.R5E.U_E0
import CollatzProof.Buchi.R3.R5E.U_TC

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace USOF2

/-! ## Sofic from a finite set of vertices -/

/-- For a labelled graph with a finite set `A` of type `W` as vertices, the set of labels of infinite paths in `A` is sofic (transferred to `Fin` by
`Fintype.equivFin`). -/
theorem isSofic_of_finite {α W : Type*} (X : Set (ℕ → α)) (A : Set W) (hA : A.Finite)
    (E : W → α → W → Prop)
    (hX : X = {ω | ∃ v : ℕ → W, (∀ n, v n ∈ A) ∧ ∀ n, E (v n) (ω n) (v (n + 1))}) : IsSofic X := by
  classical
  have : Fintype A := hA.fintype
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  refine ⟨Fintype.card A, fun i a j => E (e.symm i).1 a (e.symm j).1, ?_⟩
  rw [hX]
  ext ω
  simp only [PathLabels, Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, hvA, hv⟩
    refine ⟨fun n => e ⟨v n, hvA n⟩, fun n => ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hv n
  · rintro ⟨v, hv⟩
    exact ⟨fun n => (e.symm (v n)).1, fun n => (e.symm (v n)).2, hv⟩

variable {p K M' : ℕ}

/-! ## Segments, period certificates, vertices and edges -/

/-- The deterministic segment is finite (reaches a choice point somewhere). -/
def SegFin (G : P2Map p K M') (σ : ℕ × ℕ) : Prop := ∃ j, isChoice G ((detNext G)^[j] σ)

/-- A period certificate $q = (l_1, l_2)$: $l_1 < l_2$, and the class sequence from $l_1$ on has period $l_2 - l_1$. -/
def PerP (G : P2Map p K M') (σ : ℕ × ℕ) (q : ℕ × ℕ) : Prop :=
  q.1 < q.2 ∧ ∀ j, q.1 ≤ j → stCls G ((detNext G)^[j + (q.2 - q.1)] σ) = stCls G ((detNext G)^[j] σ)

open Classical in
/-- The chosen period certificate ($(0, 1)$ if none). -/
noncomputable def cert (G : P2Map p K M') (σ : ℕ × ℕ) : ℕ × ℕ :=
  if h : ∃ q, PerP G σ q then Classical.choose h else (0, 1)

open Classical in
/-- The next index of a vertex $(\sigma, j)$ if not a choice point: $l_1$ if the segment is infinite and $j + 1 = l_2$ (fold back), otherwise $j + 1$. -/
noncomputable def nx (G : P2Map p K M') (σ : ℕ × ℕ) (j : ℕ) : ℕ :=
  if ¬ SegFin G σ ∧ j + 1 = (cert G σ).2 then (cert G σ).1 else j + 1

/-- Segment starts: the initial states and the successors of the reachable choice-point states. -/
def Starts (G : P2Map p K M') : Set (ℕ × ℕ) :=
  {σ | (∃ c, c < p ^ K * M' ∧ σ = (0, c)) ∨
    ∃ ξ, (∃ x l, 1 ≤ x ∧ stOf G x l = ξ ∧ isChoice G ξ) ∧ σ ∈ succ G ξ}

/-- The set of vertices. -/
def Vtx (G : P2Map p K M') : Set ((ℕ × ℕ) × ℕ) :=
  {v | v.1 ∈ Starts G ∧ (∀ i < v.2, ¬ isChoice G ((detNext G)^[i] v.1)) ∧
    (SegFin G v.1 ∨ v.2 < (cert G v.1).2)}

/-- Edges: the label is **the class of the start state**. -/
def Edge (G : P2Map p K M') (v : (ℕ × ℕ) × ℕ) (a : Fin (p ^ K * M')) (w : (ℕ × ℕ) × ℕ) : Prop :=
  a = stCls G ((detNext G)^[v.2] v.1) ∧
    ((isChoice G ((detNext G)^[v.2] v.1) ∧ w.1 ∈ succ G ((detNext G)^[v.2] v.1) ∧ w.2 = 0) ∨
      (¬ isChoice G ((detNext G)^[v.2] v.1) ∧ w.1 = v.1 ∧ w.2 = nx G v.1 v.2))

/-- An actual state $\xi$ matches the vertex $(\sigma, j)$: $\xi = \eta_j$, or the segment is infinite, $l_1 \le j$, and
$\xi = \eta_{j + m(l_2 - l_1)}$. -/
def Match (G : P2Map p K M') (ξ σ : ℕ × ℕ) (j : ℕ) : Prop :=
  ξ = (detNext G)^[j] σ ∨
    (¬ SegFin G σ ∧ (cert G σ).1 ≤ j ∧ ∃ m, ξ = (detNext G)^[j + m * ((cert G σ).2 - (cert G σ).1)] σ)

/-! ## Properties of the certificates -/

theorem cert_spec (G : P2Map p K M') (σ : ℕ × ℕ) (h : ∃ q, PerP G σ q) : PerP G σ (cert G σ) := by
  unfold cert
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem cert_lt (G : P2Map p K M') (σ : ℕ × ℕ) : (cert G σ).1 < (cert G σ).2 := by
  by_cases h : ∃ q, PerP G σ q
  · exact (cert_spec G σ h).1
  · unfold cert
    rw [dif_neg h]
    exact Nat.zero_lt_one

/-- Iterating the periodicity. -/
theorem per_iter (G : P2Map p K M') (σ : ℕ × ℕ) (q : ℕ × ℕ) (hq : PerP G σ q) (j m : ℕ) (hj : q.1 ≤ j) :
    stCls G ((detNext G)^[j + m * (q.2 - q.1)] σ) = stCls G ((detNext G)^[j] σ) := by
  induction m with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ m ih =>
    have e : j + (m + 1) * (q.2 - q.1) = (j + m * (q.2 - q.1)) + (q.2 - q.1) := by ring
    rw [e, hq.2 _ (le_trans hj (Nat.le_add_right _ _)), ih]

/-- If the segment is infinite (from a state in range), there is a period certificate (parts 3 and 2 of the deterministic-segment lemma). -/
theorem per_exists (G : P2Map p K M') (σ : ℕ × ℕ) (hval : σ.2 < p ^ (K + σ.1) * M') (hf : ¬ SegFin G σ) :
    ∃ q, PerP G σ q := by
  have hnc : ∀ j, ¬ isChoice G ((detNext G)^[j] σ) := fun j hj => hf ⟨j, hj⟩
  obtain ⟨T, l1, l2, h12, -, hnc2, hcls, hht⟩ := e0_3 G σ hval hnc
  have hp := e0_2 G σ hval l1 l2 h12 hnc2 hcls hht
  exact ⟨(l1, l2), h12, fun j hj => (hp j).2 hj⟩

/-! ## Reachability -/

/-- Segment starts are realized by positive integers. -/
theorem starts_reach (G : P2Map p K M') (σ : ℕ × ℕ) (hσ : σ ∈ Starts G) :
    ∃ x l, 1 ≤ x ∧ stOf G x l = σ := by
  rcases hσ with ⟨c, hc, rfl⟩ | ⟨ξ, ⟨x, l, hx, rfl, -⟩, hσ⟩
  · have hpos : 0 < p ^ K * M' := lt_of_le_of_lt (Nat.zero_le c) hc
    refine ⟨c + p ^ K * M', 0, le_trans hpos (Nat.le_add_left _ _), ?_⟩
    rw [stOf_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  · obtain ⟨x', hx', -, h'⟩ := trans_complete G x l hx σ hσ
    exact ⟨x', l + 1, hx', h'⟩

/-- The states of segment starts are in range. -/
theorem starts_val (G : P2Map p K M') (σ : ℕ × ℕ) (hσ : σ ∈ Starts G) : σ.2 < p ^ (K + σ.1) * M' := by
  obtain ⟨x, l, -, h⟩ := starts_reach G σ hσ
  rw [← h]
  exact stOf_lt G x l

/-- At a segment start with an infinite segment, the chosen certificate is a period certificate. -/
theorem per_of_starts (G : P2Map p K M') (σ : ℕ × ℕ) (hσ : σ ∈ Starts G) (hf : ¬ SegFin G σ) :
    PerP G σ (cert G σ) :=
  cert_spec G σ (per_exists G σ (starts_val G σ hσ) hf)

/-- The deterministic segment up to just before a choice point is the state sequence of the path of a positive integer. -/
theorem eta_reach (G : P2Map p K M') (x l : ℕ) (hx : 1 ≤ x) (j : ℕ)
    (hj : ∀ i < j, ¬ isChoice G ((detNext G)^[i] (stOf G x l))) :
    stOf G x (l + j) = (detNext G)^[j] (stOf G x l) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih (fun i hi => hj i (Nat.lt_succ_of_lt hi))
    rw [Function.iterate_succ_apply', ← ih', ← Nat.add_assoc]
    exact detNext_stOf G x (l + j) hx (by rw [ih']; exact hj j (Nat.lt_succ_self j))

/-! ## The set of vertices is finite -/

theorem starts_finite (G : P2Map p K M') (k : ℕ) (hk : InHk G k) : (Starts G).Finite := by
  have h1 : ((fun c : ℕ => ((0 : ℕ), c)) '' Set.Iio (p ^ K * M')).Finite := (Set.finite_Iio _).image _
  have h2 : (⋃ ξ ∈ {ξ : ℕ × ℕ | ∃ x l, 1 ≤ x ∧ stOf G x l = ξ ∧ isChoice G ξ},
      (succ G ξ : Set (ℕ × ℕ))).Finite :=
    (choiceStates_finite G k hk).biUnion fun ξ _ => (succ G ξ).finite_toSet
  refine (h1.union h2).subset ?_
  rintro σ (⟨c, hc, rfl⟩ | ⟨ξ, hξ, hσ⟩)
  · exact Or.inl ⟨c, hc, rfl⟩
  · exact Or.inr (Set.mem_biUnion hξ (Finset.mem_coe.2 hσ))

theorem vtx_finite (G : P2Map p K M') (k : ℕ) (hk : InHk G k) : (Vtx G).Finite := by
  have hB : ∀ σ : ℕ × ℕ, ∃ B, ∀ j, (∀ i < j, ¬ isChoice G ((detNext G)^[i] σ)) →
      (SegFin G σ ∨ j < (cert G σ).2) → j < B := by
    intro σ
    by_cases hf : SegFin G σ
    · obtain ⟨j0, hj0⟩ := hf
      refine ⟨j0 + 1, fun j hj _ => ?_⟩
      by_contra hlt
      exact hj j0 (by omega) hj0
    · exact ⟨(cert G σ).2, fun j _ h => h.resolve_left hf⟩
  choose B hB using hB
  refine ((starts_finite G k hk).biUnion fun σ _ =>
    ((Set.finite_Iio (B σ)).image fun j => (σ, j))).subset ?_
  rintro ⟨σ, j⟩ ⟨hσ, hj, hc⟩
  exact Set.mem_biUnion hσ ⟨j, Set.mem_Iio.2 (hB σ j hj hc), rfl⟩

/-! ## Properties of matching -/

theorem match_eq (G : P2Map p K M') (ξ σ : ℕ × ℕ) (j : ℕ) (hm : Match G ξ σ j)
    (hc : isChoice G ξ ∨ isChoice G ((detNext G)^[j] σ)) : ξ = (detNext G)^[j] σ := by
  rcases hm with h | ⟨hf, -, m, rfl⟩
  · exact h
  · exfalso
    rcases hc with hc | hc
    · exact hf ⟨_, hc⟩
    · exact hf ⟨_, hc⟩

theorem match_cls (G : P2Map p K M') (ξ σ : ℕ × ℕ) (j : ℕ) (hper : ¬ SegFin G σ → PerP G σ (cert G σ))
    (hm : Match G ξ σ j) : stCls G ξ = stCls G ((detNext G)^[j] σ) := by
  rcases hm with rfl | ⟨hf, hj, m, rfl⟩
  · rfl
  · exact per_iter G σ _ (hper hf) j m hj

theorem match_step (G : P2Map p K M') (ξ σ : ℕ × ℕ) (j : ℕ) (hm : Match G ξ σ j) :
    Match G (detNext G ξ) σ (nx G σ j) := by
  have hlt := cert_lt G σ
  by_cases hcase : ¬ SegFin G σ ∧ j + 1 = (cert G σ).2
  · have hnx : nx G σ j = (cert G σ).1 := by
      unfold nx
      rw [if_pos hcase]
    obtain ⟨hf, hj2⟩ := hcase
    rw [hnx]
    right
    refine ⟨hf, le_rfl, ?_⟩
    rcases hm with rfl | ⟨-, -, m, rfl⟩
    · refine ⟨1, ?_⟩
      rw [show (cert G σ).1 + 1 * ((cert G σ).2 - (cert G σ).1) = j + 1 by omega,
        Function.iterate_succ_apply']
    · refine ⟨m + 1, ?_⟩
      have e : (cert G σ).1 + (m + 1) * ((cert G σ).2 - (cert G σ).1)
          = j + m * ((cert G σ).2 - (cert G σ).1) + 1 := by
        rw [Nat.add_mul, one_mul]
        omega
      rw [e, Function.iterate_succ_apply']
  · have hnx : nx G σ j = j + 1 := by
      unfold nx
      rw [if_neg hcase]
    rw [hnx]
    rcases hm with rfl | ⟨hf, hj, m, rfl⟩
    · left
      rw [Function.iterate_succ_apply']
    · right
      refine ⟨hf, le_trans hj (Nat.le_succ j), m, ?_⟩
      rw [show j + 1 + m * ((cert G σ).2 - (cert G σ).1)
          = j + m * ((cert G σ).2 - (cert G σ).1) + 1 by omega, Function.iterate_succ_apply']

/-! ## Closure of the set of vertices -/

theorem vtx_zero (G : P2Map p K M') (σ : ℕ × ℕ) (hσ : σ ∈ Starts G) : (σ, 0) ∈ Vtx G :=
  ⟨hσ, fun i hi => absurd hi (Nat.not_lt_zero i), Or.inr (lt_of_le_of_lt (Nat.zero_le _) (cert_lt G σ))⟩

theorem vtx_step (G : P2Map p K M') (σ : ℕ × ℕ) (j : ℕ) (hv : (σ, j) ∈ Vtx G)
    (hnc : ¬ isChoice G ((detNext G)^[j] σ)) : (σ, nx G σ j) ∈ Vtx G := by
  obtain ⟨hσ, hj, hc⟩ := hv
  by_cases hcase : ¬ SegFin G σ ∧ j + 1 = (cert G σ).2
  · have hnx : nx G σ j = (cert G σ).1 := by
      unfold nx
      rw [if_pos hcase]
    refine ⟨hσ, ?_, ?_⟩
    · intro i _ hi
      exact hcase.1 ⟨i, hi⟩
    · rw [hnx]
      exact Or.inr (cert_lt G σ)
  · have hnx : nx G σ j = j + 1 := by
      unfold nx
      rw [if_neg hcase]
    refine ⟨hσ, ?_, ?_⟩
    · intro i hi
      change i < nx G σ j at hi
      rw [hnx] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact hj i hi
      · rw [hi]
        exact hnc
    · change SegFin G σ ∨ nx G σ j < (cert G σ).2
      rw [hnx]
      by_cases hf : SegFin G σ
      · exact Or.inl hf
      · right
        have h1 : j < (cert G σ).2 := hc.resolve_left hf
        have h2 : j + 1 ≠ (cert G σ).2 := fun h => hcase ⟨hf, h⟩
        omega

/-! ## Labels ⊆ $\Sigma_g$ -/

theorem sound (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) (v : ℕ → (ℕ × ℕ) × ℕ)
    (hvA : ∀ n, v n ∈ Vtx G) (hv : ∀ n, Edge G (v n) (ω n) (v (n + 1))) : InSigma G ω := by
  have inv : ∀ n, ∃ x l0, 1 ≤ x ∧ (∀ i < n, orb G x (l0 + i) = ω i) ∧
      Match G (stOf G x (l0 + n)) (v n).1 (v n).2 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨hσ, hj, -⟩ := hvA 0
      obtain ⟨x, l, hx, hxl⟩ := starts_reach G _ hσ
      refine ⟨x, l + (v 0).2, hx, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
      left
      rw [Nat.add_zero, eta_reach G x l hx _ (by rw [hxl]; exact hj), hxl]
    | succ n ih =>
      obtain ⟨x, l0, hx, hpre, hm⟩ := ih
      obtain ⟨hσ, -, -⟩ := hvA n
      have hper : ¬ SegFin G (v n).1 → PerP G (v n).1 (cert G (v n).1) := per_of_starts G _ hσ
      obtain ⟨hlab, hcase⟩ := hv n
      rcases hcase with ⟨hc, hsucc, h0⟩ | ⟨hnc, h1, h2⟩
      · have heq := match_eq G _ _ _ hm (Or.inr hc)
        rw [← heq] at hsucc
        obtain ⟨x', hx', hagree, hst⟩ := trans_complete G x (l0 + n) hx _ hsucc
        refine ⟨x', l0, hx', fun i hi => ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
          · rw [hagree _ (by omega)]
            exact hpre i hi
          · rw [hi, hagree _ le_rfl, ← stCls_stOf, heq, hlab]
        · left
          rw [h0]
          exact hst
      · have hnc' : ¬ isChoice G (stOf G x (l0 + n)) := fun h =>
          hnc (by rw [← match_eq G _ _ _ hm (Or.inl h)]; exact h)
        refine ⟨x, l0, hx, fun i hi => ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
          · exact hpre i hi
          · rw [hi, ← stCls_stOf, match_cls G _ _ _ hper hm, hlab]
        · rw [h1, h2, ← Nat.add_assoc, detNext_stOf G x _ hx hnc']
          exact match_step G _ _ _ hm
  intro n
  obtain ⟨x, l0, hx, hpre, -⟩ := inv n
  refine ⟨G.step^[l0] x, G.iterate_pos x hx l0, fun l hl => ?_⟩
  rw [orb_iterate]
  exact hpre l hl

/-! ## $\Sigma_g$ ⊆ labels -/

open Classical in
/-- Map the state sequence of `U_SOF1.lean` to vertices: after a choice point, the start of a new segment; otherwise `nx`. -/
noncomputable def walk (G : P2Map p K M') (ξs : ℕ → ℕ × ℕ) : ℕ → (ℕ × ℕ) × ℕ
  | 0 => (ξs 0, 0)
  | n + 1 => if isChoice G (ξs n) then (ξs (n + 1), 0)
      else ((walk G ξs n).1, nx G (walk G ξs n).1 (walk G ξs n).2)

theorem walk_zero (G : P2Map p K M') (ξs : ℕ → ℕ × ℕ) : walk G ξs 0 = (ξs 0, 0) := rfl

theorem walk_succ_pos (G : P2Map p K M') (ξs : ℕ → ℕ × ℕ) (n : ℕ) (h : isChoice G (ξs n)) :
    walk G ξs (n + 1) = (ξs (n + 1), 0) := by
  rw [walk, if_pos h]

theorem walk_succ_neg (G : P2Map p K M') (ξs : ℕ → ℕ × ℕ) (n : ℕ) (h : ¬ isChoice G (ξs n)) :
    walk G ξs (n + 1) = ((walk G ξs n).1, nx G (walk G ξs n).1 (walk G ξs n).2) := by
  rw [walk, if_neg h]

theorem complete (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) (hω : InSigma G ω) :
    ∃ v : ℕ → (ℕ × ℕ) × ℕ, (∀ n, v n ∈ Vtx G) ∧ ∀ n, Edge G (v n) (ω n) (v (n + 1)) := by
  obtain ⟨ξs, ⟨c, hc, h0⟩, hs⟩ := (sigma_iff_states G ω).1 hω
  have hreach : ∀ n, ∃ x, 1 ≤ x ∧ stOf G x n = ξs n := by
    intro n
    have hpos : 0 < p ^ K * M' := lt_of_le_of_lt (Nat.zero_le c) hc
    have hx0 : 1 ≤ c + p ^ K * M' := le_trans hpos (Nat.le_add_left _ _)
    have hst0 : stOf G (c + p ^ K * M') 0 = ξs 0 := by
      rw [stOf_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hc, h0]
    obtain ⟨x', hx', -, hx'n⟩ :=
      path_realize G (c + p ^ K * M') 0 n hx0 ξs hst0.symm (fun i _ => (hs i).1)
    have := hx'n n le_rfl
    rw [Nat.zero_add] at this
    exact ⟨x', hx', this⟩
  have hS0 : ξs 0 ∈ Starts G := Or.inl ⟨c, hc, h0⟩
  -- Invariant: in the set of vertices, and the actual state matches the vertex
  have inv : ∀ n, walk G ξs n ∈ Vtx G ∧ Match G (ξs n) (walk G ξs n).1 (walk G ξs n).2 := by
    intro n
    induction n with
    | zero =>
      rw [walk_zero]
      exact ⟨vtx_zero G _ hS0, Or.inl rfl⟩
    | succ n ih =>
      obtain ⟨hvn, hm⟩ := ih
      by_cases hc : isChoice G (ξs n)
      · rw [walk_succ_pos G ξs n hc]
        obtain ⟨x, hx, hxn⟩ := hreach n
        have hS : ξs (n + 1) ∈ Starts G := Or.inr ⟨ξs n, ⟨x, n, hx, hxn, hc⟩, (hs n).1⟩
        exact ⟨vtx_zero G _ hS, Or.inl rfl⟩
      · rw [walk_succ_neg G ξs n hc]
        have hnc : ¬ isChoice G ((detNext G)^[(walk G ξs n).2] (walk G ξs n).1) := fun h =>
          hc (by rw [match_eq G _ _ _ hm (Or.inr h)]; exact h)
        have hnext : ξs (n + 1) = detNext G (ξs n) := by
          have := (hs n).1
          rw [succ_nonchoice G _ hc] at this
          exact Finset.mem_singleton.1 this
        refine ⟨vtx_step G _ _ hvn hnc, ?_⟩
        rw [hnext]
        exact match_step G _ _ _ hm
  refine ⟨walk G ξs, fun n => (inv n).1, fun n => ?_⟩
  obtain ⟨hvn, hm⟩ := inv n
  have hper : ¬ SegFin G (walk G ξs n).1 → PerP G (walk G ξs n).1 (cert G (walk G ξs n).1) :=
    per_of_starts G _ hvn.1
  refine ⟨by rw [← (hs n).2, match_cls G _ _ _ hper hm], ?_⟩
  by_cases hc : isChoice G (ξs n)
  · left
    have heq := match_eq G _ _ _ hm (Or.inl hc)
    rw [walk_succ_pos G ξs n hc]
    refine ⟨by rw [← heq]; exact hc, ?_, rfl⟩
    rw [← heq]
    exact (hs n).1
  · right
    have hnc : ¬ isChoice G ((detNext G)^[(walk G ξs n).2] (walk G ξs n).1) := fun h =>
      hc (by rw [match_eq G _ _ _ hm (Or.inr h)]; exact h)
    rw [walk_succ_neg G ξs n hc]
    exact ⟨hnc, rfl, rfl⟩

end USOF2

/-- The sofic part of `e2_1_stmt`. **The label of an edge is the class of its start state** (labelling by the class of the end state would give
$S\Sigma_g$; counterexample $M = 6$, with $x \mapsto 2x + 2$ on every class). The vertices are the reachable choice-point states,
their successors, the states of the deterministic segments, and the auxiliary vertices of the periodic parts of infinite segments. -/
theorem sofic_of_InHk {p K M' : ℕ} (G : P2Map p K M') (k : ℕ) (hk : InHk G k) : IsSofic (SigmaSet G) := by
  refine USOF2.isSofic_of_finite (SigmaSet G) (USOF2.Vtx G) (USOF2.vtx_finite G k hk) (USOF2.Edge G) ?_
  ext ω
  simp only [SigmaSet, Set.mem_setOf_eq]
  constructor
  · intro hω
    exact USOF2.complete G ω hω
  · rintro ⟨v, hvA, hv⟩
    exact USOF2.sound G ω v hvA hv

end Collatz.Buchi.R3.R5E
