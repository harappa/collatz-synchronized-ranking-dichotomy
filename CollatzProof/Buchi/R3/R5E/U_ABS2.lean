/-
The module `U_ABS2` of `R3/R5E`.
Route: the closure step $S \mapsto S \cup \bigcup_{a\in S}\mathrm{absSucc}(a)$ of `absReach` is monotone,
and every stage is contained in `absUniv` (the destinations of the abstract step from any abstract state are in `absUniv`). If
each stage grew strictly, the $n$-th stage would have at least $n$ elements, so it stops within the number of elements of `absUniv`
(pigeonhole). From the stopping stage on nothing changes, so `absReach` is fixed by one stage and closed under the abstract step.
Actual states are in `absReach` by induction on time (initially `stOf_zero`, one step `absSucc_sound` of `U_ABS1.lean`), and the classes of states of height
$> k$ are in $C_{>k}$ ((i) of `e6_stmt`). (iii) and the first half of (ii) are its contrapositives. The $g \notin \mathcal O$ of (iii) is `e5_3_thm` of
`U_E2.lean`, and halting is `halts_iff_thm`.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_ABS1
import CollatzProof.Buchi.R3.R5E.U_E2

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UABS2

/-- The closure step $S \mapsto S \cup \bigcup_{a \in S}\mathrm{absSucc}(a)$ (the function in the definition of `absReach`). -/
noncomputable def clStep {p K M' : ℕ} (G : P2Map p K M') (k : ℕ) (S : Finset AbsSt) : Finset AbsSt :=
  S ∪ S.biUnion (absSucc G k)

/-- The set of initial states. -/
def initSet (p K M' : ℕ) : Finset AbsSt :=
  (Finset.range (p ^ K * M')).image fun c => (Sum.inl ((0 : ℕ), c) : AbsSt)

/-- The $n$-th stage of the closure. -/
noncomputable def reachN {p K M' : ℕ} (G : P2Map p K M') (k n : ℕ) : Finset AbsSt :=
  (clStep G k)^[n] (initSet p K M')

lemma absReach_eq {p K M' : ℕ} (G : P2Map p K M') (k : ℕ) :
    absReach G k = reachN G k (absUniv (p := p) (K := K) (M' := M') k).card := rfl

lemma reachN_succ {p K M' : ℕ} (G : P2Map p K M') (k n : ℕ) :
    reachN G k (n + 1) = clStep G k (reachN G k n) := by
  simp only [reachN]
  exact Function.iterate_succ_apply' _ _ _

/-- The closure step is increasing. -/
lemma sub_clStep {p K M' : ℕ} (G : P2Map p K M') (k : ℕ) (S : Finset AbsSt) : S ⊆ clStep G k S :=
  Finset.subset_union_left

/-- The sets increase with the stage. -/
lemma reachN_mono {p K M' : ℕ} (G : P2Map p K M') (k : ℕ) {n m : ℕ} (h : n ≤ m) :
    reachN G k n ⊆ reachN G k m := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h1 | h1
    · rw [reachN_succ]
      exact (ih (by omega)).trans (sub_clStep G k _)
    · have : n = m + 1 := by omega
      subst this; exact le_rfl

/-- The modulus is positive. -/
lemma mod_pos {p K M' : ℕ} (G : P2Map p K M') (h : ℕ) : 0 < p ^ (K + h) * M' :=
  Nat.mul_pos (pow_pos G.prime.pos _) (by have := G.two_le_M'; omega)

/-- The abstraction of a state whose residue is in range is in the set `absUniv` of all abstract states. -/
lemma absOf_mem_univ {p K M' : ℕ} (G : P2Map p K M') (k : ℕ) (η : ℕ × ℕ) (hη : η.2 < p ^ (K + η.1) * M') :
    absOf (p := p) (K := K) (M' := M') k η ∈ absUniv (p := p) (K := K) (M' := M') k := by
  unfold absUniv
  rw [Finset.mem_union]
  by_cases hk : η.1 ≤ k
  · left
    have habs : absOf (p := p) (K := K) (M' := M') k η = Sum.inl η := by
      simp only [absOf, hk, ↓reduceIte]
    rw [habs, Finset.mem_biUnion]
    refine ⟨η.1, Finset.mem_range.2 (by omega), ?_⟩
    rw [Finset.mem_image]
    exact ⟨η.2, Finset.mem_range.2 hη, rfl⟩
  · right
    have habs : absOf (p := p) (K := K) (M' := M') k η = Sum.inr (η.2 % (p ^ (K + k + 1) * M')) := by
      simp only [absOf, hk, ↓reduceIte]
    rw [habs, Finset.mem_image]
    refine ⟨η.2 % (p ^ (K + k + 1) * M'), Finset.mem_range.2 ?_, rfl⟩
    exact Nat.mod_lt _ (by simpa [Nat.add_assoc] using mod_pos G (k + 1))

/-- The residues of successors are in range. -/
lemma succ_lt {p K M' : ℕ} (G : P2Map p K M') (ξ η : ℕ × ℕ) (hη : η ∈ succ G ξ) :
    η.2 < p ^ (K + η.1) * M' := by
  unfold succ at hη
  rw [Finset.mem_image] at hη
  obtain ⟨y', hy', rfl⟩ := hη
  rw [Finset.mem_filter, Finset.mem_range] at hy'
  exact hy'.1

/-- All destinations of the abstract step are in `absUniv` (from any abstract state). -/
lemma absSucc_sub_univ {p K M' : ℕ} (G : P2Map p K M') (k : ℕ) (a : AbsSt) :
    absSucc G k a ⊆ absUniv (p := p) (K := K) (M' := M') k := by
  intro b hb
  cases a with
  | inl ξ =>
    simp only [absSucc] at hb
    rw [Finset.mem_image] at hb
    obtain ⟨η, hη, rfl⟩ := hb
    exact absOf_mem_univ G k η (succ_lt G ξ η hη)
  | inr y =>
    simp only [absSucc] at hb
    rw [Finset.mem_biUnion] at hb
    obtain ⟨h, -, hb⟩ := hb
    rw [Finset.mem_biUnion] at hb
    obtain ⟨y', -, hb⟩ := hb
    rw [Finset.mem_image] at hb
    obtain ⟨η, hη, rfl⟩ := hb
    exact absOf_mem_univ G k η (succ_lt G _ η hη)

/-- The initial set is contained in `absUniv`. -/
lemma initSet_sub_univ {p K M' : ℕ} (k : ℕ) :
    initSet p K M' ⊆ absUniv (p := p) (K := K) (M' := M') k := by
  intro a ha
  unfold initSet at ha
  rw [Finset.mem_image] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  unfold absUniv
  rw [Finset.mem_union, Finset.mem_biUnion]
  left
  refine ⟨0, Finset.mem_range.2 (Nat.succ_pos k), ?_⟩
  rw [Finset.mem_image]
  exact ⟨c, by simpa using hc, rfl⟩

/-- Every stage of the closure is contained in `absUniv`. -/
lemma reachN_sub_univ {p K M' : ℕ} (G : P2Map p K M') (k n : ℕ) :
    reachN G k n ⊆ absUniv (p := p) (K := K) (M' := M') k := by
  induction n with
  | zero => exact initSet_sub_univ k
  | succ n ih =>
    rw [reachN_succ]
    unfold clStep
    refine Finset.union_subset ih ?_
    intro b hb
    rw [Finset.mem_biUnion] at hb
    obtain ⟨a, -, hab⟩ := hb
    exact absSucc_sub_univ G k a hab

/-- Pigeonhole: the closure stops within the number of elements of `absUniv` stages. -/
lemma exists_fixed {p K M' : ℕ} (G : P2Map p K M') (k : ℕ) :
    ∃ n ≤ (absUniv (p := p) (K := K) (M' := M') k).card, reachN G k (n + 1) = reachN G k n := by
  by_contra hcon
  push Not at hcon
  -- Each stage grows strictly, so the $n$-th stage has at least $n$ elements
  have hgrow : ∀ n, n ≤ (absUniv (p := p) (K := K) (M' := M') k).card + 1 → n ≤ (reachN G k n).card := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have hne := hcon n (by omega)
      have hss : reachN G k n ⊂ reachN G k (n + 1) :=
        Finset.ssubset_iff_subset_ne.2 ⟨reachN_mono G k (Nat.le_succ n), fun h => hne h.symm⟩
      have := Finset.card_lt_card hss
      omega
  have h1 := hgrow _ le_rfl
  have h2 := Finset.card_le_card (reachN_sub_univ G k ((absUniv (p := p) (K := K) (M' := M') k).card + 1))
  omega

/-- From the stopping stage on nothing changes. -/
lemma reachN_stable {p K M' : ℕ} (G : P2Map p K M') (k n : ℕ) (hn : reachN G k (n + 1) = reachN G k n) :
    ∀ m, n ≤ m → reachN G k m = reachN G k n := by
  intro m hm
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h1 | h1
    · have ih' := ih (by omega)
      rw [reachN_succ, ih', ← reachN_succ, hn]
    · have : n = m + 1 := by omega
      subst this; rfl

/-- `absReach` is fixed by one closure step. -/
lemma clStep_absReach {p K M' : ℕ} (G : P2Map p K M') (k : ℕ) :
    clStep G k (absReach G k) = absReach G k := by
  obtain ⟨n, hn, hfix⟩ := exists_fixed G k
  have hst := reachN_stable G k n hfix
  rw [absReach_eq, ← reachN_succ, hst _ (by omega), hst _ hn]

/-- The class does not change when taking the remainder modulo a multiple of the modulus $M = p^KM'$. -/
lemma cls_mod_of_dvd {p K M' : ℕ} (G : P2Map p K M') (y N : ℕ) (hN : p ^ K * M' ∣ N) :
    G.cls (y % N) = G.cls y := by
  ext
  simp only [P2Map.cls]
  exact Nat.mod_mod_of_dvd y hN

end UABS2

/-- The set of reachable abstract states contains the initial state. -/
theorem absReach_init {p K M' : ℕ} (G : P2Map p K M') (k c : ℕ) (hc : c < p ^ K * M') :
    (Sum.inl ((0 : ℕ), c) : AbsSt) ∈ absReach G k := by
  rw [UABS2.absReach_eq]
  refine UABS2.reachN_mono G k (Nat.zero_le _) ?_
  show (Sum.inl ((0 : ℕ), c) : AbsSt) ∈ UABS2.initSet p K M'
  unfold UABS2.initSet
  rw [Finset.mem_image]
  exact ⟨c, Finset.mem_range.2 hc, rfl⟩

/-- The set of reachable abstract states is closed under the abstract step (the repeated closure stops within the number of all abstract states). -/
theorem absReach_closed {p K M' : ℕ} (G : P2Map p K M') (k : ℕ) (a : AbsSt) (ha : a ∈ absReach G k) :
    absSucc G k a ⊆ absReach G k := by
  intro b hb
  rw [← UABS2.clStep_absReach G k]
  unfold UABS2.clStep
  rw [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨a, ha, hb⟩

/-- The abstraction of an actual state is in the set of reachable abstract states. -/
theorem absOf_stOf_mem {p K M' : ℕ} (G : P2Map p K M') (k x l : ℕ) (hx : 1 ≤ x) :
    absOf (p := p) (K := K) (M' := M') k (stOf G x l) ∈ absReach G k := by
  induction l with
  | zero =>
    rw [stOf_zero]
    have habs : absOf (p := p) (K := K) (M' := M') k ((0 : ℕ), x % (p ^ K * M')) =
        Sum.inl ((0 : ℕ), x % (p ^ K * M')) := by
      simp only [absOf, Nat.zero_le, ↓reduceIte]
    rw [habs]
    exact absReach_init G k _ (Nat.mod_lt _ G.M_pos)
  | succ l ih =>
    exact absReach_closed G k _ ih (absSucc_sound G k x l hx)

namespace UABS2

/-- The core of (i) of `e6_stmt`: a class that actually occurs at height $> k$ is in $C_{>k}$. -/
lemma mem_cstar {p K M' : ℕ} (G : P2Map p K M') (k x l : ℕ) (hx : 1 ≤ x) (hkl : k < ht G x l) :
    orb G x l ∈ CStar G k := by
  have hm := absOf_stOf_mem G k x l hx
  have hkl' : ¬ (stOf G x l).1 ≤ k := by
    show ¬ ht G x l ≤ k
    omega
  have habs : absOf (p := p) (K := K) (M' := M') k (stOf G x l) =
      Sum.inr ((stOf G x l).2 % (p ^ (K + k + 1) * M')) := by
    simp only [absOf, hkl', ↓reduceIte]
  rw [habs] at hm
  unfold CStar
  rw [Finset.mem_biUnion]
  refine ⟨_, hm, ?_⟩
  simp only [Sum.elim_inr, Finset.mem_singleton]
  have hdvd : p ^ K * M' ∣ p ^ (K + k + 1) * M' :=
    Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) M'
  rw [cls_mod_of_dvd G _ _ hdvd, ← stCls_stOf G x l]
  rfl

end UABS2

/-- The statement of (i) and (iii) of `e6_stmt` (the part without measures). -/
theorem e6_unc_thm : e6_unc_stmt := by
  intro p K M' G k
  refine ⟨fun x hx l hkl => UABS2.mem_cstar G k x l hx hkl, ?_⟩
  intro hdq
  have hHk : InHk G k := by
    intro x hx l hd
    by_contra hcon
    have hmem := UABS2.mem_cstar G k x l hx (not_le.mp hcon)
    have := hdq _ hmem
    omega
  have hnO : ¬ G.InO := e5_3_thm p K M' G k hHk
  exact ⟨hHk, hnO, (halts_iff_thm p K M' G).2 hnO⟩

/-- The first half of (ii) of `e6_stmt`: if $C_{>k}$ has no class with $A' > 1$, then $g \in \mathcal A_k$. -/
theorem inAk_of_cstar {p K M' : ℕ} (G : P2Map p K M') (k : ℕ) (h : ∀ s ∈ CStar G k, G.Ap s = 1) : InAk G k := by
  intro x hx l hA
  by_contra hcon
  have hmem := UABS2.mem_cstar G k x l hx (not_le.mp hcon)
  have := h _ hmem
  omega

end Collatz.Buchi.R3.R5E
