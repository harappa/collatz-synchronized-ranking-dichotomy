/-
The method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`): implementation of the module `U_RunCount`.
The base lemma `TransCh.chainSparse_sum` is not used;
the counting for the union of chain-sparse cells is written directly in this file. Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.F28b.URunCount`.
Written proof: the remark after the definition (self-avoiding implies $(1,1)$-run-bounded) and the proof of lemma `F28b.runCount` (counting the runs).
The counting: take the set of run starts $\mathrm{St} \subseteq M$ (those $k$ with $k = k^*$, or $k - 1 \in N$, or $k - 1 \in M$ with $j(k-1) \ne j(k)$);
then $\#\mathrm{St} \le 1 + \#N + \tau_t(x)$. Each point $k \ge k^*$ of $M$ has $k - i \in \mathrm{St}$ for some $i < r^*$
(otherwise $k - r^*, \dots, k$ all lie in the same $F_{j(k)}$, contradicting run-boundedness). There are at most $k^* - 1$ points $k < k^*$ of $M$.
-/
import CollatzProof.Buchi.R3.F28b.Statements
import CollatzProof.Buchi.R3.TransCh.U_ChainA

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

open Collatz.Buchi

universe u v

theorem le_rStar {ι : Type} [Fintype ι] (r : ι → ℕ) (j : ι) : r j ≤ rStar r :=
  le_max_of_le_right (Finset.le_sup (f := r) (Finset.mem_univ j))

theorem one_le_rStar {ι : Type} [Fintype ι] (r : ι → ℕ) : 1 ≤ rStar r :=
  le_max_left _ _

namespace URunCount

/-- `Finset.mem_filter` in a form that takes the `DecidablePred` instance as an argument (`transCount` is defined under `open Classical in`,
and that instance is not definitionally the one synthesized under `classical`, so it is taken by unification). -/
theorem mem_filter_inst {s : Finset ℕ} {p : ℕ → Prop} (inst : DecidablePred p) {a : ℕ} :
    a ∈ @Finset.filter ℕ p inst s ↔ a ∈ s ∧ p a :=
  Finset.mem_filter

/-- Extracts the set counted by `transCount` (its cardinality and the condition on its elements). -/
theorem transCount_spec {ι : Type} (F : ι → ℕ → ℕ → Prop) (x t : ℕ) (y : ℕ → ℕ) :
    ∃ Tr : Finset ℕ, Tr.card = transCount F x t y ∧
      ∀ k, k ∈ Tr ↔ (k ∈ Finset.Icc 1 (t - 1) ∧ ∃ i j, i ≠ j ∧ F i (y k) x ∧ F j (y (k + 1)) x) := by
  unfold transCount
  exact ⟨_, rfl, fun k => mem_filter_inst _⟩

end URunCount

/-- With at most one index there are no transitions. -/
theorem transCount_subsingleton {ι : Type} [Subsingleton ι] (F : ι → ℕ → ℕ → Prop) (x t : ℕ) (y : ℕ → ℕ) :
    transCount F x t y = 0 := by
  obtain ⟨Tr, hTrc, hTr⟩ := URunCount.transCount_spec F x t y
  rw [← hTrc, Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨-, i, j, hij, -⟩ := (hTr k).1 hk
  exact hij (Subsingleton.elim i j)

theorem selfAvoidRB : selfAvoidRB_stmt := by
  intro D S hS
  refine ⟨le_rfl, le_rfl, ?_⟩
  intro x k y _ hy hall
  have h1 : S (y k) := hall k le_rfl (by omega)
  have h2 : S (y (k + 1)) := hall (k + 1) (by omega) le_rfl
  exact hS (y k) (y (k + 1)) h1 (hy.2 k (by omega)) h2

namespace URunCount

/-- Counting for the union of chain-sparse cells: $N := \{k \in [1, t] \mid \exists i, (y_k, x) \in H_i\}$ has at most $\Phi(t) = \sum_i\varphi_i(t)$ elements
(for $t = 0$, $N = \emptyset$ and $\varphi_i \ge 0$). -/
theorem card_N_le (D : ℕ) {ιH : Type} [Fintype ιH] (H : ιH → ℕ → ℕ → Prop) (φ : ιH → ℕ → ℝ)
    (hH : ∀ i, TransCh.ChainSparse D (φ i) (H i)) (x t : ℕ) (y : ℕ → ℕ) (hy : TransCh.IsChain D x t y)
    (N : Finset ℕ) (hNsub : N ⊆ Finset.Icc 1 t) (hNH : ∀ k ∈ N, ∃ i, H i (y k) x) :
    (N.card : ℝ) ≤ ∑ i, φ i t := by
  classical
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    have hN0 : N = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro k hk
      have := Finset.mem_Icc.1 (hNsub hk)
      omega
    rw [hN0, Finset.card_empty, Nat.cast_zero]
    exact Finset.sum_nonneg (fun i _ => (hH i).1 0)
  · -- $N \subseteq \bigcup_iN_i$, $N_i := \{k \in N \mid (y_k, x) \in H_i\}$
    have hsub : N ⊆ Finset.univ.biUnion (fun i => N.filter (fun k => H i (y k) x)) := by
      intro k hk
      obtain ⟨i, hi⟩ := hNH k hk
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hk, hi⟩⟩
    have hcard : N.card ≤ ∑ i, (N.filter (fun k => H i (y k) x)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hle : ∀ i, ((N.filter (fun k => H i (y k) x)).card : ℝ) ≤ φ i t := by
      intro i
      exact (hH i).2.2 x t y ht hy _ ((Finset.filter_subset _ _).trans hNsub)
        (fun k hk => (Finset.mem_filter.1 hk).2)
    calc (N.card : ℝ) ≤ ((∑ i, (N.filter (fun k => H i (y k) x)).card : ℕ) : ℝ) := by
          exact_mod_cast hcard
      _ = ∑ i, ((N.filter (fun k => H i (y k) x)).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ i, φ i t := Finset.sum_le_sum (fun i _ => hle i)

/-- The run counting of lemma `F28b.runCount` (the body of the written proof). If every point of $M \subseteq [1, t]$ lies in some run-bounded cell $F_j$,
every point of $[1, t]$ lies in $N$ or $M$, and $\mathrm{Tr}$ contains all transition points, then $\#M \le r^*(1 + \#N + \#\mathrm{Tr}) + (k^* - 1)$. -/
theorem card_M_le (D : ℕ) {ιF : Type} [Fintype ιF] (F : ιF → ℕ → ℕ → Prop) (r k0 : ιF → ℕ)
    (hF : ∀ j, RunBounded D (r j) (k0 j) (F j)) (x t : ℕ) (y : ℕ → ℕ) (hy : TransCh.IsChain D x t y)
    (N M Tr : Finset ℕ) (hNM : ∀ k ∈ Finset.Icc 1 t, k ∈ N ∨ k ∈ M) (hMsub : M ⊆ Finset.Icc 1 t)
    (hMF : ∀ k ∈ M, ∃ j, F j (y k) x)
    (hTr : ∀ k ∈ Finset.Icc 1 (t - 1), (∃ i j, i ≠ j ∧ F i (y k) x ∧ F j (y (k + 1)) x) → k ∈ Tr) :
    M.card ≤ rStar r * (1 + N.card + Tr.card) + (rStar k0 - 1) := by
  classical
  by_cases hne : Nonempty ιF
  swap
  · -- With no run-bounded cells, $M = \emptyset$
    have hM0 : M = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨j, -⟩ := hMF k hk
      exact hne ⟨j⟩
    rw [hM0, Finset.card_empty]
    exact Nat.zero_le _
  set rs := rStar r with hrs
  set ks := rStar k0 with hks
  have hks1 : 1 ≤ ks := one_le_rStar k0
  -- For each point $k$ of $M$ choose one $j(k)$ with $(y_k, x) \in F_{j(k)}$
  have hjex : ∀ k, ∃ j : ιF, k ∈ M → F j (y k) x := by
    intro k
    by_cases hk : k ∈ M
    · obtain ⟨j, hj⟩ := hMF k hk
      exact ⟨j, fun _ => hj⟩
    · exact ⟨Classical.arbitrary ιF, fun h => absurd h hk⟩
  choose jf hjf using hjex
  -- Run starts
  set St := M.filter (fun k => k = ks ∨ k - 1 ∈ N ∨ (k - 1 ∈ M ∧ jf (k - 1) ≠ jf k)) with hSt
  -- The number of starts: $\mathrm{St} \subseteq \{k^*\} \cup (N + 1) \cup (\mathrm{Tr} + 1)$
  have hStsub : St ⊆ insert ks (N.image (· + 1) ∪ Tr.image (· + 1)) := by
    intro k hk
    obtain ⟨hkM, hk'⟩ := Finset.mem_filter.1 hk
    have hk1 := Finset.mem_Icc.1 (hMsub hkM)
    rcases hk' with h | h | ⟨h1, h2⟩
    · exact Finset.mem_insert.2 (Or.inl h)
    · refine Finset.mem_insert.2 (Or.inr (Finset.mem_union.2 (Or.inl (Finset.mem_image.2 ⟨k - 1, h, ?_⟩))))
      omega
    · refine Finset.mem_insert.2 (Or.inr (Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨k - 1, ?_, ?_⟩))))
      · have hk1' := Finset.mem_Icc.1 (hMsub h1)
        apply hTr
        · exact Finset.mem_Icc.2 ⟨hk1'.1, by omega⟩
        · refine ⟨jf (k - 1), jf k, h2, hjf (k - 1) h1, ?_⟩
          have e : k - 1 + 1 = k := by omega
          rw [e]
          exact hjf k hkM
      · omega
  have hcardSt : St.card ≤ 1 + N.card + Tr.card := by
    calc St.card ≤ (insert ks (N.image (· + 1) ∪ Tr.image (· + 1))).card := Finset.card_le_card hStsub
      _ ≤ (N.image (· + 1) ∪ Tr.image (· + 1)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (N.image (· + 1)).card + (Tr.image (· + 1)).card + 1 :=
          Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ N.card + Tr.card + 1 :=
          Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
      _ = 1 + N.card + Tr.card := by ring
  -- Covering: $M \cap [k^*, \infty) \subseteq \bigcup_{s \in \mathrm{St}}[s, s + r^*)$
  have hcover : M.filter (fun k => ks ≤ k) ⊆ St.biUnion (fun s => Finset.Ico s (s + rs)) := by
    intro k hk
    obtain ⟨hkM, hkks⟩ := Finset.mem_filter.1 hk
    have hkt : k ≤ t := (Finset.mem_Icc.1 (hMsub hkM)).2
    by_contra hno
    -- $k, k - 1, \dots, k - r^*$ lie in $M$, $j$ is constant, and $k - r^* \ge k^*$
    have key : ∀ i, i ≤ rs → i + ks ≤ k ∧ k - i ∈ M ∧ jf (k - i) = jf k := by
      intro i
      induction i with
      | zero =>
        intro _
        exact ⟨by omega, by simpa using hkM, by simp⟩
      | succ i ih =>
        intro hi
        obtain ⟨h1, h2, h3⟩ := ih (by omega)
        have hnot : ¬ (k - i = ks ∨ k - i - 1 ∈ N ∨ (k - i - 1 ∈ M ∧ jf (k - i - 1) ≠ jf (k - i))) := by
          intro hmem
          apply hno
          refine Finset.mem_biUnion.2 ⟨k - i, Finset.mem_filter.2 ⟨h2, hmem⟩, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
        have hne' : k - i ≠ ks := fun h => hnot (Or.inl h)
        have hnN : k - i - 1 ∉ N := fun h => hnot (Or.inr (Or.inl h))
        have hmem : k - i - 1 ∈ Finset.Icc 1 t := Finset.mem_Icc.2 ⟨by omega, by omega⟩
        have hM' : k - i - 1 ∈ M := (hNM _ hmem).resolve_left hnN
        have hj : jf (k - i - 1) = jf (k - i) := by
          by_contra h
          exact hnot (Or.inr (Or.inr ⟨hM', h⟩))
        have e : k - (i + 1) = k - i - 1 := by omega
        refine ⟨by omega, ?_, ?_⟩
        · rw [e]; exact hM'
        · rw [e, hj, h3]
    set j0 := jf k with hj0
    have hrj : r j0 ≤ rs := le_rStar r j0
    have hkj : k0 j0 ≤ ks := le_rStar k0 j0
    obtain ⟨_, _, hrb⟩ := hF j0
    have hrs' := (key rs le_rfl).1
    apply hrb x (k - r j0) y (by omega) (TransCh.isChain_le_len hy (by omega))
    intro j' hj1 hj2
    obtain ⟨_, hm, hjj⟩ := key (k - j') (by omega)
    have e : k - (k - j') = j' := by omega
    rw [e] at hm hjj
    have := hjf j' hm
    rw [hjj] at this
    exact this
  have hM1 : (M.filter (fun k => ks ≤ k)).card ≤ St.card * rs := by
    calc (M.filter (fun k => ks ≤ k)).card ≤ (St.biUnion (fun s => Finset.Ico s (s + rs))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ s ∈ St, (Finset.Ico s (s + rs)).card := Finset.card_biUnion_le
      _ = ∑ _s ∈ St, rs := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [Nat.card_Ico]
          omega
      _ = St.card * rs := by rw [Finset.sum_const, smul_eq_mul]
  -- At most $k^* - 1$ points have index below $k^*$
  have hM2 : (M.filter (fun k => ¬ ks ≤ k)).card ≤ ks - 1 := by
    calc (M.filter (fun k => ¬ ks ≤ k)).card ≤ (Finset.Ico 1 ks).card := by
          apply Finset.card_le_card
          intro k hk
          obtain ⟨hkM, hk'⟩ := Finset.mem_filter.1 hk
          have := Finset.mem_Icc.1 (hMsub hkM)
          exact Finset.mem_Ico.2 ⟨this.1, by omega⟩
      _ = ks - 1 := Nat.card_Ico _ _
  have hMsplit : M.card ≤ (M.filter (fun k => ks ≤ k)).card + (M.filter (fun k => ¬ ks ≤ k)).card := by
    calc M.card ≤ (M.filter (fun k => ks ≤ k) ∪ M.filter (fun k => ¬ ks ≤ k)).card := by
          apply Finset.card_le_card
          intro k hk
          by_cases h : ks ≤ k
          · exact Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨hk, h⟩))
          · exact Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨hk, h⟩))
      _ ≤ _ := Finset.card_union_le _ _
  calc M.card ≤ St.card * rs + (ks - 1) := hMsplit.trans (add_le_add hM1 hM2)
    _ ≤ (1 + N.card + Tr.card) * rs + (ks - 1) := by gcongr
    _ = rs * (1 + N.card + Tr.card) + (ks - 1) := by ring

end URunCount

/-- **Lemma `F28b.runCount`**. -/
theorem runCount : runCount_stmt := by
  intro D ιH ιF _ _ H φ hH F r k0 hF x t y hy hcov
  classical
  set N := (Finset.Icc 1 t).filter (fun k => ∃ i, H i (y k) x) with hN
  set M := Finset.Icc 1 t \ N with hM
  obtain ⟨Tr, hTrc, hTr⟩ := URunCount.transCount_spec F x t y
  have hNsub : N ⊆ Finset.Icc 1 t := Finset.filter_subset _ _
  have hNM : M.card + N.card = t := by
    rw [hM, Finset.card_sdiff_add_card_eq_card hNsub, Nat.card_Icc]
    omega
  have hNphi : (N.card : ℝ) ≤ ∑ i, φ i t :=
    URunCount.card_N_le D H φ hH x t y hy N hNsub (fun k hk => (Finset.mem_filter.1 hk).2)
  have hMb : M.card ≤ rStar r * (1 + N.card + Tr.card) + (rStar k0 - 1) := by
    refine URunCount.card_M_le D F r k0 hF x t y hy N M Tr ?_ Finset.sdiff_subset ?_ ?_
    · intro k hk
      by_cases h : k ∈ N
      · exact Or.inl h
      · exact Or.inr (Finset.mem_sdiff.2 ⟨hk, h⟩)
    · intro k hk
      obtain ⟨hkI, hkN⟩ := Finset.mem_sdiff.1 hk
      have hk' := Finset.mem_Icc.1 hkI
      rcases hcov k hk'.1 hk'.2 with h | h
      · exact absurd (Finset.mem_filter.2 ⟨hkI, h⟩) hkN
      · exact h
    · intro k hk h
      exact (hTr k).2 ⟨hk, h⟩
  -- The natural-number inequality $t \le \#N + r^*(1 + \#N + \tau) + k^*$
  have ht : t ≤ N.card + rStar r * (1 + N.card + Tr.card) + rStar k0 := by
    generalize rStar r * (1 + N.card + Tr.card) = P at hMb ⊢
    omega
  have htR : (t : ℝ) ≤ (N.card : ℝ) + (rStar r : ℝ) * (1 + (N.card : ℝ) + (Tr.card : ℝ)) + (rStar k0 : ℝ) := by
    exact_mod_cast ht
  rw [hTrc] at htR
  have hrs0 : (0 : ℝ) ≤ rStar r := Nat.cast_nonneg _
  have hmul : (rStar r : ℝ) * (1 + (N.card : ℝ) + (transCount F x t y : ℝ)) ≤
      (rStar r : ℝ) * ((∑ i, φ i t) + (transCount F x t y : ℝ) + 1) := by
    apply mul_le_mul_of_nonneg_left _ hrs0
    linarith
  linarith

end Collatz.Buchi.R3.F28b
