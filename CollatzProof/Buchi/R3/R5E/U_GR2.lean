/-
The module `U_GR2` of `R3/R5E`.
Proves `gam_lt_one_iff_cycles` and `heavy_cycle`. The counterparts in the written proof are part 3 of the upstream result whose part 1 is `r5F_1_stmt`
(if $\Sigma_g$ is sofic and $\gamma \ge 1$, there is a periodic point of weight $\ge 1$) and `e2_3_stmt` (determined by the cycles of the presenting graph).

Route:
* (The contrapositive of ⇒, `one_le_gam_of_cycle`): the periodic sequence of a closed walk (length $L \ge 1$, weight $\pi \ge 1$) is the label of a path
  (`closedWalk_mem` of `U_GR1.lean`), so it is in $\Sigma_g$, and a positive integer $x$ following its head of length $mL$ has $\lambda_{mL}(x) = \pi^m \ge 1$.
  By submultiplicativity $\Lambda_{L'L} \le \Lambda_{L'}^L$ (`UU2.lamMax_mul_le` of `R5A`), $\Lambda_{L'} \ge 1$ (for every $L' \ge 1$),
  hence $\gamma = \inf_{L'}\Lambda_{L'}^{1/L'} \ge 1$.
* (⇐, `gam_lt_one_of_cycles`): the weights of closed walks of length $\le V$ take finitely many values (there are finitely many label words), all less than
  1, so a rational $0 < r < 1$ gives "weight $\le r^L$" uniformly (Bernoulli's inequality). The upper bound for walk weights (`walk_bound_of_le` below,
  the same proof as `UGR1.walk_bound_of_le` of `U_GR1.lean`) gives $\Lambda_L \le Cr^L$ (the symbols of the path of a positive integer attaining $\Lambda_L$
  form a point of $\Sigma_g$, a label of a path of the presenting graph); take $L$ large so that $\Lambda_L < 1$, and use `gam_lt_one_iff` of `R5A`.

**On `walk_bound` of `U_GR1.lean`**: without `[Finite α]` its type is false when the label type `α` is infinite and the weights are
unbounded (`UGR1.walk_bound_type_false` of `U_GR1.lean`). Here `α = Fin (p ^ K * M')` and the weights are bounded; this file uses
the form with a bound on the weights as a hypothesis, `UGR2.walk_bound_of_le` (placed in this file, with the same proof as
`UGR1.walk_bound_of_le`). From `U_GR1.lean` only `closedWalk_mem` is used.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_GR1
import CollatzProof.Buchi.R3.R5E.U_ST
import CollatzProof.Buchi.R3.R5A.U_U13

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UGR2

/-- Pigeonhole: a vertex sequence $v_0, \ldots, v_V$ ($V + 1$ terms, values in `Fin V`) has a pair $i < j \le V$ with $v_i = v_j$. -/
theorem exists_rep {V : ℕ} (v : ℕ → Fin V) : ∃ i j, i < j ∧ j ≤ V ∧ v i = v j := by
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (V + 1) => v k) (by simp)
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hab) with h | h
  · exact ⟨a, b, h, Nat.lt_succ_iff.mp b.2, heq⟩
  · exact ⟨b, a, h, Nat.lt_succ_iff.mp a.2, heq.symm⟩

/-- An upper bound for walk weights (the form with weights at most `B`): if closed walks of length $\le V$ have weight at most $r^L$, then walks of length $L$
have weight at most $C r^L$, $C = \max(1, \max(B, 1)/r)^V$. The proof is strong induction removing one closed walk (of length $\le V$) at a repeated vertex;
once the rest has length $< V$, each weight is bounded by $\max(B, 1)$. -/
theorem walk_bound_of_le {α : Type*} {V : ℕ} (E : Fin V → α → Fin V → Prop) (wt : α → ℚ)
    (hwt : ∀ a, 0 ≤ wt a) (B : ℚ) (hB : ∀ a, wt a ≤ B) (r : ℚ) (hr : 0 < r)
    (hcyc : ∀ L v w, L ≤ V → IsClosedWalk E L v w → ∏ n ∈ Finset.range L, wt (w n) ≤ r ^ L) :
    ∀ (L : ℕ) (v : ℕ → Fin V) (w : ℕ → α), (∀ n < L, E (v n) (w n) (v (n + 1))) →
      ∏ n ∈ Finset.range L, wt (w n) ≤ (max 1 (max B 1 / r)) ^ V * r ^ L := by
  have hD0 : 0 ≤ (max 1 (max B 1 / r)) ^ V := by positivity
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro v w hw
  rcases Nat.lt_or_ge L V with hLV | hLV
  · -- The rest is short: each weight is at most $\max(B, 1)$.
    have h1 : ∏ n ∈ Finset.range L, wt (w n) ≤ (max B 1) ^ L := by
      calc ∏ n ∈ Finset.range L, wt (w n) ≤ ∏ _n ∈ Finset.range L, max B 1 :=
            Finset.prod_le_prod₀ (fun i _ => hwt _) (fun i _ => (hB _).trans (le_max_left _ _))
        _ = (max B 1) ^ L := by simp
    have h2 : (max B 1) ^ L = (max B 1 / r) ^ L * r ^ L := by
      rw [← mul_pow, div_mul_cancel₀ _ hr.ne']
    have h3 : (max B 1 / r) ^ L ≤ (max 1 (max B 1 / r)) ^ V := by
      have hb0 : 0 ≤ max B 1 / r := div_nonneg (le_max_of_le_right zero_le_one) hr.le
      calc (max B 1 / r) ^ L ≤ (max 1 (max B 1 / r)) ^ L :=
            pow_le_pow_left₀ hb0 (le_max_right _ _) L
        _ ≤ (max 1 (max B 1 / r)) ^ V := pow_le_pow_right₀ (le_max_left _ _) hLV.le
    calc ∏ n ∈ Finset.range L, wt (w n) ≤ (max B 1) ^ L := h1
      _ = (max B 1 / r) ^ L * r ^ L := h2
      _ ≤ (max 1 (max B 1 / r)) ^ V * r ^ L := mul_le_mul_of_nonneg_right h3 (by positivity)
  · -- Remove the closed walk $[i, j)$ found by pigeonhole.
    obtain ⟨i, j, hij, hjV, hvij⟩ := exists_rep v
    obtain ⟨c, rfl⟩ : ∃ c, j = i + c := ⟨j - i, by omega⟩
    have hc1 : 1 ≤ c := by omega
    obtain ⟨rest, rfl⟩ : ∃ rest, L = i + c + rest := ⟨L - (i + c), by omega⟩
    -- The walk after the removal.
    set v' : ℕ → Fin V := fun k => if k ≤ i then v k else v (k + c) with hv'
    set w' : ℕ → α := fun k => if k < i then w k else w (k + c) with hw'
    have hv'_hi : ∀ k, i ≤ k → v' k = v (k + c) := by
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hk'
      · simp only [hv', le_refl, ite_true]
        exact hvij
      · simp only [hv']
        rw [ite_eq_right (by omega)]
    have hwalk' : ∀ n < i + rest, E (v' n) (w' n) (v' (n + 1)) := by
      intro n hn
      rcases Nat.lt_or_ge n i with hni | hni
      · have e1 : v' n = v n := by simp only [hv']; rw [ite_eq_left (by omega)]
        have e2 : w' n = w n := by simp only [hw']; rw [ite_eq_left hni]
        have e3 : v' (n + 1) = v (n + 1) := by simp only [hv']; rw [ite_eq_left (by omega)]
        rw [e1, e2, e3]
        exact hw n (by omega)
      · have e1 : v' n = v (n + c) := hv'_hi n hni
        have e2 : w' n = w (n + c) := by simp only [hw']; rw [ite_eq_right (by omega)]
        have e3 : v' (n + 1) = v (n + c + 1) := by
          rw [hv'_hi (n + 1) (by omega)]
          congr 1
          omega
        rw [e1, e2, e3]
        exact hw (n + c) (by omega)
    have hih := ih (i + rest) (by omega) v' w' hwalk'
    -- The removed closed walk.
    have hcw : IsClosedWalk E c (fun k => v (i + k)) (fun k => w (i + k)) := by
      refine ⟨hc1, ?_, ?_⟩
      · simp only [Nat.add_zero]
        exact hvij.symm
      · intro k hk
        exact hw (i + k) (by omega)
    have hcyc' := hcyc c (fun k => v (i + k)) (fun k => w (i + k)) (by omega) hcw
    -- Splitting the product.
    have hsplit : ∏ n ∈ Finset.range (i + c + rest), wt (w n) =
        (∏ n ∈ Finset.range (i + rest), wt (w' n)) * ∏ k ∈ Finset.range c, wt (w (i + k)) := by
      rw [Nat.add_assoc, Finset.prod_range_add, Finset.prod_range_add (fun x => wt (w (i + x))),
        Finset.prod_range_add]
      have hA : ∏ x ∈ Finset.range i, wt (w' x) = ∏ x ∈ Finset.range i, wt (w x) := by
        apply Finset.prod_congr rfl
        intro x hx
        have hx' := Finset.mem_range.mp hx
        simp only [hw']
        rw [ite_eq_left hx']
      have hB' : ∏ x ∈ Finset.range rest, wt (w' (i + x)) = ∏ x ∈ Finset.range rest, wt (w (i + (c + x))) := by
        apply Finset.prod_congr rfl
        intro x _
        simp only [hw']
        rw [ite_eq_right (by omega)]
        congr 2
        omega
      rw [hA, hB']
      ring
    have hP0 : 0 ≤ ∏ k ∈ Finset.range c, wt (w (i + k)) := Finset.prod_nonneg (fun _ _ => hwt _)
    have hQ0 : 0 ≤ (max 1 (max B 1 / r)) ^ V * r ^ (i + rest) := by positivity
    rw [hsplit]
    calc (∏ n ∈ Finset.range (i + rest), wt (w' n)) * ∏ k ∈ Finset.range c, wt (w (i + k))
        ≤ ((max 1 (max B 1 / r)) ^ V * r ^ (i + rest)) * r ^ c := mul_le_mul hih hcyc' hP0 hQ0
      _ = (max 1 (max B 1 / r)) ^ V * r ^ (i + c + rest) := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega


variable {p K M' : ℕ}

/-- The slopes are positive. -/
theorem slope_pos (G : P2Map p K M') (s : Fin (p ^ K * M')) : 0 < G.slope s := by
  unfold P2Map.slope
  have h1 := (G.G1 s).1
  have h2 := (G.F2 s).1
  apply div_pos
  · exact_mod_cast (show 0 < (G.br s).A by omega)
  · exact_mod_cast (show 0 < (G.br s).d by omega)

/-- The symbols of the path of a positive integer are in $\Sigma_g$. -/
theorem orb_mem_sigma (G : P2Map p K M') (x : ℕ) (hx : 1 ≤ x) : orb G x ∈ SigmaSet G :=
  fun _ => ⟨x, hx, fun _ _ => rfl⟩

/-- Product over a periodic sequence: $\prod_{l < mL} f(l \bmod L) = (\prod_{l < L} f(l))^m$. -/
theorem prod_range_mul_mod {β : Type*} [CommMonoid β] (f : ℕ → β) (L m : ℕ) :
    ∏ l ∈ Finset.range (m * L), f (l % L) = (∏ l ∈ Finset.range L, f l) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

/-- If the presenting graph has a closed walk of weight $\ge 1$ (of any length $L \ge 1$), then $\gamma \ge 1$. -/
theorem one_le_gam_of_cycle (G : P2Map p K M') (V : ℕ)
    (E : Fin V → Fin (p ^ K * M') → Fin V → Prop) (hE : SigmaSet G = PathLabels V E)
    (L : ℕ) (v : ℕ → Fin V) (w : ℕ → Fin (p ^ K * M')) (hc : IsClosedWalk E L v w)
    (hw : 1 ≤ ∏ n ∈ Finset.range L, G.slope (w n)) : 1 ≤ G.gam := by
  have hL : 1 ≤ L := hc.1
  have hmem : (fun n => w (n % L)) ∈ SigmaSet G := by
    rw [hE]
    exact closedWalk_mem E L v w hc
  have hlam : ∀ m, 1 ≤ G.LamMax (m * L) := by
    intro m
    obtain ⟨x, hx, hxw⟩ := hmem (m * L)
    have h1 : G.lam x (m * L) = (∏ n ∈ Finset.range L, G.slope (w n)) ^ m := by
      rw [← prod_range_mul_mod (fun n => G.slope (w n)) L m]
      unfold P2Map.lam
      apply Finset.prod_congr rfl
      intro l hl
      exact congrArg G.slope (hxw l (Finset.mem_range.mp hl))
    calc (1 : ℚ) ≤ (∏ n ∈ Finset.range L, G.slope (w n)) ^ m := one_le_pow₀ hw
      _ = G.lam x (m * L) := h1.symm
      _ ≤ G.LamMax (m * L) := (G.lamMax_spec (m * L)).1 x hx
  rw [UU2.gam_eq]
  apply le_csInf (UU2.gset_nonempty G)
  rintro _ ⟨L', hL', rfl⟩
  have hL'1 : 1 ≤ L' := hL'
  have hsub : G.LamMax (L' * L) ≤ G.LamMax L' ^ L := UU2.lamMax_mul_le G L' L
  have hge : 1 ≤ G.LamMax L' := by
    by_contra hlt
    push Not at hlt
    have h3 := pow_lt_one₀ (G.lamMax_pos L').le hlt (show L ≠ 0 by omega)
    linarith [hlam L']
  have hR : (1 : ℝ) ≤ ((G.LamMax L' : ℚ) : ℝ) := by exact_mod_cast hge
  exact Real.one_le_rpow hR (by positivity)

/-- If all closed walks of length $\le V$ have weight less than 1, then for some rational $0 < r < 1$ they are all at most $r^L$
(the weights take finitely many values; with the maximum $q$ (raised to $\ge 1/2$), $r = 1 - (1-q)/(V+1)$, and $r^V \ge q$ by Bernoulli). -/
theorem cyc_unif (G : P2Map p K M') (V : ℕ) (E : Fin V → Fin (p ^ K * M') → Fin V → Prop)
    (h : ∀ L v w, L ≤ V → IsClosedWalk E L v w → ∏ n ∈ Finset.range L, G.slope (w n) < 1) :
    ∃ r : ℚ, 0 < r ∧ r < 1 ∧ ∀ L v w, L ≤ V → IsClosedWalk E L v w →
      ∏ n ∈ Finset.range L, G.slope (w n) ≤ r ^ L := by
  set S0 : Set ℚ := {π | ∃ (L : ℕ) (v : ℕ → Fin V) (w : ℕ → Fin (p ^ K * M')), L ≤ V ∧ IsClosedWalk E L v w ∧
    π = ∏ n ∈ Finset.range L, G.slope (w n)} with hS0
  set S : Set ℚ := insert (1 / 2) S0 with hS
  have hfin : S.Finite := by
    apply Set.Finite.insert
    apply (Set.finite_range (fun x : (Σ L : Fin (V + 1), (Fin L → Fin (p ^ K * M'))) =>
      ∏ i : Fin x.1, G.slope (x.2 i))).subset
    rintro _ ⟨L, v, w, hLV, -, rfl⟩
    refine ⟨⟨⟨L, Nat.lt_succ_of_le hLV⟩, fun i => w i⟩, ?_⟩
    exact (Finset.prod_range (fun n => G.slope (w n))).symm
  obtain ⟨q, hqS, hqmax⟩ := Set.exists_max_image S id hfin ⟨1 / 2, Set.mem_insert _ _⟩
  have hq1 : q < 1 := by
    rcases hqS with hq | ⟨L, v, w, hLV, hc, hq⟩
    · rw [hq]; norm_num
    · rw [hq]; exact h L v w hLV hc
  have hqh : 1 / 2 ≤ q := hqmax (1 / 2) (Set.mem_insert _ _)
  have hV1 : (1 : ℚ) ≤ (V : ℚ) + 1 := by have : (0 : ℚ) ≤ V := Nat.cast_nonneg V; linarith
  set t : ℚ := (1 - q) / ((V : ℚ) + 1) with ht
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t ≤ 1 - q := div_le_self (by linarith) hV1
  have hVt : (V : ℚ) * t ≤ 1 - q := by
    rw [ht, mul_div_assoc', div_le_iff₀ (by linarith)]
    have : (0 : ℚ) ≤ V := Nat.cast_nonneg V
    nlinarith
  refine ⟨1 - t, by linarith, by linarith, ?_⟩
  intro L v w hLV hc
  have hπ : ∏ n ∈ Finset.range L, G.slope (w n) ≤ q :=
    hqmax _ (Set.mem_insert_of_mem _ ⟨L, v, w, hLV, hc, rfl⟩)
  have hbern : 1 + (V : ℚ) * (-t) ≤ (1 + -t) ^ V := one_add_mul_le_pow (by linarith) V
  have hqV : q ≤ (1 - t) ^ V := by
    have e : (1 : ℚ) + -t = 1 - t := by ring
    rw [e] at hbern
    linarith
  calc ∏ n ∈ Finset.range L, G.slope (w n) ≤ q := hπ
    _ ≤ (1 - t) ^ V := hqV
    _ ≤ (1 - t) ^ L := pow_le_pow_of_le_one (by linarith) (by linarith) hLV

/-- If all closed walks of length $\le V$ have weight less than 1, then $\gamma < 1$. -/
theorem gam_lt_one_of_cycles (G : P2Map p K M') (V : ℕ)
    (E : Fin V → Fin (p ^ K * M') → Fin V → Prop) (hE : SigmaSet G = PathLabels V E)
    (h : ∀ L v w, L ≤ V → IsClosedWalk E L v w → ∏ n ∈ Finset.range L, G.slope (w n) < 1) :
    G.gam < 1 := by
  obtain ⟨r, hr0, hr1, hcyc⟩ := cyc_unif G V E h
  obtain ⟨B, hB⟩ := (Set.finite_range G.slope).bddAbove
  have hwb := walk_bound_of_le E G.slope (fun a => (slope_pos G a).le) B (fun a => hB ⟨a, rfl⟩) r hr0 hcyc
  set C : ℚ := (max 1 (max B 1 / r)) ^ V with hC
  have hC0 : 0 < C := by positivity
  have hlam : ∀ L, G.LamMax L ≤ C * r ^ L := by
    intro L
    obtain ⟨x, hx, -, hxL⟩ := (G.lamMax_spec L).2
    have hmem : orb G x ∈ PathLabels V E := hE ▸ orb_mem_sigma G x hx
    obtain ⟨v, hv⟩ := hmem
    rw [← hxL]
    exact hwb L v (orb G x) (fun n _ => hv n)
  rw [G.gam_lt_one_iff]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℚ) < 1 / C by positivity) hr1
  refine ⟨n + 1, by omega, ?_⟩
  calc G.LamMax (n + 1) ≤ C * r ^ (n + 1) := hlam _
    _ ≤ C * r ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le (by omega)) hC0.le
    _ < C * (1 / C) := mul_lt_mul_of_pos_left hn hC0
    _ = 1 := by field_simp

end UGR2

/-- With a presenting graph, $\gamma < 1$ ⇔ all closed walks of length $1..V$ have weight less than 1. -/
theorem gam_lt_one_iff_cycles {p K M' : ℕ} (G : P2Map p K M') (V : ℕ)
    (E : Fin V → Fin (p ^ K * M') → Fin V → Prop) (hE : SigmaSet G = PathLabels V E) :
    G.gam < 1 ↔ ∀ L v w, L ≤ V → IsClosedWalk E L v w → ∏ n ∈ Finset.range L, G.slope (w n) < 1 := by
  constructor
  · intro hg L v w _ hc
    by_contra hge
    push Not at hge
    have := UGR2.one_le_gam_of_cycle G V E hE L v w hc hge
    linarith
  · exact UGR2.gam_lt_one_of_cycles G V E hE

/-- Part 3 of the upstream result: with a presenting graph, if $\gamma \ge 1$, there is a closed walk of weight $\ge 1$. -/
theorem heavy_cycle {p K M' : ℕ} (G : P2Map p K M') (V : ℕ)
    (E : Fin V → Fin (p ^ K * M') → Fin V → Prop) (hE : SigmaSet G = PathLabels V E) (hg : 1 ≤ G.gam) :
    ∃ L v w, L ≤ V ∧ IsClosedWalk E L v w ∧ 1 ≤ ∏ n ∈ Finset.range L, G.slope (w n) := by
  by_contra hno
  push Not at hno
  have := UGR2.gam_lt_one_of_cycles G V E hE (fun L v w hLV hc => hno L v w hLV hc)
  linarith

end Collatz.Buchi.R3.R5E
