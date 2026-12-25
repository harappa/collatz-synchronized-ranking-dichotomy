/-
The module `U_GR1` of `R3/R5E`.
Of its two main declarations:

* `closedWalk_mem`: proved.
* `walk_bound`: **the type without `[Finite α]` is false** (when the label type `α` is infinite and the weight `wt` is unbounded),
  so `[Finite α]` was added, and `walk_bound` with it is at the end of this file. Besides it, the namespace `UGR1` contains
  - `UGR1.walk_bound_type_false`: the negation of the type without `[Finite α]` (counterexample: `α = ℕ`, 2 vertices, the only edges `0 → 1` with any natural
    number as label, `wt a = a`, `r = 1`; there is no closed walk, so the hypothesis holds vacuously, but the weights of walks of length 1 are unbounded).
  - `UGR1.walk_bound_fin`: the proof of the corrected type (only `[Finite α]` added; otherwise identical character for character).
  - `UGR1.walk_bound_of_le`: the form with the hypothesis that the weights are at most `B` (with the constant $C = \max(1, \max(B, 1)/r)^V$ explicit).
  The downstream uses (`U_GR2.lean`, `U_POLY2.lean`) all have `α = Fin (p ^ K * M')` (finite), so the corrected type is expected to suffice.
-/
import CollatzProof.Buchi.R3.R5E.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

/-- The periodic label sequence of a closed walk is the label of a path. -/
theorem closedWalk_mem {α : Type*} {V : ℕ} (E : Fin V → α → Fin V → Prop) (L : ℕ) (v : ℕ → Fin V) (w : ℕ → α)
    (h : IsClosedWalk E L v w) : (fun n => w (n % L)) ∈ PathLabels V E := by
  obtain ⟨hL, hv, hE⟩ := h
  refine ⟨fun n => v (n % L), fun n => ?_⟩
  show E (v (n % L)) (w (n % L)) (v ((n + 1) % L))
  have hlt : n % L < L := Nat.mod_lt n (by omega)
  have key := hE (n % L) hlt
  have hn : n + 1 = (n % L + 1) + L * (n / L) := by
    have := Nat.mod_add_div n L
    omega
  have hmod : (n + 1) % L = (n % L + 1) % L := by
    rw [hn, Nat.add_mul_mod_self_left]
  rcases Nat.lt_or_ge (n % L + 1) L with h1 | h1
  · rw [hmod, Nat.mod_eq_of_lt h1]
    exact key
  · have h2 : n % L + 1 = L := by omega
    have h3 : v (n % L + 1) = v 0 := by rw [h2, hv]
    rw [hmod, h2, Nat.mod_self, ← h3]
    exact key

namespace UGR1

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

/-- **The corrected type** (only `[Finite α]` added to the type of `walk_bound`). -/
theorem walk_bound_fin {α : Type*} [Finite α] {V : ℕ} (E : Fin V → α → Fin V → Prop) (wt : α → ℚ)
    (hwt : ∀ a, 0 ≤ wt a) (r : ℚ) (hr : 0 < r)
    (hcyc : ∀ L v w, L ≤ V → IsClosedWalk E L v w → ∏ n ∈ Finset.range L, wt (w n) ≤ r ^ L) :
    ∃ C : ℚ, ∀ (L : ℕ) (v : ℕ → Fin V) (w : ℕ → α), (∀ n < L, E (v n) (w n) (v (n + 1))) →
      ∏ n ∈ Finset.range L, wt (w n) ≤ C * r ^ L := by
  obtain ⟨B, hB⟩ := (Set.finite_range wt).bddAbove
  exact ⟨_, walk_bound_of_le E wt hwt B (fun a => hB ⟨a, rfl⟩) r hr hcyc⟩

/-- **The type of `walk_bound` without `[Finite α]` is false** (the negation for `α` in universe 0; the universe-polymorphic type contains this as a special
case). Counterexample: `α = ℕ`, `V = 2`, the only edges `0 →(a) 1` (for every `a`), `wt a = a`, `r = 1`. There is no closed walk (edges go only from `0`
to `1`, and no edge leaves `1`), so `hcyc` holds vacuously. On the other hand, the walk `0 →(n) 1` of length 1 has weight `n`,
and for every `C` one can take `n > C`. -/
theorem walk_bound_type_false :
    ¬ ∀ (α : Type) (V : ℕ) (E : Fin V → α → Fin V → Prop) (wt : α → ℚ) (_hwt : ∀ a, 0 ≤ wt a)
      (r : ℚ) (_hr : 0 < r)
      (_hcyc : ∀ L v w, L ≤ V → IsClosedWalk E L v w → ∏ n ∈ Finset.range L, wt (w n) ≤ r ^ L),
      ∃ C : ℚ, ∀ (L : ℕ) (v : ℕ → Fin V) (w : ℕ → α), (∀ n < L, E (v n) (w n) (v (n + 1))) →
        ∏ n ∈ Finset.range L, wt (w n) ≤ C * r ^ L := by
  intro h
  obtain ⟨C, hC⟩ := h ℕ 2 (fun u _ u' => u = 0 ∧ u' = 1) (fun a => (a : ℚ))
    (fun a => Nat.cast_nonneg a) 1 one_pos (by
      rintro L v w - ⟨hL, hv, hE⟩
      exfalso
      obtain ⟨_, h1⟩ := hE 0 (by omega)
      rcases Nat.lt_or_ge L 2 with hl | hl
      · have hL1 : L = 1 := by omega
        subst hL1
        obtain ⟨h0, _⟩ := hE 0 (by omega)
        rw [h1, h0] at hv
        exact absurd hv (by decide)
      · obtain ⟨h0', _⟩ := hE 1 (by omega)
        rw [h1] at h0'
        exact absurd h0' (by decide))
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hw := hC 1 (fun k => if k = 0 then 0 else 1) (fun _ => n) (by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp)
  simp at hw
  linarith

end UGR1

/-- An upper bound for walk weights (the type without `[Finite α]` is false (`UGR1.walk_bound_type_false`),
so `[Finite α]` is included. The proof is `UGR1.walk_bound_fin`). -/
theorem walk_bound {α : Type*} [Finite α] {V : ℕ} (E : Fin V → α → Fin V → Prop) (wt : α → ℚ) (hwt : ∀ a, 0 ≤ wt a)
    (r : ℚ) (hr : 0 < r)
    (hcyc : ∀ L v w, L ≤ V → IsClosedWalk E L v w → ∏ n ∈ Finset.range L, wt (w n) ≤ r ^ L) :
    ∃ C : ℚ, ∀ (L : ℕ) (v : ℕ → Fin V) (w : ℕ → α), (∀ n < L, E (v n) (w n) (v (n + 1))) →
      ∏ n ∈ Finset.range L, wt (w n) ≤ C * r ^ L :=
  UGR1.walk_bound_fin E wt hwt r hr hcyc

end Collatz.Buchi.R3.R5E
