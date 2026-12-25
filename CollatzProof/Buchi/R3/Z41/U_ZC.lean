/-
Implementation of the module `U_ZC` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family).

Source: the second half of (3) and (4) of theorem `Z41.z41C` in the written proof,
and the last step of theorem `Z41.z41B` ($\mu' \ge (1-\delta)\Pr$).
* `inf_of_appears`: the walk $p_i := s_{i \bmod \ell}$ (of length $\ell$, all odd, with $2^\ell < 3^\ell$). Every vertex of the cycle
  returns to $s_0$ around the cycle, and by $E'_Z$ every vertex can reach $s_0$. The branching is given by the two elements of the pair of $s_0$ (`pairEl_ne`).
* `mu_ge`: double counting. For good $\theta$, the two elements (distinct and odd) of the pairs of $D \cap \mathrm{odd}$ satisfy $E_z$
  (`ez_of_uniqueHSink`), so at least $2\lvert D \cap \mathrm{odd}\rvert \ge (1-\delta)N$ odd $z$ satisfy $E_z$.
* `z41C_core`: if $\neg$`GINFSink`, then $Y^{\mathrm{bad}}_L = Y_L$, so $Y_L \le E/2$ or $Y^{\mathrm{bad}}_L \ge E/2$.
  Chebyshev (`prθ_cheb`, `cycY_sq`) and Markov (`prθ_markov`, `cycY_bad`) give the upper bound
  $4(E + C/N)/E^2 + 2H_L(1-\mu')/E \to 4/H_L$. $L$ is chosen with $H_L > 8/b$ ($H_L \to \infty$).
-/
import CollatzProof.Buchi.R3.Z41.Statements
import CollatzProof.Buchi.R3.Z41.U_PROB
import CollatzProof.Buchi.R3.Z41.U_PAIR
import CollatzProof.Buchi.R3.Z41.U_CYCa
import CollatzProof.Buchi.R3.Z41.U_CYCb
import CollatzProof.Buchi.R3.Z41.U_ZB

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

namespace UZC

/-- `Fin (2e)` has exactly $e$ odd elements. -/
theorem card_odd_fin (e : ℕ) :
    (Finset.univ.filter fun t : Fin (2 * e) => (t : ℕ) % 2 = 1).card = e := by
  have hset : (Finset.univ.filter fun t : Fin (2 * e) => (t : ℕ) % 2 = 1) =
      (Finset.univ : Finset (Fin e)).image
        (fun i : Fin e => (⟨2 * (i : ℕ) + 1, by have := i.isLt; omega⟩ : Fin (2 * e))) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have ht := t.isLt
      refine ⟨⟨(t : ℕ) / 2, by omega⟩, ?_⟩
      apply Fin.ext
      simp only
      omega
    · rintro ⟨i, rfl⟩
      simp only
      omega
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro i j h
    simp only [Fin.mk.injEq] at h
    apply Fin.ext
    omega

/-- The form with the size passed as an equation. -/
theorem card_odd_fin' (N e : ℕ) (h : N = 2 * e) :
    (Finset.univ.filter fun t : Fin N => (t : ℕ) % 2 = 1).card = e := by
  subst h
  exact card_odd_fin e

/-- The map to the elements of pairs, $(t, b) \mapsto$ `pairEl d t b`, is injective. -/
theorem pairEl_injective (d : ℕ) :
    Function.Injective (fun x : Fin (2 ^ (d + 1)) × Bool => pairEl d x.1 x.2) := by
  intro x y h
  obtain ⟨t, b⟩ := x
  obtain ⟨t', b'⟩ := y
  have hv : (t : ℕ) + (if b then 2 ^ (d + 1) else 0) = (t' : ℕ) + (if b' then 2 ^ (d + 1) else 0) :=
    congrArg Fin.val h
  have ht := t.isLt
  have ht' := t'.isLt
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hv
  · exact Prod.ext (Fin.ext hv) rfl
  · omega
  · omega
  · exact Prod.ext (Fin.ext (show (t : ℕ) = t' by omega)) rfl

/-- The elements of an odd pair are odd. -/
theorem pairEl_odd (d : ℕ) (t : Fin (2 ^ (d + 1))) (b : Bool) (ht : (t : ℕ) % 2 = 1) :
    (pairEl d t b : ℕ) % 2 = 1 := by
  show ((t : ℕ) + (if b then 2 ^ (d + 1) else 0)) % 2 = 1
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  · exact ht
  · omega

/-- Double counting: if for each $\theta$ with $G(\theta)$ at least $c$ elements $z \in O$ satisfy $E_z(\theta)$, then
$c \Pr(G) \le \sum_{z \in O}\Pr(E_z)$ (the hypothesis is in the form of a subset $T$, to avoid a mismatch of instance arguments). -/
theorem double_count (d : ℕ) {α : Type} (O : Finset α) (E : α → Om d → Prop) (G : Om d → Prop) (c : ℝ)
    (h : ∀ θ, G θ → ∃ T : Finset α, T ⊆ O ∧ (∀ z ∈ T, E z θ) ∧ c ≤ (T.card : ℝ)) :
    c * prθ d G ≤ ∑ z ∈ O, prθ d (E z) := by
  have hO : (0 : ℝ) < (Fintype.card (Om d) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h' : ∀ θ, G θ → c ≤ ((O.filter fun z => E z θ).card : ℝ) := by
    intro θ hθ
    obtain ⟨T, hTO, hTE, hc⟩ := h θ hθ
    refine le_trans hc (Nat.cast_le.2 (Finset.card_le_card ?_))
    intro z hz
    exact Finset.mem_filter.2 ⟨hTO hz, hTE z hz⟩
  unfold prθ
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hO.le)
  simp only [Finset.natCast_card_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro θ _
  by_cases hG : G θ
  · simp only [hG, ↓reduceIte, mul_one]
    have := h' θ hG
    rwa [Finset.natCast_card_filter] at this
  · simp only [hG, ↓reduceIte, mul_zero]
    exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

/-- Properties of the walk $p_i := s_{i \bmod \ell}$ around the cycle. -/
theorem cycle_walk (d ℓ : ℕ) (θ : Om d) (s : Fin ℓ → Fin (2 ^ (d + 2))) (hℓ : 0 < ℓ)
    (ha : Appears d ℓ θ s) :
    (∀ j : ℕ, GEdge d θ (s ⟨j % ℓ, Nat.mod_lt _ hℓ⟩) (s ⟨(j + 1) % ℓ, Nat.mod_lt _ hℓ⟩)) ∧
    ∀ i : Fin ℓ, Relation.ReflTransGen (GEdge d θ) (s i) (s ⟨0 % ℓ, Nat.mod_lt _ hℓ⟩) := by
  have hstep : ∀ j : ℕ, GEdge d θ (s ⟨j % ℓ, Nat.mod_lt _ hℓ⟩) (s ⟨(j + 1) % ℓ, Nat.mod_lt _ hℓ⟩) := by
    intro j
    have h1 := ha ⟨j % ℓ, Nat.mod_lt _ hℓ⟩
    have h2 : (⟨(j + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ⟨((j % ℓ : ℕ) + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := by
      apply Fin.ext
      simp only
      rw [Nat.add_mod j 1 ℓ, Nat.add_mod (j % ℓ) 1 ℓ, Nat.mod_mod]
    rw [h2]
    exact h1
  have hreach : ∀ j k : ℕ, Relation.ReflTransGen (GEdge d θ) (s ⟨j % ℓ, Nat.mod_lt _ hℓ⟩)
      (s ⟨(j + k) % ℓ, Nat.mod_lt _ hℓ⟩) := by
    intro j k
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      have := hstep (j + k)
      rw [← add_assoc]
      exact ih.tail this
  refine ⟨hstep, fun i => ?_⟩
  have hi := i.isLt
  have := hreach i (ℓ - i)
  have e1 : (⟨(i : ℕ) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt hi
  have e2 : (⟨((i : ℕ) + (ℓ - i)) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ⟨0 % ℓ, Nat.mod_lt _ hℓ⟩ := by
    apply Fin.ext
    simp only
    rw [show (i : ℕ) + (ℓ - i) = ℓ by omega, Nat.mod_self, Nat.zero_mod]
  rw [e1, e2] at this
  exact this

/-- $H_{L+1} = H_L + 1/(L+1)$. -/
theorem harm_succ (L : ℕ) : harm (L + 1) = harm L + 1 / ((L : ℝ) + 1) := by
  unfold harm
  rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, Nat.cast_one]

/-- $\ln(L+1) \le H_L$ (summing $\ln((L+2)/(L+1)) \le 1/(L+1)$). -/
theorem log_le_harm (L : ℕ) : Real.log ((L : ℝ) + 1) ≤ harm L := by
  induction L with
  | zero =>
    rw [harm, Finset.Icc_eq_empty (by norm_num)]
    simp
  | succ L ih =>
    rw [harm_succ]
    have h1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) + 1 := by positivity
    have hlog : Real.log (((L + 1 : ℕ) : ℝ) + 1) - Real.log ((L : ℝ) + 1) ≤ 1 / ((L : ℝ) + 1) := by
      rw [← Real.log_div h2.ne' h1.ne']
      refine le_trans (Real.log_le_sub_one_of_pos (div_pos h2 h1)) (le_of_eq ?_)
      rw [div_sub_one h1.ne']
      congr 1
      push_cast
      ring
    linarith

/-- $H_L$ is not bounded above. -/
theorem harm_unbounded (B : ℝ) : ∃ L : ℕ, B < harm L := by
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.exp B)
  refine ⟨L, lt_of_lt_of_le ?_ (log_le_harm L)⟩
  calc B = Real.log (Real.exp B) := (Real.log_exp B).symm
    _ < Real.log ((L : ℝ) + 1) := Real.log_lt_log (Real.exp_pos B) (by linarith)

end UZC

open UZC

/-- **The second half of (3) of theorem `Z41.z41C`**: if an appearing cycle $Z$ satisfies $E'_Z$, there is an INF sink (the sink is the component of $Z$, and a vertex of $\Gamma$
has two distinct successors). -/
theorem inf_of_appears (d ℓ : ℕ) (θ : Om d) (s : Fin ℓ → Fin (2 ^ (d + 2))) (hs : s ∈ cycSeqs d ℓ)
    (ha : Appears d ℓ θ s) (he : EZ' d ℓ θ s) : GINFSink d θ := by
  have hℓ : 0 < ℓ := by
    obtain ⟨i, -⟩ := he 0
    exact i.pos
  have hodd : ∀ i, (s i : ℕ) % 2 = 1 := (Finset.mem_filter.1 hs).2.2
  obtain ⟨hstep, hto0⟩ := cycle_walk d ℓ θ s hℓ ha
  have hall : ∀ v, Relation.ReflTransGen (GEdge d θ) v (s ⟨0 % ℓ, Nat.mod_lt _ hℓ⟩) := by
    intro v
    obtain ⟨i, hi⟩ := he v
    exact hi.trans (hto0 i)
  have hcard : ((Finset.range ℓ).filter fun i => ((s ⟨i % ℓ, Nat.mod_lt _ hℓ⟩ : Fin (2 ^ (d + 2))) : ℕ) % 2 = 1).card
      = ℓ := by
    rw [Finset.filter_true_of_mem (fun i _ => hodd _), Finset.card_range]
  refine ⟨ℓ, fun i => s ⟨i % ℓ, Nat.mod_lt _ hℓ⟩, hℓ, ?_, fun i _ => hstep i, ?_, ?_, ?_⟩
  · show s ⟨ℓ % ℓ, Nat.mod_lt _ hℓ⟩ = s ⟨0 % ℓ, Nat.mod_lt _ hℓ⟩
    congr 1
    apply Fin.ext
    simp only [Nat.mod_self, Nat.zero_mod]
  · show 2 ^ ℓ < 3 ^ ((Finset.range ℓ).filter fun i =>
      ((s ⟨i % ℓ, Nat.mod_lt _ hℓ⟩ : Fin (2 ^ (d + 2))) : ℕ) % 2 = 1).card
    rw [hcard]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  · intro u t _ _ _
    exact hall t
  · refine ⟨s ⟨0 % ℓ, Nat.mod_lt _ hℓ⟩, pairEl d (gS d θ (s ⟨0 % ℓ, Nat.mod_lt _ hℓ⟩)) false,
      pairEl d (gS d θ (s ⟨0 % ℓ, Nat.mod_lt _ hℓ⟩)) true, Relation.ReflTransGen.refl,
      pairEl_ne d _, (gEdge_iff_pairEl d θ _ _).2 ⟨false, rfl⟩, (gEdge_iff_pairEl d θ _ _).2 ⟨true, rfl⟩,
      hall _, hall _⟩

namespace UZC

/-- If $\neg$`GINFSink`, then $Y^{\mathrm{bad}}_L = Y_L$. -/
theorem ybad_eq (d L : ℕ) (θ : Om d) (h : ¬ GINFSink d θ) : Ybad d L θ = Ycyc d L θ := by
  unfold Ybad Ycyc
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [Finset.filter_congr (p := fun s => Appears d ℓ θ s ∧ ¬ EZ' d ℓ θ s) (q := fun s => Appears d ℓ θ s) (fun s hs => ⟨fun h' => h'.1,
    fun ha => ⟨ha, fun he => h (inf_of_appears d ℓ θ s hs ha he)⟩⟩)]

end UZC

/-- "$\mu' \ge (1-\delta)\Pr$" of theorem `Z41.z41B`. -/
theorem mu_ge (d : ℕ) (δ : ℝ) (hδ : δ ≤ 1) :
    (1 - δ) * prθ d (fun θ => UniqueHSinkLarge d θ δ) ≤ muP d := by
  -- The hypothesis $\delta \le 1$ is not used (the double-counting inequality holds even if $1 - \delta < 0$).
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
  unfold muP
  rw [le_div_iff₀ h2]
  have hdc := double_count d (Finset.univ.filter (fun z : Fin (2 ^ (d + 2)) => (z : ℕ) % 2 = 1))
    (fun z θ => ∀ v, Relation.ReflTransGen (GEdge d θ) v z) (fun θ => UniqueHSinkLarge d θ δ)
    ((1 - δ) * (2 : ℝ) ^ (d + 1)) (fun θ hθ => by
      obtain ⟨D, hD, hu, hlarge⟩ := hθ
      refine ⟨((D ∩ oddH d) ×ˢ (Finset.univ : Finset Bool)).image
          (fun x : Fin (2 ^ (d + 1)) × Bool => pairEl d x.1 x.2), ?_, ?_, ?_⟩
      · intro z hz
        obtain ⟨⟨t, b⟩, htb, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨ht, -⟩ := Finset.mem_product.1 htb
        have htodd : (t : ℕ) % 2 = 1 := (Finset.mem_filter.1 (Finset.mem_inter.1 ht).2).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, pairEl_odd d t b htodd⟩
      · intro z hz
        obtain ⟨⟨t, b⟩, htb, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨ht, -⟩ := Finset.mem_product.1 htb
        exact fun v => ez_of_uniqueHSink d θ D hD hu t (Finset.mem_inter.1 ht).1 b v
      · rw [Finset.card_image_of_injective _ (pairEl_injective d), Finset.card_product,
          Finset.card_univ, Fintype.card_bool, pow_succ]
        push_cast
        nlinarith)
  calc (1 - δ) * prθ d (fun θ => UniqueHSinkLarge d θ δ) * (2 : ℝ) ^ (d + 1)
      = (1 - δ) * (2 : ℝ) ^ (d + 1) * prθ d (fun θ => UniqueHSinkLarge d θ δ) := by ring
    _ ≤ _ := hdc

/-- $\mu' \le 1$. -/
theorem muP_le_one (d : ℕ) : muP d ≤ 1 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
  unfold muP
  rw [div_le_one h2]
  have hcard : (Finset.univ.filter (fun z : Fin (2 ^ (d + 2)) => (z : ℕ) % 2 = 1)).card = 2 ^ (d + 1) :=
    card_odd_fin' (2 ^ (d + 2)) (2 ^ (d + 1)) (by ring)
  calc ∑ z ∈ Finset.univ.filter (fun z : Fin (2 ^ (d + 2)) => (z : ℕ) % 2 = 1),
        prθ d (fun θ => ∀ v, Relation.ReflTransGen (GEdge d θ) v z)
      ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin (2 ^ (d + 2)) => (z : ℕ) % 2 = 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun z _ => prθ_le_one d _)
    _ = (2 : ℝ) ^ (d + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
        push_cast
        ring

/-- **The model side of "in particular $\mu' \to 1$" of theorem `Z41.z41B`**. -/
theorem muP_tendsto : Tendsto muP atTop (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => Eventually.of_forall (fun d => lt_of_le_of_lt (muP_le_one d) hb)⟩
  -- $a < 1$: $\delta := \min((1-a)/2, 1/2)$
  set δ : ℝ := min ((1 - a) / 2) (1 / 2) with hδdef
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδle : δ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hlt : a < (1 - δ) * 1 := by
    have := min_le_left ((1 - a) / 2) (1 / 2)
    linarith
  have hlim := (z41B_core δ hδpos).const_mul (1 - δ)
  filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with d hd
  exact lt_of_lt_of_le hd (mu_ge d δ hδle)

/-- **The model side of theorem `Z41.z41C`** (`z41C_core_stmt`; the summary of (4): the upper limit is at most $4/H_L$, and $H_L \to \infty$). -/
theorem z41C_core : z41C_core_stmt := by
  unfold z41C_core_stmt
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall (fun d => lt_of_lt_of_le ha (prθ_nonneg d _)), ?_⟩
  intro b hb
  obtain ⟨L, hL⟩ := harm_unbounded (8 / b)
  have hHpos : 0 < harm L := lt_trans (by positivity) hL
  obtain ⟨C, hC⟩ := cycY_sq L
  have hElim : Tendsto (fun d => Eθ d (Ycyc d L)) atTop (𝓝 (harm L)) := cycY_mean_tendsto L
  have hNlim : Tendsto (fun d : ℕ => C / (2 : ℝ) ^ (d + 1)) atTop (𝓝 0) := by
    have h : Tendsto (fun d : ℕ => (2 : ℝ) ^ (d + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop h
  have hBlim : Tendsto (fun d => 4 * (Eθ d (Ycyc d L) + C / (2 : ℝ) ^ (d + 1)) / Eθ d (Ycyc d L) ^ 2 +
      2 * harm L * (1 - muP d) / Eθ d (Ycyc d L)) atTop
      (𝓝 (4 * (harm L + 0) / harm L ^ 2 + 2 * harm L * (1 - 1) / harm L)) := by
    apply Tendsto.add
    · exact (tendsto_const_nhds.mul (hElim.add hNlim)).div (hElim.pow 2) (by positivity)
    · exact (tendsto_const_nhds.mul (tendsto_const_nhds.sub muP_tendsto)).div hElim hHpos.ne'
  have hval : 4 * (harm L + 0) / harm L ^ 2 + 2 * harm L * (1 - 1) / harm L < b := by
    have heq : 4 * (harm L + 0) / harm L ^ 2 + 2 * harm L * (1 - 1) / harm L = 4 / harm L := by
      field_simp
      ring
    rw [heq, div_lt_iff₀ hHpos]
    have := (div_lt_iff₀ hb).1 hL
    linarith
  filter_upwards [hBlim.eventually (gt_mem_nhds hval), hElim.eventually (lt_mem_nhds hHpos)]
    with d hBd hEd
  have hE2 : (0 : ℝ) < Eθ d (Ycyc d L) ^ 2 := by positivity
  refine lt_of_le_of_lt ?_ hBd
  calc prθ d (fun θ => ¬ GINFSink d θ)
      ≤ prθ d (fun θ => Ycyc d L θ ≤ Eθ d (Ycyc d L) / 2 ∨ Eθ d (Ycyc d L) / 2 ≤ Ybad d L θ) := by
        apply prθ_mono
        intro θ hθ
        have hYeq := ybad_eq d L θ hθ
        by_cases hY : Ycyc d L θ ≤ Eθ d (Ycyc d L) / 2
        · exact Or.inl hY
        · right
          rw [hYeq]
          exact (not_le.1 hY).le
    _ ≤ prθ d (fun θ => Ycyc d L θ ≤ Eθ d (Ycyc d L) / 2) +
          prθ d (fun θ => Eθ d (Ycyc d L) / 2 ≤ Ybad d L θ) := prθ_or_le d _ _
    _ ≤ 4 * (Eθ d (fun θ => Ycyc d L θ ^ 2) - Eθ d (Ycyc d L) ^ 2) / Eθ d (Ycyc d L) ^ 2 +
          Eθ d (Ybad d L) / (Eθ d (Ycyc d L) / 2) :=
        add_le_add (prθ_cheb d _ hEd) (prθ_markov d _ (fun θ => (ybad_le d L θ).1) _ (half_pos hEd))
    _ ≤ 4 * (Eθ d (Ycyc d L) + C / (2 : ℝ) ^ (d + 1)) / Eθ d (Ycyc d L) ^ 2 +
          2 * harm L * (1 - muP d) / Eθ d (Ycyc d L) := by
        apply add_le_add
        · apply div_le_div_of_nonneg_right _ hE2.le
          have := hC d
          linarith
        · have h1 : Eθ d (Ybad d L) / (Eθ d (Ycyc d L) / 2) ≤
              harm L * (1 - muP d) / (Eθ d (Ycyc d L) / 2) :=
            div_le_div_of_nonneg_right (cycY_bad d L) (half_pos hEd).le
          have h2 : harm L * (1 - muP d) / (Eθ d (Ycyc d L) / 2) =
              2 * harm L * (1 - muP d) / Eθ d (Ycyc d L) := by
            field_simp
          rw [h2] at h1
          exact h1

end Collatz.Buchi.R3.Z41
