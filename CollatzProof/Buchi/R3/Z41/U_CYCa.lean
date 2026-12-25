/-
Implementation of the module `U_CYCa` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family).
Source: (1) and (3) of theorem `Z41.z41C` in the written proof.
-/
import CollatzProof.Buchi.R3.Z41.Statements
import CollatzProof.Buchi.R3.Z41.U_PROB
import CollatzProof.Buchi.R3.Z41.U_PAIR

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

/-- Sequences of length $\ell$ of distinct odd vertices. -/
def cycSeqs (d ℓ : ℕ) : Finset (Fin ℓ → Fin (2 ^ (d + 2))) :=
  Finset.univ.filter fun s => Function.Injective s ∧ ∀ i, (s i : ℕ) % 2 = 1

/-- The sequence $s$ appears as a cycle: $s_i \to s_{i+1}$ (indices modulo $\ell$). -/
def Appears (d ℓ : ℕ) (θ : Om d) (s : Fin ℓ → Fin (2 ^ (d + 2))) : Prop :=
  ∀ i : Fin ℓ, GEdge d θ (s i) (s ⟨((i : ℕ) + 1) % ℓ, Nat.mod_lt _ (Fin.pos i)⟩)

/-- The $E'_Z$ of the written proof: from every vertex some vertex of the cycle can be reached. -/
def EZ' (d ℓ : ℕ) (θ : Om d) (s : Fin ℓ → Fin (2 ^ (d + 2))) : Prop :=
  ∀ v, ∃ i : Fin ℓ, Relation.ReflTransGen (GEdge d θ) v (s i)

/-- The $Y_L$ of the written proof: the number of odd simple cycles of length $\le L$ (sequences divided by $\ell$). -/
noncomputable def Ycyc (d L : ℕ) (θ : Om d) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 L, (((cycSeqs d ℓ).filter fun s => Appears d ℓ θ s).card : ℝ) / ℓ

/-- The number of appearing cycles that are not $E'_Z$. -/
noncomputable def Ybad (d L : ℕ) (θ : Om d) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 L, (((cycSeqs d ℓ).filter fun s => Appears d ℓ θ s ∧ ¬ EZ' d ℓ θ s).card : ℝ) / ℓ

/-- The $\mu' := N^{-1}\sum_z \Pr(E_z)$ of the written proof ($z$ an odd class). -/
noncomputable def muP (d : ℕ) : ℝ :=
  (∑ z ∈ Finset.univ.filter (fun z : Fin (2 ^ (d + 2)) => (z : ℕ) % 2 = 1),
    prθ d (fun θ => ∀ v, Relation.ReflTransGen (GEdge d θ) v z)) / (2 : ℝ) ^ (d + 1)

/-- The harmonic number $H_L$. -/
noncomputable def harm (L : ℕ) : ℝ := ∑ ℓ ∈ Finset.Icc 1 L, (1 : ℝ) / ℓ

namespace UCYCa

/-- The set of odd vertices (the odd classes among the vertices of $\Gamma$, $N = 2^{d+1}$ of them). -/
def oddV (d : ℕ) : Finset (Fin (2 ^ (d + 2))) := Finset.univ.filter fun s => (s : ℕ) % 2 = 1

theorem mem_oddV (d : ℕ) (x : Fin (2 ^ (d + 2))) : x ∈ oddV d ↔ (x : ℕ) % 2 = 1 := by
  simp [oddV]

/-- There are $2^{d+1}$ odd vertices (the bijection $t \mapsto 2t + 1$). -/
theorem oddV_card (d : ℕ) : (oddV d).card = 2 ^ (d + 1) := by
  have h2 : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := pow_succ 2 (d + 1)
  calc (oddV d).card = (Finset.univ : Finset (Fin (2 ^ (d + 1)))).card := by
        refine Finset.card_nbij' (fun x => ⟨(x : ℕ) / 2, by have := x.isLt; omega⟩)
          (fun t => ⟨2 * (t : ℕ) + 1, by have := t.isLt; omega⟩) ?_ ?_ ?_ ?_
        · intro x _; simp
        · intro t _
          simp only [Finset.mem_coe, mem_oddV]
          omega
        · intro x hx
          simp only [Finset.mem_coe, mem_oddV] at hx
          ext; simp only; omega
        · intro t _
          ext; simp only; omega
    _ = 2 ^ (d + 1) := Finset.card_fin _

theorem mem_cycSeqs (d ℓ : ℕ) (s : Fin ℓ → Fin (2 ^ (d + 2))) :
    s ∈ cycSeqs d ℓ ↔ Function.Injective s ∧ ∀ i, (s i : ℕ) % 2 = 1 := by
  simp [cycSeqs]

/-- The number of sequences of distinct odd vertices is $(N)_\ell$ (a bijection with `Fin ℓ ↪ oddV d`). -/
theorem cycSeqs_card (d ℓ : ℕ) : (cycSeqs d ℓ).card = (2 ^ (d + 1)).descFactorial ℓ := by
  let e : (cycSeqs d ℓ) ≃ (Finset.univ : Finset (Fin ℓ ↪ (oddV d))) :=
    { toFun := fun s => ⟨⟨fun i => ⟨s.1 i, (mem_oddV d _).2 (((mem_cycSeqs d ℓ _).1 s.2).2 i)⟩,
          fun i j h => ((mem_cycSeqs d ℓ _).1 s.2).1 (congrArg Subtype.val h)⟩, Finset.mem_univ _⟩
      invFun := fun e => ⟨fun i => (e.1 i).1, (mem_cycSeqs d ℓ _).2
          ⟨fun i j h => e.1.injective (Subtype.ext h), fun i => (mem_oddV d _).1 (e.1 i).2⟩⟩
      left_inv := fun s => rfl
      right_inv := fun e => rfl }
  rw [Finset.card_eq_of_equiv e, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_coe, oddV_card]

/-- At odd vertices, $g(s) = \theta_s$. -/
theorem gS_odd (d : ℕ) (θ : Om d) (x : Fin (2 ^ (d + 2))) (hx : (x : ℕ) % 2 = 1) : gS d θ x = θ x := by
  unfold gS
  split_ifs with h
  · omega
  · rfl

/-- $g(s)$ depends only on $\theta_s$. -/
theorem gS_congr (d : ℕ) (θ θ' : Om d) (x : Fin (2 ^ (d + 2))) (h : θ x = θ' x) :
    gS d θ x = gS d θ' x := by
  unfold gS
  rw [h]

/-- The probability, for any choice of the instance argument of `Q`. -/
theorem prθ_eq_card (d : ℕ) (Q : Om d → Prop) [DecidablePred Q] :
    prθ d Q = ((Finset.univ.filter Q).card : ℝ) / (Fintype.card (Om d) : ℝ) := by
  unfold prθ
  congr

/-- Linearity of expectation (the expectation of a count is the sum of the probabilities of the sequences). -/
theorem Eθ_card_filter (d : ℕ) {σ : Type} (T : Finset σ) (P : Om d → σ → Prop)
    [inst : ∀ θ, DecidablePred (P θ)] :
    Eθ d (fun θ => ((T.filter (P θ)).card : ℝ)) = ∑ s ∈ T, prθ d (fun θ => P θ s) := by
  have h : ∀ s ∈ T, prθ d (fun θ => P θ s) =
      ((Finset.univ.filter (fun θ => P θ s)).card : ℝ) / (Fintype.card (Om d) : ℝ) :=
    fun s _ => prθ_eq_card d (fun θ => P θ s)
  rw [Finset.sum_congr rfl h]
  unfold Eθ
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  simp only [Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]

/-- Linearity of expectation (the sum over $\ell$ and the division by $\ell$). -/
theorem Eθ_sum_div (d : ℕ) (I : Finset ℕ) (f : ℕ → Om d → ℝ) :
    Eθ d (fun θ => ∑ ℓ ∈ I, f ℓ θ / ℓ) = ∑ ℓ ∈ I, Eθ d (f ℓ) / ℓ := by
  unfold Eθ
  simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun θ _ => ?_
  ring

/-- The next index $(i + 1) \bmod \ell$. -/
def nxt (ℓ : ℕ) (i : Fin ℓ) : Fin ℓ := ⟨((i : ℕ) + 1) % ℓ, Nat.mod_lt _ (Fin.pos i)⟩

theorem appears_iff (d ℓ : ℕ) (θ : Om d) (s : Fin ℓ → Fin (2 ^ (d + 2))) :
    Appears d ℓ θ s ↔ ∀ i, GEdge d θ (s i) (s (nxt ℓ i)) := Iff.rfl

/-- **One sequence in (1)**: the probability that a sequence of distinct odd vertices appears is $N^{-\ell}$ (`prθ_coords`). -/
theorem prθ_appears (d ℓ : ℕ) (s : Fin ℓ → Fin (2 ^ (d + 2))) (hs : s ∈ cycSeqs d ℓ) :
    prθ d (fun θ => Appears d ℓ θ s) = ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) ^ ℓ := by
  obtain ⟨hinj, hodd⟩ := (mem_cycSeqs d ℓ s).1 hs
  let A : Fin (2 ^ (d + 2)) → Finset (Fin (2 ^ (d + 1))) := fun x =>
    Finset.univ.filter fun y => ∀ j, s j = x → ((s (nxt ℓ j) : ℕ) % 2 ^ (d + 1)) = (y : ℕ)
  have hA : ∀ i, (A (s i)).card = 1 := by
    intro i
    rw [Finset.card_eq_one]
    refine ⟨⟨(s (nxt ℓ i) : ℕ) % 2 ^ (d + 1), Nat.mod_lt _ (by positivity)⟩, ?_⟩
    ext y
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      ext
      exact (h i rfl).symm
    · rintro rfl j hj
      rw [hinj hj]
  have hev : ∀ θ : Om d, Appears d ℓ θ s ↔ ∀ x ∈ Finset.univ.image s, θ x ∈ A x := by
    intro θ
    rw [appears_iff]
    constructor
    · intro h x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj
      have hj' := h j
      unfold GEdge at hj'
      rw [gS_odd d θ _ (hodd j)] at hj'
      rw [hj', hj]
    · intro h i
      have hi := h (s i) (Finset.mem_image_of_mem s (Finset.mem_univ i))
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      unfold GEdge
      rw [gS_odd d θ _ (hodd i)]
      exact hi i rfl
  rw [show (fun θ => Appears d ℓ θ s) = (fun θ => ∀ x ∈ Finset.univ.image s, θ x ∈ A x) from
    funext fun θ => propext (hev θ), prθ_coords,
    Finset.prod_image (by intro x _ y _ h; exact hinj h)]
  simp only [hA, Nat.cast_one]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Appearing depends only on the coordinates of the vertices of the cycle. -/
theorem appears_congr (d ℓ : ℕ) (s : Fin ℓ → Fin (2 ^ (d + 2))) (θ θ' : Om d)
    (h : ∀ x ∈ Finset.univ.image s, θ x = θ' x) : Appears d ℓ θ s ↔ Appears d ℓ θ' s := by
  have hg : ∀ i, gS d θ (s i) = gS d θ' (s i) := fun i =>
    gS_congr d θ θ' _ (h _ (Finset.mem_image_of_mem s (Finset.mem_univ i)))
  unfold Appears GEdge
  simp only [hg]

/-- A path up to its first arrival at the cycle uses no edge leaving the cycle: if $\theta$ and $\theta'$ agree outside the cycle, then a vertex that can reach
the cycle under $\theta$ can also reach the cycle under $\theta'$. -/
theorem reach_cyc (d ℓ : ℕ) (s : Fin ℓ → Fin (2 ^ (d + 2))) (θ θ' : Om d)
    (h : ∀ x, x ∉ Finset.univ.image s → θ x = θ' x) (v : Fin (2 ^ (d + 2))) (i : Fin ℓ)
    (hv : Relation.ReflTransGen (GEdge d θ) v (s i)) :
    ∃ j, Relation.ReflTransGen (GEdge d θ') v (s j) := by
  induction hv using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨i, Relation.ReflTransGen.refl⟩
  | @head a c hac _ ih =>
    obtain ⟨j, hj⟩ := ih
    by_cases ha : a ∈ Finset.univ.image s
    · obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨j', Relation.ReflTransGen.refl⟩
    · have hac' : GEdge d θ' a c := by
        unfold GEdge at hac ⊢
        rw [← gS_congr d θ θ' a (h a ha)]
        exact hac
      exact ⟨j, Relation.ReflTransGen.head hac' hj⟩

theorem ez_of (d ℓ : ℕ) (s : Fin ℓ → Fin (2 ^ (d + 2))) (θ θ' : Om d)
    (h : ∀ x, x ∉ Finset.univ.image s → θ x = θ' x) : EZ' d ℓ θ s → EZ' d ℓ θ' s := by
  intro hE v
  obtain ⟨i, hi⟩ := hE v
  exact reach_cyc d ℓ s θ θ' h v i hi

/-- $\sum_{s} f(s_0) \le N^{k}\sum_z f(z)$ (sequences of length $k + 1$, $f \ge 0$): sequences of distinct vertices are, coordinatewise, sequences of odd vertices. -/
theorem sum_head_le (d k : ℕ) (f : Fin (2 ^ (d + 2)) → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ s ∈ cycSeqs d (k + 1), f (s 0) ≤ ((oddV d).card : ℝ) ^ k * ∑ z ∈ oddV d, f z := by
  have hsub : cycSeqs d (k + 1) ⊆ Fintype.piFinset (fun _ : Fin (k + 1) => oddV d) := by
    intro s hs
    rw [Fintype.mem_piFinset]
    intro i
    exact (mem_oddV d _).2 (((mem_cycSeqs d (k + 1) s).1 hs).2 i)
  calc ∑ s ∈ cycSeqs d (k + 1), f (s 0)
      ≤ ∑ s ∈ Fintype.piFinset (fun _ : Fin (k + 1) => oddV d), f (s 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hf _)
    _ = ∑ s ∈ Fintype.piFinset (fun _ : Fin (k + 1) => oddV d),
          ∏ i : Fin (k + 1), (if i = 0 then f (s i) else 1) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Fin.prod_univ_succ]
        simp [Fin.succ_ne_zero]
    _ = ∏ i : Fin (k + 1), ∑ z ∈ oddV d, (if i = 0 then f z else 1) :=
        (Finset.prod_univ_sum (fun _ : Fin (k + 1) => oddV d) (fun i z => if i = 0 then f z else 1)).symm
    _ = ((oddV d).card : ℝ) ^ k * ∑ z ∈ oddV d, f z := by
        rw [Fin.prod_univ_succ]
        simp [Fin.succ_ne_zero]
        ring

/-- A one-line computation: $N^{-(k+1)} N^k (N - S) = 1 - S/N$. -/
theorem alg_aux (N S : ℝ) (hN : 0 < N) (k : ℕ) : (1 / N) ^ (k + 1) * (N ^ k * (N - S)) = 1 - S / N := by
  rw [one_div_pow, pow_succ]
  field_simp

/-- **One $\ell$ in (3)**: $E[\#\{\text{sequences that appear and are not } E'_Z\}] \le 1 - \mu'$. -/
theorem bad_term (d ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Eθ d (fun θ => (((cycSeqs d ℓ).filter fun s => Appears d ℓ θ s ∧ ¬ EZ' d ℓ θ s).card : ℝ)) ≤
      1 - muP d := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  rw [Eθ_card_filter d (cycSeqs d (k + 1)) (fun θ s => Appears d (k + 1) θ s ∧ ¬ EZ' d (k + 1) θ s)]
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
  have hterm : ∀ s ∈ cycSeqs d (k + 1),
      prθ d (fun θ => Appears d (k + 1) θ s ∧ ¬ EZ' d (k + 1) θ s) ≤
        ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) ^ (k + 1) *
          (1 - prθ d (fun θ => ∀ v, Relation.ReflTransGen (GEdge d θ) v (s 0))) := by
    intro s hs
    rw [prθ_indep d (Finset.univ.image s) (fun θ => Appears d (k + 1) θ s)
      (fun θ => ¬ EZ' d (k + 1) θ s) (fun θ θ' h => appears_congr d (k + 1) s θ θ' h)
      (fun θ θ' h => not_congr ⟨ez_of d (k + 1) s θ θ' h,
        ez_of d (k + 1) s θ' θ (fun x hx => (h x hx).symm)⟩),
      prθ_appears d (k + 1) s hs]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← prθ_not]
    apply prθ_mono
    intro θ h hE
    exact h fun v => ⟨0, hE v⟩
  have hmu : muP d = (∑ z ∈ oddV d,
      prθ d (fun θ => ∀ v, Relation.ReflTransGen (GEdge d θ) v z)) / (2 : ℝ) ^ (d + 1) := rfl
  have hcard : ((oddV d).card : ℝ) = (2 : ℝ) ^ (d + 1) := by
    rw [oddV_card]; push_cast; ring
  calc ∑ s ∈ cycSeqs d (k + 1), prθ d (fun θ => Appears d (k + 1) θ s ∧ ¬ EZ' d (k + 1) θ s)
      ≤ ∑ s ∈ cycSeqs d (k + 1), ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) ^ (k + 1) *
          (1 - prθ d (fun θ => ∀ v, Relation.ReflTransGen (GEdge d θ) v (s 0))) :=
        Finset.sum_le_sum hterm
    _ = ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) ^ (k + 1) * ∑ s ∈ cycSeqs d (k + 1),
          (1 - prθ d (fun θ => ∀ v, Relation.ReflTransGen (GEdge d θ) v (s 0))) := by
        rw [Finset.mul_sum]
    _ ≤ ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) ^ (k + 1) * (((oddV d).card : ℝ) ^ k * ∑ z ∈ oddV d,
          (1 - prθ d (fun θ => ∀ v, Relation.ReflTransGen (GEdge d θ) v z))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_head_le d k (fun z => 1 - prθ d (fun θ => ∀ v, Relation.ReflTransGen (GEdge d θ) v z))
          (fun z => sub_nonneg.2 (prθ_le_one d _))
    _ = 1 - muP d := by
        rw [hmu, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        exact alg_aux _ _ hNpos k

/-- $(N)_\ell / N^\ell \to 1$ ($N = 2^{d+1} \to \infty$). -/
theorem descFactorial_ratio_tendsto (ℓ : ℕ) :
    Tendsto (fun d : ℕ => ((2 ^ (d + 1)).descFactorial ℓ : ℝ) / ((2 : ℝ) ^ (d + 1)) ^ ℓ) atTop (𝓝 1) := by
  have hN : Tendsto (fun d : ℕ => (2 : ℝ) ^ (d + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
  have hlow : Tendsto (fun d : ℕ => (1 - (ℓ : ℝ) / (2 : ℝ) ^ (d + 1)) ^ ℓ) atTop (𝓝 1) := by
    have h0 : Tendsto (fun d : ℕ => (ℓ : ℝ) / (2 : ℝ) ^ (d + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).pow ℓ
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [Filter.eventually_ge_atTop ℓ] with d hd
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
    have hle : ℓ ≤ 2 ^ (d + 1) := by
      have h1 : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
      have h2 : 2 ^ ℓ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hleR : (ℓ : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by exact_mod_cast hle
    rw [show (1 - (ℓ : ℝ) / (2 : ℝ) ^ (d + 1)) = ((2 : ℝ) ^ (d + 1) - ℓ) / (2 : ℝ) ^ (d + 1) by
      field_simp, div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 := Nat.pow_sub_le_descFactorial (2 ^ (d + 1)) ℓ
    have h2 : ((2 : ℝ) ^ (d + 1) - ℓ) ≤ ((2 ^ (d + 1) + 1 - ℓ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    exact (pow_le_pow_left₀ (by linarith) h2 ℓ).trans (by exact_mod_cast h1)
  · filter_upwards with d
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.descFactorial_le_pow (2 ^ (d + 1)) ℓ

end UCYCa

/-- **(1) of theorem `Z41.z41C`**: $E[Y_L] = \sum_{\ell \le L}(N)_\ell N^{-\ell}/\ell$. -/
theorem cycY_mean (d L : ℕ) :
    Eθ d (Ycyc d L) = ∑ ℓ ∈ Finset.Icc 1 L,
      ((2 ^ (d + 1)).descFactorial ℓ : ℝ) / ((2 : ℝ) ^ (d + 1)) ^ ℓ / ℓ := by
  refine (UCYCa.Eθ_sum_div d (Finset.Icc 1 L)
    (fun ℓ θ => (((cycSeqs d ℓ).filter fun s => Appears d ℓ θ s).card : ℝ))).trans
    (Finset.sum_congr rfl fun ℓ _ => ?_)
  congr 1
  refine (UCYCa.Eθ_card_filter d (cycSeqs d ℓ) (fun θ s => Appears d ℓ θ s)).trans ?_
  rw [Finset.sum_congr rfl (fun s hs => UCYCa.prθ_appears d ℓ s hs), Finset.sum_const, nsmul_eq_mul,
    UCYCa.cycSeqs_card, one_div_pow]
  ring

/-- $E[Y_L] \to H_L$. -/
theorem cycY_mean_tendsto (L : ℕ) : Tendsto (fun d => Eθ d (Ycyc d L)) atTop (𝓝 (harm L)) := by
  rw [show (fun d => Eθ d (Ycyc d L)) = fun d => ∑ ℓ ∈ Finset.Icc 1 L,
      ((2 ^ (d + 1)).descFactorial ℓ : ℝ) / ((2 : ℝ) ^ (d + 1)) ^ ℓ / ℓ from
    funext fun d => cycY_mean d L]
  unfold harm
  apply tendsto_finsetSum
  intro ℓ _
  exact (UCYCa.descFactorial_ratio_tendsto ℓ).div_const _

/-- **(3) of theorem `Z41.z41C`**: $E[\#\{Z : \neg E'_Z\}] \le H_L(1 - \mu')$ ($E'_Z$ is independent of the coordinates of $Z$, and $E_{s_1} \Rightarrow E'_Z$). -/
theorem cycY_bad (d L : ℕ) : Eθ d (Ybad d L) ≤ harm L * (1 - muP d) := by
  refine (UCYCa.Eθ_sum_div d (Finset.Icc 1 L)
    (fun ℓ θ => (((cycSeqs d ℓ).filter fun s => Appears d ℓ θ s ∧ ¬ EZ' d ℓ θ s).card : ℝ))).trans_le ?_
  unfold harm
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (UCYCa.bad_term d ℓ (Finset.mem_Icc.1 hℓ).1) (Nat.cast_nonneg _)

/-- $0 \le Y^{\mathrm{bad}}_L \le Y_L$. -/
theorem ybad_le (d L : ℕ) (θ : Om d) : 0 ≤ Ybad d L θ ∧ Ybad d L θ ≤ Ycyc d L θ := by
  constructor
  · unfold Ybad
    exact Finset.sum_nonneg fun ℓ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · unfold Ybad Ycyc
    refine Finset.sum_le_sum fun ℓ _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (fun s hs => by
      simp only [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hs.2.1⟩)

end Collatz.Buchi.R3.Z41
