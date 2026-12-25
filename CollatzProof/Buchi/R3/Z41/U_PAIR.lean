/-
Implementation of the module `U_PAIR` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family).
Source: the proof of the pair lemma (`Z41.z41_0pair_stmt`, `Root.paper_typical_pair_lemma`) in the written proof.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.Z41.UPAIR`.
-/
import CollatzProof.Buchi.R3.Z41.Statements
import CollatzProof.Buchi.R3.Z41.U_RATIO

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

namespace UPAIR

/-- $M = 2N$. -/
theorem pow_two_eq (d : ℕ) : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := pow_succ 2 (d + 1)

/-- The residue $v \bmod N$. -/
def modN (d : ℕ) (v : Fin (2 ^ (d + 2))) : Fin (2 ^ (d + 1)) :=
  ⟨(v : ℕ) % 2 ^ (d + 1), Nat.mod_lt _ (by positivity)⟩

theorem modN_val (d : ℕ) (v : Fin (2 ^ (d + 2))) : (modN d v : ℕ) = (v : ℕ) % 2 ^ (d + 1) := rfl

theorem pairEl_val (d : ℕ) (t : Fin (2 ^ (d + 1))) (b : Bool) :
    (pairEl d t b : ℕ) = (t : ℕ) + (if b then 2 ^ (d + 1) else 0) := rfl

/-- The residue of an element of a pair is the number of the pair. -/
theorem pairEl_mod (d : ℕ) (t : Fin (2 ^ (d + 1))) (b : Bool) :
    (pairEl d t b : ℕ) % 2 ^ (d + 1) = (t : ℕ) := by
  rw [pairEl_val]
  cases b
  · simp only [Bool.false_eq_true, ite_false, add_zero]
    exact Nat.mod_eq_of_lt t.isLt
  · simp only [ite_true, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt t.isLt

theorem mk_mod_pairEl (d : ℕ) (t : Fin (2 ^ (d + 1))) (b : Bool)
    (h : (pairEl d t b : ℕ) % 2 ^ (d + 1) < 2 ^ (d + 1)) :
    (⟨(pairEl d t b : ℕ) % 2 ^ (d + 1), h⟩ : Fin (2 ^ (d + 1))) = t :=
  Fin.ext (pairEl_mod d t b)

theorem modN_pairEl (d : ℕ) (t : Fin (2 ^ (d + 1))) (b : Bool) : modN d (pairEl d t b) = t :=
  Fin.ext (pairEl_mod d t b)

/-- Every vertex is an element of the pair of its residue. -/
theorem eq_pairEl_modN (d : ℕ) (v : Fin (2 ^ (d + 2))) : ∃ b : Bool, pairEl d (modN d v) b = v := by
  have h1 := v.isLt
  have h2 := pow_two_eq d
  by_cases hv : (v : ℕ) < 2 ^ (d + 1)
  · refine ⟨false, Fin.ext ?_⟩
    rw [pairEl_val, modN_val, Nat.mod_eq_of_lt hv]
    simp
  · refine ⟨true, Fin.ext ?_⟩
    have hm : (v : ℕ) % 2 ^ (d + 1) = (v : ℕ) - 2 ^ (d + 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [pairEl_val, modN_val, hm]
    simp only [ite_true]
    omega

/-- `gS` looks only at the odd coordinates. -/
theorem gS_congr (d : ℕ) (θ θ' : Om d) (h : ∀ s : Fin (2 ^ (d + 2)), (s : ℕ) % 2 = 1 → θ s = θ' s)
    (s : Fin (2 ^ (d + 2))) : gS d θ s = gS d θ' s := by
  unfold gS
  split_ifs with hs
  · rfl
  · exact h s (by omega)

/-- The edges of $H$: $v \bmod N \to g(v)$. -/
theorem hEdge_pairEl (d : ℕ) (θ : Om d) (t : Fin (2 ^ (d + 1))) (b : Bool) :
    HEdge d θ t (gS d θ (pairEl d t b)) := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem hEdge_modN (d : ℕ) (θ : Om d) (v : Fin (2 ^ (d + 2))) : HEdge d θ (modN d v) (gS d θ v) := by
  obtain ⟨b, hb⟩ := eq_pairEl_modN d v
  have := hEdge_pairEl d θ (modN d v) b
  rw [hb] at this
  exact this

/-- `GEdge` is an equation of residues. -/
theorem gEdge_iff_modN (d : ℕ) (θ : Om d) (s t : Fin (2 ^ (d + 2))) :
    GEdge d θ s t ↔ modN d t = gS d θ s := by
  constructor
  · intro h; exact Fin.ext h
  · intro h; exact congrArg Fin.val h

/-- A set closed in $H$ is closed under reachability in $H$. -/
theorem hClosed_reach (d : ℕ) (θ : Om d) (T : Finset (Fin (2 ^ (d + 1)))) (hc : HClosed d θ T)
    (t : Fin (2 ^ (d + 1))) (ht : t ∈ T) (u : Fin (2 ^ (d + 1))) (hu : HReach d θ t u) : u ∈ T := by
  induction hu with
  | refl => exact ht
  | tail _ he ih => exact hc _ ih _ he

/-- The set of reachable vertices. -/
noncomputable def reachSet (d : ℕ) (θ : Om d) (t : Fin (2 ^ (d + 1))) : Finset (Fin (2 ^ (d + 1))) :=
  Finset.univ.filter fun u => HReach d θ t u

theorem mem_reachSet (d : ℕ) (θ : Om d) (t u : Fin (2 ^ (d + 1))) :
    u ∈ reachSet d θ t ↔ HReach d θ t u := by
  simp [reachSet]

theorem reachSet_closed (d : ℕ) (θ : Om d) (t : Fin (2 ^ (d + 1))) : HClosed d θ (reachSet d θ t) := by
  intro u hu w hw
  rw [mem_reachSet] at hu ⊢
  exact Relation.ReflTransGen.tail hu hw

theorem self_mem_reachSet (d : ℕ) (θ : Om d) (t : Fin (2 ^ (d + 1))) : t ∈ reachSet d θ t := by
  rw [mem_reachSet]
  exact Relation.ReflTransGen.refl

/-- If $u$ can be reached from $g(v)$ in $H$, then both elements of the pair $P_u$ can be reached from $v$ in $\Gamma$ (with length at least 1). -/
theorem transGen_of_hReach (d : ℕ) (θ : Om d) (v : Fin (2 ^ (d + 2))) (u : Fin (2 ^ (d + 1)))
    (hu : HReach d θ (gS d θ v) u) (b : Bool) : Relation.TransGen (GEdge d θ) v (pairEl d u b) := by
  induction hu generalizing b with
  | refl =>
      apply Relation.TransGen.single
      rw [gEdge_iff_modN, modN_pairEl]
  | @tail w w' _ he ih =>
      rcases he with he | he
      · refine Relation.TransGen.tail (ih false) ?_
        rw [gEdge_iff_modN, modN_pairEl]
        exact he
      · refine Relation.TransGen.tail (ih true) ?_
        rw [gEdge_iff_modN, modN_pairEl]
        exact he

/-- Paths of $\Gamma$ map to reachability in $H$ (reachability of length at least 1). -/
theorem hReach_of_transGen (d : ℕ) (θ : Om d) (v t : Fin (2 ^ (d + 2)))
    (h : Relation.TransGen (GEdge d θ) v t) : HReach d θ (gS d θ v) (modN d t) := by
  induction h with
  | single hvt =>
      rw [(gEdge_iff_modN d θ _ _).mp hvt]
      exact Relation.ReflTransGen.refl
  | @tail w c _ hbc ih =>
      rw [(gEdge_iff_modN d θ _ _).mp hbc]
      exact Relation.ReflTransGen.tail ih (hEdge_modN d θ w)

end UPAIR

open UPAIR

/-- The edges of $\Gamma$ depend only on the odd coordinates of $\theta$. -/
theorem gEdge_congr (d : ℕ) (θ θ' : Om d) (h : ∀ s : Fin (2 ^ (d + 2)), (s : ℕ) % 2 = 1 → θ s = θ' s)
    (s t : Fin (2 ^ (d + 2))) : GEdge d θ s t ↔ GEdge d θ' s t := by
  unfold GEdge
  rw [gS_congr d θ θ' h s]

/-- The edges of $\Gamma$ go to the two elements of a pair: $s \to t \iff t \in P_{g(s)}$. -/
theorem gEdge_iff_pairEl (d : ℕ) (θ : Om d) (s t : Fin (2 ^ (d + 2))) :
    GEdge d θ s t ↔ ∃ b : Bool, t = pairEl d (gS d θ s) b := by
  rw [gEdge_iff_modN]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := eq_pairEl_modN d t
    rw [h] at hb
    exact ⟨b, hb.symm⟩
  · rintro ⟨b, rfl⟩
    exact modN_pairEl d _ b

/-- The two elements of a pair are distinct. -/
theorem pairEl_ne (d : ℕ) (t : Fin (2 ^ (d + 1))) : pairEl d t false ≠ pairEl d t true := by
  intro h
  have h1 := congrArg Fin.val h
  rw [pairEl_val, pairEl_val] at h1
  have h2 : 0 < 2 ^ (d + 1) := by positivity
  simp only [Bool.false_eq_true, ite_false, add_zero, ite_true] at h1
  omega

/-- **The pair lemma** (`z41_0pair_stmt`). -/
theorem z41_0pair : z41_0pair_stmt := by
  intro d θ v t
  constructor
  · intro h
    exact hReach_of_transGen d θ v t h
  · intro h
    obtain ⟨b, hb⟩ := eq_pairEl_modN d t
    have := transGen_of_hReach d θ v (modN d t) h b
    rw [hb] at this
    exact this

/-- A nonempty closed set contains a sink (a finite graph). -/
theorem hsink_exists (d : ℕ) (θ : Om d) (T : Finset (Fin (2 ^ (d + 1)))) (hT : T.Nonempty)
    (hc : HClosed d θ T) : ∃ D ⊆ T, IsHSink d θ D := by
  obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_min_image T (fun t => (reachSet d θ t).card) hT
  refine ⟨reachSet d θ t₀, ?_, ⟨t₀, self_mem_reachSet d θ t₀⟩, reachSet_closed d θ t₀, ?_⟩
  · intro u hu
    rw [mem_reachSet] at hu
    exact hClosed_reach d θ T hc t₀ ht₀ u hu
  · intro u hu w hw
    rw [mem_reachSet] at hu hw
    have hsub : reachSet d θ u ⊆ reachSet d θ t₀ := by
      intro x hx
      rw [mem_reachSet] at hx ⊢
      exact Relation.ReflTransGen.trans hu hx
    have hcard := hmin u (hClosed_reach d θ T hc t₀ ht₀ u hu)
    have heq : reachSet d θ u = reachSet d θ t₀ := Finset.eq_of_subset_of_card_le hsub hcard
    have h0 : t₀ ∈ reachSet d θ u := by
      rw [heq]
      exact self_mem_reachSet d θ t₀
    rw [mem_reachSet] at h0
    exact Relation.ReflTransGen.trans h0 hw

/-- If the sink is unique ($D$), then the two elements of the pair of each $t \in D$ can be reached from every vertex of $\Gamma$ (the step
$\mu' \ge (1-\delta)\Pr$ of theorem `Z41.z41B`). -/
theorem ez_of_uniqueHSink (d : ℕ) (θ : Om d) (D : Finset (Fin (2 ^ (d + 1)))) (hD : IsHSink d θ D)
    (hu : ∀ D', IsHSink d θ D' → D' = D) (t : Fin (2 ^ (d + 1))) (ht : t ∈ D) (b : Bool)
    (v : Fin (2 ^ (d + 2))) : Relation.ReflTransGen (GEdge d θ) v (pairEl d t b) := by
  obtain ⟨D', hD'R, hD'⟩ := hsink_exists d θ (reachSet d θ (gS d θ v))
    ⟨gS d θ v, self_mem_reachSet d θ _⟩ (reachSet_closed d θ _)
  have hDD : D' = D := hu D' hD'
  rw [hDD] at hD'R
  have htR := hD'R ht
  rw [mem_reachSet] at htR
  exact (transGen_of_hReach d θ v t htR b).to_reflTransGen

/-- The same component of $\Gamma$. -/
def GComp (d : ℕ) (θ : Om d) (u v : Fin (2 ^ (d + 2))) : Prop :=
  Relation.ReflTransGen (GEdge d θ) u v ∧ Relation.ReflTransGen (GEdge d θ) v u

/-- The sink of $\Gamma$ is unique ($C(s_0)$) and contains at least a $(1-\delta)$ fraction of the odd classes ($N$ of them) (the model form of `UniqueSinkLarge`). -/
def GSinkLarge (d : ℕ) (θ : Om d) (δ : ℝ) : Prop :=
  ∃ s₀ : Fin (2 ^ (d + 2)), (∀ u t, GComp d θ u s₀ → GEdge d θ u t → GComp d θ t s₀) ∧
    (∀ s₁, (∀ u t, GComp d θ u s₁ → GEdge d θ u t → GComp d θ t s₁) → GComp d θ s₁ s₀) ∧
    (1 - δ) * (2 : ℝ) ^ (d + 1) ≤
      ((Finset.univ.filter fun s : Fin (2 ^ (d + 2)) => (s : ℕ) % 2 = 1 ∧ GComp d θ s s₀).card : ℝ)

namespace UPAIR

/-- The elements of an odd pair are odd. -/
theorem pairEl_odd (d : ℕ) (t : Fin (2 ^ (d + 1))) (b : Bool) (ht : (t : ℕ) % 2 = 1) :
    (pairEl d t b : ℕ) % 2 = 1 := by
  rw [pairEl_val]
  have h2 : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
  cases b
  · simpa using ht
  · simp only [ite_true]
    omega

/-- The map to elements of pairs is injective. -/
theorem pairEl_inj (d : ℕ) (t t' : Fin (2 ^ (d + 1))) (b b' : Bool)
    (h : pairEl d t b = pairEl d t' b') : t = t' ∧ b = b' := by
  have h1 := congrArg Fin.val h
  rw [pairEl_val, pairEl_val] at h1
  have ht := t.isLt
  have ht' := t'.isLt
  cases b <;> cases b' <;>
    simp only [Bool.false_eq_true, ite_false, add_zero, ite_true] at h1 <;>
    first
    | exact ⟨Fin.ext (by omega), rfl⟩
    | exact absurd h1 (by omega)

end UPAIR

/-- **Part (i) of the pair lemma**: if the sink of $H$ is unique and large, then the sink of $\Gamma$ is also unique and large (the sink of $\Gamma$ is
$\bigcup_{t \in D} P_t$, and its number of odd classes is $2\lvert D \cap \mathrm{odd}\rvert$). -/
theorem gSinkLarge_of_uniqueHSinkLarge (d : ℕ) (θ : Om d) (δ : ℝ) :
    UniqueHSinkLarge d θ δ → GSinkLarge d θ δ := by
  rintro ⟨D, hD, hu, hlarge⟩
  obtain ⟨t₀, ht₀⟩ := hD.1
  have hall : ∀ t ∈ D, ∀ (b : Bool) (v : Fin (2 ^ (d + 2))),
      Relation.ReflTransGen (GEdge d θ) v (pairEl d t b) :=
    fun t ht b v => ez_of_uniqueHSink d θ D hD hu t ht b v
  have hchar : ∀ u : Fin (2 ^ (d + 2)), GComp d θ u (pairEl d t₀ false) ↔ modN d u ∈ D := by
    intro u
    constructor
    · rintro ⟨_, h2⟩
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp h2 with h3 | h3
      · rw [h3, modN_pairEl]
        exact ht₀
      · have h4 := hReach_of_transGen d θ _ _ h3
        have h5 : gS d θ (pairEl d t₀ false) ∈ D := hD.2.1 t₀ ht₀ _ (hEdge_pairEl d θ t₀ false)
        exact hClosed_reach d θ D hD.2.1 _ h5 _ h4
    · intro hm
      obtain ⟨b, hb⟩ := eq_pairEl_modN d u
      refine ⟨hall t₀ ht₀ false u, ?_⟩
      have := hall (modN d u) hm b (pairEl d t₀ false)
      rw [hb] at this
      exact this
  refine ⟨pairEl d t₀ false, ?_, ?_, ?_⟩
  · intro u t hu' he
    rw [hchar] at hu' ⊢
    rw [(gEdge_iff_modN d θ _ _).mp he]
    exact hD.2.1 _ hu' _ (hEdge_modN d θ u)
  · intro s₁ hs₁
    have hstay : ∀ w, Relation.ReflTransGen (GEdge d θ) s₁ w → GComp d θ w s₁ := by
      intro w hw
      induction hw with
      | refl => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      | tail _ he ih => exact hs₁ _ _ ih he
    have h1 := hall t₀ ht₀ false s₁
    exact ⟨h1, (hstay _ h1).1⟩
  · have hsub : ((D ∩ oddH d) ×ˢ (Finset.univ : Finset Bool)).image (fun p => pairEl d p.1 p.2) ⊆
        Finset.univ.filter fun s : Fin (2 ^ (d + 2)) =>
          (s : ℕ) % 2 = 1 ∧ GComp d θ s (pairEl d t₀ false) := by
      intro s hs
      rw [Finset.mem_image] at hs
      obtain ⟨⟨t, b⟩, hp, rfl⟩ := hs
      rw [Finset.mem_product, Finset.mem_inter] at hp
      obtain ⟨⟨htD, htodd⟩, -⟩ := hp
      have htodd' : (t : ℕ) % 2 = 1 := by
        simpa [oddH] using htodd
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, pairEl_odd d t b htodd', ?_⟩
      rw [hchar, modN_pairEl]
      exact htD
    have hinj : Set.InjOn (fun p : Fin (2 ^ (d + 1)) × Bool => pairEl d p.1 p.2)
        ↑((D ∩ oddH d) ×ˢ (Finset.univ : Finset Bool)) := by
      rintro ⟨t, b⟩ _ ⟨t', b'⟩ _ h
      obtain ⟨h1, h2⟩ := pairEl_inj d t t' b b' h
      rw [h1, h2]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ,
      Fintype.card_bool] at hcard
    have hcard' : ((D ∩ oddH d).card : ℝ) * 2 ≤
        ((Finset.univ.filter fun s : Fin (2 ^ (d + 2)) =>
          (s : ℕ) % 2 = 1 ∧ GComp d θ s (pairEl d t₀ false)).card : ℝ) := by
      exact_mod_cast hcard
    have hpow : (2 : ℝ) ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
    rw [hpow]
    nlinarith [hlarge, hcard']

namespace UPAIR

theorem gEdge_eq (d : ℕ) (θ θ' : Om d) (h : ∀ s : Fin (2 ^ (d + 2)), (s : ℕ) % 2 = 1 → θ s = θ' s) :
    GEdge d θ = GEdge d θ' := by
  funext s t
  exact propext (gEdge_congr d θ θ' h s t)

theorem hEdge_eq (d : ℕ) (θ θ' : Om d) (h : ∀ s : Fin (2 ^ (d + 2)), (s : ℕ) % 2 = 1 → θ s = θ' s) :
    HEdge d θ = HEdge d θ' := by
  funext t u
  unfold HEdge
  rw [gS_congr d θ θ' h, gS_congr d θ θ' h]

end UPAIR

/-- Locality: `UniqueHSinkLarge` depends only on the odd coordinates. -/
theorem oddLocal_uniqueHSinkLarge (d : ℕ) (δ : ℝ) : OddLocal d (fun θ => UniqueHSinkLarge d θ δ) := by
  intro θ θ' h
  have he := hEdge_eq d θ θ' h
  show UniqueHSinkLarge d θ δ ↔ UniqueHSinkLarge d θ' δ
  unfold UniqueHSinkLarge IsHSink HClosed HReach
  rw [he]

/-- Locality: `GINFSink`. -/
theorem oddLocal_gINFSink (d : ℕ) : OddLocal d (GINFSink d) := by
  intro θ θ' h
  have he := gEdge_eq d θ θ' h
  unfold GINFSink
  rw [he]

/-- Locality: "$z$ can be reached from every vertex". -/
theorem oddLocal_ez (d : ℕ) (z : Fin (2 ^ (d + 2))) :
    OddLocal d (fun θ => ∀ v, Relation.ReflTransGen (GEdge d θ) v z) := by
  intro θ θ' h
  have he := gEdge_eq d θ θ' h
  show (∀ v, Relation.ReflTransGen (GEdge d θ) v z) ↔ (∀ v, Relation.ReflTransGen (GEdge d θ') v z)
  rw [he]

end Collatz.Buchi.R3.Z41
