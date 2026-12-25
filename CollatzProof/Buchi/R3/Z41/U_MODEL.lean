/-
Implementation of the module `U_MODEL` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family).
Auxiliary definitions and lemmas are in the namespace `Collatz.Buchi.R3.Z41.UMODEL`.

Source: the written proof (the counting of the family $\mathcal T(M)$).
Route:
* Under `InT`, the branch of an even class is $\langle 1, 0, 2\rangle$, that of an odd class $\langle 3, b, 2\rangle$. Every class is active, and
  the modulus of the edges is $M / 2 = 2^{d+1}$.
* For odd $s$, $b \equiv r_s \pmod M$ gives $(3s + b)/2 \equiv (3s + r_s)/2 \pmod{M/2}$ (both divide an even number by 2;
  `half_modEq`). For even $s$, $s/2 < 2^{d+1}$.
* `ExpandingWalk`: `prodD = 2^L`, `prodA = 3^{#odd}` (`Finset.prod_ite`).
* `resRealized`: $b := r_s$ ($3 \nmid r_s$) or $r_s + M$ ($3 \mid r_s$). (F4): $3x + b \ge 3$ from $b \ge 0$.
* `resInvariant`: without the hypothesis of `ResSpace`, from $b \equiv b' \pmod M$ for the intercepts of the two maps and (F3).
-/
import CollatzProof.Buchi.R3.Z41.Statements
import CollatzProof.Buchi.R3.Z41.U_RATIO
import CollatzProof.Buchi.R3.Z41.U_PAIR

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

namespace UMODEL

/-! ### Branches, coefficients and edges under `InT` -/

section General

variable {M : ℕ}

/-- The branch of an even class is $\langle 1, 0, 2\rangle$. -/
lemma br_even {g : FMap M} (hg : InT g) {s : Fin M} (hs : (s : ℕ) % 2 = 0) :
    g.br s = some ⟨1, 0, 2⟩ :=
  (hg s).1 (Nat.even_iff.2 hs)

/-- The branch of an odd class is $\langle 3, b, 2\rangle$ ($3 \nmid b$). -/
lemma br_odd {g : FMap M} (hg : InT g) {s : Fin M} (hs : (s : ℕ) % 2 = 1) :
    ∃ b : ℤ, g.br s = some ⟨3, b, 2⟩ ∧ ¬ (3 : ℤ) ∣ b :=
  (hg s).2 (Nat.odd_iff.2 hs)

/-- Under `InT` every class is active. -/
lemma active {g : FMap M} (hg : InT g) (t : Fin M) : g.ActiveClass t := by
  unfold FMap.ActiveClass
  rcases Nat.mod_two_eq_zero_or_one (t : ℕ) with h | h
  · rw [br_even hg h]; rfl
  · obtain ⟨b, hb, -⟩ := br_odd hg h
    rw [hb]; rfl

/-- Edges under `InT`: the edges from a class $s$ with branch $\beta$ are exactly those with $t \equiv (A s + b)/d \pmod{M/d}$. -/
lemma edge_iff_of_br {g : FMap M} (hg : InT g) {s : Fin M} {β : Branch} (hβ : g.br s = some β)
    (t : Fin M) :
    g.Edge s t ↔ ((t : ℕ) : ℤ) ≡ ((β.A : ℤ) * ((s : ℕ) : ℤ) + β.b) / (β.d : ℤ)
      [ZMOD ((M / β.d : ℕ) : ℤ)] := by
  unfold FMap.Edge
  constructor
  · rintro ⟨β', h1, -, h2⟩
    obtain rfl : β = β' := Option.some.inj (hβ.symm.trans h1)
    exact h2
  · intro h
    exact ⟨β, hβ, active hg t, h⟩

/-- Dividing even numbers by 2: if $x \equiv y \pmod{2k}$ and $2 \mid x$, then $x/2 \equiv y/2 \pmod k$. -/
lemma half_modEq (k : ℕ) (x y : ℤ) (h : x ≡ y [ZMOD ((2 * k : ℕ) : ℤ)]) (hx : (2 : ℤ) ∣ x) :
    x / 2 ≡ y / 2 [ZMOD (k : ℤ)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  push_cast at hc
  have h2 : y - x = 2 * ((k : ℤ) * c) := by rw [hc]; ring
  generalize (k : ℤ) * c = P at h2 ⊢
  omega

/-- The coefficient $A$ under `InT`: 3 on odd classes, 1 on even classes. -/
lemma coefA_eq {g : FMap M} (hg : InT g) (s : Fin M) :
    g.coefA s = if (s : ℕ) % 2 = 1 then 3 else 1 := by
  rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with h | h
  · rw [g.coefA_of (br_even hg h), ite_eq_right (by omega)]
  · obtain ⟨b, hb, -⟩ := br_odd hg h
    rw [g.coefA_of hb, ite_eq_left h]

/-- Under `InT` every coefficient $d$ is 2. -/
lemma coefD_eq {g : FMap M} (hg : InT g) (s : Fin M) : g.coefD s = 2 := by
  rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with h | h
  · rw [g.coefD_of (br_even hg h)]
  · obtain ⟨b, hb, -⟩ := br_odd hg h
    rw [g.coefD_of hb]

/-- $\prod d = 2^L$. -/
lemma prodD_eq {g : FMap M} (hg : InT g) (L : ℕ) (p : ℕ → Fin M) : g.prodD L p = 2 ^ L := by
  unfold FMap.prodD
  rw [Finset.prod_congr rfl (fun i _ => coefD_eq hg (p i)), Finset.prod_const, Finset.card_range]

/-- $\prod A = 3^{\#\{i < L : p_i \text{ is odd}\}}$. -/
lemma prodA_eq {g : FMap M} (hg : InT g) (L : ℕ) (p : ℕ → Fin M) :
    g.prodA L p = 3 ^ ((Finset.range L).filter fun i => (p i : ℕ) % 2 = 1).card := by
  unfold FMap.prodA
  rw [Finset.prod_congr rfl (fun i _ => coefA_eq hg (p i)), Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one]

end General

/-- $2^{d+2}/2 = 2^{d+1}$. -/
lemma div_two_pow (d : ℕ) : 2 ^ (d + 2) / 2 = 2 ^ (d + 1) := by
  rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)

/-! ### The construction for `resRealized` -/

/-- The intercept of an odd class (a natural number): $r_s + 2^m$ if $r_s$ is divisible by 3, and $r_s$ otherwise. -/
def bN (m : ℕ) (r : Fin (2 ^ m) → Fin (2 ^ m)) (s : Fin (2 ^ m)) : ℕ :=
  if (r s : ℕ) % 3 = 0 then (r s : ℕ) + 2 ^ m else (r s : ℕ)

/-- The branches of the constructed map: $\langle 1, 0, 2\rangle$ on even classes, $\langle 3, b_s, 2\rangle$ on odd classes. -/
def brOf (m : ℕ) (r : Fin (2 ^ m) → Fin (2 ^ m)) (s : Fin (2 ^ m)) : Option Branch :=
  if (s : ℕ) % 2 = 0 then some ⟨1, 0, 2⟩ else some ⟨3, (bN m r s : ℤ), 2⟩

lemma not_three_dvd_two_pow (m : ℕ) : ¬ 3 ∣ 2 ^ m := by
  intro h
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
  omega

lemma bN_not_dvd (m : ℕ) (r : Fin (2 ^ m) → Fin (2 ^ m)) (s : Fin (2 ^ m)) :
    ¬ (3 : ℤ) ∣ (bN m r s : ℤ) := by
  intro h
  have h' : 3 ∣ bN m r s := by exact_mod_cast h
  have hp := not_three_dvd_two_pow m
  unfold bN at h'
  split_ifs at h' with h0
  · exact hp ((Nat.dvd_add_right (Nat.dvd_of_mod_eq_zero h0)).1 h')
  · omega

/-- The constructed map ($m \ge 1$; $r_s$ is odd on odd classes). -/
def mkMap (m : ℕ) (hm : 1 ≤ m) (r : Fin (2 ^ m) → Fin (2 ^ m))
    (hr : ∀ s : Fin (2 ^ m), (s : ℕ) % 2 = 1 → (r s : ℕ) % 2 = 1) : FMap (2 ^ m) where
  br := brOf m r
  two_le := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  F1 := by
    intro s β h
    unfold brOf at h
    split_ifs at h
    · obtain rfl := Option.some.inj h
      exact ⟨le_refl _, Nat.coprime_one_left _⟩
    · obtain rfl := Option.some.inj h
      exact ⟨by norm_num, Nat.Coprime.pow_right _ (by norm_num)⟩
  F2 := by
    intro s β h
    unfold brOf at h
    split_ifs at h
    · obtain rfl := Option.some.inj h
      exact ⟨by norm_num, dvd_pow_self 2 (by omega)⟩
    · obtain rfl := Option.some.inj h
      exact ⟨by norm_num, dvd_pow_self 2 (by omega)⟩
  F3 := by
    intro s β h
    unfold brOf at h
    split_ifs at h with hs
    · obtain rfl := Option.some.inj h
      show ((2 : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) * ((s : ℕ) : ℤ) + 0
      push_cast
      omega
    · obtain rfl := Option.some.inj h
      show ((2 : ℕ) : ℤ) ∣ ((3 : ℕ) : ℤ) * ((s : ℕ) : ℤ) + (bN m r s : ℤ)
      have hrs := hr s (by omega)
      have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
      have key : 2 ∣ 3 * (s : ℕ) + bN m r s := by
        unfold bN
        split_ifs <;> omega
      exact_mod_cast key
  F4 := by
    intro s β h x hx hxs
    unfold brOf at h
    split_ifs at h with hs
    · obtain rfl := Option.some.inj h
      show ((2 : ℕ) : ℤ) ≤ ((1 : ℕ) : ℤ) * (x : ℤ) + 0
      have h2 : x % 2 ^ m % 2 = x % 2 := Nat.mod_mod_of_dvd x (dvd_pow_self 2 (by omega))
      rw [hxs, hs] at h2
      push_cast
      omega
    · obtain rfl := Option.some.inj h
      show ((2 : ℕ) : ℤ) ≤ ((3 : ℕ) : ℤ) * (x : ℤ) + (bN m r s : ℤ)
      push_cast
      omega

lemma mkMap_inT (m : ℕ) (hm : 1 ≤ m) (r : Fin (2 ^ m) → Fin (2 ^ m))
    (hr : ∀ s : Fin (2 ^ m), (s : ℕ) % 2 = 1 → (r s : ℕ) % 2 = 1) : InT (mkMap m hm r hr) := by
  intro s
  constructor
  · intro he
    show brOf m r s = _
    unfold brOf
    rw [ite_eq_left (Nat.even_iff.1 he)]
  · intro ho
    refine ⟨(bN m r s : ℤ), ?_, bN_not_dvd m r s⟩
    show brOf m r s = _
    unfold brOf
    rw [ite_eq_right (by rw [Nat.odd_iff] at ho; omega)]

end UMODEL

/-! ### The main lemmas -/

/-- **The edges agree**: if the residue tuple of a map $g$ of $\mathcal T(2^{d+2})$ is $r$, then the edges of $g$ are the edges of $\Gamma$ of the model `thetaOf d r`. -/
theorem edge_iff_gEdge (d : ℕ) (g : FMap (2 ^ (d + 2))) (r : Fin (2 ^ (d + 2)) → Fin (2 ^ (d + 2)))
    (hr : r ∈ ResSpace (d + 2)) (hg : InT g) (hgr : ResOf g r) (s t : Fin (2 ^ (d + 2))) :
    g.Edge s t ↔ GEdge d (thetaOf d r) s t := by
  have hr' := (Finset.mem_filter.1 hr).2 s
  unfold GEdge gS
  rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with hs | hs
  · rw [UMODEL.edge_iff_of_br hg (UMODEL.br_even hg hs), ite_eq_left hs]
    dsimp only
    rw [UMODEL.div_two_pow]
    have e : (((1 : ℕ) : ℤ) * ((s : ℕ) : ℤ) + 0) / ((2 : ℕ) : ℤ) = (((s : ℕ) / 2 : ℕ) : ℤ) := by
      push_cast; omega
    rw [e, Int.natCast_modEq_iff]
    have hlt : (s : ℕ) / 2 < 2 ^ (d + 1) := by
      have h1 := s.isLt
      have h2 : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := pow_succ 2 (d + 1)
      omega
    show (t : ℕ) % 2 ^ (d + 1) = ((s : ℕ) / 2) % 2 ^ (d + 1) ↔ _
    rw [Nat.mod_eq_of_lt hlt]
  · obtain ⟨b, hb, -⟩ := UMODEL.br_odd hg hs
    rw [UMODEL.edge_iff_of_br hg hb, ite_eq_right (by omega)]
    dsimp only
    rw [UMODEL.div_two_pow]
    have hbr : b ≡ ((r s : ℕ) : ℤ) [ZMOD ((2 * 2 ^ (d + 1) : ℕ) : ℤ)] := by
      have h1 := hgr s
      rw [g.coefB_of hb] at h1
      have h2 : ((2 ^ (d + 2) : ℕ) : ℤ) = ((2 * 2 ^ (d + 1) : ℕ) : ℤ) := by
        congr 1; rw [pow_succ]; ring
      rw [h2] at h1
      exact h1
    have h3 : (2 : ℤ) ∣ 3 * ((s : ℕ) : ℤ) + b := by
      have := g.F3 s _ hb
      simpa using this
    have hc := UMODEL.half_modEq (2 ^ (d + 1)) _ _ (hbr.add_left (3 * ((s : ℕ) : ℤ))) h3
    have hro : (r s : ℕ) % 2 = 1 := Nat.odd_iff.1 (hr'.2 (Nat.odd_iff.2 hs))
    have e : (3 * ((s : ℕ) : ℤ) + ((r s : ℕ) : ℤ)) / 2 =
        (((3 * (s : ℕ) + (r s : ℕ)) / 2 : ℕ) : ℤ) := by
      omega
    rw [e] at hc
    have key : ((t : ℕ) : ℤ) ≡ (((3 : ℕ) : ℤ) * ((s : ℕ) : ℤ) + b) / ((2 : ℕ) : ℤ)
          [ZMOD ((2 ^ (d + 1) : ℕ) : ℤ)] ↔
        ((t : ℕ) : ℤ) ≡ (((3 * (s : ℕ) + (r s : ℕ)) / 2 : ℕ) : ℤ) [ZMOD ((2 ^ (d + 1) : ℕ) : ℤ)] := by
      simp only [Nat.cast_ofNat]
      exact ⟨fun h => h.trans hc, fun h => h.trans hc.symm⟩
    rw [key, Int.natCast_modEq_iff]
    exact Iff.rfl

namespace UMODEL

/-- The edge relations themselves agree. -/
lemma edge_eq (d : ℕ) (g : FMap (2 ^ (d + 2))) (r : Fin (2 ^ (d + 2)) → Fin (2 ^ (d + 2)))
    (hr : r ∈ ResSpace (d + 2)) (hg : InT g) (hgr : ResOf g r) :
    g.Edge = GEdge d (thetaOf d r) := by
  funext s t
  exact propext (edge_iff_gEdge d g r hr hg hgr s t)

/-- Reachability agrees. -/
lemma reach_iff (d : ℕ) (g : FMap (2 ^ (d + 2))) (r : Fin (2 ^ (d + 2)) → Fin (2 ^ (d + 2)))
    (hr : r ∈ ResSpace (d + 2)) (hg : InT g) (hgr : ResOf g r) (u v : Fin (2 ^ (d + 2))) :
    Reach g u v ↔ Relation.ReflTransGen (GEdge d (thetaOf d r)) u v := by
  unfold Reach
  rw [edge_eq d g r hr hg hgr]

/-- Components agree. -/
lemma sameComp_iff (d : ℕ) (g : FMap (2 ^ (d + 2))) (r : Fin (2 ^ (d + 2)) → Fin (2 ^ (d + 2)))
    (hr : r ∈ ResSpace (d + 2)) (hg : InT g) (hgr : ResOf g r) (u v : Fin (2 ^ (d + 2))) :
    SameComp g u v ↔ GComp d (thetaOf d r) u v := by
  unfold SameComp GComp
  rw [reach_iff d g r hr hg hgr, reach_iff d g r hr hg hgr]

end UMODEL

/-- Transfer of INF sinks. -/
theorem hasINFSink_of_gINFSink (d : ℕ) (g : FMap (2 ^ (d + 2))) (r : Fin (2 ^ (d + 2)) → Fin (2 ^ (d + 2)))
    (hr : r ∈ ResSpace (d + 2)) (hg : InT g) (hgr : ResOf g r) :
    GINFSink d (thetaOf d r) → HasINFSink g := by
  have hE := UMODEL.edge_eq d g r hr hg hgr
  have hS := UMODEL.sameComp_iff d g r hr hg hgr
  rintro ⟨L, p, hL, hp, hw, hexp, hsink, u, t₁, t₂, hu, hne, h1, h2, ht1, ht2⟩
  refine ⟨L, p, ⟨⟨hL, hp, ?_⟩, ?_⟩, ?_, u, t₁, t₂, ?_, ?_, ?_, hne, ?_, ?_⟩
  · intro i hi
    rw [hE]
    exact hw i hi
  · rw [UMODEL.prodD_eq hg, UMODEL.prodA_eq hg]
    exact hexp
  · intro a b hab heb
    rw [hS] at hab ⊢
    rw [hE] at heb
    exact ⟨hsink a b hab.1 hab.2 heb, hab.2.tail heb⟩
  · rw [hS]
    exact ⟨Relation.ReflTransGen.head h1 ht1, hu⟩
  · rw [hS]
    exact ⟨ht1, hu.tail h1⟩
  · rw [hS]
    exact ⟨ht2, hu.tail h2⟩
  · rw [hE]
    exact h1
  · rw [hE]
    exact h2

/-- Transfer of large sinks. -/
theorem uniqueSinkLarge_of_gSinkLarge (d : ℕ) (g : FMap (2 ^ (d + 2)))
    (r : Fin (2 ^ (d + 2)) → Fin (2 ^ (d + 2))) (hr : r ∈ ResSpace (d + 2)) (hg : InT g) (hgr : ResOf g r)
    (δ : ℝ) : GSinkLarge d (thetaOf d r) δ → UniqueSinkLarge g δ := by
  have hE := edge_iff_gEdge d g r hr hg hgr
  have hS := UMODEL.sameComp_iff d g r hr hg hgr
  rintro ⟨s₀, hsink, huniq, hcard⟩
  have hSink : ∀ s₁, IsSinkComp g s₁ ↔
      ∀ u t, GComp d (thetaOf d r) u s₁ → GEdge d (thetaOf d r) u t → GComp d (thetaOf d r) t s₁ := by
    intro s₁
    unfold IsSinkComp
    simp only [hS, hE]
  refine ⟨s₀, (hSink s₀).2 hsink, fun s₁ h => (hS _ _).2 (huniq s₁ ((hSink s₁).1 h)), ?_⟩
  have hM : ((2 ^ (d + 2) : ℕ) : ℝ) / 2 = (2 : ℝ) ^ (d + 1) := by
    push_cast; ring
  rw [hM]
  refine le_trans hcard (le_of_eq ?_)
  norm_cast
  unfold sinkOddCard
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.odd_iff, hS]

/-- Transfer of reachability. -/
theorem reach_of_gReach (d : ℕ) (g : FMap (2 ^ (d + 2))) (r : Fin (2 ^ (d + 2)) → Fin (2 ^ (d + 2)))
    (hr : r ∈ ResSpace (d + 2)) (hg : InT g) (hgr : ResOf g r) (v z : Fin (2 ^ (d + 2))) :
    Relation.ReflTransGen (GEdge d (thetaOf d r)) v z → Reach g v z :=
  (UMODEL.reach_iff d g r hr hg hgr v z).2

/-- The counting is not vacuous (`resRealized_stmt`). -/
theorem resRealized : resRealized_stmt := by
  intro m hm r hr
  have hr' := (Finset.mem_filter.1 hr).2
  have hodd : ∀ s : Fin (2 ^ m), (s : ℕ) % 2 = 1 → (r s : ℕ) % 2 = 1 := fun s hs =>
    Nat.odd_iff.1 ((hr' s).2 (Nat.odd_iff.2 hs))
  refine ⟨UMODEL.mkMap m hm r hodd, UMODEL.mkMap_inT m hm r hodd, ?_⟩
  intro s
  rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with hs | hs
  · have hb : (UMODEL.mkMap m hm r hodd).br s = some ⟨1, 0, 2⟩ := by
      show UMODEL.brOf m r s = _
      unfold UMODEL.brOf
      rw [ite_eq_left hs]
    rw [FMap.coefB_of _ hb, (hr' s).1 (Nat.even_iff.2 hs)]
    rfl
  · have hb : (UMODEL.mkMap m hm r hodd).br s = some ⟨3, (UMODEL.bN m r s : ℤ), 2⟩ := by
      show UMODEL.brOf m r s = _
      unfold UMODEL.brOf
      rw [ite_eq_right (by omega)]
    rw [FMap.coefB_of _ hb]
    dsimp only
    unfold UMODEL.bN
    split_ifs
    · push_cast
      exact Int.add_modEq_right
    · rfl

/-- The residue tuple alone determines the graph (`resInvariant_stmt`). -/
theorem resInvariant : resInvariant_stmt := by
  intro m g g' r hm hg hg' hgr hgr' s t
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
    rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
  rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with hs | hs
  · rw [UMODEL.edge_iff_of_br hg (UMODEL.br_even hg hs),
      UMODEL.edge_iff_of_br hg' (UMODEL.br_even hg' hs)]
  · obtain ⟨b, hb, -⟩ := UMODEL.br_odd hg hs
    obtain ⟨b', hb', -⟩ := UMODEL.br_odd hg' hs
    rw [UMODEL.edge_iff_of_br hg hb, UMODEL.edge_iff_of_br hg' hb']
    dsimp only
    rw [hdiv]
    have h1 := hgr s
    rw [g.coefB_of hb] at h1
    have h2 := hgr' s
    rw [g'.coefB_of hb'] at h2
    have hbb : b ≡ b' [ZMOD ((2 * 2 ^ k : ℕ) : ℤ)] := by
      have h22 : ((2 ^ (k + 1) : ℕ) : ℤ) = ((2 * 2 ^ k : ℕ) : ℤ) := by
        congr 1; rw [pow_succ]; ring
      rw [h22] at h1 h2
      exact h1.trans h2.symm
    have h3 : (2 : ℤ) ∣ 3 * ((s : ℕ) : ℤ) + b := by
      have := g.F3 s _ hb
      simpa using this
    have hc := UMODEL.half_modEq (2 ^ k) _ _ (hbb.add_left (3 * ((s : ℕ) : ℤ))) h3
    simp only [Nat.cast_ofNat]
    exact ⟨fun h => h.trans hc, fun h => h.trans hc.symm⟩

end Collatz.Buchi.R3.Z41
