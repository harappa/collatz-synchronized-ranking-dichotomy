/-
Implementation of the module `U_Z3` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family; the form of lemma `Z41.z41_3` that is used).
Source: the written proof.

* $\delta(u) := 2u \bmod N$ is the even predecessor in $H$: $\delta(u) \to u$ is an edge of $H$, and for an edge $t \to u$ with even $t$,
  $t = \delta(u)$.
* `clos_backClosed`: if $D$ is closed, then $\delta(x) \in D \Rightarrow x \in D$, so the closure $U' = \{2^i k \bmod N\}$ of $K := \mathrm{odd} \setminus D$
  is disjoint from $D$. For $t \to u \in U'$: if $t$ is odd, then $t \notin D$ (since $D$ is closed) and
  $t \in K$; if $t$ is even, then $t = \delta(u) \in U'$ (when $i = d + 1$, $u = 0 = \delta(0)$).
* `backClosed_prob`: the odd elements of $U'$ are exactly $K$ (the terms with $i \ge 1$ are even). The values at the $2(n - \lvert K\rvert) = N - 2\lvert K\rvert$
  coordinates of the odd pairs outside $U'$ ($n - \lvert K\rvert$ of them) all avoid $U'$: `prθ_coords`.
* `z41_3`: sum over $K := \mathrm{oddH} \setminus D$ with `prθ_exists_le` (uniqueness of the sink is not used).
-/
import CollatzProof.Buchi.R3.Z41.Statements
import CollatzProof.Buchi.R3.Z41.U_PROB

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

namespace UZ3

theorem two_pow_succ (d : ℕ) : 2 ^ (d + 1) = 2 * 2 ^ d := by
  rw [pow_succ]; ring

theorem gS_val_even (d : ℕ) (θ : Om d) (s : Fin (2 ^ (d + 2))) (hs : (s : ℕ) % 2 = 0) :
    (gS d θ s : ℕ) = (s : ℕ) / 2 := by
  unfold gS; simp only [hs, ite_true]

theorem gS_odd (d : ℕ) (θ : Om d) (s : Fin (2 ^ (d + 2))) (hs : ¬ (s : ℕ) % 2 = 0) :
    gS d θ s = θ s := by
  unfold gS; simp only [hs, ite_false]

theorem pairEl_val (d : ℕ) (t : Fin (2 ^ (d + 1))) (b : Bool) :
    (pairEl d t b : ℕ) = (t : ℕ) + (if b then 2 ^ (d + 1) else 0) := rfl

/-- At the elements of the pair of an odd vertex $t$, `gS` is the value of $\theta$. -/
theorem gS_pairEl_odd (d : ℕ) (θ : Om d) (t : Fin (2 ^ (d + 1))) (ht : (t : ℕ) % 2 = 1) (b : Bool) :
    gS d θ (pairEl d t b) = θ (pairEl d t b) := by
  apply gS_odd
  have h2 := two_pow_succ d
  rw [pairEl_val]
  cases b <;> simp <;> omega

theorem mem_oddH (d : ℕ) (t : Fin (2 ^ (d + 1))) : t ∈ oddH d ↔ (t : ℕ) % 2 = 1 := by
  simp [oddH]

/-- The number of odd pairs is $n = 2^d$. -/
theorem oddH_card (d : ℕ) : (oddH d).card = 2 ^ d := by
  have h2 := two_pow_succ d
  symm
  rw [← Finset.card_fin (2 ^ d)]
  refine Finset.card_bij (fun (i : Fin (2 ^ d)) _ => (⟨2 * (i : ℕ) + 1, by have := i.isLt; omega⟩ :
    Fin (2 ^ (d + 1)))) ?_ ?_ ?_
  · intro i _
    rw [mem_oddH]
    show (2 * (i : ℕ) + 1) % 2 = 1
    omega
  · intro i _ j _ hij
    apply Fin.ext
    have := congrArg Fin.val hij
    simp at this
    omega
  · intro t ht
    rw [mem_oddH] at ht
    refine ⟨⟨(t : ℕ) / 2, by have := t.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp
    omega

/-- $\delta(u) := 2u \bmod N$. -/
def dbl (d : ℕ) (u : Fin (2 ^ (d + 1))) : Fin (2 ^ (d + 1)) :=
  ⟨(2 * (u : ℕ)) % 2 ^ (d + 1), Nat.mod_lt _ (by positivity)⟩

theorem dbl_val (d : ℕ) (u : Fin (2 ^ (d + 1))) :
    (dbl d u : ℕ) = if (u : ℕ) < 2 ^ d then 2 * (u : ℕ) else 2 * (u : ℕ) - 2 ^ (d + 1) := by
  have h2 := two_pow_succ d
  have hu := u.isLt
  show (2 * (u : ℕ)) % 2 ^ (d + 1) = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- $\delta(u) \to u$ is an edge of $H$. -/
theorem hedge_dbl (d : ℕ) (θ : Om d) (u : Fin (2 ^ (d + 1))) : HEdge d θ (dbl d u) u := by
  have h2 := two_pow_succ d
  have hu := u.isLt
  have hv := dbl_val d u
  by_cases h : (u : ℕ) < 2 ^ d
  · simp only [h, ↓reduceIte] at hv
    left
    apply Fin.ext
    rw [gS_val_even d θ _ (by rw [pairEl_val]; simp; omega), pairEl_val]
    simp
    omega
  · simp only [h, ↓reduceIte] at hv
    right
    apply Fin.ext
    rw [gS_val_even d θ _ (by rw [pairEl_val]; simp; omega), pairEl_val]
    simp
    omega

/-- For an edge $t \to u$ with even $t$, $t = \delta(u)$. -/
theorem dbl_of_hedge_even (d : ℕ) (θ : Om d) (t u : Fin (2 ^ (d + 1))) (ht : (t : ℕ) % 2 = 0)
    (htu : HEdge d θ t u) : dbl d u = t := by
  have h2 := two_pow_succ d
  have htl := t.isLt
  have hv := dbl_val d u
  apply Fin.ext
  rcases htu with h | h
  · have hu : (u : ℕ) = (t : ℕ) / 2 := by
      rw [h, gS_val_even d θ _ (by rw [pairEl_val]; simpa using ht), pairEl_val]; simp
    have hlt : (u : ℕ) < 2 ^ d := by omega
    simp only [hlt, ↓reduceIte] at hv
    omega
  · have hu : (u : ℕ) = ((t : ℕ) + 2 ^ (d + 1)) / 2 := by
      rw [h, gS_val_even d θ _ (by rw [pairEl_val]; simp; omega), pairEl_val]; simp
    have hlt : ¬ (u : ℕ) < 2 ^ d := by omega
    simp only [hlt, ↓reduceIte] at hv
    omega

theorem mem_clos (d : ℕ) (K : Finset (Fin (2 ^ (d + 1)))) (u : Fin (2 ^ (d + 1))) :
    u ∈ clos d K ↔ ∃ t ∈ K, ∃ i, i < d + 2 ∧ (2 ^ i * (t : ℕ)) % 2 ^ (d + 1) = (u : ℕ) := by
  simp only [clos, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Fin.ext_iff]

theorem self_mem_clos (d : ℕ) (K : Finset (Fin (2 ^ (d + 1)))) (k : Fin (2 ^ (d + 1))) (hk : k ∈ K) :
    k ∈ clos d K := by
  rw [mem_clos]
  exact ⟨k, hk, 0, by omega, by simpa using Nat.mod_eq_of_lt k.isLt⟩

theorem mul_two_mod (P x : ℕ) : (2 * (x % P)) % P = (2 * x) % P := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- The closure is closed under $\delta$. -/
theorem dbl_mem_clos (d : ℕ) (K : Finset (Fin (2 ^ (d + 1)))) (u : Fin (2 ^ (d + 1)))
    (hu : u ∈ clos d K) : dbl d u ∈ clos d K := by
  rw [mem_clos] at hu
  obtain ⟨k, hk, i, hi, hiu⟩ := hu
  by_cases hid : i + 1 < d + 2
  · rw [mem_clos]
    refine ⟨k, hk, i + 1, hid, ?_⟩
    show (2 ^ (i + 1) * (k : ℕ)) % 2 ^ (d + 1) = (2 * (u : ℕ)) % 2 ^ (d + 1)
    rw [← hiu, mul_two_mod, show 2 ^ (i + 1) * (k : ℕ) = 2 * (2 ^ i * (k : ℕ)) by ring]
  · have hi' : i = d + 1 := by omega
    have hu0 : (u : ℕ) = 0 := by
      rw [← hiu, hi']; exact Nat.mul_mod_right _ _
    have : dbl d u = u := by
      apply Fin.ext
      show (2 * (u : ℕ)) % 2 ^ (d + 1) = (u : ℕ)
      rw [hu0]; simp
    rw [this, mem_clos]
    exact ⟨k, hk, i, hi, hiu⟩

/-- The odd elements of the closure are elements of $K$. -/
theorem odd_of_mem_clos (d : ℕ) (K : Finset (Fin (2 ^ (d + 1)))) (u : Fin (2 ^ (d + 1)))
    (hu : u ∈ clos d K) (huo : (u : ℕ) % 2 = 1) : u ∈ K := by
  rw [mem_clos] at hu
  obtain ⟨k, hk, i, -, hiu⟩ := hu
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    have : u = k := by
      apply Fin.ext
      rw [← hiu]; simpa using Nat.mod_eq_of_lt k.isLt
    rw [this]; exact hk
  · exfalso
    have hdvd : 2 ∣ 2 ^ (d + 1) := dvd_pow_self 2 (by omega)
    have h1 : (2 ^ i * (k : ℕ)) % 2 ^ (d + 1) % 2 = (2 ^ i * (k : ℕ)) % 2 :=
      Nat.mod_mod_of_dvd _ hdvd
    have h2 : (2 ^ i * (k : ℕ)) % 2 = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [show 2 ^ (j + 1) * (k : ℕ) = 2 * (2 ^ j * (k : ℕ)) by ring]
      exact Nat.mul_mod_right 2 _
    rw [hiu] at h1
    omega

/-- The closure of the odd elements outside a closed $D$ is disjoint from $D$. -/
theorem clos_disjoint (d : ℕ) (θ : Om d) (D : Finset (Fin (2 ^ (d + 1)))) (hD : HClosed d θ D)
    (u : Fin (2 ^ (d + 1))) (hu : u ∈ clos d (oddH d \ D)) : u ∉ D := by
  have hpre : ∀ x : Fin (2 ^ (d + 1)), dbl d x ∈ D → x ∈ D :=
    fun x hx => hD _ hx _ (hedge_dbl d θ x)
  rw [mem_clos] at hu
  obtain ⟨k, hk, i, -, hiu⟩ := hu
  have hkD : k ∉ D := (Finset.mem_sdiff.mp hk).2
  have key : ∀ j : ℕ, (⟨(2 ^ j * (k : ℕ)) % 2 ^ (d + 1), Nat.mod_lt _ (by positivity)⟩ :
      Fin (2 ^ (d + 1))) ∉ D := by
    intro j
    induction j with
    | zero =>
      have : (⟨(2 ^ 0 * (k : ℕ)) % 2 ^ (d + 1), Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (d + 1))) = k := by
        apply Fin.ext; simpa using Nat.mod_eq_of_lt k.isLt
      rw [this]; exact hkD
    | succ j ih =>
      intro hmem
      apply ih
      apply hpre
      have : dbl d ⟨(2 ^ j * (k : ℕ)) % 2 ^ (d + 1), Nat.mod_lt _ (by positivity)⟩ =
          ⟨(2 ^ (j + 1) * (k : ℕ)) % 2 ^ (d + 1), Nat.mod_lt _ (by positivity)⟩ := by
        apply Fin.ext
        show (2 * ((2 ^ j * (k : ℕ)) % 2 ^ (d + 1))) % 2 ^ (d + 1) = (2 ^ (j + 1) * (k : ℕ)) % 2 ^ (d + 1)
        rw [mul_two_mod, show 2 ^ (j + 1) * (k : ℕ) = 2 * (2 ^ j * (k : ℕ)) by ring]
      rw [this]; exact hmem
  have : u = ⟨(2 ^ i * (k : ℕ)) % 2 ^ (d + 1), Nat.mod_lt _ (by positivity)⟩ := by
    apply Fin.ext; exact hiu.symm
  rw [this]; exact key i

/-- The $2\lvert S\rvert$ coordinates of the odd pairs $S$ ($t$ and $t + N$). -/
noncomputable def pc (d : ℕ) (S : Finset (Fin (2 ^ (d + 1)))) : Finset (Fin (2 ^ (d + 2))) :=
  S.image (fun t => pairEl d t false) ∪ S.image (fun t => pairEl d t true)

theorem pc_card (d : ℕ) (S : Finset (Fin (2 ^ (d + 1)))) : (pc d S).card = 2 * S.card := by
  have h2 := two_pow_succ d
  have hinj : ∀ b : Bool, (S.image (fun t => pairEl d t b)).card = S.card := by
    intro b
    apply Finset.card_image_of_injOn
    intro x _ y _ hxy
    have := congrArg Fin.val hxy
    rw [pairEl_val, pairEl_val] at this
    apply Fin.ext
    omega
  have hdisj : Disjoint (S.image (fun t => pairEl d t false)) (S.image (fun t => pairEl d t true)) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hu'
    have := congrArg Fin.val hy
    have hxlt := x.isLt
    rw [pairEl_val, pairEl_val] at this
    simp at this
    omega
  unfold pc
  rw [Finset.card_union_of_disjoint hdisj, hinj, hinj]
  ring

end UZ3

open UZ3 in
/-- The closure $U'(K)$ of the odd elements $K$ of the complement of a closed $D$ is closed backward (the edge $\delta(u) \to u$ for $\delta(u) = 2u \bmod N$,
and the edges of even vertices are only the inverses of $\delta$). -/
theorem clos_backClosed (d : ℕ) (θ : Om d) (D : Finset (Fin (2 ^ (d + 1)))) (hD : HClosed d θ D)
    (t u : Fin (2 ^ (d + 1))) (htu : HEdge d θ t u) (hu : u ∈ clos d (oddH d \ D)) :
    t ∈ clos d (oddH d \ D) := by
  by_cases ht : (t : ℕ) % 2 = 0
  · rw [← dbl_of_hedge_even d θ t u ht htu]
    exact dbl_mem_clos d _ u hu
  · apply self_mem_clos
    refine Finset.mem_sdiff.mpr ⟨(mem_oddH d t).mpr (by omega), fun htD => ?_⟩
    exact clos_disjoint d θ D hD u hu (hD t htD u htu)

open UZ3 in
/-- For a fixed $K$ (a set of odd pairs), the probability that $U'(K)$ is closed backward is at most $(1 - \lvert U'(K)\rvert/N)^{N - 2\lvert K\rvert}$. -/
theorem backClosed_prob (d : ℕ) (K : Finset (Fin (2 ^ (d + 1)))) (hK : K ⊆ oddH d) :
    prθ d (fun θ => ∀ t u, HEdge d θ t u → u ∈ clos d K → t ∈ clos d K) ≤
      (1 - ((clos d K).card : ℝ) / (2 : ℝ) ^ (d + 1)) ^ (2 ^ (d + 1) - 2 * K.card) := by
  have hmono : prθ d (fun θ => ∀ t u, HEdge d θ t u → u ∈ clos d K → t ∈ clos d K) ≤
      prθ d (fun θ => ∀ s ∈ pc d (oddH d \ K), θ s ∈ (fun _ => (clos d K)ᶜ) s) := by
    apply prθ_mono
    intro θ hB s hs
    have key : ∀ t ∈ oddH d \ K, ∀ b : Bool, θ (pairEl d t b) ∈ (clos d K)ᶜ := by
      intro t ht b
      obtain ⟨hto, htK⟩ := Finset.mem_sdiff.mp ht
      have hto' : (t : ℕ) % 2 = 1 := (mem_oddH d t).mp hto
      rw [Finset.mem_compl]
      intro hmem
      have hedge : HEdge d θ t (gS d θ (pairEl d t b)) := by
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [gS_pairEl_odd d θ t hto' b] at hedge
      exact htK (odd_of_mem_clos d K t (hB t _ hedge hmem) hto')
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact key t ht false
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact key t ht true
  refine hmono.trans (le_of_eq ?_)
  rw [prθ_coords, Finset.prod_const]
  have hexp : (pc d (oddH d \ K)).card = 2 ^ (d + 1) - 2 * K.card := by
    have h2 := two_pow_succ d
    have hKc : K.card ≤ 2 ^ d := (oddH_card d) ▸ Finset.card_le_card hK
    rw [pc_card, Finset.card_sdiff_of_subset hK, oddH_card]
    omega
  have hc : (clos d K).card ≤ 2 ^ (d + 1) := by
    simpa using Finset.card_le_univ (clos d K)
  have hbase : (((clos d K)ᶜ.card : ℕ) : ℝ) / (2 : ℝ) ^ (d + 1) =
      1 - ((clos d K).card : ℝ) / (2 : ℝ) ^ (d + 1) := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hc]
    push_cast
    field_simp
  rw [hexp, hbase]

open UZ3 in
/-- **The form of lemma `Z41.z41_3` that is used** (`z41_3_stmt`). -/
theorem z41_3 : z41_3_stmt := by
  intro d k
  have hmono : prθ d (fun θ => ∃ D, IsHSink d θ D ∧ (∀ D', IsHSink d θ D' → D' = D) ∧
      (oddH d \ D).card = k) ≤
      prθ d (fun θ => ∃ K ∈ (oddH d).powersetCard k,
        ∀ t u, HEdge d θ t u → u ∈ clos d K → t ∈ clos d K) := by
    apply prθ_mono
    rintro θ ⟨D, hDs, -, hDk⟩
    exact ⟨oddH d \ D, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hDk⟩,
      fun t u htu hu => clos_backClosed d θ D hDs.2.1 t u htu hu⟩
  have hsum : ∑ K ∈ (oddH d).powersetCard k,
        prθ d (fun θ => ∀ t u, HEdge d θ t u → u ∈ clos d K → t ∈ clos d K) ≤ firstMoment d k := by
    unfold firstMoment
    apply Finset.sum_le_sum
    intro K hK
    obtain ⟨hKsub, hKk⟩ := Finset.mem_powersetCard.mp hK
    have := backClosed_prob d K hKsub
    rw [hKk] at this
    exact this
  exact hmono.trans ((prθ_exists_le d _ _).trans hsum)

end Collatz.Buchi.R3.Z41
