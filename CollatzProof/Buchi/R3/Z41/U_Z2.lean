/-
Implementation of the module `U_Z2` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family).
Source: proposition `Z41.z41_2` in the written proof (in its corrected form: the constant depends on $\varepsilon$).

Route:
* `z2_small_closed`: sum over the number $a$ of odd elements ($1 \le a \le (1/2-\varepsilon)n$; $a \ge 1$ by lemma `Z41.z41_1` (i)), and use
  lemma `Z41.z41_1` (ii) (`z41_1`) and the first sum (`z2_sum_small`).
* `z2_two_disjoint`: sum over the odd parts $S$, $S'$ of two disjoint closed sets. "There is a closed set with odd part $S$" depends only on
  the coordinates $\{t, t+N : t \in S\}$ (the edges of even vertices are deterministic), so if $S \cap S' = \emptyset$ the probability is a product by `prθ_indep`,
  and each factor is bounded by `closedOdd_prob`. The number $\binom{n}{a}\binom{n-a}{b}$ of pairs with $\lvert S\rvert = a$, $\lvert S'\rvert = b$ comes from
  `Finset.sum_powerset_apply_card` applied twice. The sum is the second sum (`z2_sum_two`).
* `z41_2`: outside the two events above, a sink exists (`hsink_exists` applied to the whole set), and two different sinks are disjoint closed sets, both of whose
  odd parts exceed $(1/2-\varepsilon)n \ge 2n/5$, a contradiction; hence the sink is unique. A nonempty closed set contains a sink, which is
  the unique sink.
-/
import CollatzProof.Buchi.R3.Z41.Statements
import CollatzProof.Buchi.R3.Z41.U_PROB
import CollatzProof.Buchi.R3.Z41.U_PAIR
import CollatzProof.Buchi.R3.Z41.U_Z1
import CollatzProof.Buchi.R3.Z41.U_ENT

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

namespace UZ2

theorem mem_oddH (d : ℕ) (t : Fin (2 ^ (d + 1))) : t ∈ oddH d ↔ (t : ℕ) % 2 = 1 := by
  simp [oddH]

/-- There are $n = 2^d$ odd pairs. -/
theorem card_oddH (d : ℕ) : (oddH d).card = 2 ^ d := by
  have h2 : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
  have h : ∀ i : Fin (2 ^ d), 2 * (i : ℕ) + 1 < 2 ^ (d + 1) := fun i => by
    have := i.isLt; omega
  let f : Fin (2 ^ d) ↪ Fin (2 ^ (d + 1)) :=
    ⟨fun i => ⟨2 * (i : ℕ) + 1, h i⟩, fun i j hij => by
      simp only [Fin.mk.injEq] at hij
      exact Fin.ext (by omega)⟩
  have hmap : oddH d = Finset.univ.map f := by
    ext t
    rw [mem_oddH, Finset.mem_map]
    constructor
    · intro ht
      have hlt : (t : ℕ) / 2 < 2 ^ d := by have := t.isLt; omega
      refine ⟨⟨(t : ℕ) / 2, hlt⟩, Finset.mem_univ _, Fin.ext ?_⟩
      show 2 * ((t : ℕ) / 2) + 1 = t
      omega
    · rintro ⟨i, -, rfl⟩
      show (2 * (i : ℕ) + 1) % 2 = 1
      omega
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem pairEl_mod_two (d : ℕ) (t : Fin (2 ^ (d + 1))) (b : Bool) :
    (pairEl d t b : ℕ) % 2 = (t : ℕ) % 2 := by
  have h2 : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
  cases b
  · simp [pairEl]
  · show ((t : ℕ) + 2 ^ (d + 1)) % 2 = (t : ℕ) % 2
    omega

theorem pairEl_mod (d : ℕ) (t : Fin (2 ^ (d + 1))) (b : Bool) :
    (pairEl d t b : ℕ) % 2 ^ (d + 1) = t := by
  cases b
  · show ((t : ℕ) + 0) % 2 ^ (d + 1) = t
    rw [add_zero]
    exact Nat.mod_eq_of_lt t.isLt
  · show ((t : ℕ) + 2 ^ (d + 1)) % 2 ^ (d + 1) = t
    rw [Nat.add_mod_right]
    exact Nat.mod_eq_of_lt t.isLt

theorem gS_congr (d : ℕ) (θ θ' : Om d) (s : Fin (2 ^ (d + 2)))
    (h : (s : ℕ) % 2 = 0 ∨ θ s = θ' s) : gS d θ s = gS d θ' s := by
  unfold gS
  split_ifs with hs
  · rfl
  · exact h.resolve_left hs

/-- The coordinates $\{t, t + N : t \in S\}$ of the odd pairs $S$. -/
def coordsOf (d : ℕ) (S : Finset (Fin (2 ^ (d + 1)))) : Finset (Fin (2 ^ (d + 2))) :=
  S.biUnion fun t => {pairEl d t false, pairEl d t true}

theorem mem_coordsOf (d : ℕ) (S : Finset (Fin (2 ^ (d + 1)))) (s : Fin (2 ^ (d + 2))) :
    s ∈ coordsOf d S ↔ ∃ t ∈ S, ∃ b : Bool, s = pairEl d t b := by
  simp only [coordsOf, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, ht, h | h⟩
    · exact ⟨t, ht, false, h⟩
    · exact ⟨t, ht, true, h⟩
  · rintro ⟨t, ht, b, h⟩
    refine ⟨t, ht, ?_⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h

/-- The coordinates of disjoint odd parts are disjoint. -/
theorem coordsOf_disj (d : ℕ) (S S' : Finset (Fin (2 ^ (d + 1)))) (h : Disjoint S S')
    (s : Fin (2 ^ (d + 2))) (hs : s ∈ coordsOf d S') : s ∉ coordsOf d S := by
  intro hs'
  rw [mem_coordsOf] at hs hs'
  obtain ⟨t, ht, b, rfl⟩ := hs
  obtain ⟨t', ht', b', he⟩ := hs'
  have h1 := pairEl_mod d t b
  rw [he, pairEl_mod] at h1
  have : t' = t := Fin.ext h1
  subst this
  exact Finset.disjoint_left.1 h ht' ht

/-- Locality: the event that there is a closed set with odd part $S$ depends only on the coordinates `coordsOf d S`. -/
theorem closedOdd_local (d : ℕ) (S : Finset (Fin (2 ^ (d + 1)))) (θ θ' : Om d)
    (h : ∀ s ∈ coordsOf d S, θ s = θ' s) :
    (∃ T, HClosed d θ T ∧ T ∩ oddH d = S) ↔ (∃ T, HClosed d θ' T ∧ T ∩ oddH d = S) := by
  have hedge : ∀ T : Finset (Fin (2 ^ (d + 1))), T ∩ oddH d = S → ∀ t ∈ T, ∀ u,
      HEdge d θ t u ↔ HEdge d θ' t u := by
    intro T hT t ht u
    have hg : ∀ b, gS d θ (pairEl d t b) = gS d θ' (pairEl d t b) := by
      intro b
      apply gS_congr
      rcases Nat.mod_two_eq_zero_or_one (t : ℕ) with h0 | h1
      · left; rw [pairEl_mod_two]; exact h0
      · right
        apply h
        rw [mem_coordsOf]
        refine ⟨t, ?_, b, rfl⟩
        rw [← hT]
        exact Finset.mem_inter.2 ⟨ht, (mem_oddH d t).2 h1⟩
    unfold HEdge
    rw [hg false, hg true]
  constructor
  · rintro ⟨T, hc, hT⟩
    refine ⟨T, fun t ht u hu => hc t ht u ((hedge T hT t ht u).2 hu), hT⟩
  · rintro ⟨T, hc, hT⟩
    refine ⟨T, fun t ht u hu => hc t ht u ((hedge T hT t ht u).1 hu), hT⟩

/-- A closed set is closed under reachability. -/
theorem hclosed_reach (d : ℕ) (θ : Om d) (T : Finset (Fin (2 ^ (d + 1)))) (hc : HClosed d θ T)
    (t u : Fin (2 ^ (d + 1))) (ht : t ∈ T) (h : HReach d θ t u) : u ∈ T := by
  induction h with
  | refl => exact ht
  | tail _ hbc ih => exact hc _ ih _ hbc

/-- If a sink $D$ meets a closed set $T$, then $D \subseteq T$. -/
theorem sink_subset (d : ℕ) (θ : Om d) (D T : Finset (Fin (2 ^ (d + 1)))) (hD : IsHSink d θ D)
    (hc : HClosed d θ T) (t : Fin (2 ^ (d + 1))) (htD : t ∈ D) (htT : t ∈ T) : D ⊆ T := by
  intro u hu
  exact hclosed_reach d θ T hc t u htT (hD.2.2 t htD u hu)

/-- The sum over subsets of a function determined by the size (with a size condition $c$): $\sum_{S \subseteq X,\ c(\lvert S\rvert)} f(\lvert S\rvert)
= \sum_{k,\ c(k)}\binom{\lvert X\rvert}{k}f(k)$. -/
theorem sum_powerset_filter_card {α : Type} (X : Finset α) (c : ℕ → Prop) [DecidablePred c] (f : ℕ → ℝ) :
    ∑ S ∈ X.powerset.filter (fun S => c S.card), f S.card =
      ∑ k ∈ (Finset.range (X.card + 1)).filter c, (X.card.choose k : ℝ) * f k := by
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [Finset.sum_powerset_apply_card (fun k => if c k then f k else 0)]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp [nsmul_eq_mul]

/-- Counting disjoint pairs: $\sum_{S, S'}G(\lvert S\rvert)G(\lvert S'\rvert) = \sum_{a, b}\binom{m}{a}\binom{m-a}{b}G(a)G(b)$. -/
theorem count_pairs {α : Type} [DecidableEq α] (O : Finset α) (c : ℕ → Prop) [DecidablePred c] (G : ℕ → ℝ) :
    ∑ S ∈ O.powerset.filter (fun S => c S.card),
        ∑ S' ∈ (O \ S).powerset.filter (fun S' => c S'.card), G S.card * G S'.card =
      ∑ a ∈ (Finset.range (O.card + 1)).filter c, ∑ b ∈ (Finset.range (O.card + 1 - a)).filter c,
        (O.card.choose a : ℝ) * ((O.card - a).choose b : ℝ) * G a * G b := by
  have hin : ∀ S ∈ O.powerset.filter (fun S => c S.card),
      ∑ S' ∈ (O \ S).powerset.filter (fun S' => c S'.card), G S.card * G S'.card =
        G S.card * ∑ b ∈ (Finset.range (O.card - S.card + 1)).filter c,
          ((O.card - S.card).choose b : ℝ) * G b := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    rw [← Finset.mul_sum, sum_powerset_filter_card (O \ S) c G, Finset.card_sdiff_of_subset hS.1]
  rw [Finset.sum_congr rfl hin]
  rw [sum_powerset_filter_card O c (fun a => G a * ∑ b ∈ (Finset.range (O.card - a + 1)).filter c,
    ((O.card - a).choose b : ℝ) * G b)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_filter, Finset.mem_range] at ha
  rw [show O.card + 1 - a = O.card - a + 1 by omega, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

end UZ2

/-- Small closed sets have probability $O_\varepsilon(1/N)$. -/
theorem z2_small_closed (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) : ∃ C : ℝ, ∀ d : ℕ,
    prθ d (fun θ => ∃ T : Finset (Fin (2 ^ (d + 1))), T.Nonempty ∧ HClosed d θ T ∧
      ((T ∩ oddH d).card : ℝ) ≤ (1 / 2 - ε) * (2 : ℝ) ^ d) ≤ C / (2 : ℝ) ^ (d + 1) := by
  obtain ⟨C, hC⟩ := z2_sum_small ε hε hε'
  refine ⟨2 * C, fun d => ?_⟩
  have hcast : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by norm_num
  have hn1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hmono : prθ d (fun θ => ∃ T : Finset (Fin (2 ^ (d + 1))), T.Nonempty ∧ HClosed d θ T ∧
      ((T ∩ oddH d).card : ℝ) ≤ (1 / 2 - ε) * (2 : ℝ) ^ d) ≤
      prθ d (fun θ => ∃ a ∈ (Finset.Icc 1 (2 ^ d)).filter
          (fun a : ℕ => (a : ℝ) ≤ (1 / 2 - ε) * ((2 ^ d : ℕ) : ℝ)),
        ∃ T, T.Nonempty ∧ HClosed d θ T ∧ (T ∩ oddH d).card = a) := by
    apply prθ_mono
    rintro θ ⟨T, hne, hc, hcard⟩
    refine ⟨(T ∩ oddH d).card, ?_, T, hne, hc, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h1 := closed_card_le d θ T hc
      have h2 : 1 ≤ T.card := Finset.card_pos.2 hne
      omega
    · have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := oddH d))
      rw [UZ2.card_oddH] at h3
      exact h3
    · rw [hcast]; exact hcard
  have hsum := prθ_exists_le d ((Finset.Icc 1 (2 ^ d)).filter
      (fun a : ℕ => (a : ℝ) ≤ (1 / 2 - ε) * ((2 ^ d : ℕ) : ℝ)))
    (fun a θ => ∃ T, T.Nonempty ∧ HClosed d θ T ∧ (T ∩ oddH d).card = a)
  have hterm : ∀ a ∈ (Finset.Icc 1 (2 ^ d)).filter
      (fun a : ℕ => (a : ℝ) ≤ (1 / 2 - ε) * ((2 ^ d : ℕ) : ℝ)),
      prθ d (fun θ => ∃ T, T.Nonempty ∧ HClosed d θ T ∧ (T ∩ oddH d).card = a) ≤
        ((2 ^ d).choose a : ℝ) * ((a : ℝ) / ((2 ^ d : ℕ) : ℝ)) ^ (2 * a) := by
    intro a _
    rw [hcast]
    exact z41_1.2 d a
  have hfin : C / ((2 ^ d : ℕ) : ℝ) = 2 * C / (2 : ℝ) ^ (d + 1) := by
    rw [hcast, pow_succ]; field_simp
  calc _ ≤ _ := hmono
    _ ≤ _ := hsum
    _ ≤ ∑ a ∈ (Finset.Icc 1 (2 ^ d)).filter (fun a : ℕ => (a : ℝ) ≤ (1 / 2 - ε) * ((2 ^ d : ℕ) : ℝ)),
          ((2 ^ d).choose a : ℝ) * ((a : ℝ) / ((2 ^ d : ℕ) : ℝ)) ^ (2 * a) := Finset.sum_le_sum hterm
    _ ≤ C / ((2 ^ d : ℕ) : ℝ) := hC (2 ^ d) hn1
    _ = 2 * C / (2 : ℝ) ^ (d + 1) := hfin

namespace UZ2

/-- The event that there is a closed set with odd part $S$. -/
def evS (d : ℕ) (S : Finset (Fin (2 ^ (d + 1)))) (θ : Om d) : Prop :=
  ∃ T, HClosed d θ T ∧ T ∩ oddH d = S

/-- $G(k) = (k/n)^{2k}$ ($n = 2^d$). -/
noncomputable def Gk (d k : ℕ) : ℝ := ((k : ℝ) / ((2 ^ d : ℕ) : ℝ)) ^ (2 * k)

/-- The size condition $k > 2n/5$. -/
abbrev cBig (d k : ℕ) : Prop := (2 / 5 : ℝ) * ((2 ^ d : ℕ) : ℝ) < (k : ℝ)

theorem Gk_nonneg (d k : ℕ) : 0 ≤ Gk d k := by unfold Gk; positivity

theorem evS_prob (d : ℕ) (S : Finset (Fin (2 ^ (d + 1)))) (hS : S ⊆ oddH d) :
    prθ d (evS d S) ≤ Gk d S.card := by
  have hcast : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by norm_num
  unfold Gk
  rw [hcast]
  exact closedOdd_prob d S hS

/-- The two events of disjoint odd parts are independent: the probability is at most $G(\lvert S\rvert)G(\lvert S'\rvert)$. -/
theorem pair_prob_le (d : ℕ) (S S' : Finset (Fin (2 ^ (d + 1)))) (hS : S ⊆ oddH d) (hS' : S' ⊆ oddH d)
    (hSS' : Disjoint S S') :
    prθ d (fun θ => evS d S θ ∧ evS d S' θ) ≤ Gk d S.card * Gk d S'.card := by
  rw [prθ_indep d (coordsOf d S) (evS d S) (evS d S')
    (fun θ θ' h => closedOdd_local d S θ θ' h)
    (fun θ θ' h => closedOdd_local d S' θ θ' (fun s hs => h s (coordsOf_disj d S S' hSS' s hs)))]
  exact mul_le_mul (evS_prob d S hS) (evS_prob d S' hS') (prθ_nonneg _ _) (Gk_nonneg _ _)

end UZ2

/-- Two disjoint large closed sets have probability $O(1/N)$. -/
theorem z2_two_disjoint : ∃ C : ℝ, ∀ d : ℕ,
    prθ d (fun θ => ∃ T T' : Finset (Fin (2 ^ (d + 1))), Disjoint T T' ∧ HClosed d θ T ∧ HClosed d θ T' ∧
      (2 / 5 : ℝ) * (2 : ℝ) ^ d < ((T ∩ oddH d).card : ℝ) ∧
      (2 / 5 : ℝ) * (2 : ℝ) ^ d < ((T' ∩ oddH d).card : ℝ)) ≤ C / (2 : ℝ) ^ (d + 1) := by
  obtain ⟨C, hC⟩ := z2_sum_two
  refine ⟨2 * C, fun d => ?_⟩
  have hcast : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by norm_num
  have hn1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h1 : prθ d (fun θ => ∃ T T' : Finset (Fin (2 ^ (d + 1))), Disjoint T T' ∧ HClosed d θ T ∧
      HClosed d θ T' ∧ (2 / 5 : ℝ) * (2 : ℝ) ^ d < ((T ∩ oddH d).card : ℝ) ∧
      (2 / 5 : ℝ) * (2 : ℝ) ^ d < ((T' ∩ oddH d).card : ℝ)) ≤
      prθ d (fun θ => ∃ S ∈ (oddH d).powerset.filter (fun S => UZ2.cBig d S.card),
        ∃ S' ∈ (oddH d \ S).powerset.filter (fun S' => UZ2.cBig d S'.card),
          UZ2.evS d S θ ∧ UZ2.evS d S' θ) := by
    apply prθ_mono
    rintro θ ⟨T, T', hdisj, hc, hc', hcard, hcard'⟩
    refine ⟨T ∩ oddH d, ?_, T' ∩ oddH d, ?_, ⟨T, hc, rfl⟩, ⟨T', hc', rfl⟩⟩
    · rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.inter_subset_right, ?_⟩
      show (2 / 5 : ℝ) * ((2 ^ d : ℕ) : ℝ) < ((T ∩ oddH d).card : ℝ)
      rw [hcast]; exact hcard
    · rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_inter] at hx
        rw [Finset.mem_sdiff, Finset.mem_inter]
        exact ⟨hx.2, fun h => Finset.disjoint_left.1 hdisj h.1 hx.1⟩
      · show (2 / 5 : ℝ) * ((2 ^ d : ℕ) : ℝ) < ((T' ∩ oddH d).card : ℝ)
        rw [hcast]; exact hcard'
  have h2 := prθ_exists_le d ((oddH d).powerset.filter (fun S => UZ2.cBig d S.card))
    (fun S θ => ∃ S' ∈ (oddH d \ S).powerset.filter (fun S' => UZ2.cBig d S'.card),
      UZ2.evS d S θ ∧ UZ2.evS d S' θ)
  have h3 : ∀ S ∈ (oddH d).powerset.filter (fun S => UZ2.cBig d S.card),
      prθ d (fun θ => ∃ S' ∈ (oddH d \ S).powerset.filter (fun S' => UZ2.cBig d S'.card),
        UZ2.evS d S θ ∧ UZ2.evS d S' θ) ≤
        ∑ S' ∈ (oddH d \ S).powerset.filter (fun S' => UZ2.cBig d S'.card),
          UZ2.Gk d S.card * UZ2.Gk d S'.card := by
    intro S hS
    have h5 := prθ_exists_le d ((oddH d \ S).powerset.filter (fun S' => UZ2.cBig d S'.card))
      (fun S' θ => UZ2.evS d S θ ∧ UZ2.evS d S' θ)
    refine le_trans h5 (Finset.sum_le_sum ?_)
    intro S' hS'
    rw [Finset.mem_filter, Finset.mem_powerset] at hS hS'
    have hSS' : Disjoint S S' := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_sdiff.1 (hS'.1 hx')).2 hx
    have hS'odd : S' ⊆ oddH d := fun x hx => (Finset.mem_sdiff.1 (hS'.1 hx)).1
    exact UZ2.pair_prob_le d S S' hS.1 hS'odd hSS'
  have h4 := UZ2.count_pairs (oddH d) (UZ2.cBig d) (UZ2.Gk d)
  rw [UZ2.card_oddH] at h4
  have hfin : C / ((2 ^ d : ℕ) : ℝ) = 2 * C / (2 : ℝ) ^ (d + 1) := by
    rw [hcast, pow_succ]; field_simp
  have h6 := hC (2 ^ d) hn1
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ ∑ S ∈ (oddH d).powerset.filter (fun S => UZ2.cBig d S.card),
          ∑ S' ∈ (oddH d \ S).powerset.filter (fun S' => UZ2.cBig d S'.card),
            UZ2.Gk d S.card * UZ2.Gk d S'.card :=
        Finset.sum_le_sum h3
    _ = _ := h4
    _ ≤ C / ((2 ^ d : ℕ) : ℝ) := h6
    _ = 2 * C / (2 : ℝ) ^ (d + 1) := hfin

/-- **Proposition `Z41.z41_2`** (`z41_2_stmt`; in its corrected form, the constant depends on $\varepsilon$). -/
theorem z41_2 : z41_2_stmt := by
  intro ε hε hε'
  obtain ⟨C1, hC1⟩ := z2_small_closed ε hε hε'
  obtain ⟨C2, hC2⟩ := z2_two_disjoint
  refine ⟨C1 + C2, fun d => ?_⟩
  have hgood : ∀ θ : Om d,
      ¬ ((∃ T : Finset (Fin (2 ^ (d + 1))), T.Nonempty ∧ HClosed d θ T ∧
          ((T ∩ oddH d).card : ℝ) ≤ (1 / 2 - ε) * (2 : ℝ) ^ d) ∨
        (∃ T T' : Finset (Fin (2 ^ (d + 1))), Disjoint T T' ∧ HClosed d θ T ∧ HClosed d θ T' ∧
          (2 / 5 : ℝ) * (2 : ℝ) ^ d < ((T ∩ oddH d).card : ℝ) ∧
          (2 / 5 : ℝ) * (2 : ℝ) ^ d < ((T' ∩ oddH d).card : ℝ))) →
      ∃ D, IsHSink d θ D ∧ (∀ D', IsHSink d θ D' → D' = D) ∧
        (∀ T, T.Nonempty → HClosed d θ T → D ⊆ T) ∧ (1 / 2 - ε) * (2 : ℝ) ^ d < ((D ∩ oddH d).card : ℝ) := by
    intro θ hθ
    rw [not_or] at hθ
    obtain ⟨hb1, hb2⟩ := hθ
    have hbig : ∀ T : Finset (Fin (2 ^ (d + 1))), T.Nonempty → HClosed d θ T →
        (1 / 2 - ε) * (2 : ℝ) ^ d < ((T ∩ oddH d).card : ℝ) := by
      intro T hne hc
      by_contra h
      exact hb1 ⟨T, hne, hc, not_lt.1 h⟩
    have h25 : (2 / 5 : ℝ) * (2 : ℝ) ^ d ≤ (1 / 2 - ε) * (2 : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have huniv_ne : (Finset.univ : Finset (Fin (2 ^ (d + 1)))).Nonempty :=
      ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩
    have huniv_c : HClosed d θ Finset.univ := fun _ _ u _ => Finset.mem_univ u
    obtain ⟨D, -, hD⟩ := hsink_exists d θ Finset.univ huniv_ne huniv_c
    have huniq : ∀ D', IsHSink d θ D' → D' = D := by
      intro D' hD'
      by_contra hne
      have hdisj : Disjoint D D' := by
        rw [Finset.disjoint_left]
        intro t htD htD'
        apply hne
        exact Finset.Subset.antisymm (UZ2.sink_subset d θ D' D hD' hD.2.1 t htD' htD)
          (UZ2.sink_subset d θ D D' hD hD'.2.1 t htD htD')
      exact hb2 ⟨D, D', hdisj, hD.2.1, hD'.2.1, lt_of_le_of_lt h25 (hbig D hD.1 hD.2.1),
        lt_of_le_of_lt h25 (hbig D' hD'.1 hD'.2.1)⟩
    refine ⟨D, hD, huniq, ?_, hbig D hD.1 hD.2.1⟩
    intro T hne hc
    obtain ⟨D1, hD1T, hD1⟩ := hsink_exists d θ T hne hc
    rw [← huniq D1 hD1]
    exact hD1T
  have hN : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
  have hmono := prθ_mono d _ _ hgood
  rw [prθ_not] at hmono
  have hor := prθ_or_le d
    (fun θ => ∃ T : Finset (Fin (2 ^ (d + 1))), T.Nonempty ∧ HClosed d θ T ∧
      ((T ∩ oddH d).card : ℝ) ≤ (1 / 2 - ε) * (2 : ℝ) ^ d)
    (fun θ => ∃ T T' : Finset (Fin (2 ^ (d + 1))), Disjoint T T' ∧ HClosed d θ T ∧ HClosed d θ T' ∧
      (2 / 5 : ℝ) * (2 : ℝ) ^ d < ((T ∩ oddH d).card : ℝ) ∧
      (2 / 5 : ℝ) * (2 : ℝ) ^ d < ((T' ∩ oddH d).card : ℝ))
  have e1 := hC1 d
  have e2 := hC2 d
  have hsplit : (C1 + C2) / (2 : ℝ) ^ (d + 1) = C1 / (2 : ℝ) ^ (d + 1) + C2 / (2 : ℝ) ^ (d + 1) := add_div _ _ _
  rw [hsplit]
  linarith

end Collatz.Buchi.R3.Z41
