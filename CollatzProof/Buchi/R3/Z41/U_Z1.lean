/-
Implementation of the module `U_Z1` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family; lemma `Z41.z41_1`).
Source: the written proof.

* (i) `closed_card_le`: the two successors $e/2$, $e/2 + n$ of an even vertex $e$ are distinct, and the successors of all even vertices are
  $2\lvert E\rvert$ in number, injectively (split into the lower half and the upper half). For a closed $T$ they lie in $T$, so
  $2\lvert E\rvert \le \lvert T\rvert = \lvert E\rvert + \lvert T \cap \mathrm{odd}\rvert$.
* (ii) `closedOdd_prob`: $Z_S :=$ "the vertices whose forward closure along even edges only has its odd part in $S$" does not depend on
  $\theta$, is closed under even edges, and its odd part is in $S$, so $\lvert Z_S\rvert \le 2\lvert S\rvert$.
  A closed $T$ with odd part $S$ lies in $Z_S$, and the values at the $2\lvert S\rvert$ coordinates of the pairs of $S$ all lie in $Z_S$.
  By `prθ_coords`, $(\lvert Z_S\rvert/N)^{2\lvert S\rvert} \le (\lvert S\rvert/n)^{2\lvert S\rvert}$.
* `z41_1`: sum (ii) over the odd parts $S$ ($\lvert S\rvert = a$, $\binom{n}{a}$ of them) with `prθ_exists_le`.
-/
import CollatzProof.Buchi.R3.Z41.Statements
import CollatzProof.Buchi.R3.Z41.U_PROB

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

namespace UZ1

theorem two_pow_succ (d : ℕ) : 2 ^ (d + 1) = 2 * 2 ^ d := by
  rw [pow_succ]; ring

/-- The lower successor $e/2$ of an even vertex $e$. -/
def lo (d : ℕ) (e : Fin (2 ^ (d + 1))) : Fin (2 ^ (d + 1)) :=
  ⟨(e : ℕ) / 2, by have := e.isLt; have := two_pow_succ d; omega⟩

/-- The upper successor $e/2 + n$ of an even vertex $e$. -/
def hi (d : ℕ) (e : Fin (2 ^ (d + 1))) : Fin (2 ^ (d + 1)) :=
  ⟨(e : ℕ) / 2 + 2 ^ d, by have := e.isLt; have := two_pow_succ d; omega⟩

theorem gS_val_even (d : ℕ) (θ : Om d) (s : Fin (2 ^ (d + 2))) (hs : (s : ℕ) % 2 = 0) :
    (gS d θ s : ℕ) = (s : ℕ) / 2 := by
  unfold gS; simp only [hs, ite_true]

theorem gS_odd (d : ℕ) (θ : Om d) (s : Fin (2 ^ (d + 2))) (hs : ¬ (s : ℕ) % 2 = 0) :
    gS d θ s = θ s := by
  unfold gS; simp only [hs, ite_false]

theorem pairEl_val (d : ℕ) (t : Fin (2 ^ (d + 1))) (b : Bool) :
    (pairEl d t b : ℕ) = (t : ℕ) + (if b then 2 ^ (d + 1) else 0) := rfl

/-- The edges of $H$ at an even vertex are $e/2$ and $e/2 + n$. -/
theorem hedge_lo (d : ℕ) (θ : Om d) (e : Fin (2 ^ (d + 1))) (he : (e : ℕ) % 2 = 0) :
    HEdge d θ e (lo d e) := by
  left
  apply Fin.ext
  rw [gS_val_even d θ _ (by rw [pairEl_val]; simpa using he)]
  simp [lo, pairEl_val]

theorem hedge_hi (d : ℕ) (θ : Om d) (e : Fin (2 ^ (d + 1))) (he : (e : ℕ) % 2 = 0) :
    HEdge d θ e (hi d e) := by
  right
  apply Fin.ext
  have h2 := two_pow_succ d
  rw [gS_val_even d θ _ (by rw [pairEl_val]; simp; omega)]
  simp only [hi, pairEl_val, ite_true]
  omega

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

/-- **The counting of (i)**: a set $T$ closed under even edges has $\lvert T\rvert \le 2\lvert T \cap \mathrm{odd}\rvert$. -/
theorem evClosed_card_le (d : ℕ) (T : Finset (Fin (2 ^ (d + 1))))
    (hT : ∀ e ∈ T, (e : ℕ) % 2 = 0 → lo d e ∈ T ∧ hi d e ∈ T) :
    T.card ≤ 2 * (T ∩ oddH d).card := by
  have h2 := two_pow_succ d
  have hodd : T.filter (fun e : Fin (2 ^ (d + 1)) => ¬ (e : ℕ) % 2 = 0) = T ∩ oddH d := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_inter, mem_oddH]
    constructor
    · rintro ⟨h1, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by omega⟩
  have hsplit : (T.filter (fun e : Fin (2 ^ (d + 1)) => (e : ℕ) % 2 = 0)).card + (T ∩ oddH d).card =
      T.card := by
    rw [← hodd]; exact Finset.card_filter_add_card_filter_not _
  generalize hE : T.filter (fun e : Fin (2 ^ (d + 1)) => (e : ℕ) % 2 = 0) = E at hsplit
  have hEmem : ∀ e ∈ E, e ∈ T ∧ (e : ℕ) % 2 = 0 := by
    intro e he; rw [← hE] at he; exact Finset.mem_filter.mp he
  have hlo : (E.image (lo d)).card = E.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := (hEmem x hx).2
    have hy' := (hEmem y hy).2
    have := congrArg Fin.val hxy
    simp [lo] at this
    apply Fin.ext
    omega
  have hhi : (E.image (hi d)).card = E.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := (hEmem x hx).2
    have hy' := (hEmem y hy).2
    have := congrArg Fin.val hxy
    simp [hi] at this
    apply Fin.ext
    omega
  have hdisj : Disjoint (E.image (lo d)) (E.image (hi d)) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hu'
    have := congrArg Fin.val hy
    have hxlt := x.isLt
    simp [lo, hi] at this
    omega
  have hsub : E.image (lo d) ∪ E.image (hi d) ⊆ T := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      have hx' := hEmem x hx
      exact (hT x hx'.1 hx'.2).1
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      have hx' := hEmem x hx
      exact (hT x hx'.1 hx'.2).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hlo, hhi] at hcard
  omega

/-- Even edges (independent of $\theta$): from even $x$ to $x/2$ and $x/2 + n$. -/
def EvEdge (d : ℕ) (x y : Fin (2 ^ (d + 1))) : Prop :=
  (x : ℕ) % 2 = 0 ∧ (y = lo d x ∨ y = hi d x)

/-- $Z_S$: the set of vertices whose forward closure along even edges only has its odd part in $S$ (independent of $\theta$). -/
noncomputable def Zs (d : ℕ) (S : Finset (Fin (2 ^ (d + 1)))) : Finset (Fin (2 ^ (d + 1))) :=
  Finset.univ.filter fun v => ∀ w, Relation.ReflTransGen (EvEdge d) v w → w ∈ oddH d → w ∈ S

theorem Zs_card_le (d : ℕ) (S : Finset (Fin (2 ^ (d + 1)))) : (Zs d S).card ≤ 2 * S.card := by
  have hcl : ∀ e ∈ Zs d S, (e : ℕ) % 2 = 0 → lo d e ∈ Zs d S ∧ hi d e ∈ Zs d S := by
    intro e he he0
    have he' := (Finset.mem_filter.mp he).2
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw hwo => ?_⟩
      exact he' w (Relation.ReflTransGen.head ⟨he0, Or.inl rfl⟩ hw) hwo
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw hwo => ?_⟩
      exact he' w (Relation.ReflTransGen.head ⟨he0, Or.inr rfl⟩ hw) hwo
  have h1 := evClosed_card_le d (Zs d S) hcl
  have h2 : Zs d S ∩ oddH d ⊆ S := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvZ, hvo⟩
    exact (Finset.mem_filter.mp hvZ).2 v Relation.ReflTransGen.refl hvo
  have h3 := Finset.card_le_card h2
  omega

/-- A closed $T$ is closed under even edges. -/
theorem evClosed_of_closed (d : ℕ) (θ : Om d) (T : Finset (Fin (2 ^ (d + 1)))) (hT : HClosed d θ T) :
    ∀ e ∈ T, (e : ℕ) % 2 = 0 → lo d e ∈ T ∧ hi d e ∈ T :=
  fun e he he0 => ⟨hT e he _ (hedge_lo d θ e he0), hT e he _ (hedge_hi d θ e he0)⟩

/-- Reachability along even edges from a set closed under even edges stays in the set. -/
theorem evReach_mem (d : ℕ) (θ : Om d) (T : Finset (Fin (2 ^ (d + 1)))) (hT : HClosed d θ T)
    (v w : Fin (2 ^ (d + 1))) (hw : Relation.ReflTransGen (EvEdge d) v w) (hv : v ∈ T) : w ∈ T := by
  induction hw with
  | refl => exact hv
  | tail _ hxy ih =>
    obtain ⟨hx0, hy | hy⟩ := hxy
    · rw [hy]; exact (evClosed_of_closed d θ T hT _ ih hx0).1
    · rw [hy]; exact (evClosed_of_closed d θ T hT _ ih hx0).2

/-- A closed $T$ with odd part $S$ lies in $Z_S$. -/
theorem subset_Zs (d : ℕ) (θ : Om d) (T : Finset (Fin (2 ^ (d + 1)))) (hT : HClosed d θ T) :
    T ⊆ Zs d (T ∩ oddH d) := by
  intro v hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw hwo => ?_⟩
  exact Finset.mem_inter.mpr ⟨evReach_mem d θ T hT v w hw hv, hwo⟩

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

end UZ1

open UZ1 in
/-- **Lemma `Z41.z41_1` (i)**: a closed set $T$ of $H$ has $\lvert T\rvert \le 2\lvert T \cap \mathrm{odd}\rvert$. -/
theorem closed_card_le (d : ℕ) (θ : Om d) (T : Finset (Fin (2 ^ (d + 1)))) (hT : HClosed d θ T) :
    T.card ≤ 2 * (T ∩ oddH d).card :=
  evClosed_card_le d T (evClosed_of_closed d θ T hT)

open UZ1 in
/-- **The form of lemma `Z41.z41_1` (ii) with a fixed odd part**: the probability that there is a closed set whose odd part is exactly $S$ ($\lvert S\rvert = a$)
is at most $(a/n)^{2a}$ (the $2a$ edges of the odd pairs of $S$ go into $S \cup F(S)$, with $\lvert S \cup F(S)\rvert \le 2a$). -/
theorem closedOdd_prob (d : ℕ) (S : Finset (Fin (2 ^ (d + 1)))) (hS : S ⊆ oddH d) :
    prθ d (fun θ => ∃ T, HClosed d θ T ∧ T ∩ oddH d = S) ≤ ((S.card : ℝ) / 2 ^ d) ^ (2 * S.card) := by
  have hmono : prθ d (fun θ => ∃ T, HClosed d θ T ∧ T ∩ oddH d = S) ≤
      prθ d (fun θ => ∀ s ∈ pc d S, θ s ∈ (fun _ => Zs d S) s) := by
    apply prθ_mono
    rintro θ ⟨T, hT, hTS⟩ s hs
    have hZ : T ⊆ Zs d S := hTS ▸ subset_Zs d θ T hT
    have key : ∀ t ∈ S, ∀ b : Bool, θ (pairEl d t b) ∈ Zs d S := by
      intro t ht b
      have htT : t ∈ T := by
        rw [← hTS] at ht; exact (Finset.mem_inter.mp ht).1
      have hto : (t : ℕ) % 2 = 1 := (mem_oddH d t).mp (hS ht)
      have hedge : HEdge d θ t (gS d θ (pairEl d t b)) := by
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      have := hT t htT _ hedge
      rw [gS_pairEl_odd d θ t hto b] at this
      exact hZ this
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact key t ht false
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact key t ht true
  refine hmono.trans ?_
  rw [prθ_coords, Finset.prod_const, pc_card]
  apply pow_le_pow_left₀ (by positivity)
  have hZ : ((Zs d S).card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast Zs_card_le d S
  have hpos : (0 : ℝ) < 2 ^ d := by positivity
  have hp2 : (2 : ℝ) ^ (d + 1) = 2 * 2 ^ d := by ring
  rw [div_le_div_iff₀ (by positivity) hpos, hp2]
  nlinarith

open UZ1 in
/-- **Lemma `Z41.z41_1`** (`z41_1_stmt`). -/
theorem z41_1 : z41_1_stmt := by
  refine ⟨fun d θ T hT => closed_card_le d θ T hT, ?_⟩
  intro d a
  have hmono : prθ d (fun θ => ∃ T, T.Nonempty ∧ HClosed d θ T ∧ (T ∩ oddH d).card = a) ≤
      prθ d (fun θ => ∃ S ∈ (oddH d).powersetCard a, ∃ T, HClosed d θ T ∧ T ∩ oddH d = S) := by
    apply prθ_mono
    rintro θ ⟨T, -, hT, hTa⟩
    exact ⟨T ∩ oddH d, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hTa⟩, T, hT, rfl⟩
  have hsum : ∑ S ∈ (oddH d).powersetCard a, prθ d (fun θ => ∃ T, HClosed d θ T ∧ T ∩ oddH d = S)
      ≤ ∑ S ∈ (oddH d).powersetCard a, ((a : ℝ) / 2 ^ d) ^ (2 * a) := by
    apply Finset.sum_le_sum
    intro S hS
    obtain ⟨hSsub, hSa⟩ := Finset.mem_powersetCard.mp hS
    have := closedOdd_prob d S hSsub
    rw [hSa] at this
    exact this
  have heq : ∑ S ∈ (oddH d).powersetCard a, ((a : ℝ) / 2 ^ d) ^ (2 * a) =
      ((2 ^ d).choose a : ℝ) * ((a : ℝ) / 2 ^ d) ^ (2 * a) := by
    rw [Finset.sum_const, Finset.card_powersetCard, oddH_card, nsmul_eq_mul]
  exact hmono.trans ((prθ_exists_le d _ _).trans (hsum.trans heq.le))

end Collatz.Buchi.R3.Z41
