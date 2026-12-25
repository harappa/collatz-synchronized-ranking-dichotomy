/-
Implementation of the module `U_GF` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family).
Declarations: `Zit`, `gf_identity`, `zit_nonneg`, `zit_step_le`.

Route (the generating function of leaves):
* $\lvert U'_{d+1}(K)\rvert = \lvert K\rvert + \lvert U'_d(K \bmod 2^{d+1})\rvert$ ($K$ a set of odd pairs).
  $U'_{d+1}(K)$ is the disjoint union of $K$ (odd) and the doubled set of $U'_d(K \bmod 2^{d+1})$ (even).
* Sums over fibres: every fibre of the projection from odd residues $\bmod 2^{d+2}$ to $\bmod 2^{d+1}$ has two elements, and
  $\sum_{K} x^{\lvert K\rvert}G(\pi K) = \sum_{K'}((1+x)^2 - 1)^{\lvert K'\rvert}G(K')$.
* Hence $S_{d+1}(z) = S_d((1 + zw)^2 - 1)$, $S_0(z) = 1 + zw^2$, $Z_{d+1}(z) = Z_d((1 + wz)^2 - 1)$.
-/
import CollatzProof.Buchi.R3.Z41.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

/-- The recursion on the side of leaves: $Z_0 = z$, $Z_{j+1} = (1 + wZ_j)^2 - 1$. -/
noncomputable def Zit (w z : ℝ) : ℕ → ℝ
  | 0 => z
  | j + 1 => (1 + w * Zit w z j) ^ 2 - 1

namespace UGF

/-- $Z_{j+1}(z) = Z_j((1 + wz)^2 - 1)$ (iteration of the map $x \mapsto (1+wx)^2 - 1$). -/
theorem zit_succ_shift (w : ℝ) : ∀ (j : ℕ) (z : ℝ), Zit w z (j + 1) = Zit w ((1 + w * z) ^ 2 - 1) j
  | 0, z => by simp [Zit]
  | j + 1, z => by
      show (1 + w * Zit w z (j + 1)) ^ 2 - 1 = (1 + w * Zit w ((1 + w * z) ^ 2 - 1) j) ^ 2 - 1
      rw [zit_succ_shift w j z]

/-- **Sums over fibres**: when every fibre of the projection $\pi$ over $T$ consists of two distinct elements,
$\sum_{K \subseteq \pi^{-1}T} x^{\lvert K\rvert}G(\pi K) = \sum_{K' \subseteq T}((1+x)^2 - 1)^{\lvert K'\rvert}G(K')$. -/
theorem fiber_sum {α β : Type*} [DecidableEq α] [DecidableEq β] (π : α → β) (A : Finset α) (x : ℝ) :
    ∀ T : Finset β, (∀ b ∈ T, ∃ p q : α, p ≠ q ∧ A.filter (fun a => π a = b) = {p, q}) →
    ∀ G : Finset β → ℝ,
    ∑ K ∈ (A.filter (fun a => π a ∈ T)).powerset, x ^ K.card * G (K.image π) =
      ∑ K' ∈ T.powerset, ((1 + x) ^ 2 - 1) ^ K'.card * G K' := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G
    simp
  | insert b T hb ih =>
    intro hT G
    obtain ⟨p, q, hpq, hfib⟩ := hT b (Finset.mem_insert_self b T)
    have ih' := ih (fun b' hb' => hT b' (Finset.mem_insert_of_mem hb'))
    have hp : p ∈ A ∧ π p = b := by
      have : p ∈ A.filter (fun a => π a = b) := by rw [hfib]; simp
      simpa using this
    have hq : q ∈ A ∧ π q = b := by
      have : q ∈ A.filter (fun a => π a = b) := by rw [hfib]; simp
      simpa using this
    set S := A.filter (fun a => π a ∈ T) with hS
    have hsplit : A.filter (fun a => π a ∈ insert b T) = insert p (insert q S) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, hS]
      constructor
      · rintro ⟨ha, hab | haT⟩
        · have : a ∈ A.filter (fun a => π a = b) := Finset.mem_filter.2 ⟨ha, hab⟩
          rw [hfib] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨ha, haT⟩)
      · rintro (rfl | rfl | ⟨ha, haT⟩)
        · exact ⟨hp.1, Or.inl hp.2⟩
        · exact ⟨hq.1, Or.inl hq.2⟩
        · exact ⟨ha, Or.inr haT⟩
    have hqS : q ∉ S := by
      rw [hS, Finset.mem_filter]
      exact fun h => hb (hq.2 ▸ h.2)
    have hpS' : p ∉ S := by
      rw [hS, Finset.mem_filter]
      exact fun h => hb (hp.2 ▸ h.2)
    have hpS : p ∉ insert q S := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hpq, hpS'⟩
    rw [hsplit, Finset.sum_powerset_insert hpS, Finset.sum_powerset_insert hqS,
      Finset.sum_powerset_insert hqS, Finset.sum_powerset_insert hb]
    have e1 : ∑ K ∈ S.powerset, x ^ (insert q K).card * G ((insert q K).image π) =
        x * ∑ K ∈ S.powerset, x ^ K.card * G (insert b (K.image π)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K hK => ?_
      have hqK : q ∉ K := fun h => hqS (Finset.mem_powerset.1 hK h)
      rw [Finset.card_insert_of_notMem hqK, Finset.image_insert, hq.2, pow_succ]
      ring
    have e2 : ∑ K ∈ S.powerset, x ^ (insert p K).card * G ((insert p K).image π) =
        x * ∑ K ∈ S.powerset, x ^ K.card * G (insert b (K.image π)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K hK => ?_
      have hpK : p ∉ K := fun h => hpS' (Finset.mem_powerset.1 hK h)
      rw [Finset.card_insert_of_notMem hpK, Finset.image_insert, hp.2, pow_succ]
      ring
    have e3 : ∑ K ∈ S.powerset, x ^ (insert p (insert q K)).card *
          G ((insert p (insert q K)).image π) =
        x ^ 2 * ∑ K ∈ S.powerset, x ^ K.card * G (insert b (K.image π)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K hK => ?_
      have hqK : q ∉ K := fun h => hqS (Finset.mem_powerset.1 hK h)
      have hpK : p ∉ insert q K := by
        rw [Finset.mem_insert, not_or]
        exact ⟨hpq, fun h => hpS' (Finset.mem_powerset.1 hK h)⟩
      rw [Finset.card_insert_of_notMem hpK, Finset.card_insert_of_notMem hqK, Finset.image_insert,
        Finset.image_insert, hp.2, hq.2, Finset.insert_idem]
      ring
    have eR : ∑ K' ∈ T.powerset, ((1 + x) ^ 2 - 1) ^ (insert b K').card * G (insert b K') =
        ((1 + x) ^ 2 - 1) * ∑ K' ∈ T.powerset, ((1 + x) ^ 2 - 1) ^ K'.card * G (insert b K') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K' hK' => ?_
      have hbK : b ∉ K' := fun h => hb (Finset.mem_powerset.1 hK' h)
      rw [Finset.card_insert_of_notMem hbK, pow_succ]
      ring
    have i1 := ih' G
    have i2 := ih' (fun K => G (insert b K))
    rw [e1, e2, e3, eR, i1, i2]
    ring

/-- The projection $\bmod 2^{d+1}$: $\mathbb Z/2^{d+2} \to \mathbb Z/2^{d+1}$. -/
def proj (d : ℕ) (t : Fin (2 ^ (d + 2))) : Fin (2 ^ (d + 1)) :=
  ⟨(t : ℕ) % 2 ^ (d + 1), Nat.mod_lt _ (by positivity)⟩

/-- Doubling: $\mathbb Z/2^{d+1} \hookrightarrow \mathbb Z/2^{d+2}$. -/
def dbl (d : ℕ) : Fin (2 ^ (d + 1)) ↪ Fin (2 ^ (d + 2)) where
  toFun y := ⟨2 * (y : ℕ), by
    have h1 := y.isLt
    have h2 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [pow_succ]; ring
    omega⟩
  inj' a b h := by
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)

theorem dbl_val (d : ℕ) (y : Fin (2 ^ (d + 1))) : ((dbl d y : Fin (2 ^ (d + 2))) : ℕ) = 2 * (y : ℕ) :=
  rfl

/-- Arithmetic: $2 \cdot ((2^i (t \bmod P)) \bmod P) = 2^{i+1}t \bmod 2P$. -/
theorem dbl_mod (P i t : ℕ) : 2 * (2 ^ i * (t % P) % P) = 2 ^ (i + 1) * t % (2 * P) := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_mod_mul_left]
  congr 1
  ring

/-- $U'_{d+1}(K) = K \cup 2U'_d(\pi K)$. -/
theorem clos_succ_eq (d : ℕ) (K : Finset (Fin (2 ^ (d + 2)))) :
    clos (d + 1) K = K ∪ (clos d (K.image (proj d))).map (dbl d) := by
  have hP : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by rw [pow_succ]; ring
  ext x
  simp only [clos, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
    Finset.mem_map]
  constructor
  · rintro ⟨t, htK, i, hi, rfl⟩
    cases i with
    | zero =>
      left
      convert htK using 1
      ext
      simp [Nat.mod_eq_of_lt t.isLt]
    | succ i =>
      right
      refine ⟨⟨2 ^ i * (proj d t : ℕ) % 2 ^ (d + 1), Nat.mod_lt _ (by positivity)⟩,
        ⟨proj d t, ⟨t, htK, rfl⟩, i, by omega, rfl⟩, ?_⟩
      ext
      rw [dbl_val]
      simp only [proj]
      rw [dbl_mod, ← hP]
  · rintro (hx | ⟨y, ⟨t', ⟨t, htK, rfl⟩, i, hi, rfl⟩, rfl⟩)
    · refine ⟨x, hx, 0, by omega, ?_⟩
      ext
      simp [Nat.mod_eq_of_lt x.isLt]
    · refine ⟨t, htK, i + 1, by omega, ?_⟩
      ext
      rw [dbl_val]
      simp only [proj]
      rw [dbl_mod, ← hP]

/-- $\lvert U'_{d+1}(K)\rvert = \lvert K\rvert + \lvert U'_d(\pi K)\rvert$ ($K$ a set of odd pairs). -/
theorem clos_succ_card (d : ℕ) (K : Finset (Fin (2 ^ (d + 2)))) (hK : K ⊆ oddH (d + 1)) :
    (clos (d + 1) K).card = K.card + (clos d (K.image (proj d))).card := by
  rw [clos_succ_eq, Finset.card_union_of_disjoint, Finset.card_map]
  rw [Finset.disjoint_left]
  intro a haK haM
  have hodd : (a : ℕ) % 2 = 1 := by
    have := hK haK
    simp only [oddH, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  rw [Finset.mem_map] at haM
  obtain ⟨y, -, rfl⟩ := haM
  rw [dbl_val] at hodd
  omega

/-- The projection maps odd elements to odd elements: $\pi^{-1}(\text{odd pairs}) = $ odd pairs. -/
theorem filter_proj_eq (d : ℕ) :
    (oddH (d + 1)).filter (fun t => proj d t ∈ oddH d) = oddH (d + 1) := by
  apply Finset.filter_true_of_mem
  intro t ht
  simp only [oddH, Finset.mem_filter, Finset.mem_univ, true_and, proj] at ht ⊢
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.succ_ne_zero d))]
  exact ht

/-- The fibres of the projection are the two-element sets $\{b, b + 2^{d+1}\}$. -/
theorem fiber_two (d : ℕ) :
    ∀ b ∈ oddH d, ∃ p q : Fin (2 ^ (d + 2)), p ≠ q ∧
      (oddH (d + 1)).filter (fun a => proj d a = b) = {p, q} := by
  intro b hb
  have hb2 : (b : ℕ) % 2 = 1 := by
    simp only [oddH, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact hb
  have hbl := b.isLt
  have hP : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [pow_succ]; ring
  have hQ : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
  refine ⟨⟨b, by omega⟩, ⟨b + 2 ^ (d + 1), by omega⟩, ?_, ?_⟩
  · intro h
    simp only [Fin.mk.injEq] at h
    have : 0 < 2 ^ (d + 1) := by positivity
    omega
  · ext t
    simp only [oddH, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, proj, Fin.ext_iff]
    have htl := t.isLt
    constructor
    · rintro ⟨-, h⟩
      by_cases ht : (t : ℕ) < 2 ^ (d + 1)
      · left
        rw [Nat.mod_eq_of_lt ht] at h
        exact h
      · right
        have h' : (t : ℕ) % 2 ^ (d + 1) = (t : ℕ) - 2 ^ (d + 1) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    · rintro (h | h)
      · rw [h, Nat.mod_eq_of_lt hbl]
        exact ⟨hb2, rfl⟩
      · rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hbl]
        refine ⟨?_, rfl⟩
        omega

/-- The form of the identity of generating functions uniform in $z$ (induction on $d$). -/
theorem gf_aux (w : ℝ) (d : ℕ) : ∀ z : ℝ,
    ∑ K ∈ (oddH d).powerset, z ^ K.card * w ^ (clos d K).card = 1 + w ^ 2 * Zit w z d := by
  induction d with
  | zero =>
    intro z
    have h1 : (oddH 0).powerset = {∅, {⟨1, by norm_num⟩}} := by decide
    have h2 : (clos 0 {⟨1, by norm_num⟩}).card = 2 := by decide
    have hne : (∅ : Finset (Fin (2 ^ (0 + 1)))) ≠ {⟨1, by norm_num⟩} := by decide
    rw [h1, Finset.sum_pair hne, h2]
    simp [Zit, clos]
    ring
  | succ d ih =>
    intro z
    calc ∑ K ∈ (oddH (d + 1)).powerset, z ^ K.card * w ^ (clos (d + 1) K).card
        = ∑ K ∈ (oddH (d + 1)).powerset,
            (z * w) ^ K.card * w ^ (clos d (K.image (proj d))).card := by
          refine Finset.sum_congr rfl fun K hK => ?_
          rw [clos_succ_card d K (Finset.mem_powerset.1 hK)]
          ring
      _ = ∑ K' ∈ (oddH d).powerset, ((1 + z * w) ^ 2 - 1) ^ K'.card * w ^ (clos d K').card := by
          have h := fiber_sum (proj d) (oddH (d + 1)) (z * w) (oddH d) (fiber_two d)
            (fun K' => w ^ (clos d K').card)
          rw [filter_proj_eq d] at h
          exact h
      _ = 1 + w ^ 2 * Zit w ((1 + z * w) ^ 2 - 1) d := ih _
      _ = 1 + w ^ 2 * Zit w z (d + 1) := by rw [zit_succ_shift, mul_comm z w]

end UGF

/-- **The identity of the generating function of leaves**: $\sum_{K \subseteq \mathrm{odd}} z^{\lvert K\rvert}w^{\lvert U'(K)\rvert} = 1 + w^2 Z_d$
($\lvert U'(K)\rvert = 1 + \sum_{j=1}^{d+1}\lvert K \bmod 2^j\rvert$ for $K \ne \emptyset$; fold from the top digit down to $K \bmod 2^d$). -/
theorem gf_identity (d : ℕ) (z w : ℝ) :
    ∑ K ∈ (oddH d).powerset, z ^ K.card * w ^ (clos d K).card = 1 + w ^ 2 * Zit w z d :=
  UGF.gf_aux w d z

/-- $Z_j \ge 0$. -/
theorem zit_nonneg (w z : ℝ) (hw : 0 ≤ w) (hz : 0 ≤ z) (j : ℕ) : 0 ≤ Zit w z j := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    show 0 ≤ (1 + w * Zit w z j) ^ 2 - 1
    have h : 0 ≤ w * Zit w z j := mul_nonneg hw ih
    nlinarith

/-- $1 + wZ_{j+1} \le (1 + wZ_j)^2$ ($0 \le w \le 1$). Hence $\ln(1 + wZ_d)/2^d$ decreases in $d$. -/
theorem zit_step_le (w z : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : 0 ≤ z) (j : ℕ) :
    1 + w * Zit w z (j + 1) ≤ (1 + w * Zit w z j) ^ 2 := by
  have h := zit_nonneg w z hw0 hz (j + 1)
  have e : Zit w z (j + 1) = (1 + w * Zit w z j) ^ 2 - 1 := rfl
  have h2 : w * Zit w z (j + 1) ≤ Zit w z (j + 1) := by
    have := mul_le_mul_of_nonneg_right hw1 h
    linarith
  linarith

end Collatz.Buchi.R3.Z41
