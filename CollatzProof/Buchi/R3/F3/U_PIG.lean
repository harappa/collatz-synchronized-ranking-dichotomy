/-
Implementation module `U_PIG` (the pigeonhole and one cutting step; steps 2 to 4 of the written proof).
-/
import CollatzProof.Buchi.R3.F3.U_SPL
import CollatzProof.Buchi.R3.F3.U_CAR

set_option autoImplicit false

namespace Collatz.Buchi.R3.F3

open Collatz.Buchi Collatz.Buchi.R3.F22a

theorem pos_of_ell {k y : ℕ} (h : 1 ≤ ell k y) : 0 < y := by
  rcases Nat.eq_zero_or_pos y with h0 | h0
  · rw [h0] at h; simp [ell] at h
  · exact h0

/-- Steps 2 and 3 in the written proof: cutting at cuts $i < j \le L$ with the same symbol $\sigma_i$. -/
theorem q1_step {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : AutoOn (encLowB k) R A) {r x : ℕ}
    (hmin : ∀ t, t ≤ r → Lq (Fintype.card σ) r + 1 ≤ ell k (T^[t] x)) :
    ∃ x' J, 1 ≤ J ∧ J ≤ Lq (Fintype.card σ) r ∧ (∀ t, t ≤ r → ell k (T^[t] x') + J = ell k (T^[t] x)) ∧
      ∀ d, 1 ≤ d → d ≤ r → (R (T^[d] x') x' ↔ R (T^[d] x) x) := by
  classical
  set L := Lq (Fintype.card σ) r with hL
  let sig : ℕ → (Fin r → ℤ) × (Fin r → σ) := fun i =>
    (fun t => Dl k i (T^[t.1] x) (T (T^[t.1] x)),
      fun t => A.evalFrom A.start ((encLowB k (T^[t.1 + 1] x) x).take i))
  have hmaps : Set.MapsTo sig ↑(Finset.range (L + 1))
      ↑((Fintype.piFinset fun _ : Fin r => Finset.Icc (-1 : ℤ) 2) ×ˢ (Finset.univ : Finset (Fin r → σ))) := by
    intro i _
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_univ,
      and_true]
    intro t
    exact Dl_mem hk i _
  have hcard : ((Fintype.piFinset fun _ : Fin r => Finset.Icc (-1 : ℤ) 2) ×ˢ
      (Finset.univ : Finset (Fin r → σ))).card < (Finset.range (L + 1)).card := by
    rw [Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fun, Finset.card_range,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    rw [hL, Lq, mul_pow]
    norm_num
  obtain ⟨i0, hi0, j0, hj0, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  obtain ⟨i, j, hij, hjL, hsig⟩ : ∃ i j, i < j ∧ j ≤ L ∧ sig i = sig j := by
    rw [Finset.mem_range] at hi0 hj0
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i0, j0, h, by omega, heq⟩
    · exact ⟨j0, i0, h, by omega, heq.symm⟩
  have hD : ∀ t, t < r → Dl k i (T^[t] x) (T (T^[t] x)) = Dl k j (T^[t] x) (T (T^[t] x)) :=
    fun t ht => congrFun (congrArg Prod.fst hsig) ⟨t, ht⟩
  have hS : ∀ t, t < r → A.evalFrom A.start ((encLowB k (T^[t + 1] x) x).take i) =
      A.evalFrom A.start ((encLowB k (T^[t + 1] x) x).take j) :=
    fun t ht => congrFun (congrArg Prod.snd hsig) ⟨t, ht⟩
  have hit := iter_sp (r := r) hk hD
  refine ⟨sp k i j x, j - i, by omega, by omega, ?_, ?_⟩
  · intro t ht
    rw [hit t ht]
    exact ell_sp hk hij.le (by have := hmin t ht; omega)
  · intro d hd1 hd2
    have hj_d : j < ell k (T^[d] x) := by have := hmin d hd2; omega
    have hj_0 : j < ell k x := by have := hmin 0 (Nat.zero_le _); simp at this; omega
    rw [hit d hd2]
    have hp1 := sp_pos hk hij.le hj_d
    have hp0 := sp_pos hk hij.le hj_0
    have hpd : 0 < T^[d] x := pos_of_ell (k := k) (by omega)
    have hpx : 0 < x := pos_of_ell (k := k) (by omega)
    rw [← hA _ _ hp1 hp0, ← hA _ _ hpd hpx, encLowB_eq_encG, encLowB_eq_encG, digits_sp hk hij.le hj_d,
      digits_sp hk hij.le hj_0]
    obtain ⟨w1, w2, w3, hw, hl1, hl2, hw'⟩ := encG_splice (u := Nat.digits k (T^[d] x))
      (v := Nat.digits k x) hij.le (by unfold ell at hj_d; omega) (by unfold ell at hj_0; omega)
    rw [hw', hw]
    apply accepts_splice
    have hs := hS (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega, encLowB_eq_encG, hw] at hs
    have e1 : (w1 ++ w2 ++ w3).take i = w1 := by
      rw [List.append_assoc]; exact List.take_left' hl1
    have e2 : (w1 ++ w2 ++ w3).take j = w1 ++ w2 := List.take_left' (by simp [hl1, hl2]; omega)
    rw [e1, e2] at hs
    exact hs

end Collatz.Buchi.R3.F3
