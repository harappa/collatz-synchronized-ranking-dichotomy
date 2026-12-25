/-
Module `U_TPIG` of `R3/F8a` (the pigeonhole principle and one step of cutting from the top; the second step of the written proof of theorem `F8a.topband`).
-/
import CollatzProof.Buchi.R3.F8a.U_TSPL
import CollatzProof.Buchi.R3.F8a.U_ETA
import CollatzProof.Buchi.R3.F3.U_PIG

set_option autoImplicit false

namespace Collatz.Buchi.R3.F8a

open Collatz.Buchi Collatz.Buchi.R3.F22a Collatz.Buchi.R3.F3

/-- Written proof, second step: if all widths of the orbit are at least $L^{\uparrow} + 1$, then cutting from the top at $1 \le \lambda_1 < \lambda_2 \le L^{\uparrow} + 1$ with equal signatures $\tau_\lambda$
maps the orbit to an orbit, decreases every width by $J = \lambda_2 - \lambda_1 \in [1, L^{\uparrow}]$, and does not change the comparisons. -/
theorem top_step {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : AutoOn (TopShort.encTop k) R A) {r x : ℕ}
    (hmin : ∀ t, t ≤ r → Ltop k (Fintype.card σ) r + 1 ≤ ell k (T^[t] x)) :
    ∃ x' J, 1 ≤ J ∧ J ≤ Ltop k (Fintype.card σ) r ∧
      (∀ t, t ≤ r → ell k (T^[t] x') + J = ell k (T^[t] x)) ∧
      ∀ d, 1 ≤ d → d ≤ r → (R (T^[d] x') x' ↔ R (T^[d] x) x) := by
  classical
  set L := Ltop k (Fintype.card σ) r with hL
  have hx : 0 < x := pos_of_ell (k := k) (by have := hmin 0 (Nat.zero_le _); simp at this; omega)
  let sig : ℕ → (Fin r → ℤ) × (Fin r → σ) := fun l =>
    (fun t => Veta k l (T^[t.1] x),
      fun t => A.evalFrom A.start ((TopShort.encTop k (T^[t.1 + 1] x) x).take l))
  have hmaps : Set.MapsTo sig ↑(Finset.Icc 1 (L + 1))
      ↑((Fintype.piFinset fun t : Fin r => Seta k (dlt k (T^[t.1] x))) ×ˢ
        (Finset.univ : Finset (Fin r → σ))) := by
    intro l hl
    simp only [Finset.coe_Icc, Set.mem_Icc] at hl
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_univ,
      and_true]
    intro t
    have h1 := hmin t.1 t.2.le
    have h2 := hmin (t.1 + 1) t.2
    rw [Function.iterate_succ_apply'] at h2
    exact Veta_mem hk (iter_pos hx _) (by omega) (by omega)
  have hcard : ((Fintype.piFinset fun t : Fin r => Seta k (dlt k (T^[t.1] x))) ×ˢ
      (Finset.univ : Finset (Fin r → σ))).card < (Finset.Icc 1 (L + 1)).card := by
    rw [Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.card_Icc]
    have hprod : ∏ t : Fin r, (Seta k (dlt k (T^[t.1] x))).card ≤ (2 * k + 2) ^ r := by
      calc ∏ t : Fin r, (Seta k (dlt k (T^[t.1] x))).card
          ≤ (2 * k + 2) ^ (Finset.univ : Finset (Fin r)).card :=
            Finset.prod_le_pow_card _ _ _ (fun t _ => Seta_card hk _)
        _ = (2 * k + 2) ^ r := by rw [Finset.card_univ, Fintype.card_fin]
    have : (∏ t : Fin r, (Seta k (dlt k (T^[t.1] x))).card) * Fintype.card σ ^ r ≤ L := by
      rw [hL, Ltop, mul_pow]; exact Nat.mul_le_mul_right _ hprod
    omega
  obtain ⟨i0, hi0, j0, hj0, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  obtain ⟨l1, l2, h12, h1, h2L, hsig⟩ : ∃ l1 l2, l1 < l2 ∧ 1 ≤ l1 ∧ l2 ≤ L + 1 ∧ sig l1 = sig l2 := by
    rw [Finset.mem_Icc] at hi0 hj0
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i0, j0, h, hi0.1, hj0.2, heq⟩
    · exact ⟨j0, i0, h, hj0.1, hi0.2, heq.symm⟩
  have hV : ∀ t, t < r → Veta k l1 (T^[t] x) = Veta k l2 (T^[t] x) :=
    fun t ht => congrFun (congrArg Prod.fst hsig) ⟨t, ht⟩
  have hS : ∀ t, t < r → A.evalFrom A.start ((TopShort.encTop k (T^[t + 1] x) x).take l1) =
      A.evalFrom A.start ((TopShort.encTop k (T^[t + 1] x) x).take l2) :=
    fun t ht => congrFun (congrArg Prod.snd hsig) ⟨t, ht⟩
  have hl2 : ∀ t, t ≤ r → l2 ≤ ell k (T^[t] x) := fun t ht => by have := hmin t ht; omega
  have hit := iter_spT hk hx hl2 hV
  refine ⟨spT k l1 l2 x, l2 - l1, by omega, by omega, ?_, ?_⟩
  · intro t ht
    rw [hit t ht]
    exact ell_spT hk h1 h12.le (hl2 t ht)
  · intro d hd1 hd2
    rw [hit d hd2]
    have hl2d := hl2 d hd2
    have hl20 := hl2 0 (Nat.zero_le _)
    simp only [Function.iterate_zero, id] at hl20
    have hp1 := spT_pos hk h1 h12.le hl2d
    have hp0 := spT_pos hk h1 h12.le hl20
    have hpd := iter_pos hx d
    rw [← hA _ _ hp1 hp0, ← hA _ _ hpd hx]
    obtain ⟨w1, w2, w3, hw, hlen1, hlen2, hw'⟩ := encTop_spT hk h1 h12.le hl2d hl20
    rw [hw', hw]
    apply accepts_splice
    have hs := hS (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega, hw] at hs
    have e1 : (w1 ++ w2 ++ w3).take l1 = w1 := by
      rw [List.append_assoc]; exact List.take_left' hlen1
    have e2 : (w1 ++ w2 ++ w3).take l2 = w1 ++ w2 := List.take_left' (by simp [hlen1, hlen2]; omega)
    rw [e1, e2] at hs
    exact hs

end Collatz.Buchi.R3.F8a
