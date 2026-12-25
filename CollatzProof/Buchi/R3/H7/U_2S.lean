/- Proofs adapted from `F12` (no `sorry`). -/
import CollatzProof.Buchi.R3.H7.U_T
import CollatzProof.Buchi.R3.H7.U_CL

/-!
# The module `U_2S` of `R3/H7` (the theorem `thm2sharp`, every base $k \ge 2$)

The theorem `thm2sharp` for every base $k \ge 2$, following the written proofs for base $2^e$ and for bases that are not powers of 2.

**This module contains an assembly without `sorry`** (depending only on the upstream `target_all` and `climb_all`).
It is a copy of the proof of `thm2sharp` of `F12` (`F2.lean`); the only changes are: the hypothesis `hk : NotPowTwo k` → `hk : 2 ≤ k`,
`f2_climb` → `climb_all` (the target `2 ^ f` of the climb made an abstract `y`), `target` → `target_all`, and the `private`
`le_wv`, `T_iter_two_pow_mul'`, `wv_append` of `F12` → the public copies `h7_le_wv`, `h7_T_iter_two_pow_mul`, `h7_wv_append` in `Defs`.
This confirms that the changed type of `climb_all` suffices downstream.


-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H7

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.F12

universe u in
/-- **The theorem `thm2sharp` (every base $k \ge 2$)**. -/
theorem thm2sharp_all : thm2sharp_all_stmt.{u} := by
  intro τ _ k hk R N hN htrans hirr B K hK
  have hk2 : 2 ≤ k := hk
  by_contra hcon
  have hdesc : ∀ Z, Good B Z → ∃ d, 1 ≤ d ∧ d ≤ K ∧ R (T^[d] Z) Z := by
    intro Z hZ
    by_contra h
    apply hcon
    refine ⟨Z, hZ, fun j hj1 hjK hR => h ⟨j, hj1, hjK, hR⟩⟩
  -- Step 2 (the climb)
  obtain ⟨x, n, y, hxg, hx3, hTn, hel, hclimb⟩ := climb_all hk N B K hK
  -- Step 3 (a minimal element of the finite window)
  let r : Fin K → Fin K → Prop := fun i i' => R (T^[i.val] x) (T^[i'.val] x)
  have : IsTrans (Fin K) r := ⟨fun a b c hab hbc => htrans _ _ _ hab hbc⟩
  have : Std.Irrefl r := ⟨fun a => hirr _⟩
  obtain ⟨i0, -, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
    ⟨⟨0, hK⟩, Set.mem_univ _⟩
  set X := T^[i0.val] x with hX
  have hXmin : ∀ l, l < K → ¬ R (T^[l] x) X := fun l hl => hmin ⟨l, hl⟩ (Set.mem_univ _)
  have hX1 : 1 ≤ X := (hel.2 i0.val (by have := hel.1; have := i0.isLt; omega)).1.1
  obtain ⟨j, hj, hRj⟩ := chain12 htrans hdesc hel i0.val i0.isLt
  rw [hTn] at hRj
  obtain ⟨pj, wj, hpj, hwj, hrec, hTj, hlt⟩ := hclimb j hj
  rw [hTj] at hRj
  have hXw : X < k ^ wj.length := hlt i0.val i0.isLt
  -- Step 4 (pulling back)
  set q := topSt N k pj with hq
  obtain ⟨g, hg⟩ := common_length (dstep N) (fun d => d < k) ⟨0, by omega⟩ hrec
  obtain ⟨Λ, -, hΛ⟩ := hg.2.2 q ⟨0, [], by simp, rfl, rfl⟩ 0
  let ι := {σ : Set τ // ∃ m, g ∣ m ∧ ReachIn (dstep N) (fun d => d < k) q m σ}
  have : Finite ι := Subtype.finite
  have : Nonempty ι := ⟨⟨q, 0, dvd_zero g, [], by simp, rfl, rfl⟩⟩
  have hρ : ∀ σ : ι, ∃ ρ : List ℕ, (∀ a ∈ ρ, a < k) ∧ ρ.length = Λ ∧ ρ.foldl (dstep N) σ.1 = q :=
    fun σ => hΛ σ.1 σ.2
  choose ρ hρ using hρ
  have hωd : ∀ σ : ι, Dig k (wj ++ (ρ σ).reverse) := fun σ =>
    Dig.append hwj (fun d hd => (hρ σ).1 d (List.mem_reverse.mp hd))
  have hωl : ∀ σ : ι, (wj ++ (ρ σ).reverse).length = wj.length + Λ := fun σ => by
    rw [List.length_append, List.length_reverse, (hρ σ).2.1]
  have hxb : 1 ≤ x := hxg.1.1
  obtain ⟨nx, hnx, hTnx⟩ := hxg.1.2
  obtain ⟨C, hC⟩ := target_all hk (fun σ : ι => wj ++ (ρ σ).reverse) hωd hωl (ν := nd k pj) hpj hg.1 hxb hx3
  obtain ⟨f', u, hf', ⟨w0, hw0, hu⟩, hnd, hTC⟩ := hC (3 * C + nx + B + K + 1)
  -- The state of u is in the cyclic class of q
  obtain ⟨hstu, hndu⟩ := topSt_wv hk2 N hw0 hpj
  rw [← hu] at hstu hndu
  have hgw0 : g ∣ w0.length := by
    have h1 : nd k pj + w0.length ≡ nd k pj + 0 [MOD g] := by
      rw [← hndu, add_zero]; exact hnd
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ h1)
  have hσ : ∃ m, g ∣ m ∧ ReachIn (dstep N) (fun d => d < k) q m (topSt N k u) :=
    ⟨w0.length, hgw0, w0.reverse, fun d hd => hw0 d (List.mem_reverse.mp hd), List.length_reverse,
      by rw [hstu]; rfl⟩
  set σ : ι := ⟨topSt N k u, hσ⟩ with hσdef
  have hu1 : 1 ≤ u := le_trans hpj (by rw [hu]; exact h7_le_wv k (by omega) w0 pj)
  set u' := wv k (ρ σ).reverse u with hu'
  have hdigρ : Dig k (ρ σ).reverse := fun d hd => (hρ σ).1 d (List.mem_reverse.mp hd)
  have hstu' : topSt N k u' = q := by
    rw [hu', (topSt_wv hk2 N hdigρ hu1).1, List.reverse_reverse]
    unfold dsteps; exact (hρ σ).2.2
  have hu'1 : 1 ≤ u' := le_trans hu1 (h7_le_wv k (by omega) _ u)
  set z := wv k wj u' with hz
  have hRz : R z X := (pres hk2 hN hwj hu'1 hpj hX1 hXw hstu').mpr hRj
  have hzT : T^[C] z = 2 ^ f' * x := by
    rw [hz, hu', ← h7_wv_append]; exact hTC σ
  -- The path z → 2^f' x → x is eligible
  have hfC : 3 * C + nx ≤ f' := by omega
  have hBf : B < 2 ^ (f' - 3 * C - nx) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have helz : Eligible B K z (f' + C) := by
    refine ⟨by omega, fun i hi => ?_⟩
    by_cases hiC : i ≤ C
    · apply good_of_reach (b := x) (nb := nx) (f := f') (t := C - i) (C := C) hxb hnx hTnx _
        (Nat.sub_le _ _) hfC hBf
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hiC, hzT]
    · have e : T^[i] z = 2 ^ (f' - (i - C)) * x := by
        rw [show i = (i - C) + C by omega, Function.iterate_add_apply, hzT,
          h7_T_iter_two_pow_mul (by omega)]
        congr 2; omega
      rw [e]; exact good_two_pow_mul hxg _
  obtain ⟨l, hl, hRl⟩ := chain12 htrans hdesc helz 0 (by omega)
  have hzx : T^[f' + C] z = x := by
    rw [Function.iterate_add_apply, hzT, T_iter_two_pow_mul]
  rw [hzx, Function.iterate_zero_apply] at hRl
  exact hXmin l hl (htrans _ _ _ hRl hRz)

end Collatz.Buchi.R3.H7
