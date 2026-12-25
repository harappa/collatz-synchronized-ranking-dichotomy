/-
Module `U_TWA` of `R3/F22a` (the assembly of theorem `F22a.tw`).
-/
import CollatzProof.Buchi.R3.F22a.Defs
import CollatzProof.Buchi.R3.H5.U_U4
import CollatzProof.Buchi.R3.F22a.U_TW1
import CollatzProof.Buchi.R3.F22a.U_TW2A
import CollatzProof.Buchi.R3.F22a.U_TW2B
import CollatzProof.Buchi.R3.F22a.U_TW3

set_option autoImplicit false

namespace Collatz.Buchi.R3.F22a

open Collatz.Buchi

universe u

/-- **Theorem `F22a.tw`**. $W := N + q + t_1$, `exists_excl` → `exists_short` (transfer the exclusion by `excl_iff`) → the orbit → the shift (`R3.H5.shift`
applied to `PosRel R`). -/
theorem tw : TW_stmt.{u} := by
  intro σ _ k hk hev R A hA ht hw B N hN
  have hq1 : 1 ≤ Fintype.card σ := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have ht1 : 1 ≤ t1 k (Fintype.card σ) := one_le_t1 (by omega) _
  obtain ⟨x0, hx0, hex0⟩ := exists_excl hk hA hw (N + Fintype.card σ + t1 k (Fintype.card σ))
  obtain ⟨x, hx, hlx, hS⟩ := exists_short hk A hx0
  have hxpos : 0 < x := hx.1
  have hex : Excl k (Fintype.card σ) R x := by
    have h1 := (excl_iff hk hA hx0.1 (Fintype.card σ)).mp hex0
    rw [← hS] at h1
    exact (excl_iff hk hA hxpos _).mpr h1
  have hBN : B < k ^ N :=
    (Nat.digits_length_le_iff (by omega) B).mp (le_trans (le_max_right _ _) hN)
  have hxW := ell_ge_of_EW hk hx
  have hxbig : k ^ N ≤ x := (Nat.lt_digits_length_iff (by omega) x).mp (by
    have : 1 ≤ N := le_trans (le_max_left _ _) hN
    unfold ell at hxW; omega)
  have hval : ∀ t, t ≤ N + t1 k (Fintype.card σ) → B < T^[t] x := by
    intro t htt
    have := orbit_mono hev hx (show t ≤ N + Fintype.card σ + t1 k (Fintype.card σ) by omega)
    omega
  have hno : ∀ t, t1 k (Fintype.card σ) ≤ t → t ≤ N + t1 k (Fintype.card σ) →
      ¬ PosRel R (T^[t] x) x := by
    intro t ht1' ht2 hR
    have hm := orbit_mono hev hx (show t ≤ N + Fintype.card σ + t1 k (Fintype.card σ) by omega)
    exact hex _ (lt_of_lt_of_le hxpos hm) (orbit_ell hk hev hx ht1' (by omega))
      (orbit_dvd hev hx (by omega) (by omega)) hR.2.2
  obtain ⟨i, hi, hv, hd⟩ := Collatz.Buchi.R3.H5.shift (trans_posRel ht) ht1 (by omega) hval hno
  have hmi := orbit_mono hev hx (show i ≤ N + Fintype.card σ + t1 k (Fintype.card σ) by omega)
  have hl1 : ell k x ≤ ell k (T^[i] x) := Nat.le_length_digits_le k x _ hmi
  have hl2 := ell_iter_le hk x i
  have h2q : 1 ≤ 2 ^ Fintype.card σ := Nat.one_le_two_pow
  refine ⟨T^[i] x, N + t1 k (Fintype.card σ) - i, by omega, by omega, by omega, by omega, hv, ?_⟩
  intro d hd1 hd2 hR
  refine hd d hd1 hd2 ⟨?_, ?_, hR⟩
  · exact lt_of_le_of_lt (Nat.zero_le B) (hv d hd2)
  · exact lt_of_le_of_lt (Nat.zero_le B) (by simpa using hv 0 (Nat.zero_le _))

theorem twTop : TWtop_stmt.{u} := tw_top_of_tw tw

end Collatz.Buchi.R3.F22a
