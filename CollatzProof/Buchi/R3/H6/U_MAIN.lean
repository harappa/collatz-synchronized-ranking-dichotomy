import CollatzProof.Buchi.R3.H6.Defs
import CollatzProof.Buchi.R3.H6.U_ZW
import CollatzProof.Buchi.R3.H6.U_PUMP
import CollatzProof.Buchi.R3.H6.U_LEN
import CollatzProof.Buchi.R3.H6.U_TM
import CollatzProof.Buchi.R3.H6.U_ORD
import CollatzProof.Buchi.R3.H6.U_BALL

/-!
# `R3/H6`, implementation `U_MAIN`: the assembly

Upstream: `U_ZW.lean`, `U_PUMP.lean`, `U_LEN.lean`, `U_TM.lean`, `U_ORD.lean`, `U_BALL.lean`.
Modeled on `Collatz.Buchi.autoWF_odd` (`AutoWFOdd.lean`). Case A takes $z = 2^a - 1$ directly,
and case B follows steps 1–8 of the written proof.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H6

open Collatz.Buchi Matrix

universe u

/-- Step 6: an odd `a` is invertible modulo `2^κ`. -/
theorem exists_mu0 (a b κ : ℕ) (ha : a % 2 = 1) : ∃ μ0, μ0 < 2 ^ κ ∧ 2 ^ κ ∣ b + a * μ0 + 1 := by
  have hcop : Nat.Coprime a (2 ^ κ) :=
    Nat.Coprime.pow_right κ (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ha))
  have : NeZero (2 ^ κ) := ⟨by positivity⟩
  set u0 := ZMod.unitOfCoprime a hcop with hu0
  refine ⟨((-((b : ZMod (2 ^ κ)) + 1)) * ((u0⁻¹ : (ZMod (2 ^ κ))ˣ) : ZMod (2 ^ κ))).val,
    ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have h1 : (a : ZMod (2 ^ κ)) * ((u0⁻¹ : (ZMod (2 ^ κ))ˣ) : ZMod (2 ^ κ)) = 1 := by
    rw [← ZMod.coe_unitOfCoprime a hcop, ← hu0]
    exact Units.mul_inv u0
  linear_combination (-((b : ZMod (2 ^ κ)) + 1)) * h1

/-- **The corollary `za_stmt`**. -/
theorem za : za_stmt.{u} := by
  intro τ _ R N hN htrans hwf hdesc
  set c := Fintype.card τ with hc
  set CZ := 2 ^ (c * 3 + 1) with hCZ
  by_cases hG : ∀ x, {y | R y x}.Finite
  · -- Case A: z = 2^a - 1
    obtain ⟨a, ha2, habig⟩ := exists_three_pow_gt CZ
    have hiter := AutoWF.T_iter_mersenne_mul a 1 le_rfl
    have h4 : 4 ≤ 2 ^ a := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha2
    have horbit : ∀ i, i < a → 2 < T^[i] (2 ^ a * 1 - 1) := by
      intro i hi
      rw [hiter i hi.le]
      have h1 : 2 ^ a ≤ 3 ^ i * 2 ^ (a - i) * 1 := by
        calc 2 ^ a = 2 ^ i * 2 ^ (a - i) := by rw [← pow_add]; congr 1; omega
          _ ≤ 3 ^ i * 2 ^ (a - i) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) i)
          _ = 3 ^ i * 2 ^ (a - i) * 1 := (mul_one _).symm
      omega
    have hrel : R (T^[a] (2 ^ a * 1 - 1)) (2 ^ a * 1 - 1) :=
      AutoWF.rel_iter_chain htrans hdesc _ a horbit a (by omega) le_rfl
    have hval := lt_of_rel_fin hN (hG _) hrel
    rw [hiter a le_rfl] at hval
    have e1 : 3 ^ a * 2 ^ (a - a) * 1 - 1 = 3 ^ a - 1 := by simp
    have e2 : 2 ^ a * 1 - 1 + 1 = 2 ^ a := by omega
    rw [e1, e2] at hval
    exact absurd (lt_trans hval habig) (lt_irrefl _)
  · -- Case B
    push Not at hG
    -- Step 1: a minimal element among those whose lower set is infinite
    obtain ⟨x0, hx0G, hmin⟩ := hwf.has_min {x | ¬ {y | R y x}.Finite} hG
    have hbelow : ∀ y, R y x0 → {w | R w y}.Finite := by
      intro y hy
      by_contra h
      exact hmin y h hy
    have hinf : {y | R y x0}.Infinite := hx0G
    -- Step 2: a long lower element and pumping
    obtain ⟨y1, hy1, hy1big⟩ := hinf.exists_gt (Nat.fib (zlen x0 + c * 3 + 2))
    have hylen : zlen x0 + c * 3 < zlen y1 := by
      by_contra h
      push Not at h
      have := lt_fib_of_zlen_le h
      omega
    obtain ⟨P, B, C, hB, ⟨C', hC'⟩, hpw⟩ := pumpZ N ((hN y1 x0).mpr hy1) hylen
    set f : ℕ → ℕ := fun t => zv (pw P B C t) with hf
    have hfR : ∀ t, R (f t) x0 := fun t => (hN (f t) x0).mp (hpw t).2
    -- Step 3: transfer matrices and the order modulo 4
    obtain ⟨Minv, hMinv⟩ := Sw_left_inv B
    obtain ⟨L, E, hL1, hLE⟩ := exists_pow_eq_one_add_four (Sw B) ⟨Minv, hMinv⟩
    set lam := Sw C 2 with hlam
    set w := Sw P *ᵥ sigma0 with hw
    have hg : ∀ t, gfam E lam w t = ((f (L * t) : ℕ) : ℤ) := by
      intro t
      have h := zv_family P B C (L * t)
      rw [pow_mul, hLE] at h
      exact h.symm
    -- Step 4: g(1) ≠ g(0)
    have hf0 : f 0 < Nat.fib (P.length + C.length + 2) := by
      have h := zv_lt_fib (hpw 0).1
      have hl : (pw P B C 0).length = P.length + C.length := by simp [pw]
      rw [hl] at h
      exact h
    have hfL : Nat.fib (P.length + L * B.length + C'.length + 2) ≤ f L := by
      have h := fib_le_zv_last (P ++ (List.flatten (List.replicate L B) ++ C'))
      have he : pw P B C L = (P ++ (List.flatten (List.replicate L B) ++ C')) ++ [1] := by
        simp [pw, hC']
      have hl : (P ++ (List.flatten (List.replicate L B) ++ C')).length =
          P.length + L * B.length + C'.length := by
        simp [List.length_flatten]
        ring
      rw [hl, ← he] at h
      exact h
    have hBlen : 1 ≤ B.length := List.length_pos_iff.mpr hB
    have hLB : 1 ≤ L * B.length := Nat.mul_pos hL1 hBlen
    have hCl : C.length = C'.length + 1 := by rw [hC']; simp
    have hmono : Nat.fib (P.length + C.length + 2) ≤
        Nat.fib (P.length + L * B.length + C'.length + 2) := Nat.fib_mono (by omega)
    have hnc : gfam E lam w 1 ≠ gfam E lam w 0 := by
      rw [hg, hg, mul_one, mul_zero]
      intro h
      have h' : f L = f 0 := by exact_mod_cast h
      omega
    -- Step 5: the ball lemma
    obtain ⟨t0, s, Rr, hball⟩ := ball E lam w hnc
    set X0 := f (L * t0) with hX0
    set z0 := X0 % 2 ^ Rr with hz0
    have hz0lt : z0 < 2 ^ Rr := Nat.mod_lt _ (by positivity)
    -- Step 6: the Terras translation, the length of the climb, the target residue
    obtain ⟨η, hη⟩ := AutoWF.T_iter_add Rr z0
    obtain ⟨κ, hκ2, hκbig⟩ := exists_three_pow_gt (CZ * 2 ^ Rr)
    have h3odd : (3 ^ η) % 2 = 1 := by rw [Nat.pow_mod]; simp
    obtain ⟨μ0, -, hμ0dvd⟩ := exists_mu0 (3 ^ η) (T^[Rr] z0) κ h3odd
    have hcs_cong : ((z0 : ℤ) + 2 ^ Rr * μ0) ≡ gfam E lam w t0 [ZMOD 2 ^ Rr] := by
      rw [hg]
      show ((z0 : ℤ) + 2 ^ Rr * μ0) % 2 ^ Rr = ((X0 : ℕ) : ℤ) % 2 ^ Rr
      have hz0c : (z0 : ℤ) = (X0 : ℤ) % 2 ^ Rr := by rw [hz0]; push_cast; rfl
      rw [Int.add_mul_emod_self_left, hz0c, Int.emod_emod]
    -- Step 7: a point in the ball
    obtain ⟨ys, hys⟩ := hball κ _ hcs_cong
    set z := f (L * (t0 + 2 ^ s * ys)) with hzdef
    have hzR : R z x0 := hfR _
    have hzfin := hbelow z hzR
    rw [hg] at hys
    obtain ⟨k, hk⟩ := Int.ModEq.dvd hys
    have hzint : (z : ℤ) = z0 + 2 ^ Rr * (μ0 - 2 ^ κ * k) := by
      rw [pow_add] at hk
      linear_combination (-1 : ℤ) * hk
    have hzmod : z % 2 ^ Rr = z0 := by
      have h2 : (z : ℤ) % 2 ^ Rr = (z0 : ℤ) := by
        rw [hzint, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hz0lt)
      exact_mod_cast h2
    set μ := z / 2 ^ Rr with hμ
    have hzdec : z = z0 + 2 ^ Rr * μ := by
      have := Nat.mod_add_div z (2 ^ Rr)
      rw [hzmod] at this
      rw [hμ]
      exact this.symm
    have hμint : (μ : ℤ) = μ0 - 2 ^ κ * k := by
      have h1 : (z : ℤ) = z0 + 2 ^ Rr * μ := by exact_mod_cast hzdec
      have h2 : (2 : ℤ) ^ Rr * (μ - (μ0 - 2 ^ κ * k)) = 0 := by linear_combination hzint - h1
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h (pow_ne_zero _ two_ne_zero)
      · linarith
    have hTRz : T^[Rr] z = T^[Rr] z0 + 3 ^ η * μ := by rw [hzdec, hη]
    have hdvd : 2 ^ κ ∣ T^[Rr] z + 1 := by
      obtain ⟨d, hd⟩ := hμ0dvd
      have hd' : ((T^[Rr] z0 : ℕ) : ℤ) + 3 ^ η * μ0 + 1 = 2 ^ κ * d := by exact_mod_cast hd
      have : ((2 ^ κ : ℕ) : ℤ) ∣ ((T^[Rr] z + 1 : ℕ) : ℤ) := by
        refine ⟨d - 3 ^ η * k, ?_⟩
        rw [hTRz]
        push_cast
        rw [hμint]
        linear_combination hd'
      exact_mod_cast this
    -- Step 8: the climb and the contradiction
    obtain ⟨h, hh⟩ := hdvd
    have hh1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · rw [h0] at hh; simp at hh
      · exact h0
    have hTR' : T^[Rr] z = 2 ^ κ * h - 1 := by omega
    have hTK : T^[κ + Rr] z = 3 ^ κ * h - 1 := by
      rw [Function.iterate_add_apply, hTR', AutoWF.T_iter_mersenne_mul κ h hh1 κ le_rfl]
      simp
    have h9 : 9 ≤ 3 ^ κ * h := by
      have : 9 ≤ 3 ^ κ := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ2
      exact le_trans this (Nat.le_mul_of_pos_right _ hh1)
    have hbig : 2 < T^[κ + Rr] z := by rw [hTK]; omega
    have horbit : ∀ i, i < κ + Rr → 2 < T^[i] z :=
      fun i hi => AutoWFAccAux.gt_two_of_later hbig i hi.le
    have hrel : R (T^[κ + Rr] z) z :=
      AutoWF.rel_iter_chain htrans hdesc z (κ + Rr) horbit (κ + Rr) (by omega) le_rfl
    have hval : 3 ^ κ * h - 1 < CZ * (z + 1) := by
      have h0 := lt_of_rel_fin hN hzfin hrel
      rw [hTK] at h0
      exact h0
    have hzle := AutoWF.le_two_pow_T_iter Rr z
    have hz1 : z + 1 ≤ 2 ^ Rr * (2 ^ κ * h) := by
      have h1 : 1 ≤ 2 ^ Rr := Nat.one_le_two_pow
      calc z + 1 ≤ 2 ^ Rr * T^[Rr] z + 2 ^ Rr := by omega
        _ = 2 ^ Rr * (T^[Rr] z + 1) := by ring
        _ = 2 ^ Rr * (2 ^ κ * h) := by rw [hh]
    have hb1 : CZ * (z + 1) ≤ CZ * 2 ^ Rr * 2 ^ κ * h := by
      calc CZ * (z + 1) ≤ CZ * (2 ^ Rr * (2 ^ κ * h)) := Nat.mul_le_mul_left _ hz1
        _ = CZ * 2 ^ Rr * 2 ^ κ * h := by ring
    have hb2 : CZ * 2 ^ Rr * 2 ^ κ * h < (3 ^ κ - 1) * h :=
      Nat.mul_lt_mul_of_pos_right hκbig (by omega)
    have hb3 : (3 ^ κ - 1) * h = 3 ^ κ * h - h := by rw [Nat.sub_mul, one_mul]
    have hfin : 3 ^ κ * h - 1 < 3 ^ κ * h - h :=
      lt_of_lt_of_le hval (hb1.trans (le_of_lt (lt_of_lt_of_eq hb2 hb3)))
    omega

end Collatz.Buchi.R3.H6
