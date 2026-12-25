import CollatzProof.Buchi.R3.H7.U_B0

/-!
# Implementation of the module `U_CL` of `H7`

Writes `climb_pow2`, `climb_all`, without `sorry`.
The import is the upstream module `U_B0` (which includes `Defs`).

`climb_pow2` (the climbing lemma for base $2^e$ of the written proof) starts from a copy of `f2_climb` of `F12` (`F2.lean`),
with the rotation step replaced by `b0_exists` and $2^f$ replaced by $y := 2^fb_0$:

1. The $b_0$ of `b0_exists` (good, $3 \nmid b_0$, $s(2^rb_0)$ recurrent for $r < e$).
2. $n \ge K$ with $2^{2K+e}b_0\cdot 2^n < 3^n$ (`exists_J'` of TopShort).
3. $f_0$ with $3^{n+1} \mid 2^{f_0}b_0 + 1$ (`f1b1_gg` of `F12`); adding the period $\varphi(3^{n+1})$ modulo $3^{n+1}$ $t$ times gives
   $f := f_0 + \varphi(3^{n+1})t \ge t := K + e + 3n + n_{b_0} + B + 1$.
4. $x := 2^nv - 1$ ($2^fb_0 + 1 = 3^nv$), $T^nx = y$ (`AutoWF.T_iter_mersenne_mul`). Goodness is `good_of_reach` ($b = b_0$).
5. $p_j := 2^{(f-j) \bmod e}b_0$, $\omega_j := 0^{m_j}$, $m_j := (f - j)/e$.
6. Sizes: $T^ix\cdot 3^n < 2^{i+1+j+r_j}\cdot 2^n b_0\cdot 2^{em_j} \le 3^n k^{m_j}$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H7

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.F12

namespace UCL

/-- The value of a word of zeros only is 0. -/
lemma ofDigits_replicate_zero (k : ℕ) : ∀ m, Nat.ofDigits k (List.replicate m 0) = 0
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, Nat.ofDigits_cons, ofDigits_replicate_zero k m]; ring

/-- $0^m(p) = k^mp$. -/
lemma wv_replicate_zero (k m p : ℕ) : wv k (List.replicate m 0) p = k ^ m * p := by
  unfold wv; rw [List.length_replicate, ofDigits_replicate_zero, add_zero]

end UCL

open UCL

/-- **The climbing lemma for base $2^e$** (written proof). -/
theorem climb_pow2 {τ : Type*} [Fintype τ] {k : ℕ} (hk : PowTwoBase k) (N : DFA (ℕ × ℕ) τ)
    (B K : ℕ) (hK : 1 ≤ K) :
    ∃ x n y, Good B x ∧ ¬ 3 ∣ x ∧ T^[n] x = y ∧ Eligible B K x n ∧
      ∀ j, j < K → ∃ pj wj, 1 ≤ pj ∧ Dig k wj ∧
        Recurrent (dstep N) (fun d => d < k) (topSt N k pj) ∧ T^[j] y = wv k wj pj ∧
        ∀ i, i < K → T^[i] x < k ^ wj.length := by
  obtain ⟨e, he, hke⟩ := hk
  have hk2 : 2 ≤ k := PowTwoBase.two_le ⟨e, he, hke⟩
  -- 1. The target b0
  obtain ⟨b0, hgb0, hb03, hrec⟩ := b0_exists he hke N B
  obtain ⟨⟨hb01, nb, hnb, hTnb⟩, -⟩ := hgb0
  -- 2. The length n of the climb
  obtain ⟨n, hnK, hn⟩ := exists_J' (2 ^ (2 * K + e) * b0) K
  -- 3. 3^(n+1) ∣ 2^f0 b0 + 1, the period
  obtain ⟨f0, hf0⟩ := f1b1_gg (n + 1) b0 hb03
  set Ω := Nat.totient (3 ^ (n + 1)) with hΩ
  have hΩ1 : 1 ≤ Ω := Nat.totient_pos.mpr (by positivity)
  have hper : ∀ t, 3 ^ (n + 1) ∣ 2 ^ (f0 + Ω * t) * b0 + 1 := by
    intro t
    have h1 : 2 ^ Ω ≡ 1 [MOD 3 ^ (n + 1)] :=
      Nat.ModEq.pow_totient (Nat.Coprime.pow_right _ (by norm_num))
    have h2 : 2 ^ (f0 + Ω * t) * b0 ≡ 2 ^ f0 * b0 [MOD 3 ^ (n + 1)] := by
      rw [pow_add 2 f0, pow_mul]
      calc 2 ^ f0 * (2 ^ Ω) ^ t * b0 ≡ 2 ^ f0 * 1 ^ t * b0 [MOD 3 ^ (n + 1)] :=
            Nat.ModEq.mul_right _ (Nat.ModEq.mul_left _ (Nat.ModEq.pow t h1))
        _ = 2 ^ f0 * b0 := by rw [one_pow, mul_one]
    have h3 := Nat.ModEq.add_right 1 h2
    exact (Nat.modEq_zero_iff_dvd.mp (h3.trans (Nat.modEq_zero_iff_dvd.mpr hf0)))
  set t := K + e + 3 * n + nb + B + 1 with ht
  set f := f0 + Ω * t with hf
  have htf : t ≤ f := by
    have : t ≤ Ω * t := Nat.le_mul_of_pos_left t (by omega)
    omega
  set y := 2 ^ f * b0 with hy
  -- 4. x
  have hdv : 3 ^ (n + 1) ∣ y + 1 := hper t
  obtain ⟨v, hv⟩ : 3 ^ n ∣ y + 1 := (pow_dvd_pow 3 (by omega)).trans hdv
  have hv3 : 3 ∣ v := by
    rw [hv, pow_succ] at hdv
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) hdv
  have hv1' : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h, mul_zero] at hv; exact absurd hv (Nat.succ_ne_zero _)
    · exact h
  set x := 2 ^ n * v - 1 with hx
  have hx1 : 1 ≤ 2 ^ n * v := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hTn : T^[n] x = y := by
    rw [hx, AutoWF.T_iter_mersenne_mul n v hv1' n le_rfl, Nat.sub_self, pow_zero, mul_one, ← hv]
    exact Nat.add_sub_cancel _ _
  have hx3 : ¬ 3 ∣ x := by
    intro h
    have : 3 ∣ x + 1 := by rw [hx, Nat.sub_add_cancel hx1]; exact Dvd.dvd.mul_left hv3 _
    omega
  -- good
  have hgood : ∀ i, i ≤ n → Good B (T^[i] x) := by
    intro i hi
    apply good_of_reach (b := b0) (nb := nb) (f := f) (t := n - i) (C := n) hb01 hnb hTnb _
      (Nat.sub_le _ _) (by omega)
    · have h1 : B < 2 ^ B := Nat.lt_two_pow_self
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi, hTn]
  refine ⟨x, n, y, hgood 0 (Nat.zero_le _), hx3, hTn, ⟨hnK, hgood⟩, fun j hj => ?_⟩
  -- 5. p_j, ω_j
  have hjf : j ≤ f := by omega
  set r := (f - j) % e with hr
  set m := (f - j) / e with hm
  have hre : r < e := Nat.mod_lt _ (by omega)
  have hfj : f - j = e * m + r := (Nat.div_add_mod (f - j) e).symm
  have hkm : k ^ m = 2 ^ (e * m) := by rw [hke, pow_mul]
  refine ⟨2 ^ r * b0, List.replicate m 0, Nat.one_le_iff_ne_zero.mpr (by positivity),
    fun d hd => by rw [List.eq_of_mem_replicate hd]; omega, hrec r hre, ?_, fun i hi => ?_⟩
  · rw [hy, h7_T_iter_two_pow_mul hjf, wv_replicate_zero, hkm, hfj, pow_add]; ring
  · -- 6. T^i x < k^|ω_j|
    rw [List.length_replicate, hkm]
    have h1 : T^[i] x ≤ 2 ^ i * x := h7_T_iter_le i x
    have h2 : 3 ^ n * x < 2 ^ n * (y + 1) := by
      rw [hv]
      have : x < 2 ^ n * v := by omega
      calc 3 ^ n * x < 3 ^ n * (2 ^ n * v) := Nat.mul_lt_mul_of_pos_left this (by positivity)
        _ = 2 ^ n * (3 ^ n * v) := by ring
    have h3 : y + 1 ≤ 2 * y := by
      have : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr (by rw [hy]; positivity)
      omega
    have h4 : y = 2 ^ (e * m) * (2 ^ (j + r) * b0) := by
      rw [hy, show f = j + (e * m + r) by omega]; ring
    have h5 : 2 ^ (i + 1 + j + r) ≤ 2 ^ (2 * K + e) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h7 : T^[i] x * 3 ^ n < 2 ^ (i + 1 + j + r) * b0 * 2 ^ n * 2 ^ (e * m) := by
      calc T^[i] x * 3 ^ n ≤ 2 ^ i * x * 3 ^ n := Nat.mul_le_mul_right _ h1
        _ = 2 ^ i * (3 ^ n * x) := by ring
        _ < 2 ^ i * (2 ^ n * (y + 1)) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ ≤ 2 ^ i * (2 ^ n * (2 * y)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
        _ = 2 ^ (i + 1 + j + r) * b0 * 2 ^ n * 2 ^ (e * m) := by rw [h4]; ring
    have h8 : T^[i] x * 3 ^ n < 2 ^ (e * m) * 3 ^ n := by
      calc T^[i] x * 3 ^ n < 2 ^ (i + 1 + j + r) * b0 * 2 ^ n * 2 ^ (e * m) := h7
        _ ≤ 2 ^ (2 * K + e) * b0 * 2 ^ n * 2 ^ (e * m) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h5))
        _ ≤ 3 ^ n * 2 ^ (e * m) := Nat.mul_le_mul_right _ hn.le
        _ = 2 ^ (e * m) * 3 ^ n := by ring
    exact Nat.lt_of_mul_lt_mul_right h8

/-- **The climb (every base $k \ge 2$)**. -/
theorem climb_all {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (N : DFA (ℕ × ℕ) τ)
    (B K : ℕ) (hK : 1 ≤ K) :
    ∃ x n y, Good B x ∧ ¬ 3 ∣ x ∧ T^[n] x = y ∧ Eligible B K x n ∧
      ∀ j, j < K → ∃ pj wj, 1 ≤ pj ∧ Dig k wj ∧
        Recurrent (dstep N) (fun d => d < k) (topSt N k pj) ∧ T^[j] y = wv k wj pj ∧
        ∀ i, i < K → T^[i] x < k ^ wj.length := by
  rcases notPowTwo_or_powTwoBase hk with h | h
  · obtain ⟨x, n, f, h1, h2, h3, h4, h5⟩ := f2_climb h N B K hK
    exact ⟨x, n, 2 ^ f, h1, h2, h3, h4, h5⟩
  · exact climb_pow2 h N B K hK

end Collatz.Buchi.R3.H7
