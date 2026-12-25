import CollatzProof.Buchi.R3.PM2aX1.Statements
import CollatzProof.Buchi.R3.H4.U_U15b
import CollatzProof.Buchi.R3.PM2aX1.U_ORB
import CollatzProof.Buchi.R3.PM2aX1.U_TOPA

/-!
# Module `U_TOPB` of `R3/PM2aX1`

Leading-digit alignment, bases divisible by 3 (copies of `UU15b.final3_even_wait`, `final3_odd_wait`, `finalE_wait_3` with the same replacement), and the leading-digit-aligned assembly of `PM2aX1.x12E`, `PM2aX1.x12`, `PM2aX1.x13up`, `PM2aX1.x14*` (b).
No `sorry`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.PM2aX1

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

section TOPB

open Collatz.Buchi.AutoWF Collatz.Buchi.R3.H4

namespace UTOPB

open Collatz.Buchi.R3.H4.UU15b

/-- The (Seg↑_E) version for even bases divisible by 3: `k = 3^f 2^g o` (`f ≥ 1`, `o` prime to 6). An extension of a copy of `TopShort.final3_even`. -/
lemma final3_even_seg {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (heven : k % 2 = 0)
    {f g o : ℕ} (hf : 1 ≤ f) (hkf : k = 3 ^ f * (2 ^ g * o)) (ho2 : Nat.Coprime 2 o)
    (ho3 : Nat.Coprime 3 o) {K : ℕ} (hK1 : 1 ≤ K) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    {E : Set ℕ} (hE : UDZero E)
    (hseg : SegUpE R E) {P : ℕ → Prop} (hP : FamB k P) : ∃ y, P y ∧ GoodPt k A y := by
  obtain ⟨Bc, w0, cz, Lp, β₁, β₂, top, hw0, hc, hLp0, hLpA, h₁, h₂, hl, hlt, htop, hLpD, hfam⟩ :=
    hP
  have ho1 : 1 ≤ o := by
    rcases Nat.eq_zero_or_pos o with h0 | h0
    · subst h0; simp at ho2
    · exact h0
  have hkpow : ∀ n, k ^ n = 3 ^ (f * n) * (2 ^ (g * n) * o ^ n) := by
    intro n; rw [hkf, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  set m0 := w0.length with hm0
  set A0 := Nat.ofDigits k w0 with hA0
  set a := g * m0 with ha
  set oo := 3 ^ (f * m0) * o ^ m0 with hoo
  have hkoo : k ^ m0 = 2 ^ a * oo := by rw [hkpow, hoo, ha]; ring
  have hoo2 : Nat.Coprime 2 oo :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide)) (Nat.Coprime.pow_right _ ho2)
  obtain ⟨W, hW⟩ := killK_uniform hk A K
  set c := padicValNat 3 (Nat.totient o) with hc0
  set Λ := m0 + (c + 1) + W with hΛ
  set N := f * Λ with hN
  set n0 := Nat.totient o * o ^ Λ with hn0
  have hn0ne : n0 ≠ 0 := Nat.mul_ne_zero
    (by have := Nat.totient_pos.mpr (show 0 < o by omega); omega) (pow_ne_zero _ (by omega))
  have hv3 : padicValNat 3 n0 = c := v3_n0 ho1 ho3 Λ
  have h4 : 4 ^ n0 ≡ 1 [MOD o ^ Λ] := four_pow_one_mod ho2 Λ
  set D := 2 * n0 * (3 ^ N + K) with hDdef
  obtain ⟨J, hJN, hJ⟩ := exists_J' (2 ^ (a + D) * (k ^ (Λ + 1) + 1)) N
  -- the first class (a steps and J steps)
  obtain ⟨ρ0, hρ0lt, hρ0mod, hρ0⟩ := ascent_class a J 0 (A0 % 2 ^ a) (Nat.mod_lt _ (by positivity))
  simp only [add_zero, pow_zero, one_mul] at hρ0lt hρ0
  -- the point y0 that fixes the lower o-part
  obtain ⟨y0, hy0a, hy0b⟩ := Nat.chineseRemainder (Nat.Coprime.pow_left (a + J) hoo2) ρ0 A0
  set t1 := T^[a + J] y0 with ht1
  set F := f * (m0 + (c + 1)) with hF
  obtain ⟨r, hr1, hr2⟩ := Nat.chineseRemainder
    (Nat.Coprime.pow m0 F (Nat.Coprime.symm ho3)) t1 (3 ^ F - 1)
  set w := lw k (m0 + (c + 1)) r with hw
  have hwl : w.length = m0 + (c + 1) := by rw [hw, lw_length]
  obtain ⟨zk, hzkd, hzkl, hKz⟩ := hW w (lw_dig (by omega) _ _)
  rw [hwl] at hKz
  set τ := Nat.ofDigits k (w ++ zk) with hτ
  have hτw : τ ≡ r [MOD k ^ (m0 + (c + 1))] := by
    unfold Nat.ModEq
    have := ofDigits_append_lt hk (w := w) (z := zk)
    rw [hw, lw_length] at this
    rw [hτ, hw, this, ofDigits_lw hk, Nat.mod_mod]
  have hko : o ^ m0 ∣ k ^ (m0 + (c + 1)) := by
    rw [hkpow]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow o (by omega)) _) _
  have hk3 : 3 ^ F ∣ k ^ (m0 + (c + 1)) := by rw [hkpow, hF]; exact dvd_mul_right _ _
  have hτt1 : τ ≡ t1 [MOD o ^ m0] := (hτw.of_dvd hko).trans hr1
  have hτ3 : (τ + 1) % 3 ^ (c + 1) = 0 := by
    have h1 := neg_one_class (hτw.of_dvd hk3 |>.trans hr2)
    have hcF : c + 1 ≤ F := by
      rw [hF]; exact le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hf)
    exact mod_zero_of_dvd_of (pow_dvd_pow 3 hcF) h1
  have hcN : padicValNat 3 n0 + 1 ≤ N := by
    rw [hv3, hN]; exact le_trans (by omega : c + 1 ≤ Λ) (Nat.le_mul_of_pos_left _ hf)
  obtain ⟨i, hiK, hi, hiτ⟩ := exists_pow_neg_one_ge n0 N τ K hn0ne hcN (by rw [hv3]; exact hτ3)
  set d := 2 * n0 * i with hd
  have h2d : 2 ^ d = (4 ^ n0) ^ i := by rw [hd, pow_mul, pow_mul]; norm_num
  have hdD : d ≤ D := by rw [hd, hDdef]; exact Nat.mul_le_mul_left _ hi.le
  have hKd : K ≤ d := by
    rw [hd]; exact le_trans hiK (Nat.le_mul_of_pos_left _ (by omega))
  have h2do : 2 ^ d ≡ 1 [MOD o ^ Λ] := by
    rw [h2d]; simpa using Nat.ModEq.pow i h4
  have h2dτ : (2 ^ d * τ + 1) % 3 ^ N = 0 := by rw [h2d]; exact hiτ
  -- the second class (the following d steps)
  obtain ⟨ρ, hρlt, hρmod, hρ⟩ := class_even (a + J) d ρ0
  rw [Nat.mod_eq_of_lt hρ0lt] at hρmod
  set M := a + J + d with hM
  have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
    calc 2 ^ M * (k ^ (Λ + 1) + 1) ≤ 2 ^ (a + D) * (k ^ (Λ + 1) + 1) * 2 ^ J := by
          rw [mul_comm _ (2 ^ J), ← mul_assoc, ← pow_add]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 3 ^ J := hJ
  -- composing the properties of the classes
  have hcls : ∀ y, y % 2 ^ M = ρ →
      3 ^ J * y ≤ 2 ^ M * (T^[M] y + 1) ∧ (2 ^ d * T^[M] y + 1) % 3 ^ J = 0 ∧
      T^[a + J] y = 2 ^ d * T^[M] y := by
    intro y hy
    have hyaJ : y % 2 ^ (a + J) = ρ0 := by
      rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by omega : a + J ≤ M)), hy, hρmod]
    have h1 := hρ y hy
    obtain ⟨h2, h3⟩ := hρ0 y hyaJ
    rw [h1] at h2 h3
    refine ⟨?_, h3, h1⟩
    calc 3 ^ J * y ≤ 2 ^ (a + J) * (2 ^ d * T^[M] y + 1) := h2
      _ ≤ 2 ^ (a + J) * (2 ^ d * (T^[M] y + 1)) := by
          apply Nat.mul_le_mul_left
          rw [mul_add, mul_one]
          have := Nat.one_le_two_pow (n := d)
          omega
      _ = 2 ^ M * (T^[M] y + 1) := by rw [hM, pow_add 2 (a + J) d]; ring
  -- the point y*
  obtain ⟨ys, hys1, hys2⟩ := Nat.chineseRemainder (Nat.Coprime.pow_left M hoo2) ρ A0
  have hysM : ys % 2 ^ M = ρ := by
    unfold Nat.ModEq at hys1; rw [hys1, Nat.mod_eq_of_lt hρlt]
  set t2 := T^[M] ys with ht2
  have hdvd_o : o ^ m0 ∣ oo := dvd_mul_left _ _
  have ht2τ : t2 ≡ τ [MOD o ^ m0] := by
    have e1 : T^[a + J] ys = 2 ^ d * t2 := (hcls ys hysM).2.2
    have hy0ys : ys ≡ y0 [MOD 2 ^ (a + J) * o ^ m0] := by
      have hA : ys ≡ y0 [MOD 2 ^ (a + J)] := by
        unfold Nat.ModEq
        rw [← Nat.mod_mod_of_dvd ys (pow_dvd_pow 2 (by omega : a + J ≤ M)), hysM, hρmod]
        unfold Nat.ModEq at hy0a; rw [hy0a, Nat.mod_eq_of_lt hρ0lt]
      have hB : ys ≡ y0 [MOD o ^ m0] := (hys2.trans hy0b.symm).of_dvd hdvd_o
      exact (Nat.modEq_and_modEq_iff_modEq_mul
        (Nat.Coprime.pow _ _ ho2)).mp ⟨hA, hB⟩
    have h1 := T_iter_congr hy0ys
    rw [e1, ← ht1] at h1
    have h2 : 2 ^ d * t2 ≡ 1 * t2 [MOD o ^ m0] :=
      Nat.ModEq.mul_right t2 (h2do.of_dvd (pow_dvd_pow o (by omega)))
    rw [one_mul] at h2
    exact h2.symm.trans (h1.trans hτt1.symm)
  obtain ⟨e', he'⟩ := T_iter_add M ys
  have hu : Nat.Coprime (3 ^ e' * 3 ^ (f * m0)) (2 ^ (g * Λ) * o ^ (Λ - m0)) := by
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.mul_right (Nat.Coprime.pow _ _ (by decide))
        (Nat.Coprime.pow _ _ ho3)
    · exact Nat.Coprime.mul_right (Nat.Coprime.pow _ _ (by decide))
        (Nat.Coprime.pow _ _ ho3)
  obtain ⟨E1, hE1⟩ := gen_lift (a := o ^ m0) (q := 2 ^ (g * Λ) * o ^ (Λ - m0))
    (Nat.one_le_iff_ne_zero.mpr (by positivity)) hu ht2τ
  set yr := ys + 2 ^ M * (oo * E1) with hyr
  have hTyr : T^[M] yr = t2 + 3 ^ e' * 3 ^ (f * m0) * o ^ m0 * E1 := by
    rw [hyr, he', ht2, hoo]; ring
  have hyrM : yr % 2 ^ M = ρ := by rw [hyr, Nat.add_mul_mod_self_left, hysM]
  have hyrA : yr ≡ A0 [MOD k ^ m0] := by
    rw [hkoo]
    have hA : yr ≡ A0 [MOD 2 ^ a] := by
      unfold Nat.ModEq
      rw [← Nat.mod_mod_of_dvd yr (pow_dvd_pow 2 (by omega : a ≤ M)), hyrM,
        ← Nat.mod_mod_of_dvd ρ (pow_dvd_pow 2 (by omega : a ≤ a + J)), hρmod, hρ0mod]
    have hB : yr ≡ A0 [MOD oo] := by
      have : 2 ^ M * (oo * E1) ≡ 0 [MOD oo] :=
        Nat.modEq_zero_iff_dvd.mpr ⟨2 ^ M * E1, by ring⟩
      have h := Nat.ModEq.add_left ys this
      rw [add_zero] at h
      exact h.trans hys2
    exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow_left a hoo2)).mp ⟨hA, hB⟩
  -- T^M yr ≡ τ (mod k^Λ)
  have hTyrτ : T^[M] yr ≡ τ [MOD k ^ Λ] := by
    have hP2 : T^[M] yr ≡ τ [MOD 2 ^ (g * Λ) * o ^ Λ] := by
      rw [hTyr]
      have e : o ^ m0 * (2 ^ (g * Λ) * o ^ (Λ - m0)) = 2 ^ (g * Λ) * o ^ Λ := by
        rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (by omega : m0 ≤ Λ)]
      rw [← e]
      exact hE1
    have hP3 : T^[M] yr ≡ τ [MOD 3 ^ N] := by
      have h1 : (2 ^ d * T^[M] yr + 1) % 3 ^ N = 0 :=
        mod_zero_of_dvd_of (pow_dvd_pow 3 hJN) (hcls yr hyrM).2.1
      have h2 : 2 ^ d * T^[M] yr + 1 ≡ 2 ^ d * τ + 1 [MOD 3 ^ N] := by
        unfold Nat.ModEq; rw [h1, h2dτ]
      have h3 := Nat.ModEq.add_right_cancel' 1 h2
      exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow N d (by decide)) h3
    have hk3' : k ^ Λ = 3 ^ N * (2 ^ (g * Λ) * o ^ Λ) := by rw [hkpow, hN]
    rw [hk3']
    exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.mul_right
      (Nat.Coprime.pow _ _ (by decide)) (Nat.Coprime.pow _ _ ho3))).mp ⟨hP3, hP2⟩
  -- the lower word of the family (the part fixed by congruences)
  set L' := M + Λ + 2 with hL'
  set zlow := lw k L' (yr / k ^ m0) with hzlow
  set W1 := w0 ++ zlow with hW1
  have hW1d : Dig k W1 := hw0.append (lw_dig (by omega) _ _)
  have hW1len : W1.length = m0 + L' := by
    simp only [hW1, hzlow, List.length_append, lw_length, hm0]
  have hW1val : Nat.ofDigits k W1 = yr % k ^ (m0 + L') := by
    have := low_ofDigits hk hw0 yr L' 0 hyrA
    rw [List.replicate_zero, List.append_nil] at this
    exact this
  have hdvd : 2 ^ M * k ^ Λ ∣ k ^ (m0 + L') := by
    have h2M : 2 ^ M ∣ k ^ M := pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero heven) M
    have e : k ^ (m0 + L') = k ^ M * k ^ Λ * k ^ (m0 + 2) := by
      rw [show m0 + L' = M + Λ + (m0 + 2) by omega, pow_add, pow_add]
    rw [e]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul_right h2M _) _
  -- the free block z' = lw k L n, and a point outside the exceptions
  obtain ⟨y, ⟨hPy, hG⟩, hyS⟩ := avoid_pick hk (udzero_orbit hE M) (m0 + L')
    (m0 + L' + Bc + top)
    (Q := fun y => P y ∧ ((∀ i, i < M → T^[i] y ∉ E) → GoodPt k A y)) (by
    intro L n hn
    set z := zlow ++ lw k L n with hz
    have hzd : Dig k z := (lw_dig (by omega) _ _).append (lw_dig (by omega) _ _)
    have hassoc : w0 ++ z = W1 ++ lw k L n := (List.append_assoc w0 zlow (lw k L n)).symm
    have hPy := hfam z hzd [] hLp0
    rw [hassoc] at hPy
    obtain ⟨hc1, hc2⟩ := hc z hzd
    set y := Nat.ofDigits k (W1 ++ lw k L n ++ cz z ++ []) +
      k ^ (W1 ++ lw k L n ++ cz z ++ []).length * top with hy
    obtain ⟨hdig1, hdig2, hdig3, hdig4⟩ :=
      fam_digits hk hW1d L n top hn hc1 (Dig.nil k) htop hy
    rw [hW1len] at hdig1 hdig2 hdig3 hdig4
    refine ⟨y, ⟨hPy, fun hEy => ?_⟩, hdig1, ?_⟩
    swap
    · calc y < _ := hdig3
        _ ≤ k ^ (L + (m0 + L' + Bc + top)) :=
          Nat.pow_le_pow_right (by omega) (by simp only [List.length_nil]; omega)
    have hyyr : y ≡ yr [MOD k ^ (m0 + L')] := by
      unfold Nat.ModEq; rw [hdig2, hW1val]
    have hyyr' : y ≡ yr [MOD 2 ^ M * k ^ Λ] := hyyr.of_dvd hdvd
    have hyρ : y % 2 ^ M = ρ := by
      have := hyyr'.of_dvd (dvd_mul_right _ _)
      unfold Nat.ModEq at this; rw [this, hyrM]
    have hT : T^[M] y ≡ τ [MOD k ^ Λ] := (T_iter_congr hyyr').trans hTyrτ
    have hKy : ∀ l, l < K → KillAll k A (lw k Λ (2 ^ l * T^[M] y)) := by
      intro l hl
      rw [lw_congr hk (Nat.ModEq.mul_left (2 ^ l) hT)]
      exact hKz l hl
    have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by omega)) hdig4
    have hgrow := grow_of hJ' (hcls y hyρ).1 hy1
    have hbig : 3 * 2 ^ M ≤ y := big_of hk (by omega) hdig4
    have hev := heven_of (a := a + J) (d := d) (y := y) (hcls y hyρ).2.2
    exact goodPt_of_ascent_segE hk hA hseg hK1 hKd (by omega) hbig hgrow
      (fun i h1 h2 => hev i (by omega) h2) hKy hEy)
  exact ⟨y, hPy, hG (fun i hi hiE => hyS ⟨i, hi, hiE⟩)⟩

/-- The (Seg↑_E) version for odd bases divisible by 3: `k = 3^f o` (`f ≥ 1`, `o` prime to 6). An extension of a copy of `TopShort.final3_odd`. -/
lemma final3_odd_seg {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {f o : ℕ} (hf : 1 ≤ f)
    (hkf : k = 3 ^ f * o) (ho2 : Nat.Coprime 2 o) (ho3 : Nat.Coprime 3 o) {K : ℕ} (hK1 : 1 ≤ K)
    {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    {E : Set ℕ} (hE : UDZero E)
    (hseg : SegUpE R E) {P : ℕ → Prop} (hP : FamB k P) : ∃ y, P y ∧ GoodPt k A y := by
  obtain ⟨Bc, w0, cz, Lp, β₁, β₂, top, hw0, hc, hLp0, hLpA, h₁, h₂, hl, hlt, htop, hLpD, hfam⟩ :=
    hP
  have hk2 : Nat.Coprime 2 k := by
    rw [hkf]; exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide)) ho2
  have ho1 : 1 ≤ o := by
    rcases Nat.eq_zero_or_pos o with h0 | h0
    · subst h0; simp at ho2
    · exact h0
  set m0 := w0.length with hm0
  set A0 := Nat.ofDigits k w0 with hA0
  set δ := Nat.ofDigits k β₂ - Nat.ofDigits k β₁ with hδdef
  have hδ0 : δ ≠ 0 := by omega
  obtain ⟨ν, δ', hδ'odd, hδ⟩ := Nat.exists_eq_two_pow_mul_odd hδ0
  obtain ⟨W, hW⟩ := killK_uniform hk A K
  set c := padicValNat 3 (Nat.totient o) with hc0
  set Λ := m0 + 2 ^ ν * (c + 1 + W) with hΛ
  set N := f * Λ with hN
  set n0 := Nat.totient o * o ^ Λ with hn0
  have hn0ne : n0 ≠ 0 := Nat.mul_ne_zero
    (by have := Nat.totient_pos.mpr (show 0 < o by omega); omega) (pow_ne_zero _ (by omega))
  have hv3 : padicValNat 3 n0 = c := v3_n0 ho1 ho3 Λ
  have h4 : 4 ^ n0 ≡ 1 [MOD o ^ Λ] := four_pow_one_mod ho2 Λ
  set D := 2 * n0 * (3 ^ N + K) with hDdef
  obtain ⟨J, hJN, hJ⟩ := exists_J' (2 ^ (ν + D) * (k ^ (Λ + 1) + 1)) N
  have hasc : ∀ s, ∃ ρ, ρ < 2 ^ (ν + J) ∧ ρ % 2 ^ ν = s % 2 ^ ν ∧
      ∀ y, y % 2 ^ (ν + J) = ρ →
        3 ^ J * y ≤ 2 ^ (ν + J) * (T^[ν + J] y + 1) ∧ (T^[ν + J] y + 1) % 3 ^ J = 0 := by
    intro s
    obtain ⟨ρ, h1, h2, h3⟩ := ascent_class ν J 0 (s % 2 ^ ν) (Nat.mod_lt _ (by positivity))
    simp only [add_zero, pow_zero, one_mul] at h1 h3
    exact ⟨ρ, h1, by simpa using h2, h3⟩
  choose ρ0 hρ0lt hρ0mod hρ0 using hasc
  have hce : ∀ s d, ∃ ρ, ρ < 2 ^ (ν + J + d) ∧ ρ % 2 ^ (ν + J) = ρ0 s ∧
      ∀ y, y % 2 ^ (ν + J + d) = ρ → T^[ν + J] y = 2 ^ d * T^[ν + J + d] y := by
    intro s d
    obtain ⟨ρ, h1, h2, h3⟩ := class_even (ν + J) d (ρ0 s)
    exact ⟨ρ, h1, by rw [h2, Nat.mod_eq_of_lt (hρ0lt s)], h3⟩
  choose ρc hρclt hρcmod hρc using hce
  obtain ⟨Y, ds, hYA, hYK⟩ := mak3W hk hf hkf ho2 ho3 hW ν J m0 A0 c Λ n0 hn0ne hv3 h4 hJN ρ0
    hρ0lt (fun s y hy => (hρ0 s y hy).2) ρc hρcmod hρc (2 ^ ν) le_rfl
  -- the lower word (the part fixed by congruences)
  set Rr := ν + J + D + 2 with hRr
  set zlow := lw k (2 ^ ν * (c + 1 + W)) (Y / k ^ m0) ++ List.replicate Rr 0 with hzlow
  set W1 := w0 ++ zlow with hW1
  have hW1d : Dig k W1 :=
    hw0.append ((lw_dig (by omega) _ _).append (Dig.replicate_zero (by omega) _))
  have hW1val : Nat.ofDigits k W1 = Y % k ^ Λ :=
    low_ofDigits hk hw0 Y (2 ^ ν * (c + 1 + W)) Rr hYA
  have hW1len : W1.length = Λ + Rr := by
    simp only [hW1, hzlow, List.length_append, lw_length, List.length_replicate, hΛ, hm0]; ring
  have hΛ1 : 1 ≤ Λ := by
    have : 1 ≤ 2 ^ ν * (c + 1 + W) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hJ1 : 1 ≤ J := le_trans (le_trans hΛ1 (Nat.le_mul_of_pos_left _ hf)) hJN
  -- the modulus of the super-block matching the 2-adic classes is fixed to 2^Mmax (so that the length bound of β does not depend on z')
  set Mmax := ν + J + D with hMmax
  set φ := Nat.totient (2 ^ Mmax) with hφ
  have hφpos : 1 ≤ φ := Nat.totient_pos.mpr (by positivity)
  have hkφ : k ^ φ ≡ 1 [MOD 2 ^ Mmax] :=
    Nat.ModEq.pow_totient (Nat.Coprime.pow_left Mmax hk2).symm
  set Bβ := 2 ^ Mmax * 2 ^ Mmax * φ * β₁.length with hBβ
  obtain ⟨y, ⟨hPy, hG⟩, hyS⟩ := avoid_pick hk (udzero_orbit hE Mmax) (Λ + Rr)
    (Λ + Rr + Bc + Bβ + top)
    (Q := fun y => P y ∧ ((∀ i, i < Mmax → T^[i] y ∉ E) → GoodPt k A y)) (by
    intro L n hn
    set z := zlow ++ lw k L n with hz
    have hzd : Dig k z := (((lw_dig (by omega) _ _).append (Dig.replicate_zero (by omega) _))).append
      (lw_dig (by omega) _ _)
    have hassoc : w0 ++ z = W1 ++ lw k L n := (List.append_assoc w0 zlow (lw k L n)).symm
    obtain ⟨hc1, hc2⟩ := hc z hzd
    set L1 := W1 ++ lw k L n with hL1def
    set L2 := cz z with hL2def
    have hL1len : L1.length = Λ + Rr + L := by
      rw [hL1def, List.length_append, hW1len, lw_length]
    set C := Nat.ofDigits k L1 + k ^ L1.length * (Nat.ofDigits k L2 + k ^ L2.length * top)
      with hC
    set s0 := C % 2 ^ ν with hs0
    have hs0lt : s0 < 2 ^ ν := Nat.mod_lt _ (by positivity)
    obtain ⟨hKd0, hd0D, hK0⟩ := hYK s0 hs0lt
    set d0 := ds s0 with hd0
    have hd0D' : d0 < D := by rw [hDdef, hN]; exact hd0D
    set M := ν + J + d0 with hM
    have hMle : M ≤ Mmax := by omega
    set ρ := ρc s0 d0 with hρ
    have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
      calc 2 ^ M * (k ^ (Λ + 1) + 1) ≤ 2 ^ (ν + D) * (k ^ (Λ + 1) + 1) * 2 ^ J := by
            rw [mul_comm _ (2 ^ J), ← mul_assoc, ← pow_add]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ < 3 ^ J := hJ
    set u := k ^ L1.length * k ^ L2.length * δ' with hu
    have hu2 : Nat.Coprime u 2 :=
      Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ hk2.symm)
        (Nat.Coprime.pow_left _ hk2.symm)) (Nat.coprime_two_right.mpr hδ'odd)
    have hCρ : C ≡ ρ [MOD 2 ^ ν] := by
      unfold Nat.ModEq
      rw [hρ, ← Nat.mod_mod_of_dvd (ρc s0 d0) (pow_dvd_pow 2 (by omega : ν ≤ ν + J)), hρcmod,
        hρ0mod, hs0, Nat.mod_mod]
    obtain ⟨E0, hE0⟩ := lift (k := 2) (u := u) (m := ν) (Λ := M) (t1 := C) (τ := ρ) le_rfl hu2
      (by omega) hCρ
    set E' := E0 % 2 ^ (M - ν) with hE'def
    have hE' : C + u * 2 ^ ν * E' ≡ ρ [MOD 2 ^ M] := by
      refine Nat.ModEq.trans ?_ hE0
      have hsplit : E0 = E' + 2 ^ (M - ν) * (E0 / 2 ^ (M - ν)) := (Nat.mod_add_div _ _).symm
      have h2 : 2 ^ ν * 2 ^ (M - ν) = 2 ^ M := by rw [← pow_add]; congr 1; omega
      have e : C + u * 2 ^ ν * E0 = C + u * 2 ^ ν * E' + 2 ^ M * (u * (E0 / 2 ^ (M - ν))) := by
        conv_lhs => rw [hsplit]
        rw [← h2]; ring
      rw [e]
      unfold Nat.ModEq
      rw [Nat.add_mul_mod_self_left]
    have hE'lt : E' < 2 ^ Mmax :=
      lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))
    obtain ⟨β, hβ, hβlen, hβval, hβL⟩ :=
      super_word' (Q := 2 ^ Mmax) (Nat.one_le_two_pow) hLp0 hLpA h₁ h₂ hl hlt hφpos hkφ E'
    have hβB : β.length ≤ Bβ := by
      rw [hβL, hBβ]
      calc E' * 2 ^ Mmax * (φ * β₁.length) ≤ 2 ^ Mmax * 2 ^ Mmax * (φ * β₁.length) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hE'lt.le)
        _ = 2 ^ Mmax * 2 ^ Mmax * φ * β₁.length := by ring
    have hdvdM : 2 ^ M ∣ 2 ^ Mmax := pow_dvd_pow 2 hMle
    have hβlen' := hβlen.of_dvd hdvdM
    have hβval' := hβval.of_dvd hdvdM
    have hPy := hfam z hzd β hβ
    rw [hassoc] at hPy
    have hyval := fam_val k L1 L2 β top
    set y := Nat.ofDigits k (L1 ++ L2 ++ β) + k ^ (L1 ++ L2 ++ β).length * top with hy
    obtain ⟨hdig1, hdig2, hdig3, hdig4⟩ :=
      fam_digits hk hW1d L n top hn hc1 (hLpD β hβ) htop hy
    rw [hW1len] at hdig1 hdig2 hdig3 hdig4
    refine ⟨y, ⟨hPy, fun hEy => ?_⟩, hdig1, ?_⟩
    swap
    · calc y < _ := hdig3
        _ ≤ k ^ (L + (Λ + Rr + Bc + Bβ + top)) :=
          Nat.pow_le_pow_right (by omega) (by omega)
    have hy2 : y ≡ ρ [MOD 2 ^ M] := by
      rw [hyval]
      have e1 : Nat.ofDigits k β + k ^ β.length * top ≡ E' * δ + 1 * top [MOD 2 ^ M] :=
        Nat.ModEq.add hβval' (Nat.ModEq.mul_right _ hβlen')
      have e2 := Nat.ModEq.add_left (Nat.ofDigits k L1) (Nat.ModEq.mul_left (k ^ L1.length)
        (Nat.ModEq.add_left (Nat.ofDigits k L2) (Nat.ModEq.mul_left (k ^ L2.length) e1)))
      have e3 : Nat.ofDigits k L1 + k ^ L1.length * (Nat.ofDigits k L2 + k ^ L2.length *
          (E' * δ + 1 * top)) = C + u * 2 ^ ν * E' := by
        rw [hC, hu, hδ]; ring
      rw [e3] at e2
      exact e2.trans hE'
    have hyK : y ≡ Y [MOD k ^ Λ] := by
      unfold Nat.ModEq
      rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow k (by omega : Λ ≤ Λ + Rr)), hdig2, hW1val,
        Nat.mod_mod]
    have hyρ : y % 2 ^ M = ρ := by
      have := hy2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt (hρclt s0 d0)]
    have hK := hK0 y hyρ hyK
    have hyJ : y % 2 ^ (ν + J) = ρ0 s0 := by
      rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by omega : ν + J ≤ M)), hyρ, hρ, hρcmod]
    have hasc1 := (hρ0 s0 y hyJ).1
    have hev0 := hρc s0 d0 y hyρ
    rw [hev0] at hasc1
    have hasc2 : 3 ^ J * y ≤ 2 ^ M * (T^[M] y + 1) := by
      calc 3 ^ J * y ≤ 2 ^ (ν + J) * (2 ^ d0 * T^[M] y + 1) := hasc1
        _ ≤ 2 ^ (ν + J) * (2 ^ d0 * (T^[M] y + 1)) := by
            apply Nat.mul_le_mul_left
            rw [mul_add, mul_one]
            have := Nat.one_le_two_pow (n := d0)
            omega
        _ = 2 ^ M * (T^[M] y + 1) := by rw [hM, pow_add 2 (ν + J) d0]; ring
    have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by omega)) hdig4
    have hgrow := grow_of hJ' hasc2 hy1
    have hbig : 3 * 2 ^ M ≤ y := big_of hk (by omega) hdig4
    have hev := heven_of (a := ν + J) (d := d0) (y := y) hev0
    exact goodPt_of_ascent_segE hk hA hseg hK1 hKd0 (by omega) hbig hgrow
      (fun i h1 h2 => hev i (by omega) h2) hK (fun i hi => hEy i (by omega)))
  exact ⟨y, hPy, hG (fun i hi hiE => hyS ⟨i, hi, hiE⟩)⟩


end UTOPB

/-- The final step for bases divisible by 3 (a copy of `H4.finalE_wait_3` with the replacement). -/
theorem finalE_seg_3 {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (hk3 : 3 ∣ k)
    {K : ℕ} (hK : 1 ≤ K) {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}
    (hA : RelRecognizedTop k R A) {E : Set ℕ}
    (hE : UDZero E) (hseg : SegUpE R E) {P : ℕ → Prop} (hP : FamB k P) :
    ∃ y, P y ∧ GoodPt k A y := by
  obtain ⟨f, k', hk'3, hkf⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) 3
    (by norm_num)
  have hf : 1 ≤ f := by
    by_contra h
    have hf0 : f = 0 := by omega
    rw [hf0, pow_zero, one_mul] at hkf
    rw [hkf] at hk3
    exact hk'3 hk3
  have hk'0 : k' ≠ 0 := by
    rintro rfl; simp at hkf; omega
  obtain ⟨g, o, hoodd, hk'o⟩ := Nat.exists_eq_two_pow_mul_odd hk'0
  have ho2 : Nat.Coprime 2 o := Nat.coprime_two_left.mpr hoodd
  have ho3 : Nat.Coprime 3 o := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h
    exact hk'3 (hk'o ▸ Dvd.dvd.mul_left h _)
  rw [hk'o] at hkf
  rcases Nat.mod_two_eq_zero_or_one k with he | hodd
  · exact UTOPB.final3_even_seg hk he hf hkf ho2 ho3 hK hA hE hseg hP
  · have hg : g = 0 := by
      by_contra hg
      have h2 : 2 ∣ k := by
        rw [hkf]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self 2 hg) _) _
      omega
    rw [hg, pow_zero, one_mul] at hkf
    exact UTOPB.final3_odd_seg hk hf hkf ho2 ho3 hK hA hE hseg hP

end TOPB

/-- **`PM2aX1.x12E`**. The proof has the same shape as the assembly of `H4.densSUp_wait` (`K = 1`). -/
theorem x12E : x12E_stmt.{u} := by
  intro σ _ k hk R A hA hwf E hE hseg
  have final : ∀ P, H4.FamB k P → ∃ y, P y ∧ GoodPt k A y := fun P hP => by
    by_cases h3 : 3 ∣ k
    · exact finalE_seg_3 hk h3 le_rfl hA hE hseg hP
    · exact finalE_seg_not3 hk ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3) le_rfl hA
        hE hseg hP
  obtain ⟨y0, -, hy0⟩ := final _ (H4.famB_univ hk)
  obtain ⟨x, hx, hmin⟩ := hwf.has_min {x | GoodPt k A x} ⟨y0, hy0⟩
  obtain ⟨y, hyx, hy⟩ := final _ (H4.famB_of_goodPt hk hA hx)
  exact hmin y hy hyx

/-- **`PM2aX1.x12`**: `x12E` with `E = ∅` (a check by a route different from `F34.propTopSeg`). -/
theorem x12 : x12_stmt.{u} := by
  intro σ _ k hk R A hA hwf hseg
  exact x12E hk hA hwf ∅ H4.udzero_empty ((segUpE_empty_iff R).mpr hseg)

/-- **`PM2aX1.x13up`**. -/
theorem x13up : x13up_stmt.{u} := by
  intro σ _ k hk R A hA hwf hE
  exact x12E hk hA hwf (EUp R) hE (segUpE_EUp R)

/-- **`propTop_stmt` in `PM2aX1.x14*` (b)**: transitivity + (D) ⟹ (Seg′) ⟹ (Seg↑) (`F34.segP_of_trans`, `F34.segUp_of_segP`). -/
theorem x14b_propTop : x14b_propTop_stmt.{u} := by
  intro h12 σ _ k hk R A hA htrans hwf hdesc
  exact h12 hk hA hwf (F34.segUp_of_segP (F34.segP_of_trans htrans hdesc))

/-- **`H4.densSUp` in `PM2aX1.x14*` (b)** (`K = 1`). -/
theorem x14b_densSUp : x14b_densSUp_stmt.{u} := by
  intro h12E σ _ k hk R A hA htrans hwf E hE hD
  exact h12E hk hA hwf E hE (x14a R E htrans hD)

/-- **The core of `PM2aX1.x15*` (c) (leading-digit alignment)**. -/
theorem x15c_core_top : x15c_core_top_stmt.{u} := by
  intro σ _ k hk R A hA hwf hM
  exact x12 hk hA hwf ((segUp_iff_MUp R).mpr hM)

end Collatz.Buchi.R3.PM2aX1
