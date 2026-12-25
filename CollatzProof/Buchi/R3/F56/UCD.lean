import CollatzProof.Buchi.R3.F56.UA

/-!
# `final_gen` and `makT`

Proves `final_gen` and `makT`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F56

open Collatz.Buchi

/-! ### Auxiliary lemmas: residues, the tail of even steps, the choice of `d` -/

open TopShort in
/-- A `t` with `2^j t ≡ k^b (mod k^(b+W))` (`j ≤ b`; division for even bases, the inverse of 2 for odd bases). -/
lemma f56c_two_inv {k : ℕ} (hk : 2 ≤ k) {j b : ℕ} (hjb : j ≤ b) (W : ℕ) :
    ∃ t, 2 ^ j * t ≡ k ^ b [MOD k ^ (b + W)] := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · obtain ⟨t, ht⟩ : 2 ^ j ∣ k ^ b :=
      (pow_dvd_pow 2 hjb).trans (pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero h) b)
    exact ⟨t, by rw [← ht]⟩
  · have hc : Nat.Coprime (2 ^ j) (k ^ (b + W)) :=
      Nat.Coprime.pow _ _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h))
    rcases Nat.eq_zero_or_pos (b + W) with h0 | h0
    · refine ⟨0, ?_⟩
      rw [h0, pow_zero]; exact Nat.modEq_one
    · have h1 : 1 < k ^ (b + W) := Nat.one_lt_pow (by omega) (by omega)
      obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc h1
      refine ⟨u * k ^ b, ?_⟩
      have h2 : 2 ^ j * u ≡ 1 [MOD k ^ (b + W)] := by
        unfold Nat.ModEq; rw [hu, Nat.mod_eq_of_lt h1]
      have := Nat.ModEq.mul_right (k ^ b) h2
      rw [one_mul, mul_assoc] at this
      exact this

open TopShort in
/-- The residue lemma: extend the prefix `p` (modulo `k^Λ0`) to build an `X` such that, for every `j < n`, the low digits
of `2^j X` kill all states that are not good. Each stage adds a buffer of `r` digits and a killing word of `W` digits. -/
lemma f56c_resid {σ : Type*} [Fintype σ] {k : ℕ} {A : DFA (Option ℕ × Option ℕ) σ} (hk : 2 ≤ k)
    {W : ℕ} (hW : ∀ w, Dig k w → ∃ z, Dig k z ∧ z.length = W ∧ KillAll k A (w ++ z))
    (r Λ0 p : ℕ) :
    ∀ n, n ≤ r → ∃ X, X ≡ p [MOD k ^ Λ0] ∧ ∀ j, j < n → ∀ X', X' ≡ X [MOD k ^ (Λ0 + n * (r + W))] →
      KillAll k A (lw k (Λ0 + n * (r + W)) (2 ^ j * X')) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨p, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    intro hn
    obtain ⟨X, hXp, hX⟩ := ih (by omega)
    set Λn := Λ0 + n * (r + W) with hΛn
    set L := Λn + r + W with hL
    have hΛ' : Λ0 + (n + 1) * (r + W) = L := by rw [hL, hΛn]; ring
    rw [hΛ']
    set w := lw k (Λn + r) (2 ^ n * X) with hw
    obtain ⟨zk, hzkd, hzkl, hK⟩ := hW w (lw_dig (by omega) _ _)
    set τ := Nat.ofDigits k (w ++ zk) with hτ
    have hτlen : (w ++ zk).length = L := by simp [hw, lw_length, hzkl, hL]
    have hτw : τ ≡ 2 ^ n * X [MOD k ^ (Λn + r)] := by
      unfold Nat.ModEq
      have := ofDigits_append_lt hk (w := w) (z := zk)
      rw [hw, lw_length] at this
      rw [hτ, hw, this, ofDigits_lw hk, Nat.mod_mod]
    set τ' := τ + k ^ L * (2 ^ n * X) with hτ'
    have hle : 2 ^ n * X ≤ τ' := by
      have : 2 ^ n * X ≤ k ^ L * (2 ^ n * X) := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have hτ'L : τ' ≡ τ [MOD k ^ L] := by
      have : k ^ L * (2 ^ n * X) ≡ 0 [MOD k ^ L] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have h := Nat.ModEq.add_left τ this
      rw [add_zero] at h
      exact h
    have hτ'w : 2 ^ n * X ≡ τ' [MOD k ^ (Λn + r)] := by
      have h0 : k ^ L * (2 ^ n * X) ≡ 0 [MOD k ^ (Λn + r)] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow k (by omega)) _)
      have := Nat.ModEq.add hτw h0
      rw [add_zero] at this
      exact this.symm
    obtain ⟨δ, hδ⟩ := (Nat.modEq_iff_dvd' hle).mp hτ'w
    have hτ'eq : τ' = 2 ^ n * X + k ^ (Λn + r) * δ := by omega
    obtain ⟨t, ht⟩ := f56c_two_inv hk (j := n) (b := r) (by omega) W
    set X1 := X + k ^ Λn * (t * δ) with hX1
    have hX1X : X1 ≡ X [MOD k ^ Λn] := by
      have : k ^ Λn * (t * δ) ≡ 0 [MOD k ^ Λn] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have h := Nat.ModEq.add_left X this
      rw [add_zero] at h
      exact h
    have hX1τ : 2 ^ n * X1 ≡ τ [MOD k ^ L] := by
      have h1 : 2 ^ n * t * δ * k ^ Λn ≡ k ^ r * δ * k ^ Λn [MOD k ^ (r + W) * k ^ Λn] :=
        Nat.ModEq.mul_right' _ (Nat.ModEq.mul_right δ ht)
      have e1 : k ^ (r + W) * k ^ Λn = k ^ L := by rw [← pow_add, hL]; ring_nf
      rw [e1] at h1
      have h2 := Nat.ModEq.add_left (2 ^ n * X) h1
      have e2 : 2 ^ n * X + 2 ^ n * t * δ * k ^ Λn = 2 ^ n * X1 := by rw [hX1]; ring
      have e3 : 2 ^ n * X + k ^ r * δ * k ^ Λn = τ' := by rw [hτ'eq, pow_add]; ring
      rw [e2, e3] at h2
      exact h2.trans hτ'L
    refine ⟨X1, (hX1X.of_dvd (pow_dvd_pow k (by omega))).trans hXp, ?_⟩
    intro j hj X' hX'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · have hX'X : X' ≡ X [MOD k ^ Λn] :=
        (hX'.of_dvd (pow_dvd_pow k (by omega))).trans hX1X
      have := hX j hj X' hX'X
      rw [show L = Λn + (r + W) by omega, lw_add]
      exact KillAll_mono this (lw_dig (by omega) _ _)
    · have h2 : 2 ^ j * X' ≡ τ [MOD k ^ L] := (Nat.ModEq.mul_left _ hX').trans hX1τ
      rw [lw_congr hk h2, ← hτlen, hτ, lw_ofDigits hk ((lw_dig (by omega) _ _).append hzkd)]
      exact hK

/-- The tail of even steps: if `T^P y = 2^d T^(P+d) y`, then `T^(P+d-j) y = 2^j T^(P+d) y` for `j ≤ d`. -/
lemma f56c_tail {P d y : ℕ} (h : T^[P] y = 2 ^ d * T^[P + d] y) {j : ℕ} (hj : j ≤ d) :
    T^[P + d - j] y = 2 ^ j * T^[P + d] y := by
  rw [show P + d - j = (d - j) + P by omega, Function.iterate_add_apply, h,
    show 2 ^ d * T^[P + d] y = 2 ^ (d - j) * (2 ^ j * T^[P + d] y) by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj],
    TopShort.T_iter_two_pow_mul]

/-- `4^n0 ≡ 1 (mod 3^(v₃ n0 + 1))`. -/
lemma f56c_four_mod {n0 : ℕ} (hn0 : n0 ≠ 0) : 4 ^ n0 ≡ 1 [MOD 3 ^ (padicValNat 3 n0 + 1)] := by
  have h1 := TopShort.v3_four_pow n0 hn0
  have hg1 : 1 < 4 ^ n0 := Nat.one_lt_pow hn0 (by norm_num)
  have hd : 3 ^ (padicValNat 3 n0 + 1) ∣ 4 ^ n0 - 1 :=
    (padicValNat_dvd_iff_le (p := 3) (by omega)).mpr (by rw [h1]; omega)
  exact ((Nat.modEq_iff_dvd' hg1.le).mpr hd).symm

/-- The choice of the number `d` of following even steps: `r ≤ d`, `2^d ≡ 1 (mod o^Λ)`, `2^d X ≡ -1 (mod 3^(fΛ))`. -/
lemma f56c_choose_d {f o : ℕ} (ho2 : Nat.Coprime 2 o) (ho3 : Nat.Coprime 3 o) (ho1 : 1 ≤ o)
    (Λ r X : ℕ) (hX : 1 ≤ f → padicValNat 3 (Nat.totient o) + 1 ≤ Λ ∧
      (X + 1) % 3 ^ (padicValNat 3 (Nat.totient o) + 1) = 0) :
    ∃ d, r ≤ d ∧ d < 2 * (Nat.totient o * o ^ Λ) * (3 ^ (f * Λ) + r) ∧
      2 ^ d ≡ 1 [MOD o ^ Λ] ∧ (2 ^ d * X + 1) % 3 ^ (f * Λ) = 0 := by
  set n0 := Nat.totient o * o ^ Λ with hn0
  have hn0ne : n0 ≠ 0 := Nat.mul_ne_zero
    (by have := Nat.totient_pos.mpr (show 0 < o by omega); omega) (pow_ne_zero _ (by omega))
  have h4 : 4 ^ n0 ≡ 1 [MOD o ^ Λ] := TopShort.four_pow_one_mod ho2 Λ
  have h2d : ∀ m, 2 ^ (2 * n0 * m) = (4 ^ n0) ^ m := by
    intro m; rw [pow_mul, pow_mul]; norm_num
  rcases Nat.eq_zero_or_pos f with hf | hf
  · refine ⟨2 * n0 * r, ?_, ?_, ?_, ?_⟩
    · nlinarith [Nat.one_le_iff_ne_zero.mpr hn0ne]
    · rw [hf, zero_mul, pow_zero]; nlinarith [Nat.one_le_iff_ne_zero.mpr hn0ne]
    · rw [h2d]; simpa using Nat.ModEq.pow r h4
    · rw [hf, zero_mul, pow_zero, Nat.mod_one]
  · obtain ⟨hΛ, hX3⟩ := hX hf
    have hv3 : padicValNat 3 n0 = padicValNat 3 (Nat.totient o) := TopShort.v3_n0 ho1 ho3 Λ
    set X' := (4 ^ n0) ^ r * X with hX'
    have hX'3 : (X' + 1) % 3 ^ (padicValNat 3 n0 + 1) = 0 := by
      have h1 : (4 ^ n0) ^ r ≡ 1 [MOD 3 ^ (padicValNat 3 n0 + 1)] := by
        simpa using Nat.ModEq.pow r (f56c_four_mod hn0ne)
      have h2 : X' + 1 ≡ 1 * X + 1 [MOD 3 ^ (padicValNat 3 n0 + 1)] :=
        Nat.ModEq.add_right 1 (Nat.ModEq.mul_right X h1)
      rw [one_mul] at h2
      unfold Nat.ModEq at h2
      rw [h2, hv3, hX3]
    have hN : padicValNat 3 n0 + 1 ≤ f * Λ := by
      rw [hv3]; exact le_trans hΛ (Nat.le_mul_of_pos_left _ hf)
    obtain ⟨i, hi, hiX⟩ := TopShort.exists_pow_neg_one n0 (f * Λ) X' hn0ne hN hX'3
    refine ⟨2 * n0 * (i + r), ?_, ?_, ?_, ?_⟩
    · nlinarith [Nat.one_le_iff_ne_zero.mpr hn0ne]
    · exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    · rw [h2d]; simpa using Nat.ModEq.pow (i + r) h4
    · rw [h2d, pow_add, mul_assoc]; exact hiX

open TopShort in
/-- The window version of `mak3` (odd base `k = 3^f o`, `f ≥ 0`): for each class, choose the number `d_s ≥ r` of following even steps so that,
for every `i < r`, the low digits of `2^i T^(ν+J+d_s) y` kill all states that are not good. -/
lemma f56c_makW {σ : Type*} [Fintype σ] {k : ℕ} {A : DFA (Option ℕ × Option ℕ) σ} (hk : 2 ≤ k)
    {f o : ℕ} (hkf : k = 3 ^ f * o) (ho2 : Nat.Coprime 2 o) (ho3 : Nat.Coprime 3 o)
    {W : ℕ} (hW : ∀ w, Dig k w → ∃ z, Dig k z ∧ z.length = W ∧ KillAll k A (w ++ z))
    (ν J m0 A0 Λf r : ℕ) (hJ : f * Λf ≤ J)
    (ρ0 : ℕ → ℕ) (hρ0lt : ∀ s, ρ0 s < 2 ^ (ν + J))
    (hρ0 : ∀ s y, y % 2 ^ (ν + J) = ρ0 s → (T^[ν + J] y + 1) % 3 ^ J = 0)
    (ρc : ℕ → ℕ → ℕ) (hρcmod : ∀ s d, ρc s d % 2 ^ (ν + J) = ρ0 s)
    (hρc : ∀ s d y, y % 2 ^ (ν + J + d) = ρc s d → T^[ν + J] y = 2 ^ d * T^[ν + J + d] y) :
    ∀ j, m0 + j * (padicValNat 3 (Nat.totient o) + 1 + r * (r + W)) ≤ Λf →
      ∃ Y : ℕ, ∃ ds : ℕ → ℕ, Y ≡ A0 [MOD k ^ m0] ∧
      ∀ s, s < j → r ≤ ds s ∧ ds s < 2 * (Nat.totient o * o ^ Λf) * (3 ^ (f * Λf) + r) ∧
        ∀ y, y % 2 ^ (ν + J + ds s) = ρc s (ds s) →
          y ≡ Y [MOD k ^ (m0 + j * (padicValNat 3 (Nat.totient o) + 1 + r * (r + W)))] →
          ∀ i, i < r → KillAll k A (lw k (m0 + j * (padicValNat 3 (Nat.totient o) + 1 + r * (r + W)))
            (2 ^ i * T^[ν + J + ds s] y)) := by
  set c := padicValNat 3 (Nat.totient o) with hc0
  have hk2 : Nat.Coprime 2 k := by
    rw [hkf]; exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide)) ho2
  have hkpow : ∀ n, k ^ n = 3 ^ (f * n) * o ^ n := by
    intro n; rw [hkf, mul_pow, ← pow_mul]
  have ho1 : 1 ≤ o := by
    rcases Nat.eq_zero_or_pos o with h0 | h0
    · subst h0; simp at ho2
    · exact h0
  intro j
  induction j with
  | zero => exact fun _ => ⟨A0, fun _ => 0, rfl, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
  | succ j ih =>
    intro hj
    obtain ⟨Y, ds, hYA, hY⟩ := ih (by nlinarith)
    set Λj := m0 + j * (c + 1 + r * (r + W)) with hΛj
    have hΛ' : m0 + (j + 1) * (c + 1 + r * (r + W)) = Λj + (c + 1) + r * (r + W) := by
      rw [hΛj]; ring
    rw [hΛ'] at hj ⊢
    obtain ⟨y0, hy0a, hy0b⟩ := Nat.chineseRemainder (Nat.Coprime.pow (ν + J) Λj hk2) (ρ0 j) Y
    have hy0J : y0 % 2 ^ (ν + J) = ρ0 j := by
      unfold Nat.ModEq at hy0a; rw [hy0a, Nat.mod_eq_of_lt (hρ0lt j)]
    set t1 := T^[ν + J] y0 with ht1
    set F := f * (Λj + (c + 1)) with hF
    obtain ⟨p, hp1, hp2⟩ := Nat.chineseRemainder
      (Nat.Coprime.pow Λj F (Nat.Coprime.symm ho3)) t1 (3 ^ F - 1)
    obtain ⟨X, hXp, hXK⟩ := f56c_resid hk hW r (Λj + (c + 1)) p r le_rfl
    have hko : o ^ Λj ∣ k ^ (Λj + (c + 1)) := by
      rw [hkpow]; exact Dvd.dvd.mul_left (pow_dvd_pow o (by omega)) _
    have hk3 : 3 ^ F ∣ k ^ (Λj + (c + 1)) := by rw [hkpow, hF]; exact dvd_mul_right _ _
    have hXt1 : X ≡ t1 [MOD o ^ Λj] := (hXp.of_dvd hko).trans hp1
    obtain ⟨d, hrd, hdD, h2do, h2dX⟩ := f56c_choose_d (f := f) ho2 ho3 ho1 Λf r X (by
      intro hf
      refine ⟨by omega, ?_⟩
      have h1 := TopShort.neg_one_class (hXp.of_dvd hk3 |>.trans hp2)
      have hcF : c + 1 ≤ F := by
        rw [hF]; exact le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hf)
      exact TopShort.mod_zero_of_dvd_of (pow_dvd_pow 3 hcF) h1)
    set Λn := Λj + (c + 1) + r * (r + W) with hΛn
    have hΛfN : f * Λn ≤ f * Λf := Nat.mul_le_mul_left _ hj
    obtain ⟨e, he⟩ := AutoWF.T_iter_add (ν + J) y0
    have hu : Nat.Coprime (3 ^ e * 3 ^ (f * Λj)) (o ^ (c + 1 + r * (r + W))) :=
      Nat.Coprime.mul_left (Nat.Coprime.pow _ _ ho3) (Nat.Coprime.pow _ _ ho3)
    obtain ⟨E, hE⟩ := TopShort.gen_lift (a := o ^ Λj) (q := o ^ (c + 1 + r * (r + W)))
      (Nat.one_le_pow _ _ (by omega)) hu hXt1.symm
    set y1 := y0 + 2 ^ (ν + J) * (k ^ Λj * E) with hy1
    have hTy1 : T^[ν + J] y1 = t1 + 3 ^ e * 3 ^ (f * Λj) * o ^ Λj * E := by
      rw [hy1, he, ht1, hkpow]; ring
    have hy1y0 : y1 ≡ y0 [MOD k ^ Λj] := by
      have : 2 ^ (ν + J) * (k ^ Λj * E) ≡ 0 [MOD k ^ Λj] :=
        Nat.modEq_zero_iff_dvd.mpr ⟨2 ^ (ν + J) * E, by ring⟩
      have h := Nat.ModEq.add_left y0 this
      rw [add_zero] at h
      exact h
    have hy1J : y1 % 2 ^ (ν + J) = ρ0 j := by rw [hy1, Nat.add_mul_mod_self_left, hy0J]
    refine ⟨y1, fun s => if s = j then d else ds s, ?_, ?_⟩
    · exact ((hy1y0.trans hy0b).of_dvd (pow_dvd_pow k (by omega))).trans hYA
    intro s hs
    have hdvdj : k ^ Λj ∣ k ^ Λn := pow_dvd_pow k (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
    · have hsj : s ≠ j := by omega
      simp only [hsj, ite_false]
      obtain ⟨hdsr, hdsb, hds⟩ := hY s hs
      refine ⟨hdsr, hdsb, fun y hyc hyY i hi => ?_⟩
      have hyY' : y ≡ Y [MOD k ^ Λj] := ((hyY.of_dvd hdvdj).trans hy1y0).trans hy0b
      have := hds y hyc hyY' i hi
      rw [show Λn = Λj + (c + 1 + r * (r + W)) by omega, lw_add]
      exact KillAll_mono this (lw_dig (by omega) _ _)
    · simp only [ite_true]
      refine ⟨hrd, hdD, fun y hyc hyY i hi => ?_⟩
      have hyJ : y % 2 ^ (ν + J) = ρ0 s := by
        rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by omega : ν + J ≤ ν + J + d)), hyc,
          hρcmod]
      have e1 : T^[ν + J] y = 2 ^ d * T^[ν + J + d] y := hρc s d y hyc
      have hP3 : T^[ν + J + d] y ≡ X [MOD 3 ^ (f * Λn)] := by
        have h0 := hρ0 s y hyJ
        rw [e1] at h0
        have h1 : (2 ^ d * T^[ν + J + d] y + 1) % 3 ^ (f * Λn) = 0 :=
          TopShort.mod_zero_of_dvd_of (pow_dvd_pow 3 (le_trans hΛfN hJ)) h0
        have h1' : (2 ^ d * X + 1) % 3 ^ (f * Λn) = 0 :=
          TopShort.mod_zero_of_dvd_of (pow_dvd_pow 3 hΛfN) h2dX
        have h2 : 2 ^ d * T^[ν + J + d] y + 1 ≡ 2 ^ d * X + 1 [MOD 3 ^ (f * Λn)] := by
          unfold Nat.ModEq; rw [h1, h1']
        exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow _ d (by decide))
          (Nat.ModEq.add_right_cancel' 1 h2)
      have hPo : T^[ν + J + d] y ≡ X [MOD o ^ Λn] := by
        have hyy1 : y ≡ y1 [MOD 2 ^ (ν + J) * o ^ Λn] := by
          have hA : y ≡ y1 [MOD 2 ^ (ν + J)] := by unfold Nat.ModEq; rw [hyJ, hy1J]
          have hB : y ≡ y1 [MOD o ^ Λn] :=
            hyY.of_dvd (by rw [hkpow]; exact dvd_mul_left _ _)
          exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ ho2)).mp ⟨hA, hB⟩
        have h1 := TopShort.T_iter_congr hyy1
        rw [e1, hTy1] at h1
        have e2 : o ^ Λj * o ^ (c + 1 + r * (r + W)) = o ^ Λn := by
          rw [← pow_add, hΛn]; ring_nf
        rw [e2] at hE
        have h2 : 2 ^ d * T^[ν + J + d] y ≡ 1 * T^[ν + J + d] y [MOD o ^ Λn] :=
          Nat.ModEq.mul_right _ (h2do.of_dvd (pow_dvd_pow o (by omega)))
        rw [one_mul] at h2
        exact h2.symm.trans (h1.trans hE)
      have hT : T^[ν + J + d] y ≡ X [MOD k ^ Λn] := by
        rw [hkpow]
        exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ ho3)).mp ⟨hP3, hPo⟩
      exact hXK i hi _ hT

/-- Lower bound: if `k^n ≤ y` and `M + B + 2 ≤ n`, then `B < T^m y` for `m ≤ M`. -/
lemma f56c_low {k n M B y : ℕ} (hk : 2 ≤ k) (hn : M + B + 2 ≤ n) (hy : k ^ n ≤ y) :
    ∀ m, m ≤ M → B < T^[m] y := by
  intro m hm
  by_contra hc
  push Not at hc
  have h1 := AutoWF.le_two_pow_T_iter m y
  have h2 : 2 ^ n ≤ k ^ n := Nat.pow_le_pow_left hk n
  have h3 : 2 ^ (M + B + 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h4 : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hm
  have h5 : B < 2 ^ B := Nat.lt_two_pow_self
  have h6 : 2 ^ m * T^[m] y ≤ 2 ^ M * B := Nat.mul_le_mul h4 hc
  have h7 : 2 ^ (M + B + 2) = 2 ^ M * 2 ^ B * 4 := by rw [pow_add, pow_add]; norm_num
  have h8 : 2 ^ M * B < 2 ^ M * 2 ^ B := Nat.mul_lt_mul_of_pos_left h5 (by positivity)
  omega

open TopShort in
/-- Odd base `k = 3^f o` (`f ≥ 0`): at every time in the window `(M-r, M]` a climb and a killing word; at time `M` the target class. -/
lemma f56c_final_odd {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (A : DFA (Option ℕ × Option ℕ) σ)
    {f o : ℕ} (hkf : k = 3 ^ f * o) (ho2 : Nat.Coprime 2 o) (ho3 : Nat.Coprime 3 o)
    (r B c d0 : ℕ) (hr : 1 ≤ r) {P : ℕ → Prop} (hP : Fam k P) :
    ∃ y M Λ, P y ∧ r ≤ M ∧ (∀ m, m ≤ M → B < T^[m] y) ∧ T^[M] y % 2 ^ c = d0 % 2 ^ c ∧
      ∀ s, M < s + r → s ≤ M →
        k ^ (Λ + 1) * y ≤ T^[s] y ∧ KillAll k A (lw k Λ (T^[s] y)) := by
  obtain ⟨w0, cz, Lp, β₁, β₂, top, hw0, hc, hLp0, hLpA, h₁, h₂, hl, hlt, htop, hfam⟩ := hP
  have hk2 : Nat.Coprime 2 k := by
    rw [hkf]; exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide)) ho2
  set m0 := w0.length with hm0
  set A0 := Nat.ofDigits k w0 with hA0
  set δ := Nat.ofDigits k β₂ - Nat.ofDigits k β₁ with hδdef
  have hδ0 : δ ≠ 0 := by omega
  obtain ⟨ν, δ', hδ'odd, hδ⟩ := Nat.exists_eq_two_pow_mul_odd hδ0
  obtain ⟨W, hW⟩ := kill_uniform (k := k) (A := A) (by omega)
  set c3 := padicValNat 3 (Nat.totient o) with hc3
  set Λ := m0 + 2 ^ ν * (c3 + 1 + r * (r + W)) with hΛ
  set N := f * Λ with hN
  set D := 2 * (Nat.totient o * o ^ Λ) * (3 ^ N + r) with hD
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
  obtain ⟨Y, ds, hYA, hYK⟩ := f56c_makW hk hkf ho2 ho3 hW ν J m0 A0 Λ r hJN ρ0 hρ0lt
    (fun s y hy => (hρ0 s y hy).2) ρc hρcmod hρc (2 ^ ν) le_rfl
  set Rr := ν + J + D + 2 + B with hRr
  set z := lw k (2 ^ ν * (c3 + 1 + r * (r + W))) (Y / k ^ m0) ++ List.replicate Rr 0 with hz
  have hzd : Dig k z := (lw_dig (by omega) _ _).append (Dig.replicate_zero (by omega) _)
  have hL1 : Nat.ofDigits k (w0 ++ z) = Y % k ^ Λ :=
    low_ofDigits hk hw0 Y (2 ^ ν * (c3 + 1 + r * (r + W))) Rr hYA
  have hL1len : (w0 ++ z).length = Λ + Rr := by
    simp only [hz, List.length_append, lw_length, List.length_replicate, hΛ, hm0]; ring
  set L1 := w0 ++ z with hL1def
  set L2 := cz z with hL2def
  set C := Nat.ofDigits k L1 + k ^ L1.length * (Nat.ofDigits k L2 + k ^ L2.length * top) with hC
  set s0 := C % 2 ^ ν with hs0
  have hs0lt : s0 < 2 ^ ν := Nat.mod_lt _ (by positivity)
  obtain ⟨hrd, hdD, hK0⟩ := hYK s0 hs0lt
  set dd := ds s0 with hdd
  have hdD' : dd < D := by rw [hD, hN]; exact hdD
  set M := ν + J + dd with hM
  set ρ := ρc s0 dd with hρ
  have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
    calc 2 ^ M * (k ^ (Λ + 1) + 1) ≤ 2 ^ (ν + D) * (k ^ (Λ + 1) + 1) * 2 ^ J := by
          rw [mul_comm _ (2 ^ J), ← mul_assoc, ← pow_add]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 3 ^ J := hJ
  obtain ⟨ρ', hρ'lt, hρ'mod, hρ'T⟩ := lift_target M c d0 ρ
  set φ := Nat.totient (2 ^ (M + c)) with hφ
  have hφpos : 1 ≤ φ := Nat.totient_pos.mpr (by positivity)
  have hkφ : k ^ φ ≡ 1 [MOD 2 ^ (M + c)] :=
    Nat.ModEq.pow_totient (Nat.Coprime.pow_left (M + c) hk2).symm
  set u := k ^ L1.length * k ^ L2.length * δ' with hu
  have hu2 : Nat.Coprime u 2 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ hk2.symm)
      (Nat.Coprime.pow_left _ hk2.symm)) (Nat.coprime_two_right.mpr hδ'odd)
  have hρlt : ρ < 2 ^ M := hρclt s0 dd
  have hCρ : C ≡ ρ' [MOD 2 ^ ν] := by
    unfold Nat.ModEq
    rw [← Nat.mod_mod_of_dvd ρ' (pow_dvd_pow 2 (by omega : ν ≤ M)), hρ'mod,
      Nat.mod_eq_of_lt hρlt, hρ, ← Nat.mod_mod_of_dvd (ρc s0 dd) (pow_dvd_pow 2 (by omega : ν ≤ ν + J)),
      hρcmod, hρ0mod, hs0, Nat.mod_mod]
  obtain ⟨E, hE⟩ := lift (k := 2) (u := u) (m := ν) (Λ := M + c) (t1 := C) (τ := ρ') le_rfl hu2
    (by omega) hCρ
  obtain ⟨β, hβ, hβlen, hβval⟩ :=
    super_word (Q := 2 ^ (M + c)) (Nat.one_le_two_pow) hLp0 hLpA h₁ h₂ hl hlt hφpos hkφ E
  have hPy := hfam z hzd β hβ
  have hyval := fam_val k L1 L2 β top
  set y := Nat.ofDigits k (L1 ++ L2 ++ β) + k ^ (L1 ++ L2 ++ β).length * top with hy
  have hy2 : y ≡ ρ' [MOD 2 ^ (M + c)] := by
    rw [hyval]
    have e1 : Nat.ofDigits k β + k ^ β.length * top ≡ E * δ + 1 * top [MOD 2 ^ (M + c)] :=
      Nat.ModEq.add hβval (Nat.ModEq.mul_right _ hβlen)
    have e2 := Nat.ModEq.add_left (Nat.ofDigits k L1) (Nat.ModEq.mul_left (k ^ L1.length)
      (Nat.ModEq.add_left (Nat.ofDigits k L2) (Nat.ModEq.mul_left (k ^ L2.length) e1)))
    have e3 : Nat.ofDigits k L1 + k ^ L1.length * (Nat.ofDigits k L2 + k ^ L2.length *
        (E * δ + 1 * top)) = C + u * 2 ^ ν * E := by
      rw [hC, hu, hδ]; ring
    rw [e3] at e2
    exact e2.trans hE
  have hyK : y ≡ Y [MOD k ^ Λ] := by
    rw [hyval]
    unfold Nat.ModEq
    have e : k ^ L1.length = k ^ Λ * k ^ Rr := by rw [hL1len, pow_add]
    rw [e, mul_assoc, Nat.add_mul_mod_self_left, hL1, Nat.mod_mod]
  have hyρ' : y % 2 ^ (M + c) = ρ' % 2 ^ (M + c) := hy2
  have hyρ : y % 2 ^ M = ρ := by
    rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by omega : M ≤ M + c)), hyρ',
      Nat.mod_mod_of_dvd ρ' (pow_dvd_pow 2 (by omega : M ≤ M + c)), hρ'mod, Nat.mod_eq_of_lt hρlt]
  have hK := hK0 y hyρ hyK
  have hyJ : y % 2 ^ (ν + J) = ρ0 s0 := by
    rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by omega : ν + J ≤ M)), hyρ, hρ, hρcmod]
  have htail := hρc s0 dd y hyρ
  have hasc1 := (hρ0 s0 y hyJ).1
  rw [htail] at hasc1
  have hasc2 : 3 ^ J * y ≤ 2 ^ M * (T^[M] y + 1) := by
    calc 3 ^ J * y ≤ 2 ^ (ν + J) * (2 ^ dd * T^[M] y + 1) := hasc1
      _ ≤ 2 ^ (ν + J) * (2 ^ dd * (T^[M] y + 1)) := by
          apply Nat.mul_le_mul_left
          rw [mul_add, mul_one]
          have := Nat.one_le_two_pow (n := dd)
          omega
      _ = 2 ^ M * (T^[M] y + 1) := by rw [hM, pow_add 2 (ν + J) dd]; ring
  have hylow : k ^ L1.length ≤ y := by
    have h1 : k ^ L1.length ≤ k ^ (L1 ++ L2 ++ β).length :=
      Nat.pow_le_pow_right (by omega) (by simp only [List.length_append]; omega)
    have h2 : k ^ (L1 ++ L2 ++ β).length ≤ k ^ (L1 ++ L2 ++ β).length * top :=
      Nat.le_mul_of_pos_right _ htop
    rw [hy]; omega
  have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by omega)) hylow
  have hgrow := grow_of hJ' hasc2 hy1
  refine ⟨y, M, Λ, hPy, by omega, f56c_low hk (by rw [hL1len]; omega) hylow,
    hρ'T y (by rw [hyρ', Nat.mod_eq_of_lt hρ'lt]), ?_⟩
  intro s hs1 hs2
  have hTs : T^[s] y = 2 ^ (M - s) * T^[M] y := by
    have := f56c_tail htail (j := M - s) (by omega)
    rw [show ν + J + dd - (M - s) = s by omega] at this
    exact this
  rw [hTs]
  exact ⟨le_trans hgrow (Nat.le_mul_of_pos_left _ (by positivity)), hK (M - s) (by omega)⟩

open TopShort in
/-- Even base `k = 3^f 2^g o` (`f ≥ 0`, `g ≥ 1`): at every time in the window `(M-r, M]` a climb and a killing word; at time `M` the target class. -/
lemma f56c_final_even {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (A : DFA (Option ℕ × Option ℕ) σ)
    {f g o : ℕ} (hg : 1 ≤ g) (hkf : k = 3 ^ f * (2 ^ g * o)) (ho2 : Nat.Coprime 2 o)
    (ho3 : Nat.Coprime 3 o) (r B c d0 : ℕ) (hr : 1 ≤ r) {P : ℕ → Prop} (hP : Fam k P) :
    ∃ y M Λ, P y ∧ r ≤ M ∧ (∀ m, m ≤ M → B < T^[m] y) ∧ T^[M] y % 2 ^ c = d0 % 2 ^ c ∧
      ∀ s, M < s + r → s ≤ M →
        k ^ (Λ + 1) * y ≤ T^[s] y ∧ KillAll k A (lw k Λ (T^[s] y)) := by
  obtain ⟨w0, cz, Lp, β₁, β₂, top, hw0, hc, hLp0, hLpA, h₁, h₂, hl, hlt, htop, hfam⟩ := hP
  have ho1 : 1 ≤ o := by
    rcases Nat.eq_zero_or_pos o with h0 | h0
    · subst h0; simp at ho2
    · exact h0
  have heven : k % 2 = 0 := by
    rw [hkf]
    exact Nat.mod_eq_zero_of_dvd
      (Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _) _)
  have hkpow : ∀ n, k ^ n = 3 ^ (f * n) * (2 ^ (g * n) * o ^ n) := by
    intro n; rw [hkf, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  set m0 := w0.length with hm0
  set A0 := Nat.ofDigits k w0 with hA0
  set a := g * m0 with ha
  set oo := 3 ^ (f * m0) * o ^ m0 with hoo
  have hkoo : k ^ m0 = 2 ^ a * oo := by rw [hkpow, hoo, ha]; ring
  have hoo2 : Nat.Coprime 2 oo :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide)) (Nat.Coprime.pow_right _ ho2)
  obtain ⟨W, hW⟩ := kill_uniform (k := k) (A := A) (by omega)
  set c3 := padicValNat 3 (Nat.totient o) with hc3
  set Λ0 := m0 + (c3 + 1) + c with hΛ0
  set Λ := Λ0 + r * (r + W) with hΛ
  set N := f * Λ with hN
  set D := 2 * (Nat.totient o * o ^ Λ) * (3 ^ N + r) with hD
  obtain ⟨J, hJN, hJ⟩ := exists_J' (2 ^ (a + D) * (k ^ (Λ + 1) + 1)) N
  -- The first class (a steps and J steps)
  obtain ⟨ρ0, hρ0lt, hρ0mod, hρ0⟩ := ascent_class a J 0 (A0 % 2 ^ a) (Nat.mod_lt _ (by positivity))
  simp only [add_zero, pow_zero, one_mul] at hρ0lt hρ0
  obtain ⟨y0, hy0a, hy0b⟩ := Nat.chineseRemainder (Nat.Coprime.pow_left (a + J) hoo2) ρ0 A0
  set t1 := T^[a + J] y0 with ht1
  -- The prefix: t1 on the o-part, -1 on the 3-part, d0 on the 2-part
  set F := f * (m0 + (c3 + 1)) with hF
  obtain ⟨p1, hp1a, hp1b⟩ := Nat.chineseRemainder
    (Nat.Coprime.pow m0 F (Nat.Coprime.symm ho3)) t1 (3 ^ F - 1)
  have hcop2 : Nat.Coprime (o ^ m0 * 3 ^ F) (2 ^ c) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow _ _ ho2.symm) (Nat.Coprime.pow _ _ (by decide))
  obtain ⟨p, hpa, hpb⟩ := Nat.chineseRemainder hcop2 p1 d0
  obtain ⟨X, hXp, hXK⟩ := f56c_resid hk hW r Λ0 p r le_rfl
  have hdvdo : o ^ m0 ∣ k ^ Λ0 := by
    rw [hkpow]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow o (by omega)) _) _
  have hdvd3 : 3 ^ F ∣ k ^ Λ0 := by
    rw [hkpow]; exact Dvd.dvd.mul_right (pow_dvd_pow 3 (Nat.mul_le_mul_left _ (by omega))) _
  have hdvd2 : 2 ^ c ∣ k ^ Λ0 := by
    rw [hkpow]
    refine Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 2 ?_) _) _
    exact le_trans (by omega : c ≤ Λ0) (Nat.le_mul_of_pos_left _ hg)
  have hXo : X ≡ t1 [MOD o ^ m0] :=
    (hXp.of_dvd hdvdo).trans ((hpa.of_dvd (dvd_mul_right _ _)).trans hp1a)
  have hX2 : X ≡ d0 [MOD 2 ^ c] := (hXp.of_dvd hdvd2).trans hpb
  obtain ⟨d, hrd, hdD, h2do, h2dX⟩ := f56c_choose_d (f := f) ho2 ho3 ho1 Λ r X (by
    intro hf
    refine ⟨by omega, ?_⟩
    have h1 := TopShort.neg_one_class ((hXp.of_dvd hdvd3).trans
      ((hpa.of_dvd (dvd_mul_left _ _)).trans hp1b))
    have hcF : c3 + 1 ≤ F := by
      rw [hF]; exact le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hf)
    exact TopShort.mod_zero_of_dvd_of (pow_dvd_pow 3 hcF) h1)
  have hdD' : d < D := by rw [hD, hN]; exact hdD
  have hdD2 : d ≤ D := hdD'.le
  -- The second class (the following d steps)
  obtain ⟨ρ, hρlt, hρmod, hρ⟩ := class_even (a + J) d ρ0
  rw [Nat.mod_eq_of_lt hρ0lt] at hρmod
  set M := a + J + d with hM
  have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
    calc 2 ^ M * (k ^ (Λ + 1) + 1) ≤ 2 ^ (a + D) * (k ^ (Λ + 1) + 1) * 2 ^ J := by
          rw [mul_comm _ (2 ^ J), ← mul_assoc, ← pow_add]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 3 ^ J := hJ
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
  -- The point y*
  obtain ⟨ys, hys1, hys2⟩ := Nat.chineseRemainder (Nat.Coprime.pow_left M hoo2) ρ A0
  have hysM : ys % 2 ^ M = ρ := by
    unfold Nat.ModEq at hys1; rw [hys1, Nat.mod_eq_of_lt hρlt]
  set t2 := T^[M] ys with ht2
  have hdvd_o : o ^ m0 ∣ oo := dvd_mul_left _ _
  have h2do' : 2 ^ d ≡ 1 [MOD o ^ m0] := h2do.of_dvd (pow_dvd_pow o (by omega))
  have ht2X : t2 ≡ X [MOD o ^ m0] := by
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
    have h2 : 2 ^ d * t2 ≡ 1 * t2 [MOD o ^ m0] := Nat.ModEq.mul_right t2 h2do'
    rw [one_mul] at h2
    exact h2.symm.trans (h1.trans hXo.symm)
  obtain ⟨e', he'⟩ := AutoWF.T_iter_add M ys
  have hu : Nat.Coprime (3 ^ e' * 3 ^ (f * m0)) (2 ^ (g * Λ) * o ^ (Λ - m0)) := by
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.mul_right (Nat.Coprime.pow _ _ (by decide))
        (Nat.Coprime.pow _ _ ho3)
    · exact Nat.Coprime.mul_right (Nat.Coprime.pow _ _ (by decide))
        (Nat.Coprime.pow _ _ ho3)
  obtain ⟨E, hE⟩ := gen_lift (a := o ^ m0) (q := 2 ^ (g * Λ) * o ^ (Λ - m0))
    (Nat.one_le_iff_ne_zero.mpr (by positivity)) hu ht2X
  set yr := ys + 2 ^ M * (oo * E) with hyr
  have hTyr : T^[M] yr = t2 + 3 ^ e' * 3 ^ (f * m0) * o ^ m0 * E := by
    rw [hyr, he', ht2, hoo]; ring
  have hyrM : yr % 2 ^ M = ρ := by rw [hyr, Nat.add_mul_mod_self_left, hysM]
  have hyrA : yr ≡ A0 [MOD k ^ m0] := by
    rw [hkoo]
    have hA : yr ≡ A0 [MOD 2 ^ a] := by
      unfold Nat.ModEq
      rw [← Nat.mod_mod_of_dvd yr (pow_dvd_pow 2 (by omega : a ≤ M)), hyrM,
        ← Nat.mod_mod_of_dvd ρ (pow_dvd_pow 2 (by omega : a ≤ a + J)), hρmod, hρ0mod]
    have hB : yr ≡ A0 [MOD oo] := by
      have : 2 ^ M * (oo * E) ≡ 0 [MOD oo] :=
        Nat.modEq_zero_iff_dvd.mpr ⟨2 ^ M * E, by ring⟩
      have h := Nat.ModEq.add_left ys this
      rw [add_zero] at h
      exact h.trans hys2
    exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow_left a hoo2)).mp ⟨hA, hB⟩
  have hTyrX : T^[M] yr ≡ X [MOD k ^ Λ] := by
    have hP2 : T^[M] yr ≡ X [MOD 2 ^ (g * Λ) * o ^ Λ] := by
      rw [hTyr]
      have e : o ^ m0 * (2 ^ (g * Λ) * o ^ (Λ - m0)) = 2 ^ (g * Λ) * o ^ Λ := by
        rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (by omega : m0 ≤ Λ)]
      rw [← e]
      exact hE
    have hP3 : T^[M] yr ≡ X [MOD 3 ^ N] := by
      have h1 : (2 ^ d * T^[M] yr + 1) % 3 ^ N = 0 :=
        mod_zero_of_dvd_of (pow_dvd_pow 3 hJN) (hcls yr hyrM).2.1
      have h2 : 2 ^ d * T^[M] yr + 1 ≡ 2 ^ d * X + 1 [MOD 3 ^ N] := by
        unfold Nat.ModEq; rw [h1, h2dX]
      have h3 := Nat.ModEq.add_right_cancel' 1 h2
      exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow N d (by decide)) h3
    have hk3' : k ^ Λ = 3 ^ N * (2 ^ (g * Λ) * o ^ Λ) := by rw [hkpow, hN]
    rw [hk3']
    exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.mul_right
      (Nat.Coprime.pow _ _ (by decide)) (Nat.Coprime.pow _ _ ho3))).mp ⟨hP3, hP2⟩
  -- The elements of the family
  set L := M + Λ + 2 + B with hL
  set z := lw k L (yr / k ^ m0) ++ List.replicate 0 0 with hz
  have hzd : Dig k z := (lw_dig (by omega) _ _).append (Dig.replicate_zero (by omega) _)
  have hL1 : Nat.ofDigits k (w0 ++ z) = yr % k ^ (m0 + L) := low_ofDigits hk hw0 yr L 0 hyrA
  have hL1len : (w0 ++ z).length = m0 + L := by
    simp only [hz, List.length_append, lw_length, List.length_replicate, hm0]; ring
  have hPy := hfam z hzd [] hLp0
  set L1 := w0 ++ z with hL1def
  set L2 := cz z with hL2def
  have hyval := fam_val k L1 L2 [] top
  set y := Nat.ofDigits k (L1 ++ L2 ++ []) + k ^ (L1 ++ L2 ++ []).length * top with hy
  have hyyr : y ≡ yr [MOD k ^ (m0 + L)] := by
    rw [hyval]
    unfold Nat.ModEq
    rw [hL1len, Nat.add_mul_mod_self_left, hL1, Nat.mod_mod]
  have hdvd : 2 ^ M * k ^ Λ ∣ k ^ (m0 + L) := by
    have h2M : 2 ^ M ∣ k ^ M := pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero heven) M
    have e : k ^ (m0 + L) = k ^ M * k ^ Λ * k ^ (m0 + 2 + B) := by
      rw [show m0 + L = M + Λ + (m0 + 2 + B) by omega, pow_add, pow_add]
    rw [e]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul_right h2M _) _
  have hyyr' : y ≡ yr [MOD 2 ^ M * k ^ Λ] := hyyr.of_dvd hdvd
  have hyρ : y % 2 ^ M = ρ := by
    have := hyyr'.of_dvd (dvd_mul_right _ _)
    unfold Nat.ModEq at this; rw [this, hyrM]
  have hT : T^[M] y ≡ X [MOD k ^ Λ] := (T_iter_congr hyyr').trans hTyrX
  have hylow : k ^ L1.length ≤ y := by
    have h1 : k ^ L1.length ≤ k ^ (L1 ++ L2 ++ []).length :=
      Nat.pow_le_pow_right (by omega) (by simp only [List.length_append]; omega)
    have h2 : k ^ (L1 ++ L2 ++ []).length ≤ k ^ (L1 ++ L2 ++ []).length * top :=
      Nat.le_mul_of_pos_right _ htop
    rw [hy]; omega
  have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by omega)) hylow
  have hgrow := grow_of hJ' (hcls y hyρ).1 hy1
  have hdvd2Λ : 2 ^ c ∣ k ^ Λ := hdvd2.trans (pow_dvd_pow k (by omega))
  refine ⟨y, M, Λ, hPy, by omega, f56c_low hk (by rw [hL1len]; omega) hylow,
    (hT.of_dvd hdvd2Λ).trans hX2, ?_⟩
  intro s hs1 hs2
  have hTs : T^[s] y = 2 ^ (M - s) * T^[M] y := by
    have := f56c_tail (hcls y hyρ).2.2 (j := M - s) (by omega)
    rw [show a + J + d - (M - s) = s by omega] at this
    exact this
  rw [hTs]
  exact ⟨le_trans hgrow (Nat.le_mul_of_pos_left _ (by positivity)), hXK (M - s) (by omega) _ hT⟩

/-- **`final_gen`** (a generalization of `final_all`, with window width `r`, lower bound `B`, and target class `d0 mod 2^c`): in the family there is
a point `y` that stays above `B` during `0..M` and such that at every time `s` in `(M - r, M]` "it climbs by at least `Λ + 1` digits in length,
its low `Λ` digits kill all states that are not good, and `T^s y ≡ d0 (mod 2^c)`". `r = 1` is for `btop_stmt`, `c = 0` is for `wtop_stmt`.
`r = 1`, `c = 0`, `B = 2` is the content of the existing `final_all`.
The hypothesis `hrc : r = 1 ∨ c = 0` was added: for `r ≥ 2` and `c ≥ 2` the type is false, with the counterexample
`k = 2, r = 2, B = 0, c = 2, d0 = 1`. The assembly uses only `r = 1` and `c = 0`. -/
theorem final_gen {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (A : DFA (Option ℕ × Option ℕ) σ)
    (r B c d0 : ℕ) (hr : 1 ≤ r) (hrc : r = 1 ∨ c = 0) {P : ℕ → Prop} (hP : TopShort.Fam k P) :
    ∃ y M Λ, P y ∧ r ≤ M ∧ (∀ m, m ≤ M → B < T^[m] y) ∧
      ∀ s, M < s + r → s ≤ M →
        k ^ (Λ + 1) * y ≤ T^[s] y ∧ TopShort.KillAll k A (TopShort.lw k Λ (T^[s] y)) ∧
          T^[s] y % 2 ^ c = d0 % 2 ^ c := by
  -- Split the base as `k = 3^f 2^g o` (`o` coprime to 6) and pass to the lemmas for odd bases (`g = 0`) and even bases (`g ≥ 1`). The lemmas give a
  -- climb and a killing word at every time in the window and the target class at time `M`; `hrc` turns this into the class at every time in the window.
  obtain ⟨y, M, Λ, hPy, hrM, hB, hcls, hwin⟩ : ∃ y M Λ, P y ∧ r ≤ M ∧
      (∀ m, m ≤ M → B < T^[m] y) ∧ T^[M] y % 2 ^ c = d0 % 2 ^ c ∧
      ∀ s, M < s + r → s ≤ M →
        k ^ (Λ + 1) * y ≤ T^[s] y ∧ TopShort.KillAll k A (TopShort.lw k Λ (T^[s] y)) := by
    obtain ⟨f, k', hk'3, hkf⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) 3
      (by norm_num)
    have hk'0 : k' ≠ 0 := by
      rintro rfl; simp at hkf; omega
    obtain ⟨g, o, hoodd, hk'o⟩ := Nat.exists_eq_two_pow_mul_odd hk'0
    have ho2 : Nat.Coprime 2 o := Nat.coprime_two_left.mpr hoodd
    have ho3 : Nat.Coprime 3 o := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      intro h
      exact hk'3 (hk'o ▸ Dvd.dvd.mul_left h _)
    rw [hk'o] at hkf
    rcases Nat.eq_zero_or_pos g with hg | hg
    · rw [hg, pow_zero, one_mul] at hkf
      exact f56c_final_odd hk A hkf ho2 ho3 r B c d0 hr hP
    · exact f56c_final_even hk A hg hkf ho2 ho3 r B c d0 hr hP
  refine ⟨y, M, Λ, hPy, hrM, hB, fun s hs1 hs2 => ⟨(hwin s hs1 hs2).1, (hwin s hs1 hs2).2, ?_⟩⟩
  rcases hrc with rfl | rfl
  · rw [show s = M by omega]; exact hcls
  · rw [pow_zero, Nat.mod_one, Nat.mod_one]

/-- **The part `makT`** (a generalization of `mak`: the time `tm s ≤ M` may vary with the class; odd bases, `3 ∤ k`). -/
theorem makT {σ : Type*} [Fintype σ] {k : ℕ} {A : DFA (Option ℕ × Option ℕ) σ} (hk : 2 ≤ k)
    (hk2 : Nat.Coprime 2 k) (hk3 : Nat.Coprime 3 k) {W : ℕ}
    (hW : ∀ w, TopShort.Dig k w → ∃ z, TopShort.Dig k z ∧ z.length = W ∧
      TopShort.KillAll k A (w ++ z))
    (M m0 A0 : ℕ) (ρ tm : ℕ → ℕ) (htm : ∀ s, tm s ≤ M) :
    ∀ j, ∃ Y, Y ≡ A0 [MOD k ^ m0] ∧ ∀ s, s < j → ∀ y, y ≡ ρ s [MOD 2 ^ M] →
      y ≡ Y [MOD k ^ (m0 + j * W)] →
        TopShort.KillAll k A (TopShort.lw k (m0 + j * W) (T^[tm s] y)) := by
  -- A copy of the proof of `TopShort.mak`. The difference: the lift at stage `j` is done at time `tm j`, and the unit
  -- becomes `3^e 2^(M - tm j)` (coprime to `k` for odd bases with `3 ∤ k`).
  open TopShort in
  intro j
  induction j with
  | zero => exact ⟨A0, rfl, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
  | succ j ih =>
    obtain ⟨Y, hYA, hY⟩ := ih
    set Λj := m0 + j * W with hΛj
    have hcop : Nat.Coprime (2 ^ M) (k ^ Λj) := Nat.Coprime.pow M Λj hk2
    obtain ⟨y0, hy0a, hy0b⟩ := Nat.chineseRemainder hcop (ρ j) Y
    set tj := tm j with htj
    have htjM : tj ≤ M := htm j
    set t := T^[tj] y0 with ht
    obtain ⟨zk, hzkd, hzkl, hK⟩ := hW (lw k Λj t) (lw_dig (by omega) _ _)
    set τ := Nat.ofDigits k (lw k Λj t ++ zk) with hτ
    have hτt : τ ≡ t [MOD k ^ Λj] := by
      unfold Nat.ModEq
      have := ofDigits_append_lt hk (w := lw k Λj t) (z := zk)
      rw [lw_length] at this
      rw [hτ, this, ofDigits_lw hk, Nat.mod_mod]
    obtain ⟨e, he⟩ := AutoWF.T_iter_add tj y0
    have hu : Nat.Coprime (3 ^ e * 2 ^ (M - tj)) k :=
      Nat.Coprime.mul_left (Nat.Coprime.pow_left e hk3) (Nat.Coprime.pow_left _ hk2)
    obtain ⟨E, hE⟩ := lift (u := 3 ^ e * 2 ^ (M - tj)) (m := Λj) (Λ := Λj + W) (t1 := t) (τ := τ)
      hk hu (by omega) hτt.symm
    set y1 := y0 + 2 ^ M * (k ^ Λj * E) with hy1
    have hsplit : 2 ^ M * (k ^ Λj * E) = 2 ^ tj * (2 ^ (M - tj) * (k ^ Λj * E)) := by
      rw [show 2 ^ M = 2 ^ tj * 2 ^ (M - tj) by rw [← pow_add, Nat.add_sub_cancel' htjM]]; ring
    have hTy1 : T^[tj] y1 = t + 3 ^ e * 2 ^ (M - tj) * k ^ Λj * E := by
      rw [hy1, hsplit, he, ht]; ring
    have hy1y0 : y1 ≡ y0 [MOD k ^ Λj] := by
      have : 2 ^ M * (k ^ Λj * E) ≡ 0 [MOD k ^ Λj] :=
        Nat.modEq_zero_iff_dvd.mpr ⟨2 ^ M * E, by ring⟩
      have h := Nat.ModEq.add_left y0 this
      rw [add_zero] at h
      exact h
    have hy1y02 : y1 ≡ y0 [MOD 2 ^ M] := by
      have : 2 ^ M * (k ^ Λj * E) ≡ 0 [MOD 2 ^ M] :=
        Nat.modEq_zero_iff_dvd.mpr ⟨k ^ Λj * E, rfl⟩
      have h := Nat.ModEq.add_left y0 this
      rw [add_zero] at h
      exact h
    have hm0 : k ^ m0 ∣ k ^ Λj := pow_dvd_pow k (by omega)
    refine ⟨y1, ?_, ?_⟩
    · exact ((hy1y0.trans hy0b).of_dvd hm0).trans hYA
    intro s hs y hys hyY
    have hΛ' : m0 + (j + 1) * W = Λj + W := by rw [hΛj]; ring
    rw [hΛ'] at hyY ⊢
    have hdvd : k ^ Λj ∣ k ^ (Λj + W) := pow_dvd_pow k (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
    · have hyY' : y ≡ Y [MOD k ^ Λj] := ((hyY.of_dvd hdvd).trans hy1y0).trans hy0b
      have := hY s hs y hys hyY'
      rw [lw_add]
      exact KillAll_mono this (lw_dig (by omega) _ _)
    · have h2 : y ≡ y1 [MOD 2 ^ M] := hys.trans (hy0a.symm.trans hy1y02.symm)
      have hboth : y ≡ y1 [MOD 2 ^ M * k ^ (Λj + W)] :=
        (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow M (Λj + W) hk2)).mp ⟨h2, hyY⟩
      have hboth' : y ≡ y1 [MOD 2 ^ tj * k ^ (Λj + W)] :=
        hboth.of_dvd (Nat.mul_dvd_mul_right (pow_dvd_pow 2 htjM) _)
      have hT : T^[tj] y ≡ τ [MOD k ^ (Λj + W)] := by
        have := T_iter_congr hboth'
        rw [hTy1] at this
        exact this.trans hE
      rw [lw_congr hk hT]
      have hlen : (lw k Λj t ++ zk).length = Λj + W := by simp [lw_length, hzkl]
      rw [← hlen, hτ, lw_ofDigits hk ((lw_dig (by omega) _ _).append hzkd)]
      exact hK

end Collatz.Buchi.R3.F56
