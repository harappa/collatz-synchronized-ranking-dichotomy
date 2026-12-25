import CollatzProof.Buchi.R3.F34.Statements

/-!
# The (Seg↑) form of `prop:top` (most-significant-digit alignment, every base `k ≥ 2`)

The statement is `propTopSeg_stmt` in `Statements.lean`. Hypotheses: `R` is recognized by a deterministic finite automaton with
most-significant-digit alignment and is well-founded (neither transitivity nor irreflexivity is assumed); then `R` never satisfies (Seg↑).

The proof copies the route of `prop_top` in `TopShort.lean`. On the original route, transitivity and descent at every step are used
in one place only, `R (T^[M] y) y` in `goodPt_of_ascent`, and that place is replaced by one application of (Seg↑)
(the intermediate points exceed 2 by `y ≥ 3·2^M` and `2^i T^i y ≥ y`; `y < T^M y` follows from
`k^(Λ+1) y ≤ T^M y`). The bodies of `final_*` are copies, apart from the replacement of names and hypotheses.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F34

open Collatz.Buchi TopShort AutoWF

universe u

/-- From a climb to a good point (the (Seg↑) version of `TopShort.goodPt_of_ascent`). -/
lemma l3a_goodPt_of_ascent {σ : Type*} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (hseg : SegUp R)
    {y M Λ : ℕ} (hM : 1 ≤ M) (hy : 3 * 2 ^ M ≤ y) (hgrow : k ^ (Λ + 1) * y ≤ T^[M] y)
    (hK : KillAll k A (lw k Λ (T^[M] y))) : GoodPt k A y := by
  have hy0 : y ≠ 0 := by have := Nat.one_le_two_pow (n := M); omega
  have hchain : R (T^[M] y) y := by
    refine hseg y M hM (fun i hi => ?_) ?_
    · have h1 := le_two_pow_T_iter i y
      have h2 : 2 ^ i ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hi.le
      by_contra hc
      push Not at hc
      have : 2 ^ i * T^[i] y ≤ 2 ^ M * 2 := Nat.mul_le_mul h2 hc
      have := Nat.one_le_two_pow (n := M)
      omega
    · have hk1 : 2 ≤ k ^ (Λ + 1) :=
        le_trans hk (Nat.le_self_pow (by omega) k)
      have : 2 * y ≤ k ^ (Λ + 1) * y := Nat.mul_le_mul_right _ hk1
      omega
  set Y := T^[M] y with hY
  have hlen := len_add_le hk hy0 hgrow
  obtain ⟨hw, hω, hωlen, ⟨hne, hlast⟩, hYeq⟩ := decomp hk (y := Y) (x := y) hy0 (by omega)
  set H := (Nat.digits k Y).length - (Nat.digits k y).length with hH
  set w := (Nat.digits k Y).take H with hwdef
  set ωL := (Nat.digits k Y).drop H with hωdef
  have hR : R (Nat.ofDigits k (w ++ ωL)) y := by rw [← hYeq]; exact hchain
  have hacc := (rel_iff_acc hk hA hω hωlen hne hlast hw).mp hR
  refine ⟨ωL, hω, hωlen, ⟨hne, hlast⟩, ?_⟩
  by_contra hng
  have hkill := hK _ hng
  have hΛH : Λ ≤ H := by omega
  have hwsplit : w = lw k Λ Y ++ w.drop Λ := by
    have e1 : w.take Λ = lw k Λ Y := by
      rw [hwdef, List.take_take, min_eq_left hΛH]
      exact take_digits_eq_lw hk (by omega)
    rw [← e1, List.take_append_drop]
  have := hkill (w.drop Λ) (hw.drop Λ)
  rw [← hwsplit] at this
  exact this hacc

/-- Odd bases (not divisible by 3). -/
lemma l3a_final_odd {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (hodd : k % 2 = 1)
    (hk3 : Nat.Coprime 3 k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (hseg : SegUp R)
    {P : ℕ → Prop} (hP : Fam k P) : ∃ y, P y ∧ GoodPt k A y := by
  obtain ⟨w0, c, Lp, β₁, β₂, top, hw0, hc, hLp0, hLpA, h₁, h₂, hl, hlt, htop, hfam⟩ := hP
  have hk2 : Nat.Coprime 2 k := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
  set m0 := w0.length with hm0
  set A0 := Nat.ofDigits k w0 with hA0
  set δ := Nat.ofDigits k β₂ - Nat.ofDigits k β₁ with hδdef
  have hδ0 : δ ≠ 0 := by omega
  obtain ⟨ν, δ', hδ'odd, hδ⟩ := Nat.exists_eq_two_pow_mul_odd hδ0
  obtain ⟨W, hW⟩ := kill_uniform (k := k) (A := A) (by omega)
  set Λ := m0 + 2 ^ ν * W with hΛ
  obtain ⟨J, hJ2, hJ⟩ := exists_J (2 ^ ν * (k ^ (Λ + 1) + 1))
  have hasc : ∀ s, ∃ ρ, ρ < 2 ^ (ν + J) ∧ ρ % 2 ^ ν = s % 2 ^ ν ∧
      ∀ y, y % 2 ^ (ν + J) = ρ → 3 ^ J * y ≤ 2 ^ (ν + J) * (T^[ν + J] y + 1) := by
    intro s
    obtain ⟨ρ, h1, h2, h3⟩ := ascent_class ν J 0 (s % 2 ^ ν) (Nat.mod_lt _ (by positivity))
    simp only [add_zero] at h1 h3
    exact ⟨ρ, h1, by simpa using h2, fun y hy => (h3 y hy).1⟩
  choose ρ hρlt hρmod hρ using hasc
  set M := ν + J with hM
  have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
    calc 2 ^ M * (k ^ (Λ + 1) + 1) = 2 ^ ν * (k ^ (Λ + 1) + 1) * 2 ^ J := by
          rw [hM, pow_add]; ring
      _ < 3 ^ J := hJ
  obtain ⟨Y, hYA, hYK⟩ := mak hk hk2 hk3 hW M m0 A0 ρ (2 ^ ν)
  set z := lw k (2 ^ ν * W) (Y / k ^ m0) ++ List.replicate (M + 2) 0 with hz
  have hzd : Dig k z := (lw_dig (by omega) _ _).append (Dig.replicate_zero (by omega) _)
  have hL1 : Nat.ofDigits k (w0 ++ z) = Y % k ^ Λ := low_ofDigits hk hw0 Y (2 ^ ν * W) (M + 2) hYA
  have hL1len : (w0 ++ z).length = Λ + (M + 2) := by
    simp only [hz, List.length_append, lw_length, List.length_replicate, hΛ, hm0]; ring
  set φ := Nat.totient (2 ^ M) with hφ
  have hφpos : 1 ≤ φ := Nat.totient_pos.mpr (by positivity)
  have hkφ : k ^ φ ≡ 1 [MOD 2 ^ M] := Nat.ModEq.pow_totient (Nat.Coprime.pow_left M hk2).symm
  set L1 := w0 ++ z with hL1def
  set L2 := c z with hL2def
  set C := Nat.ofDigits k L1 + k ^ L1.length * (Nat.ofDigits k L2 + k ^ L2.length * top) with hC
  set u := k ^ L1.length * k ^ L2.length * δ' with hu
  have hu2 : Nat.Coprime u 2 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ hk2.symm)
      (Nat.Coprime.pow_left _ hk2.symm)) (Nat.coprime_two_right.mpr hδ'odd)
  set s0 := C % 2 ^ ν with hs0
  have hCρ : C ≡ ρ s0 [MOD 2 ^ ν] := by
    unfold Nat.ModEq; rw [hρmod, hs0, Nat.mod_mod]
  obtain ⟨E, hE⟩ := lift (k := 2) (u := u) (m := ν) (Λ := M) (t1 := C) (τ := ρ s0) le_rfl hu2
    (by omega) hCρ
  obtain ⟨β, hβ, hβlen, hβval⟩ :=
    super_word (Q := 2 ^ M) (Nat.one_le_two_pow) hLp0 hLpA h₁ h₂ hl hlt hφpos hkφ E
  have hPy := hfam z hzd β hβ
  have hyval := fam_val k L1 L2 β top
  set y := Nat.ofDigits k (L1 ++ L2 ++ β) + k ^ (L1 ++ L2 ++ β).length * top with hy
  have hy2 : y ≡ ρ s0 [MOD 2 ^ M] := by
    rw [hyval]
    have e1 : Nat.ofDigits k β + k ^ β.length * top ≡ E * δ + 1 * top [MOD 2 ^ M] :=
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
    have e : k ^ L1.length = k ^ Λ * k ^ (M + 2) := by rw [hL1len, pow_add]
    rw [e, mul_assoc, Nat.add_mul_mod_self_left, hL1, Nat.mod_mod]
  have hyρ : y % 2 ^ M = ρ s0 := by
    have := hy2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt (hρlt s0)]
  have hs0lt : s0 < 2 ^ ν := Nat.mod_lt _ (by positivity)
  have hK := hYK s0 hs0lt y (by unfold Nat.ModEq; rw [hyρ, Nat.mod_eq_of_lt (hρlt s0)]) hyK
  have hylow : k ^ L1.length ≤ y := by
    have h1 : k ^ L1.length ≤ k ^ (L1 ++ L2 ++ β).length :=
      Nat.pow_le_pow_right (by omega) (by simp only [List.length_append]; omega)
    have h2 : k ^ (L1 ++ L2 ++ β).length ≤ k ^ (L1 ++ L2 ++ β).length * top :=
      Nat.le_mul_of_pos_right _ htop
    rw [hy]; omega
  have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by omega)) hylow
  have hgrow := grow_of hJ' (hρ s0 y hyρ) hy1
  have hbig : 3 * 2 ^ M ≤ y := big_of hk (by rw [hL1len]; omega) hylow
  exact ⟨y, hPy, l3a_goodPt_of_ascent hk hA hseg (by omega) hbig hgrow hK⟩

/-- Even bases (not divisible by 3). -/
lemma l3a_final_even {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (heven : k % 2 = 0)
    (hk3 : Nat.Coprime 3 k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (hseg : SegUp R)
    {P : ℕ → Prop} (hP : Fam k P) : ∃ y, P y ∧ GoodPt k A y := by
  obtain ⟨w0, c, Lp, β₁, β₂, top, hw0, hc, hLp0, hLpA, h₁, h₂, hl, hlt, htop, hfam⟩ := hP
  set m0 := w0.length with hm0
  set A0 := Nat.ofDigits k w0 with hA0
  obtain ⟨a, o, hoodd, hko⟩ := Nat.exists_eq_two_pow_mul_odd (pow_ne_zero m0 (by omega : k ≠ 0))
  obtain ⟨W, hW⟩ := kill_uniform (k := k) (A := A) (by omega)
  set Λ := m0 + W with hΛ
  obtain ⟨J, hJ2, hJ⟩ := exists_J (2 ^ a * (k ^ (Λ + 1) + 1))
  obtain ⟨ρ, hρlt, hρmod, hρ⟩ := ascent_class a J 0 (A0 % 2 ^ a) (Nat.mod_lt _ (by positivity))
  simp only [add_zero] at hρlt hρ
  set M := a + J with hM
  have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
    calc 2 ^ M * (k ^ (Λ + 1) + 1) = 2 ^ a * (k ^ (Λ + 1) + 1) * 2 ^ J := by
          rw [hM, pow_add]; ring
      _ < 3 ^ J := hJ
  have ho2 : Nat.Coprime 2 o := Nat.coprime_two_left.mpr hoodd
  obtain ⟨ys, hys1, hys2⟩ := Nat.chineseRemainder (Nat.Coprime.pow_left M ho2) ρ A0
  have hysA : ys ≡ A0 [MOD k ^ m0] := by
    rw [hko]
    have h1 : ys ≡ A0 [MOD 2 ^ a] := (hys1.of_dvd (pow_dvd_pow 2 (by omega))).trans hρmod
    exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow_left a ho2)).mp ⟨h1, hys2⟩
  set t1 := T^[M] ys with ht1
  obtain ⟨zk, hzkd, hzkl, hK⟩ := hW (lw k m0 t1) (lw_dig (by omega) _ _)
  set τ := Nat.ofDigits k (lw k m0 t1 ++ zk) with hτ
  have hτt : τ ≡ t1 [MOD k ^ m0] := by
    unfold Nat.ModEq
    have := ofDigits_append_lt hk (w := lw k m0 t1) (z := zk)
    rw [lw_length] at this
    rw [hτ, this, ofDigits_lw hk, Nat.mod_mod]
  obtain ⟨e, he⟩ := T_iter_add M ys
  obtain ⟨E, hE⟩ := lift (u := 3 ^ e) (m := m0) (Λ := Λ) (t1 := t1) (τ := τ) hk
    (Nat.Coprime.pow_left e hk3) (by omega) hτt.symm
  set yr := ys + 2 ^ M * (k ^ m0 * E) with hyr
  have hTyr : T^[M] yr = t1 + 3 ^ e * k ^ m0 * E := by rw [hyr, he, ht1]; ring
  have hyrA : yr ≡ A0 [MOD k ^ m0] := by
    have : 2 ^ M * (k ^ m0 * E) ≡ 0 [MOD k ^ m0] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨2 ^ M * E, by ring⟩
    have h := Nat.ModEq.add_left ys this
    rw [add_zero] at h
    exact h.trans hysA
  have hyr2 : yr ≡ ρ [MOD 2 ^ M] := by
    have : 2 ^ M * (k ^ m0 * E) ≡ 0 [MOD 2 ^ M] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨k ^ m0 * E, rfl⟩
    have h := Nat.ModEq.add_left ys this
    rw [add_zero] at h
    exact h.trans hys1
  set L := M + Λ + 2 with hL
  set z := lw k L (yr / k ^ m0) ++ List.replicate 0 0 with hz
  have hzd : Dig k z := (lw_dig (by omega) _ _).append (Dig.replicate_zero (by omega) _)
  have hL1 : Nat.ofDigits k (w0 ++ z) = yr % k ^ (m0 + L) := low_ofDigits hk hw0 yr L 0 hyrA
  have hL1len : (w0 ++ z).length = m0 + L := by
    simp only [hz, List.length_append, lw_length, List.length_replicate, hm0]; ring
  have hPy := hfam z hzd [] hLp0
  set L1 := w0 ++ z with hL1def
  set L2 := c z with hL2def
  have hyval := fam_val k L1 L2 [] top
  set y := Nat.ofDigits k (L1 ++ L2 ++ []) + k ^ (L1 ++ L2 ++ []).length * top with hy
  have hyyr : y ≡ yr [MOD k ^ (m0 + L)] := by
    rw [hyval]
    unfold Nat.ModEq
    rw [hL1len, Nat.add_mul_mod_self_left, hL1, Nat.mod_mod]
  have hdvd : 2 ^ M * k ^ Λ ∣ k ^ (m0 + L) := by
    have h2M : 2 ^ M ∣ k ^ M := pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero heven) M
    have e : k ^ (m0 + L) = k ^ M * k ^ Λ * k ^ (m0 + 2) := by
      rw [show m0 + L = M + Λ + (m0 + 2) by omega, pow_add, pow_add]
    rw [e]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul_right h2M _) _
  have hyyr' : y ≡ yr [MOD 2 ^ M * k ^ Λ] := hyyr.of_dvd hdvd
  have hyρ : y % 2 ^ M = ρ := by
    have := (hyyr'.of_dvd (dvd_mul_right _ _)).trans hyr2
    unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hρlt]
  have hT : T^[M] y ≡ τ [MOD k ^ Λ] := by
    have := T_iter_congr hyyr'
    rw [hTyr] at this
    exact this.trans hE
  have hKy : KillAll k A (lw k Λ (T^[M] y)) := by
    rw [lw_congr hk hT]
    have hlen : (lw k m0 t1 ++ zk).length = Λ := by simp [lw_length, hzkl, hΛ]
    rw [← hlen, hτ, lw_ofDigits hk ((lw_dig (by omega) _ _).append hzkd)]
    exact hK
  have hylow : k ^ L1.length ≤ y := by
    have h1 : k ^ L1.length ≤ k ^ (L1 ++ L2 ++ []).length :=
      Nat.pow_le_pow_right (by omega) (by simp only [List.length_append]; omega)
    have h2 : k ^ (L1 ++ L2 ++ []).length ≤ k ^ (L1 ++ L2 ++ []).length * top :=
      Nat.le_mul_of_pos_right _ htop
    rw [hy]; omega
  have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by omega)) hylow
  have hgrow := grow_of hJ' (hρ y hyρ).1 hy1
  have hbig : 3 * 2 ^ M ≤ y := big_of hk (by rw [hL1len]; omega) hylow
  exact ⟨y, hPy, l3a_goodPt_of_ascent hk hA hseg (by omega) hbig hgrow hKy⟩

/-- Even bases divisible by 3: `k = 3^f 2^g o` (`f ≥ 1`, `o` coprime to 6). -/
lemma l3a_final3_even {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (heven : k % 2 = 0)
    {f g o : ℕ} (hf : 1 ≤ f) (hkf : k = 3 ^ f * (2 ^ g * o)) (ho2 : Nat.Coprime 2 o)
    (ho3 : Nat.Coprime 3 o) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (hseg : SegUp R)
    {P : ℕ → Prop} (hP : Fam k P) : ∃ y, P y ∧ GoodPt k A y := by
  obtain ⟨w0, cz, Lp, β₁, β₂, top, hw0, hc, hLp0, hLpA, h₁, h₂, hl, hlt, htop, hfam⟩ := hP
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
  obtain ⟨W, hW⟩ := kill_uniform (k := k) (A := A) (by omega)
  set c := padicValNat 3 (Nat.totient o) with hc0
  set Λ := m0 + (c + 1) + W with hΛ
  set N := f * Λ with hN
  set n0 := Nat.totient o * o ^ Λ with hn0
  have hn0ne : n0 ≠ 0 := Nat.mul_ne_zero (by have := Nat.totient_pos.mpr (show 0 < o by omega); omega)
    (pow_ne_zero _ (by omega))
  have hv3 : padicValNat 3 n0 = c := v3_n0 ho1 ho3 Λ
  have h4 : 4 ^ n0 ≡ 1 [MOD o ^ Λ] := four_pow_one_mod ho2 Λ
  set D := 2 * n0 * 3 ^ N with hD
  obtain ⟨J, hJN, hJ⟩ := exists_J' (2 ^ (a + D) * (k ^ (Λ + 1) + 1)) N
  -- The first class (a steps and J steps)
  obtain ⟨ρ0, hρ0lt, hρ0mod, hρ0⟩ := ascent_class a J 0 (A0 % 2 ^ a) (Nat.mod_lt _ (by positivity))
  simp only [add_zero, pow_zero, one_mul] at hρ0lt hρ0
  -- The point y0 fixing the low o-part
  obtain ⟨y0, hy0a, hy0b⟩ := Nat.chineseRemainder (Nat.Coprime.pow_left (a + J) hoo2) ρ0 A0
  set t1 := T^[a + J] y0 with ht1
  set F := f * (m0 + (c + 1)) with hF
  obtain ⟨r, hr1, hr2⟩ := Nat.chineseRemainder
    (Nat.Coprime.pow m0 F (Nat.Coprime.symm ho3)) t1 (3 ^ F - 1)
  set w := lw k (m0 + (c + 1)) r with hw
  obtain ⟨zk, hzkd, hzkl, hK⟩ := hW w (lw_dig (by omega) _ _)
  set τ := Nat.ofDigits k (w ++ zk) with hτ
  have hτlen : (w ++ zk).length = Λ := by simp [hw, lw_length, hzkl, hΛ]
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
  obtain ⟨i, hi, hiτ⟩ := exists_pow_neg_one n0 N τ hn0ne hcN (by rw [hv3]; exact hτ3)
  set d := 2 * n0 * i with hd
  have h2d : 2 ^ d = (4 ^ n0) ^ i := by rw [hd, pow_mul, pow_mul]; norm_num
  have hdD : d ≤ D := by rw [hd, hD]; exact Nat.mul_le_mul_left _ hi.le
  have h2do : 2 ^ d ≡ 1 [MOD o ^ Λ] := by
    rw [h2d]; simpa using Nat.ModEq.pow i h4
  have h2dτ : (2 ^ d * τ + 1) % 3 ^ N = 0 := by rw [h2d]; exact hiτ
  -- The second class (the following d steps)
  obtain ⟨ρ, hρlt, hρmod, hρ⟩ := class_even (a + J) d ρ0
  rw [Nat.mod_eq_of_lt hρ0lt] at hρmod
  set M := a + J + d with hM
  have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
    calc 2 ^ M * (k ^ (Λ + 1) + 1) ≤ 2 ^ (a + D) * (k ^ (Λ + 1) + 1) * 2 ^ J := by
          rw [mul_comm _ (2 ^ J), ← mul_assoc, ← pow_add]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 3 ^ J := hJ
  -- Composing the properties of the classes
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
  obtain ⟨E, hE⟩ := gen_lift (a := o ^ m0) (q := 2 ^ (g * Λ) * o ^ (Λ - m0))
    (Nat.one_le_iff_ne_zero.mpr (by positivity)) hu ht2τ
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
  -- T^M yr ≡ τ (mod k^Λ)
  have hTyrτ : T^[M] yr ≡ τ [MOD k ^ Λ] := by
    have hP2 : T^[M] yr ≡ τ [MOD 2 ^ (g * Λ) * o ^ Λ] := by
      rw [hTyr]
      have e : o ^ m0 * (2 ^ (g * Λ) * o ^ (Λ - m0)) = 2 ^ (g * Λ) * o ^ Λ := by
        rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (by omega : m0 ≤ Λ)]
      rw [← e]
      have e2 : t2 + 3 ^ e' * 3 ^ (f * m0) * o ^ m0 * E =
          t2 + 3 ^ e' * 3 ^ (f * m0) * o ^ m0 * E := rfl
      exact hE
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
  -- The elements of the family
  set L := M + Λ + 2 with hL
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
    have e : k ^ (m0 + L) = k ^ M * k ^ Λ * k ^ (m0 + 2) := by
      rw [show m0 + L = M + Λ + (m0 + 2) by omega, pow_add, pow_add]
    rw [e]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul_right h2M _) _
  have hyyr' : y ≡ yr [MOD 2 ^ M * k ^ Λ] := hyyr.of_dvd hdvd
  have hyρ : y % 2 ^ M = ρ := by
    have := hyyr'.of_dvd (dvd_mul_right _ _)
    unfold Nat.ModEq at this; rw [this, hyrM]
  have hT : T^[M] y ≡ τ [MOD k ^ Λ] := (T_iter_congr hyyr').trans hTyrτ
  have hKy : KillAll k A (lw k Λ (T^[M] y)) := by
    rw [lw_congr hk hT, ← hτlen, hτ, lw_ofDigits hk ((lw_dig (by omega) _ _).append hzkd)]
    exact hK
  have hylow : k ^ L1.length ≤ y := by
    have h1 : k ^ L1.length ≤ k ^ (L1 ++ L2 ++ []).length :=
      Nat.pow_le_pow_right (by omega) (by simp only [List.length_append]; omega)
    have h2 : k ^ (L1 ++ L2 ++ []).length ≤ k ^ (L1 ++ L2 ++ []).length * top :=
      Nat.le_mul_of_pos_right _ htop
    rw [hy]; omega
  have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by omega)) hylow
  have hgrow := grow_of hJ' (hcls y hyρ).1 hy1
  have hbig : 3 * 2 ^ M ≤ y := big_of hk (by rw [hL1len]; omega) hylow
  exact ⟨y, hPy, l3a_goodPt_of_ascent hk hA hseg (by omega) hbig hgrow hKy⟩

/-- Odd bases divisible by 3: `k = 3^f o` (`f ≥ 1`, `o` coprime to 6). -/
lemma l3a_final3_odd {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {f o : ℕ} (hf : 1 ≤ f)
    (hkf : k = 3 ^ f * o) (ho2 : Nat.Coprime 2 o) (ho3 : Nat.Coprime 3 o) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (hseg : SegUp R)
    {P : ℕ → Prop} (hP : Fam k P) : ∃ y, P y ∧ GoodPt k A y := by
  obtain ⟨w0, cz, Lp, β₁, β₂, top, hw0, hc, hLp0, hLpA, h₁, h₂, hl, hlt, htop, hfam⟩ := hP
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
  obtain ⟨W, hW⟩ := kill_uniform (k := k) (A := A) (by omega)
  set c := padicValNat 3 (Nat.totient o) with hc0
  set Λ := m0 + 2 ^ ν * (c + 1 + W) with hΛ
  set N := f * Λ with hN
  set n0 := Nat.totient o * o ^ Λ with hn0
  have hn0ne : n0 ≠ 0 := Nat.mul_ne_zero
    (by have := Nat.totient_pos.mpr (show 0 < o by omega); omega) (pow_ne_zero _ (by omega))
  have hv3 : padicValNat 3 n0 = c := v3_n0 ho1 ho3 Λ
  have h4 : 4 ^ n0 ≡ 1 [MOD o ^ Λ] := four_pow_one_mod ho2 Λ
  set D := 2 * n0 * 3 ^ N with hD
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
  obtain ⟨Y, ds, hYA, hYK⟩ := mak3 hk hf hkf ho2 ho3 hW ν J m0 A0 c Λ n0 hn0ne hv3 h4 hJN ρ0
    hρ0lt (fun s y hy => (hρ0 s y hy).2) ρc hρcmod hρc (2 ^ ν) le_rfl
  -- The lower word
  set Rr := ν + J + D + 2 with hRr
  set z := lw k (2 ^ ν * (c + 1 + W)) (Y / k ^ m0) ++ List.replicate Rr 0 with hz
  have hzd : Dig k z := (lw_dig (by omega) _ _).append (Dig.replicate_zero (by omega) _)
  have hL1 : Nat.ofDigits k (w0 ++ z) = Y % k ^ Λ :=
    low_ofDigits hk hw0 Y (2 ^ ν * (c + 1 + W)) Rr hYA
  have hL1len : (w0 ++ z).length = Λ + Rr := by
    simp only [hz, List.length_append, lw_length, List.length_replicate, hΛ, hm0]; ring
  set L1 := w0 ++ z with hL1def
  set L2 := cz z with hL2def
  set C := Nat.ofDigits k L1 + k ^ L1.length * (Nat.ofDigits k L2 + k ^ L2.length * top) with hC
  set s0 := C % 2 ^ ν with hs0
  have hs0lt : s0 < 2 ^ ν := Nat.mod_lt _ (by positivity)
  obtain ⟨hd0D, hK0⟩ := hYK s0 hs0lt
  set d0 := ds s0 with hd0
  have hd0D' : d0 < D := by rw [hD, hN]; exact hd0D
  have hΛ1 : 1 ≤ Λ := by
    have : 1 ≤ 2 ^ ν * (c + 1 + W) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hJ1 : 1 ≤ J := le_trans (le_trans hΛ1 (Nat.le_mul_of_pos_left _ hf)) hJN
  set M := ν + J + d0 with hM
  set ρ := ρc s0 d0 with hρ
  have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
    calc 2 ^ M * (k ^ (Λ + 1) + 1) ≤ 2 ^ (ν + D) * (k ^ (Λ + 1) + 1) * 2 ^ J := by
          rw [mul_comm _ (2 ^ J), ← mul_assoc, ← pow_add]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 3 ^ J := hJ
  set φ := Nat.totient (2 ^ M) with hφ
  have hφpos : 1 ≤ φ := Nat.totient_pos.mpr (by positivity)
  have hkφ : k ^ φ ≡ 1 [MOD 2 ^ M] := Nat.ModEq.pow_totient (Nat.Coprime.pow_left M hk2).symm
  set u := k ^ L1.length * k ^ L2.length * δ' with hu
  have hu2 : Nat.Coprime u 2 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ hk2.symm)
      (Nat.Coprime.pow_left _ hk2.symm)) (Nat.coprime_two_right.mpr hδ'odd)
  have hCρ : C ≡ ρ [MOD 2 ^ ν] := by
    unfold Nat.ModEq
    rw [hρ, ← Nat.mod_mod_of_dvd (ρc s0 d0) (pow_dvd_pow 2 (by omega : ν ≤ ν + J)), hρcmod,
      hρ0mod, hs0, Nat.mod_mod]
  obtain ⟨E, hE⟩ := lift (k := 2) (u := u) (m := ν) (Λ := M) (t1 := C) (τ := ρ) le_rfl hu2
    (by omega) hCρ
  obtain ⟨β, hβ, hβlen, hβval⟩ :=
    super_word (Q := 2 ^ M) (Nat.one_le_two_pow) hLp0 hLpA h₁ h₂ hl hlt hφpos hkφ E
  have hPy := hfam z hzd β hβ
  have hyval := fam_val k L1 L2 β top
  set y := Nat.ofDigits k (L1 ++ L2 ++ β) + k ^ (L1 ++ L2 ++ β).length * top with hy
  have hy2 : y ≡ ρ [MOD 2 ^ M] := by
    rw [hyval]
    have e1 : Nat.ofDigits k β + k ^ β.length * top ≡ E * δ + 1 * top [MOD 2 ^ M] :=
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
  have hyρ : y % 2 ^ M = ρ := by
    have := hy2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt (hρclt s0 d0)]
  have hK := hK0 y hyρ hyK
  have hyJ : y % 2 ^ (ν + J) = ρ0 s0 := by
    rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by omega : ν + J ≤ M)), hyρ, hρ, hρcmod]
  have hasc1 := (hρ0 s0 y hyJ).1
  rw [hρc s0 d0 y hyρ] at hasc1
  have hasc2 : 3 ^ J * y ≤ 2 ^ M * (T^[M] y + 1) := by
    calc 3 ^ J * y ≤ 2 ^ (ν + J) * (2 ^ d0 * T^[M] y + 1) := hasc1
      _ ≤ 2 ^ (ν + J) * (2 ^ d0 * (T^[M] y + 1)) := by
          apply Nat.mul_le_mul_left
          rw [mul_add, mul_one]
          have := Nat.one_le_two_pow (n := d0)
          omega
      _ = 2 ^ M * (T^[M] y + 1) := by rw [hM, pow_add 2 (ν + J) d0]; ring
  have hylow : k ^ L1.length ≤ y := by
    have h1 : k ^ L1.length ≤ k ^ (L1 ++ L2 ++ β).length :=
      Nat.pow_le_pow_right (by omega) (by simp only [List.length_append]; omega)
    have h2 : k ^ (L1 ++ L2 ++ β).length ≤ k ^ (L1 ++ L2 ++ β).length * top :=
      Nat.le_mul_of_pos_right _ htop
    rw [hy]; omega
  have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by omega)) hylow
  have hgrow := grow_of hJ' hasc2 hy1
  have hbig : 3 * 2 ^ M ≤ y := big_of hk (by rw [hL1len]; omega) hylow
  exact ⟨y, hPy, l3a_goodPt_of_ascent hk hA hseg (by omega) hbig hgrow hK⟩

/-- There is a good point in the family (every base `k ≥ 2`). -/
lemma l3a_final_all {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (hseg : SegUp R)
    {P : ℕ → Prop} (hP : Fam k P) : ∃ y, P y ∧ GoodPt k A y := by
  by_cases h3 : k % 3 = 0
  · obtain ⟨f, k', hk'3, hkf⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) 3
      (by norm_num)
    have hf : 1 ≤ f := by
      by_contra h
      have hf0 : f = 0 := by omega
      rw [hf0, pow_zero, one_mul] at hkf
      rw [hkf] at h3
      exact hk'3 (Nat.dvd_of_mod_eq_zero h3)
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
    · exact l3a_final3_even hk he hf hkf ho2 ho3 hA hseg hP
    · have hg : g = 0 := by
        by_contra hg
        have h2 : 2 ∣ k := by
          rw [hkf]
          exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self 2 hg) _) _
        omega
      rw [hg, pow_zero, one_mul] at hkf
      exact l3a_final3_odd hk hf hkf ho2 ho3 hA hseg hP
  · have hk3' : Nat.Coprime 3 k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact l3a_final_even hk h hk3' hA hseg hP
    · exact l3a_final_odd hk h hk3' hA hseg hP


/-- A well-founded relation recognized by a deterministic finite automaton in base `k ≥ 2` with most-significant-digit alignment does not satisfy (Seg↑). -/
theorem propTopSeg : propTopSeg_stmt.{u} := by
  intro σ _ k hk R A hA hwf hseg
  obtain ⟨y0, -, hy0⟩ := l3a_final_all hk hA hseg (fam_univ hk)
  obtain ⟨x, hx, hmin⟩ := hwf.has_min {x | GoodPt k A x} ⟨y0, hy0⟩
  obtain ⟨y, hyx, hy⟩ := l3a_final_all hk hA hseg (fam_of_goodPt hk hA hx)
  exact hmin y hy hyx

end Collatz.Buchi.R3.F34
