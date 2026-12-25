import CollatzProof.Buchi.R3.PM2aX1.Statements
import CollatzProof.Buchi.R3.H4.U_U15a

/-!
# Module `U_TOPA` of `R3/PM2aX1`

Leading-digit alignment, bases not divisible by 3 (copies of `H4.goodPt_of_ascent_wait`, `UU15a.finalE_odd`, `finalE_even`, `finalE_wait_not3`, with transitivity and the waiting descent replaced by (Seg↑$_E$)).
No `sorry`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.PM2aX1

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

section TOP

open Collatz.Buchi.AutoWF Collatz.Buchi.R3.H4

/-- From an ascent to a good point: a copy of `H4.goodPt_of_ascent_wait` with `wait_chain htrans hD` replaced by one application of (Seg↑$_E$) (landing at `t = M`, killing word `hKill 0`). -/
theorem goodPt_of_ascent_segE {σ : Type u} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    {E : Set ℕ} (hseg : SegUpE R E)
    {K : ℕ} (hK1 : 1 ≤ K) {y M Λ d : ℕ} (hKd : K ≤ d) (hdM : d ≤ M) (hy : 3 * 2 ^ M ≤ y)
    (hgrow : k ^ (Λ + 1) * y ≤ T^[M] y)
    (_heven : ∀ i, M - d ≤ i → i ≤ M → T^[i] y = 2 ^ (M - i) * T^[M] y)
    (hKill : ∀ j, j < K → KillAll k A (lw k Λ (2 ^ j * T^[M] y)))
    (hEy : ∀ i, i < M → T^[i] y ∉ E) : GoodPt k A y := by
  have hgood' : ∀ i, i < M → 2 < T^[i] y ∧ T^[i] y ∉ E := by
    intro i hi
    refine ⟨?_, hEy i hi⟩
    have h1 := le_two_pow_T_iter i y
    have h2 : 2 ^ i ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    by_contra hc
    push Not at hc
    have : 2 ^ i * T^[i] y ≤ 2 ^ M * 2 := Nat.mul_le_mul h2 hc
    have := Nat.one_le_two_pow (n := M)
    omega
  -- one application of (Seg↑_E) (the only place that differs from `goodPt_of_ascent_wait`; landing at t = M)
  have hy0' : y ≠ 0 := by have := Nat.one_le_two_pow (n := M); omega
  have hkΛ : 2 ≤ k ^ (Λ + 1) :=
    le_trans hk (Nat.le_self_pow (by omega) k)
  have hasc : y < T^[M] y := by
    have : 2 * y ≤ k ^ (Λ + 1) * y := Nat.mul_le_mul_right _ hkΛ
    omega
  have hRt : R (T^[M] y) y :=
    hseg y M (by omega) (fun i hi => ⟨(hgood' i hi).1, hEy i hi⟩) hasc
  set Y := T^[M] y with hY
  have hgrowY : k ^ (Λ + 1) * y ≤ Y := hgrow
  have hKY : KillAll k A (lw k Λ Y) := by
    have := hKill 0 (by omega)
    simpa using this
  have hy0 : y ≠ 0 := by have := Nat.one_le_two_pow (n := M); omega
  have hlen := len_add_le hk hy0 hgrowY
  obtain ⟨hw, hω, hωlen, ⟨hne, hlast⟩, hYeq'⟩ := decomp hk (y := Y) (x := y) hy0 (by omega)
  set H := (Nat.digits k Y).length - (Nat.digits k y).length with hH
  set w := (Nat.digits k Y).take H with hwdef
  set ωL := (Nat.digits k Y).drop H with hωdef
  have hR : R (Nat.ofDigits k (w ++ ωL)) y := by rw [← hYeq']; exact hRt
  have hacc := (rel_iff_acc hk hA hω hωlen hne hlast hw).mp hR
  refine ⟨ωL, hω, hωlen, ⟨hne, hlast⟩, ?_⟩
  by_contra hng
  have hkill := hKY _ hng
  have hΛH : Λ ≤ H := by omega
  have hwsplit : w = lw k Λ Y ++ w.drop Λ := by
    have e1 : w.take Λ = lw k Λ Y := by
      rw [hwdef, List.take_take, min_eq_left hΛH]
      exact take_digits_eq_lw hk (by omega)
    rw [← e1, List.take_append_drop]
  have := hkill (w.drop Λ) (hw.drop Λ)
  rw [← hwsplit] at this
  exact this hacc


namespace UTOPA

open Collatz.Buchi.R3.H4.UU15a

/-- Odd bases (not divisible by 3). An extension of a copy of `TopShort.final_odd`. -/
lemma finalE_odd {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (hodd : k % 2 = 1)
    (hk3 : Nat.Coprime 3 k) {K : ℕ} (hK : 1 ≤ K) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    {E : Set ℕ}
    (hE : UDZero E) (hseg : SegUpE R E) {P : ℕ → Prop} (hP : FamB k P) :
    ∃ y, P y ∧ GoodPt k A y := by
  obtain ⟨Bc, w0, c, Lp, β₁, β₂, top, hw0, hc, hLp0, hLpA, h₁, h₂, hl, hlt, htop, hLpD, hfam⟩ := hP
  have hk2 : Nat.Coprime 2 k := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
  set m0 := w0.length with hm0
  set A0 := Nat.ofDigits k w0 with hA0
  set δ := Nat.ofDigits k β₂ - Nat.ofDigits k β₁ with hδdef
  have hδ0 : δ ≠ 0 := by omega
  obtain ⟨ν, δ', hδ'odd, hδ⟩ := Nat.exists_eq_two_pow_mul_odd hδ0
  obtain ⟨W, hW⟩ := killK_uniform hk A K
  set Λ := m0 + 2 ^ ν * W with hΛ
  obtain ⟨J, hJ2, hJ⟩ := exists_J (2 ^ (ν + K) * (k ^ (Λ + 1) + 1))
  have hasc : ∀ s, ∃ ρ, ρ < 2 ^ (ν + J + K) ∧ ρ % 2 ^ ν = s % 2 ^ ν ∧
      ∀ y, y % 2 ^ (ν + J + K) = ρ → 3 ^ J * y ≤ 2 ^ (ν + J + K) * (T^[ν + J + K] y + 1) ∧
      ∀ i, ν + J ≤ i → i ≤ ν + J + K → T^[i] y = 2 ^ (ν + J + K - i) * T^[ν + J + K] y :=
    fun s => wclass ν J K (s % 2 ^ ν) (Nat.mod_lt _ (by positivity))
  choose ρ hρlt hρmod hρ using hasc
  set M := ν + J + K with hM
  have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
    calc 2 ^ M * (k ^ (Λ + 1) + 1) = 2 ^ (ν + K) * (k ^ (Λ + 1) + 1) * 2 ^ J := by
          rw [hM, pow_add, pow_add, pow_add]; ring
      _ < 3 ^ J := hJ
  obtain ⟨Y, hYA, hYK⟩ := makK hk hk2 hk3 hW M m0 A0 ρ (2 ^ ν)
  -- the cycle word is chosen for each value modulo `2^M` (so that the length bound does not depend on the free block)
  set φ := Nat.totient (2 ^ M) with hφ
  have hφpos : 1 ≤ φ := Nat.totient_pos.mpr (by positivity)
  have hkφ : k ^ φ ≡ 1 [MOD 2 ^ M] := Nat.ModEq.pow_totient (Nat.Coprime.pow_left M hk2).symm
  have hsw : ∀ e, ∃ β, Lp β ∧ k ^ β.length ≡ 1 [MOD 2 ^ M] ∧
      Nat.ofDigits k β ≡ e * δ [MOD 2 ^ M] := fun e =>
    super_word (Q := 2 ^ M) (Nat.one_le_two_pow) hLp0 hLpA h₁ h₂ hl hlt hφpos hkφ e
  choose βf hβL hβlen hβval using hsw
  set Bβ := (Finset.range (2 ^ M)).sup (fun e => (βf e).length) with hBβ
  set z1 := lw k (2 ^ ν * W) (Y / k ^ m0) ++ List.replicate (M + 2) 0 with hz1
  have hz1d : Dig k z1 := (lw_dig (by omega) _ _).append (Dig.replicate_zero (by omega) _)
  have hz1len : z1.length = 2 ^ ν * W + (M + 2) := by
    simp only [hz1, List.length_append, lw_length, List.length_replicate]
  set B := m0 + z1.length with hB
  have hpre : Nat.ofDigits k (w0 ++ z1) = Y % k ^ Λ :=
    low_ofDigits hk hw0 Y (2 ^ ν * W) (M + 2) hYA
  have hprelen : (w0 ++ z1).length = B := by simp [hB, hm0]
  set S := {n | ∃ i, i < M ∧ T^[i] n ∈ E} with hS
  obtain ⟨L, hL⟩ := pick hk (udzero_orbit hE M) (B + Bc + Bβ + top)
  -- the points for each free block `lw k L n`
  have key : ∀ n, ∃ y, P y ∧ (∃ s, s < 2 ^ ν ∧ y % 2 ^ M = ρ s) ∧ y ≡ Y [MOD k ^ Λ] ∧
      3 * 2 ^ M ≤ y ∧ 1 ≤ y ∧ y < k ^ (L + (B + Bc + Bβ + top)) ∧
      y % k ^ (B + L) = Y % k ^ Λ + k ^ B * (n % k ^ L) := by
    intro n
    set z := z1 ++ lw k L n with hz
    have hzd : Dig k z := hz1d.append (lw_dig (by omega) _ _)
    set L1 := w0 ++ z with hL1def
    set L2 := c z with hL2def
    have hL1e : L1 = (w0 ++ z1) ++ lw k L n := (List.append_assoc w0 z1 (lw k L n)).symm
    have hL1len : L1.length = B + L := by rw [hL1e, List.length_append, hprelen, lw_length]
    set C := Nat.ofDigits k L1 + k ^ L1.length * (Nat.ofDigits k L2 + k ^ L2.length * top) with hC
    set u := k ^ L1.length * k ^ L2.length * δ' with hu
    have hu2 : Nat.Coprime u 2 :=
      Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ hk2.symm)
        (Nat.Coprime.pow_left _ hk2.symm)) (Nat.coprime_two_right.mpr hδ'odd)
    set s0 := C % 2 ^ ν with hs0
    have hCρ : C ≡ ρ s0 [MOD 2 ^ ν] := by
      unfold Nat.ModEq; rw [hρmod, hs0, Nat.mod_mod]
    obtain ⟨E0, hE0⟩ := lift (k := 2) (u := u) (m := ν) (Λ := M) (t1 := C) (τ := ρ s0) le_rfl hu2
      (by omega) hCρ
    set β := βf (E0 % 2 ^ M) with hβdef
    have hβ : Lp β := hβL _
    have hβl : k ^ β.length ≡ 1 [MOD 2 ^ M] := hβlen _
    have hβv : Nat.ofDigits k β ≡ E0 * δ [MOD 2 ^ M] :=
      (hβval _).trans (Nat.ModEq.mul_right _ (Nat.mod_modEq E0 (2 ^ M)))
    have hβB : β.length ≤ Bβ :=
      Finset.le_sup (f := fun e => (βf e).length) (Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)))
    have hPy := hfam z hzd β hβ
    have hyval := fam_val k L1 L2 β top
    set y := Nat.ofDigits k (L1 ++ L2 ++ β) + k ^ (L1 ++ L2 ++ β).length * top with hy
    have hy2 : y ≡ ρ s0 [MOD 2 ^ M] := by
      rw [hyval]
      have e1 : Nat.ofDigits k β + k ^ β.length * top ≡ E0 * δ + 1 * top [MOD 2 ^ M] :=
        Nat.ModEq.add hβv (Nat.ModEq.mul_right _ hβl)
      have e2 := Nat.ModEq.add_left (Nat.ofDigits k L1) (Nat.ModEq.mul_left (k ^ L1.length)
        (Nat.ModEq.add_left (Nat.ofDigits k L2) (Nat.ModEq.mul_left (k ^ L2.length) e1)))
      have e3 : Nat.ofDigits k L1 + k ^ L1.length * (Nat.ofDigits k L2 + k ^ L2.length *
          (E0 * δ + 1 * top)) = C + u * 2 ^ ν * E0 := by
        rw [hC, hu, hδ]; ring
      rw [e3] at e2
      exact e2.trans hE0
    have hysplit : y = Y % k ^ Λ + k ^ B * (n % k ^ L) + k ^ (B + L) *
        (Nat.ofDigits k L2 + k ^ L2.length * (Nat.ofDigits k β + k ^ β.length * top)) := by
      have := y_split hk (w0 ++ z1) L2 β L n top
      rw [← hL1e, hpre, hprelen] at this
      exact this
    have hX : 1 ≤ Nat.ofDigits k L2 + k ^ L2.length * (Nat.ofDigits k β + k ^ β.length * top) := by
      have : 1 ≤ k ^ L2.length * (Nat.ofDigits k β + k ^ β.length * top) :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have hYlt : Y % k ^ Λ < k ^ B := by
      have := Nat.mod_lt Y (by positivity : 0 < k ^ Λ)
      have : k ^ Λ ≤ k ^ B := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨hymod, hylow, hyblt⟩ := split_facts hYlt (Nat.mod_lt _ (by positivity)) hX hysplit
    refine ⟨y, hPy, ⟨s0, Nat.mod_lt _ (by positivity), ?_⟩, ?_, ?_, ?_, ?_, hymod⟩
    · unfold Nat.ModEq at hy2; rw [hy2, Nat.mod_eq_of_lt (hρlt s0)]
    · have hdvd : k ^ Λ ∣ k ^ (B + L) := pow_dvd_pow k (by omega)
      have h1 : y ≡ Y % k ^ Λ + k ^ B * (n % k ^ L) [MOD k ^ (B + L)] := by
        unfold Nat.ModEq; rw [hymod, Nat.mod_eq_of_lt hyblt]
      have h2 : Y % k ^ Λ + k ^ B * (n % k ^ L) ≡ Y [MOD k ^ Λ] := by
        unfold Nat.ModEq
        have : k ^ B = k ^ Λ * k ^ (B - Λ) := by rw [← pow_add]; congr 1; omega
        rw [this, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_mod]
      exact (h1.of_dvd hdvd).trans h2
    · exact big_of hk (by omega) hylow
    · exact le_trans (Nat.one_le_pow _ _ (by omega)) hylow
    · have hWd : Dig k (L1 ++ L2 ++ β) :=
        ((hw0.append hzd).append (hc z hzd).1).append (hLpD β hβ)
      have h1 := val_top_lt hk hWd top
      have h2 : (L1 ++ L2 ++ β).length + top ≤ L + (B + Bc + Bβ + top) := by
        rw [List.length_append, List.length_append, hL1len]
        have h3 : L2.length ≤ Bc := (hc z hzd).2
        omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
  choose f hfP hfcls hfY hfbig hf1 hflt hfmod using key
  obtain ⟨n, hn, hnS⟩ := hL B (Y % k ^ Λ) f (fun n _ => hflt n)
    (fun n hn => by rw [hfmod n, Nat.mod_eq_of_lt hn])
  set y := f n with hydef
  obtain ⟨s, hs, hys⟩ := hfcls n
  have hEy : ∀ i, i < M → T^[i] y ∉ E := fun i hi hiE => hnS ⟨i, hi, hiE⟩
  have hcls := hρ s y hys
  have hgrow := grow_of hJ' hcls.1 (hf1 n)
  have hKill : ∀ j, j < K → KillAll k A (lw k Λ (2 ^ j * T^[M] y)) := by
    intro j hj
    exact hYK s hs y (by unfold Nat.ModEq; rw [hys, Nat.mod_eq_of_lt (hρlt s)]) (hfY n) j hj
  refine ⟨y, hfP n, goodPt_of_ascent_segE hk hA hseg hK (d := K) le_rfl (by omega) (hfbig n)
    hgrow (fun i h1 h2 => hcls.2 i (by omega) h2) hKill hEy⟩

/-- Even bases (not divisible by 3). An extension of a copy of `TopShort.final_even`. -/
lemma finalE_even {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (heven : k % 2 = 0)
    (hk3 : Nat.Coprime 3 k) {K : ℕ} (hK : 1 ≤ K) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    {E : Set ℕ}
    (hE : UDZero E) (hseg : SegUpE R E) {P : ℕ → Prop} (hP : FamB k P) :
    ∃ y, P y ∧ GoodPt k A y := by
  obtain ⟨Bc, w0, c, Lp, β₁, β₂, top, hw0, hc, hLp0, hLpA, h₁, h₂, hl, hlt, htop, hLpD, hfam⟩ := hP
  set m0 := w0.length with hm0
  set A0 := Nat.ofDigits k w0 with hA0
  obtain ⟨a, o, hoodd, hko⟩ := Nat.exists_eq_two_pow_mul_odd (pow_ne_zero m0 (by omega : k ≠ 0))
  obtain ⟨W, hW⟩ := killK_uniform hk A K
  set Λ := m0 + W with hΛ
  obtain ⟨J, hJ2, hJ⟩ := exists_J (2 ^ (a + K) * (k ^ (Λ + 1) + 1))
  obtain ⟨ρ, hρlt, hρmod, hρ⟩ := wclass a J K (A0 % 2 ^ a) (Nat.mod_lt _ (by positivity))
  set M := a + J + K with hM
  have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
    calc 2 ^ M * (k ^ (Λ + 1) + 1) = 2 ^ (a + K) * (k ^ (Λ + 1) + 1) * 2 ^ J := by
          rw [hM, pow_add, pow_add, pow_add]; ring
      _ < 3 ^ J := hJ
  have ho2 : Nat.Coprime 2 o := Nat.coprime_two_left.mpr hoodd
  obtain ⟨ys, hys1, hys2⟩ := Nat.chineseRemainder (Nat.Coprime.pow_left M ho2) ρ A0
  have hysA : ys ≡ A0 [MOD k ^ m0] := by
    rw [hko]
    have h1 : ys ≡ A0 [MOD 2 ^ a] := (hys1.of_dvd (pow_dvd_pow 2 (by omega))).trans hρmod
    exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow_left a ho2)).mp ⟨h1, hys2⟩
  set t1 := T^[M] ys with ht1
  obtain ⟨zk, hzkd, hzkl, hKz⟩ := hW (lw k m0 t1) (lw_dig (by omega) _ _)
  rw [lw_length] at hKz
  set τ := Nat.ofDigits k (lw k m0 t1 ++ zk) with hτ
  have hτt : τ ≡ t1 [MOD k ^ m0] := by
    unfold Nat.ModEq
    have := ofDigits_append_lt hk (w := lw k m0 t1) (z := zk)
    rw [lw_length] at this
    rw [hτ, this, ofDigits_lw hk, Nat.mod_mod]
  obtain ⟨e, he⟩ := T_iter_add M ys
  obtain ⟨E0, hE0⟩ := lift (u := 3 ^ e) (m := m0) (Λ := Λ) (t1 := t1) (τ := τ) hk
    (Nat.Coprime.pow_left e hk3) (by omega) hτt.symm
  set yr := ys + 2 ^ M * (k ^ m0 * E0) with hyr
  have hTyr : T^[M] yr = t1 + 3 ^ e * k ^ m0 * E0 := by rw [hyr, he, ht1]; ring
  have hyrA : yr ≡ A0 [MOD k ^ m0] := by
    have : 2 ^ M * (k ^ m0 * E0) ≡ 0 [MOD k ^ m0] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨2 ^ M * E0, by ring⟩
    have h := Nat.ModEq.add_left ys this
    rw [add_zero] at h
    exact h.trans hysA
  have hyr2 : yr ≡ ρ [MOD 2 ^ M] := by
    have : 2 ^ M * (k ^ m0 * E0) ≡ 0 [MOD 2 ^ M] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨k ^ m0 * E0, rfl⟩
    have h := Nat.ModEq.add_left ys this
    rw [add_zero] at h
    exact h.trans hys1
  set Lr := M + Λ + 2 with hLr
  set z1 := lw k Lr (yr / k ^ m0) ++ List.replicate 0 0 with hz1
  have hz1d : Dig k z1 := (lw_dig (by omega) _ _).append (Dig.replicate_zero (by omega) _)
  set B := m0 + Lr with hB
  have hpre : Nat.ofDigits k (w0 ++ z1) = yr % k ^ B := low_ofDigits hk hw0 yr Lr 0 hyrA
  have hprelen : (w0 ++ z1).length = B := by
    simp only [hz1, List.length_append, lw_length, List.length_replicate, hB, hm0]; ring
  obtain ⟨L, hL⟩ := pick hk (udzero_orbit hE M) (B + Bc + top)
  have key : ∀ n, ∃ y, P y ∧ y ≡ yr [MOD k ^ B] ∧ 3 * 2 ^ M ≤ y ∧ 1 ≤ y ∧
      y < k ^ (L + (B + Bc + top)) ∧ y % k ^ (B + L) = yr % k ^ B + k ^ B * (n % k ^ L) := by
    intro n
    set z := z1 ++ lw k L n with hz
    have hzd : Dig k z := hz1d.append (lw_dig (by omega) _ _)
    set L1 := w0 ++ z with hL1def
    set L2 := c z with hL2def
    have hL1e : L1 = (w0 ++ z1) ++ lw k L n := (List.append_assoc w0 z1 (lw k L n)).symm
    have hL1len : L1.length = B + L := by rw [hL1e, List.length_append, hprelen, lw_length]
    have hPy := hfam z hzd [] hLp0
    set y := Nat.ofDigits k (L1 ++ L2 ++ []) + k ^ (L1 ++ L2 ++ []).length * top with hy
    have hysplit : y = yr % k ^ B + k ^ B * (n % k ^ L) + k ^ (B + L) *
        (Nat.ofDigits k L2 + k ^ L2.length * (Nat.ofDigits k [] + k ^ ([] : List ℕ).length * top)) := by
      have := y_split hk (w0 ++ z1) L2 [] L n top
      rw [← hL1e, hpre, hprelen] at this
      exact this
    have hX : 1 ≤ Nat.ofDigits k L2 + k ^ L2.length *
        (Nat.ofDigits k [] + k ^ ([] : List ℕ).length * top) := by
      have : 1 ≤ k ^ L2.length * (Nat.ofDigits k [] + k ^ ([] : List ℕ).length * top) := by
        simp only [Nat.ofDigits_nil, List.length_nil, pow_zero, one_mul, zero_add]
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have hrlt : yr % k ^ B < k ^ B := Nat.mod_lt _ (by positivity)
    obtain ⟨hymod, hylow, hyblt⟩ := split_facts hrlt (Nat.mod_lt _ (by positivity)) hX hysplit
    refine ⟨y, hPy, ?_, ?_, ?_, ?_, hymod⟩
    · have hdvd : k ^ B ∣ k ^ (B + L) := pow_dvd_pow k (by omega)
      have h1 : y ≡ yr % k ^ B + k ^ B * (n % k ^ L) [MOD k ^ (B + L)] := by
        unfold Nat.ModEq; rw [hymod, Nat.mod_eq_of_lt hyblt]
      have h2 : yr % k ^ B + k ^ B * (n % k ^ L) ≡ yr [MOD k ^ B] := by
        unfold Nat.ModEq
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
      exact (h1.of_dvd hdvd).trans h2
    · exact big_of hk (by omega) hylow
    · exact le_trans (Nat.one_le_pow _ _ (by omega)) hylow
    · have hWd : Dig k (L1 ++ L2 ++ []) :=
        ((hw0.append hzd).append (hc z hzd).1).append (Dig.nil k)
      have h1 := val_top_lt hk hWd top
      have h2 : (L1 ++ L2 ++ []).length + top ≤ L + (B + Bc + top) := by
        rw [List.length_append, List.length_append, hL1len]
        have h3 : L2.length ≤ Bc := (hc z hzd).2
        simp only [List.length_nil]
        omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
  choose f hfP hfY hfbig hf1 hflt hfmod using key
  obtain ⟨n, hn, hnS⟩ := hL B (yr % k ^ B) f (fun n _ => hflt n)
    (fun n hn => by rw [hfmod n, Nat.mod_eq_of_lt hn])
  set y := f n with hydef
  have hEy : ∀ i, i < M → T^[i] y ∉ E := fun i hi hiE => hnS ⟨i, hi, hiE⟩
  have hdvd : 2 ^ M * k ^ Λ ∣ k ^ B := by
    have h2M : 2 ^ M ∣ k ^ M := pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero heven) M
    have e : k ^ B = k ^ M * k ^ Λ * k ^ (m0 + 2) := by
      rw [show B = M + Λ + (m0 + 2) by omega, pow_add, pow_add]
    rw [e]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul_right h2M _) _
  have hyyr' : y ≡ yr [MOD 2 ^ M * k ^ Λ] := (hfY n).of_dvd hdvd
  have hyρ : y % 2 ^ M = ρ := by
    have := (hyyr'.of_dvd (dvd_mul_right _ _)).trans hyr2
    unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hρlt]
  have hT : T^[M] y ≡ τ [MOD k ^ Λ] := by
    have := T_iter_congr hyyr'
    rw [hTyr] at this
    exact this.trans hE0
  have hKill : ∀ j, j < K → KillAll k A (lw k Λ (2 ^ j * T^[M] y)) := by
    intro j hj
    rw [lw_congr hk (Nat.ModEq.mul_left (2 ^ j) hT)]
    exact hKz j hj
  have hcls := hρ y hyρ
  have hgrow := grow_of hJ' hcls.1 (hf1 n)
  refine ⟨y, hfP n, goodPt_of_ascent_segE hk hA hseg hK (d := K) le_rfl (by omega) (hfbig n)
    hgrow (fun i h1 h2 => hcls.2 i (by omega) h2) hKill hEy⟩


end UTOPA

/-- The final step for bases not divisible by 3 (a copy of `H4.finalE_wait_not3` with the replacement). -/
theorem finalE_seg_not3 {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (hk3 : Nat.Coprime 3 k)
    {K : ℕ} (hK : 1 ≤ K) {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}
    (hA : RelRecognizedTop k R A) {E : Set ℕ}
    (hE : UDZero E) (hseg : SegUpE R E) {P : ℕ → Prop} (hP : FamB k P) :
    ∃ y, P y ∧ GoodPt k A y := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exact UTOPA.finalE_even hk h hk3 hK hA hE hseg hP
  · exact UTOPA.finalE_odd hk h hk3 hK hA hE hseg hP

end TOP

end Collatz.Buchi.R3.PM2aX1
