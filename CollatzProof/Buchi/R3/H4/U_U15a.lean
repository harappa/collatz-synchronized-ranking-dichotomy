import CollatzProof.Buchi.R3.H4.Defs
import CollatzProof.Buchi.R3.H4.U_U1
import CollatzProof.Buchi.R3.H4.U_U7
import CollatzProof.Buchi.R3.H4.U_U15k

/-!
# Implementation `U_U15a` of `R3/H4`: `final` with waiting, bases not divisible by 3

An extension of copies of `TopShort.final_odd`, `final_even`, `mak`:
* Put a free block `z'` (`lw k L n`) above the matching digits, and take, by `exists_avoid` (`c = 1`) and `udzero_orbit`, a point whose
  orbit does not meet `E` in the first `M` steps (for odd bases, the `β` of `super_word` is chosen for each value modulo `2^M`,
  so that the length bound does not depend on `z'`).
* Replace the target killing word of each class by `killK_uniform` (all `2^j` multiples are killing words, `j < K`).
* The class is `ascent_class a J 0` with `class_even (a+J) K` stacked on it, so that the last `K` steps are even.
* The landing is `goodPt_of_ascent_wait` (`d = K`).
The proof is an extension of the `TopShort` route; it is not a formalization of a separate written counting argument.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.AutoWF

universe u

namespace UU15a

/-- A stretch of even steps: if `T^[N] y = 2^d T^[N+d] y`, then `T^[i] y = 2^(N+d-i) T^[N+d] y` for `N ≤ i ≤ N+d`. -/
lemma iter_even_tail {N d y : ℕ} (h : T^[N] y = 2 ^ d * T^[N + d] y) :
    ∀ i, N ≤ i → i ≤ N + d → T^[i] y = 2 ^ (N + d - i) * T^[N + d] y := by
  intro i h1 h2
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
  have e1 : T^[N + t] y = T^[t] (T^[N] y) := by
    rw [Nat.add_comm, Function.iterate_add_apply]
  have e2 : 2 ^ d * T^[N + d] y = 2 ^ t * (2 ^ (N + d - (N + t)) * T^[N + d] y) := by
    rw [← mul_assoc, ← pow_add, show t + (N + d - (N + t)) = d by omega]
  rw [e1, h, e2, T_iter_two_pow_mul]

/-- An ascent class with `K` even steps stacked on it: the first `a` steps follow the parities of `s`, the next `J` steps are odd, the next `K` steps are even. -/
lemma wclass (a J K s : ℕ) (hs : s < 2 ^ a) :
    ∃ ρ, ρ < 2 ^ (a + J + K) ∧ ρ % 2 ^ a = s ∧ ∀ y, y % 2 ^ (a + J + K) = ρ →
      3 ^ J * y ≤ 2 ^ (a + J + K) * (T^[a + J + K] y + 1) ∧
      ∀ i, a + J ≤ i → i ≤ a + J + K → T^[i] y = 2 ^ (a + J + K - i) * T^[a + J + K] y := by
  obtain ⟨ρ1, hρ1lt, hρ1mod, hρ1⟩ := ascent_class a J 0 s hs
  simp only [add_zero] at hρ1lt hρ1
  obtain ⟨ρ, hρlt, hρmod, hρ⟩ := class_even (a + J) K ρ1
  have hd1 : 2 ^ a ∣ 2 ^ (a + J) := pow_dvd_pow 2 (by omega)
  have hd2 : 2 ^ (a + J) ∣ 2 ^ (a + J + K) := pow_dvd_pow 2 (by omega)
  refine ⟨ρ, hρlt, ?_, ?_⟩
  · rw [← Nat.mod_mod_of_dvd ρ hd1, hρmod, Nat.mod_mod_of_dvd _ hd1, hρ1mod]
  intro y hy
  have hy1 : y % 2 ^ (a + J) = ρ1 := by
    rw [← Nat.mod_mod_of_dvd y hd2, hy, hρmod, Nat.mod_eq_of_lt hρ1lt]
  have hev := hρ y hy
  refine ⟨?_, iter_even_tail hev⟩
  have hg := (hρ1 y hy1).1
  rw [hev] at hg
  calc 3 ^ J * y ≤ 2 ^ (a + J) * (2 ^ K * T^[a + J + K] y + 1) := hg
    _ ≤ 2 ^ (a + J) * (2 ^ K * (T^[a + J + K] y + 1)) := by
        apply Nat.mul_le_mul_left; nlinarith [Nat.one_le_two_pow (n := K)]
    _ = 2 ^ (a + J + K) * (T^[a + J + K] y + 1) := by rw [pow_add]; ring

/-- An upper bound for the number with the upper value `top` attached. -/
lemma val_top_lt {k : ℕ} (hk : 2 ≤ k) {l : List ℕ} (hl : Dig k l) (top : ℕ) :
    Nat.ofDigits k l + k ^ l.length * top < k ^ (l.length + top) := by
  have h1 : Nat.ofDigits k l < k ^ l.length := Nat.ofDigits_lt_base_pow_length (by omega) hl
  have h2 : top + 1 ≤ k ^ top := by
    have := Nat.lt_pow_self (n := top) (by omega : 1 < k)
    omega
  calc Nat.ofDigits k l + k ^ l.length * top < k ^ l.length * (top + 1) := by nlinarith
    _ ≤ k ^ l.length * k ^ top := Nat.mul_le_mul_left _ h2
    _ = k ^ (l.length + top) := by rw [pow_add]

/-- Decomposition of the value: the preceding word `pre`, the free block `lw k L n`, the words `L2`, `β` above it, and `top`. -/
lemma y_split {k : ℕ} (hk : 2 ≤ k) (pre L2 β : List ℕ) (L n top : ℕ) :
    Nat.ofDigits k (pre ++ lw k L n ++ L2 ++ β) +
        k ^ (pre ++ lw k L n ++ L2 ++ β).length * top =
      Nat.ofDigits k pre + k ^ pre.length * (n % k ^ L) +
        k ^ (pre.length + L) *
          (Nat.ofDigits k L2 + k ^ L2.length * (Nat.ofDigits k β + k ^ β.length * top)) := by
  simp only [Nat.ofDigits_append, List.length_append, pow_add, ofDigits_lw hk, lw_length]
  ring

/-- The lower digits and a lower bound of the decomposed number. -/
lemma split_facts {k : ℕ} {y b B L nn X : ℕ} (hb : b < k ^ B) (hnn : nn < k ^ L)
    (hX : 1 ≤ X) (hy : y = b + k ^ B * nn + k ^ (B + L) * X) :
    y % k ^ (B + L) = b + k ^ B * nn ∧ k ^ (B + L) ≤ y ∧ b + k ^ B * nn < k ^ (B + L) := by
  have hlt : b + k ^ B * nn < k ^ (B + L) := by
    have : k ^ B * nn + k ^ B ≤ k ^ B * k ^ L := by nlinarith
    rw [pow_add]; omega
  refine ⟨?_, ?_, hlt⟩
  · rw [hy, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [hy]; nlinarith

/-- A free block avoiding the exceptions: for an injective family over `n < k^L` with upper bound `k^(L+C)`, some value lies outside `S`. -/
lemma pick {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ} (hS : UDZero S) (C : ℕ) :
    ∃ L, ∀ (B b : ℕ) (f : ℕ → ℕ), (∀ n, n < k ^ L → f n < k ^ (L + C)) →
      (∀ n, n < k ^ L → f n % k ^ (B + L) = b + k ^ B * n) → ∃ n, n < k ^ L ∧ f n ∉ S := by
  obtain ⟨L0, hL0⟩ := exists_avoid hk hS 1 C le_rfl
  refine ⟨L0, fun B b f hlt hmod => ?_⟩
  have hinj : Set.InjOn f (Finset.range (k ^ L0) : Set ℕ) := by
    intro n hn n' hn' he
    simp only [Finset.coe_range, Set.mem_Iio] at hn hn'
    have h1 := hmod n hn
    have h2 := hmod n' hn'
    rw [he, h2] at h1
    have hpos : 0 < k ^ B := by positivity
    have := Nat.eq_of_mul_eq_mul_left hpos (by omega : k ^ B * n' = k ^ B * n)
    exact this.symm
  have hcard : ((Finset.range (k ^ L0)).image f).card = k ^ L0 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  obtain ⟨x, hx, hxS⟩ := hL0 L0 le_rfl ((Finset.range (k ^ L0)).image f) (by rw [hcard]; omega)
    (by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      exact hlt n (Finset.mem_range.mp hn))
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨n, Finset.mem_range.mp hn, hxS⟩

/-- The `K`-fold version of `TopShort.mak` (odd bases): for each of finitely many classes and every `j < K`, the lower digits of the image of `2^j T^M`
kill every state that is not good (a copy of `TopShort.mak` with the target killing word replaced by the form of `killK_uniform`). -/
lemma makK {σ : Type*} [Fintype σ] {k : ℕ} {A : DFA (Option ℕ × Option ℕ) σ} (hk : 2 ≤ k)
    (hk2 : Nat.Coprime 2 k) (hk3 : Nat.Coprime 3 k) {K W : ℕ}
    (hW : ∀ w, Dig k w → ∃ z, Dig k z ∧ z.length = W ∧
      ∀ j, j < K → KillAll k A (lw k (w.length + W) (2 ^ j * Nat.ofDigits k (w ++ z))))
    (M m0 A0 : ℕ) (ρ : ℕ → ℕ) :
    ∀ jj, ∃ Y, Y ≡ A0 [MOD k ^ m0] ∧ ∀ s, s < jj → ∀ y, y ≡ ρ s [MOD 2 ^ M] →
      y ≡ Y [MOD k ^ (m0 + jj * W)] →
        ∀ j, j < K → KillAll k A (lw k (m0 + jj * W) (2 ^ j * T^[M] y)) := by
  intro jj
  induction jj with
  | zero => exact ⟨A0, rfl, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
  | succ jj ih =>
    obtain ⟨Y, hYA, hY⟩ := ih
    set Λj := m0 + jj * W with hΛj
    have hcop : Nat.Coprime (2 ^ M) (k ^ Λj) := Nat.Coprime.pow M Λj hk2
    obtain ⟨y0, hy0a, hy0b⟩ := Nat.chineseRemainder hcop (ρ jj) Y
    set t := T^[M] y0 with ht
    obtain ⟨zk, hzkd, hzkl, hK⟩ := hW (lw k Λj t) (lw_dig (by omega) _ _)
    rw [lw_length] at hK
    set τ := Nat.ofDigits k (lw k Λj t ++ zk) with hτ
    have hτt : τ ≡ t [MOD k ^ Λj] := by
      unfold Nat.ModEq
      have := ofDigits_append_lt hk (w := lw k Λj t) (z := zk)
      rw [lw_length] at this
      rw [hτ, this, ofDigits_lw hk, Nat.mod_mod]
    obtain ⟨e, he⟩ := T_iter_add M y0
    obtain ⟨E, hE⟩ := lift (u := 3 ^ e) (m := Λj) (Λ := Λj + W) (t1 := t) (τ := τ) hk
      (Nat.Coprime.pow_left e hk3) (by omega) hτt.symm
    set y1 := y0 + 2 ^ M * (k ^ Λj * E) with hy1
    have hTy1 : T^[M] y1 = t + 3 ^ e * k ^ Λj * E := by rw [hy1, he, ht]; ring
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
    intro s hs y hys hyY j hj
    have hΛ' : m0 + (jj + 1) * W = Λj + W := by rw [hΛj]; ring
    rw [hΛ'] at hyY ⊢
    have hdvd : k ^ Λj ∣ k ^ (Λj + W) := pow_dvd_pow k (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
    · have hyY' : y ≡ Y [MOD k ^ Λj] := ((hyY.of_dvd hdvd).trans hy1y0).trans hy0b
      have := hY s hs y hys hyY' j hj
      rw [lw_add]
      exact KillAll_mono this (lw_dig (by omega) _ _)
    · have h2 : y ≡ y1 [MOD 2 ^ M] := hys.trans (hy0a.symm.trans hy1y02.symm)
      have hboth : y ≡ y1 [MOD 2 ^ M * k ^ (Λj + W)] :=
        (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow M (Λj + W) hk2)).mp ⟨h2, hyY⟩
      have hT : T^[M] y ≡ τ [MOD k ^ (Λj + W)] := by
        have := T_iter_congr hboth
        rw [hTy1] at this
        exact this.trans hE
      rw [lw_congr hk (Nat.ModEq.mul_left (2 ^ j) hT)]
      exact hK j hj

/-- Odd bases (not divisible by 3). An extension of a copy of `TopShort.final_odd`. -/
lemma finalE_odd {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (hodd : k % 2 = 1)
    (hk3 : Nat.Coprime 3 k) {K : ℕ} (hK : 1 ≤ K) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) {E : Set ℕ}
    (hE : UDZero E) (hD : DescWaitOff R K E) {P : ℕ → Prop} (hP : FamB k P) :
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
  -- The cycle words are chosen for each value modulo `2^M` (the length bound does not depend on the free block)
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
  -- A point for each free block `lw k L n`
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
  refine ⟨y, hfP n, goodPt_of_ascent_wait hk hA htrans hK hD (d := K) le_rfl (by omega) (hfbig n)
    hgrow (fun i h1 h2 => hcls.2 i (by omega) h2) hKill hEy⟩

/-- Even bases (not divisible by 3). An extension of a copy of `TopShort.final_even`. -/
lemma finalE_even {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (heven : k % 2 = 0)
    (hk3 : Nat.Coprime 3 k) {K : ℕ} (hK : 1 ≤ K) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) {E : Set ℕ}
    (hE : UDZero E) (hD : DescWaitOff R K E) {P : ℕ → Prop} (hP : FamB k P) :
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
  refine ⟨y, hfP n, goodPt_of_ascent_wait hk hA htrans hK hD (d := K) le_rfl (by omega) (hfbig n)
    hgrow (fun i h1 h2 => hcls.2 i (by omega) h2) hKill hEy⟩

end UU15a

theorem finalE_wait_not3 {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (hk3 : Nat.Coprime 3 k)
    {K : ℕ} (hK : 1 ≤ K) {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}
    (hA : RelRecognizedTop k R A) (htrans : ∀ x y z, R x y → R y z → R x z) {E : Set ℕ}
    (hE : UDZero E) (hD : DescWaitOff R K E) {P : ℕ → Prop} (hP : FamB k P) :
    ∃ y, P y ∧ GoodPt k A y := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exact UU15a.finalE_even hk h hk3 hK hA htrans hE hD hP
  · exact UU15a.finalE_odd hk h hk3 hK hA htrans hE hD hP

end Collatz.Buchi.R3.H4
