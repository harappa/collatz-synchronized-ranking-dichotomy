import CollatzProof.Buchi.R3.H4.Defs
import CollatzProof.Buchi.R3.H4.U_U1
import CollatzProof.Buchi.R3.H4.U_U7
import CollatzProof.Buchi.R3.H4.U_U15k
import CollatzProof.Buchi.R3.H4.U_U15a

/-!
# Implementation `U_U15b` of `R3/H4`: `final` with waiting for bases divisible by 3, and the assembly of `H4.densSUp` with waiting

Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H4.UU15b`.
Upstream: `U_U1` (`exists_avoid`, `udzero_orbit`), `U_U7` (`goodPt_of_ascent_wait`),
`U_U15k` (`killK_uniform`), `U_U15a` (`finalE_wait_not3`, for the assembly only).

The proof is an extension of copies of the existing `TopShort.final3_even`, `final3_odd`, `mak3` (not a formalization of a separate written counting argument).
Additions:
* (i) The free block `z' = lw k L n` (`n < k^L`) is put **above** the lower word determined by the congruences. `y` is injective in `z'` and
  `y < k^(L + C)` (`C` does not depend on `L`), so by `exists_avoid` (`c = 1`) and `udzero_orbit` there is a point with
  `T^[i] y ∉ E` (`i < M_max`) (`avoid_pick`).
* (ii) The target killing word is replaced by `killK_uniform` (all `2^j` multiples are killing words, `j < K`).
* (iii) The number of following even steps `d = 2 n0 i` is taken with `i ≥ K` (`exists_pow_neg_one_ge`, a copied lemma).
  The upper bound is `D = 2 n0 (3^N + K)`. That the last `d` steps are even (`heven_of`) is passed to `goodPt_of_ascent_wait`.
* For odd bases, `s0 = C mod 2^ν` moves with `z'`, and so does `M = ν + J + d_{s0}`; hence `udzero_orbit` is
  taken with `M_max = ν + J + D`, the `E` of `lift` is reduced modulo `2^(M-ν)`, and `super_word` is used modulo `2^M_max`, so that
  the length bound of `β` does not depend on `z'` (`super_word'` is a copy that also returns the length).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.AutoWF

universe u

namespace UU15b

/-- A copy of `exists_pow_neg_one_ge`: the version of `exists_pow_neg_one` with `i ≥ K`. -/
theorem exists_pow_neg_one_ge (n0 N τ K : ℕ) (hn0 : n0 ≠ 0) (hN : padicValNat 3 n0 + 1 ≤ N)
    (hτ : (τ + 1) % 3 ^ (padicValNat 3 n0 + 1) = 0) :
    ∃ i, K ≤ i ∧ i < 3 ^ N + K ∧ ((4 ^ n0) ^ i * τ + 1) % 3 ^ N = 0 := by
  set c := padicValNat 3 n0 with hc
  have hv := v3_four_pow n0 hn0
  have hg1 : 1 ≤ 4 ^ n0 := Nat.one_le_pow _ _ (by norm_num)
  have hne : 4 ^ n0 - 1 ≠ 0 := by
    have : 1 < 4 ^ n0 := Nat.one_lt_pow hn0 (by norm_num)
    omega
  have hd : 3 ^ (c + 1) ∣ 4 ^ n0 - 1 :=
    (padicValNat_dvd_iff_le (p := 3) hne).mpr (by rw [hv]; omega)
  have h4 : 4 ^ n0 ≡ 1 [MOD 3 ^ (c + 1)] := ((Nat.modEq_iff_dvd' hg1).mpr hd).symm
  have h4K : (4 ^ n0) ^ K ≡ 1 [MOD 3 ^ (c + 1)] := by simpa using h4.pow K
  have hτ' : ((4 ^ n0) ^ K * τ + 1) % 3 ^ (c + 1) = 0 := by
    have h1 : (4 ^ n0) ^ K * τ + 1 ≡ 1 * τ + 1 [MOD 3 ^ (c + 1)] :=
      Nat.ModEq.add_right 1 (Nat.ModEq.mul_right τ h4K)
    rw [one_mul] at h1
    unfold Nat.ModEq at h1
    rw [h1, hτ]
  obtain ⟨i, hi, hiτ⟩ := exists_pow_neg_one n0 N ((4 ^ n0) ^ K * τ) hn0 hN hτ'
  refine ⟨i + K, by omega, by omega, ?_⟩
  rw [pow_add, mul_assoc]
  exact hiτ

/-- Following even steps: if `T^[a] y = 2^d T^[a+d] y`, then `T^[i] y = 2^(a+d-i) T^[a+d] y` for `a ≤ i ≤ a + d`. -/
lemma heven_of {a d y : ℕ} (h : T^[a] y = 2 ^ d * T^[a + d] y) :
    ∀ i, a ≤ i → i ≤ a + d → T^[i] y = 2 ^ (a + d - i) * T^[a + d] y := by
  intro i hai hid
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hai
  have e1 : 2 ^ d = 2 ^ t * 2 ^ (d - t) := by rw [← pow_add]; congr 1; omega
  rw [show a + t = t + a by ring, Function.iterate_add_apply, h, e1, mul_assoc,
    T_iter_two_pow_mul, show a + d - (t + a) = d - t by omega]

/-- Choosing a point of the family outside the exceptions: if for each `n < k^L` there is a point satisfying `Q`, whose `L` digits from position `k^B`
upward are `n`, and which is less than `k^(L + C)`, then there is a point satisfying `Q` outside the set `S` of upper density 0 (`exists_avoid`, `c = 1`). -/
lemma avoid_pick {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ} (hS : UDZero S) (B C : ℕ) {Q : ℕ → Prop}
    (h : ∀ L n, n < k ^ L → ∃ y, Q y ∧ (y / k ^ B) % k ^ L = n ∧ y < k ^ (L + C)) :
    ∃ y, Q y ∧ y ∉ S := by
  classical
  obtain ⟨L0, hL0⟩ := exists_avoid hk hS 1 C le_rfl
  have h' : ∀ n, ∃ y, n < k ^ L0 → Q y ∧ (y / k ^ B) % k ^ L0 = n ∧ y < k ^ (L0 + C) := by
    intro n
    by_cases hn : n < k ^ L0
    · obtain ⟨y, hy⟩ := h L0 n hn
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose yf hyf using h'
  set F := (Finset.range (k ^ L0)).image yf with hF
  have hinj : Set.InjOn yf (Finset.range (k ^ L0) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rw [← (hyf a ha).2.1, ← (hyf b hb).2.1, hab]
  have hcard : F.card = k ^ L0 := by
    rw [hF, Finset.card_image_of_injOn hinj, Finset.card_range]
  obtain ⟨x, hx, hxS⟩ := hL0 L0 le_rfl F (by rw [hcard, one_mul]) (by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    exact (hyf n (Finset.mem_range.mp hn)).2.2)
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨yf n, (hyf n (Finset.mem_range.mp hn)).1, hxS⟩

/-- The digits of an element of the family: the lower word `W1`, the free block `lw k L n`, and above it `L2`, `β`, `top`. -/
lemma fam_digits {k : ℕ} (hk : 2 ≤ k) {W1 : List ℕ} (hW1 : Dig k W1) (L n top : ℕ)
    (hn : n < k ^ L) {L2 β : List ℕ} (hL2 : Dig k L2) (hβ : Dig k β) (htop : 1 ≤ top) {y : ℕ}
    (hy : y = Nat.ofDigits k (W1 ++ lw k L n ++ L2 ++ β) +
      k ^ (W1 ++ lw k L n ++ L2 ++ β).length * top) :
    (y / k ^ W1.length) % k ^ L = n ∧ y % k ^ W1.length = Nat.ofDigits k W1 ∧
      y < k ^ (W1.length + L + L2.length + β.length + top) ∧ k ^ W1.length ≤ y := by
  have hv : Nat.ofDigits k (lw k L n) = n := by rw [ofDigits_lw hk, Nat.mod_eq_of_lt hn]
  have hW1lt : Nat.ofDigits k W1 < k ^ W1.length := Nat.ofDigits_lt_base_pow_length (by omega) hW1
  set X := Nat.ofDigits k L2 + k ^ L2.length * (Nat.ofDigits k β + k ^ β.length * top) with hX
  have hyeq : y = Nat.ofDigits k W1 + k ^ W1.length * (n + k ^ L * X) := by
    rw [hy, fam_val k (W1 ++ lw k L n) L2 β top, Nat.ofDigits_append, hv, List.length_append,
      lw_length, pow_add]
    ring
  set l := W1 ++ lw k L n ++ L2 ++ β with hl
  have hlen : l.length = W1.length + L + L2.length + β.length := by
    simp only [hl, List.length_append, lw_length]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hyeq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hW1lt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
  · rw [hyeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hW1lt]
  · have hdig : Dig k l := ((hW1.append (lw_dig (by omega) _ _)).append hL2).append hβ
    have h1 : Nat.ofDigits k l < k ^ l.length := Nat.ofDigits_lt_base_pow_length (by omega) hdig
    have h2 : top + 1 ≤ k ^ top :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hk top)
    calc y < k ^ l.length + k ^ l.length * top := by rw [hy]; omega
      _ = k ^ l.length * (top + 1) := by ring
      _ ≤ k ^ l.length * k ^ top := Nat.mul_le_mul_left _ h2
      _ = k ^ (W1.length + L + L2.length + β.length + top) := by rw [← pow_add, hlen]
  · have h1 : k ^ W1.length ≤ k ^ l.length := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : k ^ l.length ≤ k ^ l.length * top := Nat.le_mul_of_pos_right _ htop
    rw [hy]; omega

lemma len_rep_flatten (l : List ℕ) : ∀ n, (List.replicate n l).flatten.length = n * l.length
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.length_append, len_rep_flatten l n]; ring

/-- A copy of `TopShort.super_word` with the word length `c Q (φ |β₁|)` added. -/
lemma super_word' {k Q : ℕ} (hQ : 1 ≤ Q) {Lp : List ℕ → Prop} (hLp0 : Lp [])
    (hLpA : ∀ β β', Lp β → Lp β' → Lp (β ++ β')) {β₁ β₂ : List ℕ} (h₁ : Lp β₁) (h₂ : Lp β₂)
    (hl : β₁.length = β₂.length) (hlt : Nat.ofDigits k β₁ < Nat.ofDigits k β₂) {φ : ℕ}
    (hφ : 1 ≤ φ) (hkφ : k ^ φ ≡ 1 [MOD Q]) (c : ℕ) :
    ∃ β, Lp β ∧ k ^ β.length ≡ 1 [MOD Q] ∧
      Nat.ofDigits k β ≡ c * (Nat.ofDigits k β₂ - Nat.ofDigits k β₁) [MOD Q] ∧
      β.length = c * Q * (φ * β₁.length) := by
  set ρ := (List.replicate (φ - 1) β₁).flatten with hρ
  have hρL : Lp ρ := (rep_word (k := k) (Q := 1) hLp0 hLpA h₁ (Nat.modEq_one) (φ - 1)).1
  set γ₁ := β₁ ++ ρ with hγ₁
  set γ₂ := β₂ ++ ρ with hγ₂
  have hlen₁ : γ₁.length = φ * β₁.length := by
    rw [hγ₁, hρ, List.length_append]; simp
    have : φ = (φ - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  have hlen₂ : γ₂.length = φ * β₁.length := by
    rw [hγ₂, List.length_append, ← hl]; rw [← hlen₁, hγ₁, List.length_append]
  have hk₁ : k ^ γ₁.length ≡ 1 [MOD Q] := by
    rw [hlen₁, pow_mul]; simpa using Nat.ModEq.pow β₁.length hkφ
  have hk₂ : k ^ γ₂.length ≡ 1 [MOD Q] := by
    rw [hlen₂, pow_mul]; simpa using Nat.ModEq.pow β₁.length hkφ
  have hv : Nat.ofDigits k γ₂ = Nat.ofDigits k γ₁ + (Nat.ofDigits k β₂ - Nat.ofDigits k β₁) := by
    rw [hγ₁, hγ₂, Nat.ofDigits_append, Nat.ofDigits_append, hl]; omega
  obtain ⟨a1, a2, a3⟩ := rep_word hLp0 hLpA (hLpA _ _ h₂ hρL) hk₂ c
  obtain ⟨b1, b2, b3⟩ := rep_word hLp0 hLpA (hLpA _ _ h₁ hρL) hk₁ (c * (Q - 1))
  refine ⟨(List.replicate c γ₂).flatten ++ (List.replicate (c * (Q - 1)) γ₁).flatten,
    hLpA _ _ a1 b1, ?_, ?_, ?_⟩
  · rw [List.length_append, pow_add]
    have := Nat.ModEq.mul a2 b2
    rw [one_mul] at this
    exact this
  · rw [Nat.ofDigits_append]
    have := Nat.ModEq.add a3 (Nat.ModEq.mul a2 b3)
    refine this.trans ?_
    rw [hv, one_mul]
    have e : c * (Nat.ofDigits k γ₁ + (Nat.ofDigits k β₂ - Nat.ofDigits k β₁)) +
        c * (Q - 1) * Nat.ofDigits k γ₁ =
        c * (Nat.ofDigits k β₂ - Nat.ofDigits k β₁) + Q * (c * Nat.ofDigits k γ₁) := by
      have : Q = (Q - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    rw [e]
    have h0 : Q * (c * Nat.ofDigits k γ₁) ≡ 0 [MOD Q] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have h1 := Nat.ModEq.add_left (c * (Nat.ofDigits k β₂ - Nat.ofDigits k β₁)) h0
    rw [add_zero] at h1
    exact h1
  · rw [List.length_append, len_rep_flatten, len_rep_flatten, hlen₁, hlen₂]
    have : Q = (Q - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring

/-- An extension of a copy of `TopShort.mak3`: the extension of the form of `killK_uniform` (all `2^l` multiples are killing words, `l < K`), and
`K ≤ d_s < 2 n0 (3^(f Λf) + K)`. `k = 3^f o` (odd bases). -/
lemma mak3W {σ : Type u} [Fintype σ] {k : ℕ} {A : DFA (Option ℕ × Option ℕ) σ} (hk : 2 ≤ k)
    {f o : ℕ} (hf : 1 ≤ f) (hkf : k = 3 ^ f * o) (ho2 : Nat.Coprime 2 o) (ho3 : Nat.Coprime 3 o)
    {K W : ℕ} (hW : ∀ w, Dig k w → ∃ z, Dig k z ∧ z.length = W ∧
      ∀ j, j < K → KillAll k A (lw k (w.length + W) (2 ^ j * Nat.ofDigits k (w ++ z))))
    (ν J m0 A0 c Λf n0 : ℕ) (hn0 : n0 ≠ 0) (hv3 : padicValNat 3 n0 = c)
    (h4 : 4 ^ n0 ≡ 1 [MOD o ^ Λf]) (hJ : f * Λf ≤ J)
    (ρ0 : ℕ → ℕ) (hρ0lt : ∀ s, ρ0 s < 2 ^ (ν + J))
    (hρ0 : ∀ s y, y % 2 ^ (ν + J) = ρ0 s → (T^[ν + J] y + 1) % 3 ^ J = 0)
    (ρc : ℕ → ℕ → ℕ) (hρcmod : ∀ s d, ρc s d % 2 ^ (ν + J) = ρ0 s)
    (hρc : ∀ s d y, y % 2 ^ (ν + J + d) = ρc s d → T^[ν + J] y = 2 ^ d * T^[ν + J + d] y) :
    ∀ j, m0 + j * (c + 1 + W) ≤ Λf → ∃ Y : ℕ, ∃ ds : ℕ → ℕ, Y ≡ A0 [MOD k ^ m0] ∧
      ∀ s, s < j → K ≤ ds s ∧ ds s < 2 * n0 * (3 ^ (f * Λf) + K) ∧
        ∀ y, y % 2 ^ (ν + J + ds s) = ρc s (ds s) → y ≡ Y [MOD k ^ (m0 + j * (c + 1 + W))] →
          ∀ l, l < K →
            KillAll k A (lw k (m0 + j * (c + 1 + W)) (2 ^ l * T^[ν + J + ds s] y)) := by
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
    set Λj := m0 + j * (c + 1 + W) with hΛj
    have hΛ' : m0 + (j + 1) * (c + 1 + W) = Λj + (c + 1) + W := by rw [hΛj]; ring
    rw [hΛ'] at hj ⊢
    obtain ⟨y0, hy0a, hy0b⟩ := Nat.chineseRemainder (Nat.Coprime.pow (ν + J) Λj hk2) (ρ0 j) Y
    have hy0J : y0 % 2 ^ (ν + J) = ρ0 j := by
      unfold Nat.ModEq at hy0a; rw [hy0a, Nat.mod_eq_of_lt (hρ0lt j)]
    set t1 := T^[ν + J] y0 with ht1
    set F := f * (Λj + (c + 1)) with hF
    obtain ⟨r, hr1, hr2⟩ := Nat.chineseRemainder
      (Nat.Coprime.pow Λj F (Nat.Coprime.symm ho3)) t1 (3 ^ F - 1)
    set w := lw k (Λj + (c + 1)) r with hw
    have hwl : w.length = Λj + (c + 1) := by rw [hw, lw_length]
    obtain ⟨zk, hzkd, hzkl, hK⟩ := hW w (lw_dig (by omega) _ _)
    rw [hwl] at hK
    set τ := Nat.ofDigits k (w ++ zk) with hτ
    have hτw : τ ≡ r [MOD k ^ (Λj + (c + 1))] := by
      unfold Nat.ModEq
      have := ofDigits_append_lt hk (w := w) (z := zk)
      rw [hw, lw_length] at this
      rw [hτ, hw, this, ofDigits_lw hk, Nat.mod_mod]
    have hko : o ^ Λj ∣ k ^ (Λj + (c + 1)) := by
      rw [hkpow]; exact Dvd.dvd.mul_left (pow_dvd_pow o (by omega)) _
    have hk3 : 3 ^ F ∣ k ^ (Λj + (c + 1)) := by rw [hkpow, hF]; exact dvd_mul_right _ _
    have hτt1 : τ ≡ t1 [MOD o ^ Λj] := (hτw.of_dvd hko).trans hr1
    have hτ3 : (τ + 1) % 3 ^ (c + 1) = 0 := by
      have h1 := neg_one_class (hτw.of_dvd hk3 |>.trans hr2)
      have hcF : c + 1 ≤ F := by
        rw [hF]; exact le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hf)
      exact mod_zero_of_dvd_of (pow_dvd_pow 3 hcF) h1
    set N := f * Λf with hN
    have hΛfN : f * (Λj + (c + 1) + W) ≤ N := Nat.mul_le_mul_left _ hj
    have hcN : padicValNat 3 n0 + 1 ≤ N := by
      rw [hv3]
      exact le_trans (le_trans (by omega : c + 1 ≤ Λj + (c + 1) + W)
        (Nat.le_mul_of_pos_left _ hf)) hΛfN
    obtain ⟨i, hiK, hi, hiτ⟩ := exists_pow_neg_one_ge n0 N τ K hn0 hcN (by rw [hv3]; exact hτ3)
    set d := 2 * n0 * i with hd
    have h2d : 2 ^ d = (4 ^ n0) ^ i := by rw [hd, pow_mul, pow_mul]; norm_num
    have hdD : d < 2 * n0 * (3 ^ N + K) := by
      rw [hd]; exact Nat.mul_lt_mul_of_pos_left hi (by omega)
    have hKd : K ≤ d := by
      rw [hd]; exact le_trans hiK (Nat.le_mul_of_pos_left _ (by omega))
    have h2do : 2 ^ d ≡ 1 [MOD o ^ Λf] := by
      rw [h2d]; simpa using Nat.ModEq.pow i h4
    have h2dτ : (2 ^ d * τ + 1) % 3 ^ N = 0 := by rw [h2d]; exact hiτ
    obtain ⟨e, he⟩ := T_iter_add (ν + J) y0
    have hu : Nat.Coprime (3 ^ e * 3 ^ (f * Λj)) (o ^ (c + 1 + W)) :=
      Nat.Coprime.mul_left (Nat.Coprime.pow _ _ ho3) (Nat.Coprime.pow _ _ ho3)
    obtain ⟨E, hE⟩ := gen_lift (a := o ^ Λj) (q := o ^ (c + 1 + W))
      (Nat.one_le_pow _ _ (by omega)) hu hτt1.symm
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
    have hdvdj : k ^ Λj ∣ k ^ (Λj + (c + 1) + W) := pow_dvd_pow k (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
    · have hsj : s ≠ j := by omega
      simp only [hsj, ite_false]
      obtain ⟨hKs, hdsb, hds⟩ := hY s hs
      refine ⟨hKs, hdsb, fun y hyc hyY l hl => ?_⟩
      have hyY' : y ≡ Y [MOD k ^ Λj] := ((hyY.of_dvd hdvdj).trans hy1y0).trans hy0b
      have := hds y hyc hyY' l hl
      rw [show Λj + (c + 1) + W = Λj + (c + 1 + W) by ring, lw_add]
      exact KillAll_mono this (lw_dig (by omega) _ _)
    · simp only [ite_true]
      refine ⟨hKd, hdD, fun y hyc hyY l hl => ?_⟩
      set Λn := Λj + (c + 1) + W with hΛn
      have hyJ : y % 2 ^ (ν + J) = ρ0 s := by
        rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by omega : ν + J ≤ ν + J + d)), hyc,
          hρcmod]
      have e1 : T^[ν + J] y = 2 ^ d * T^[ν + J + d] y := hρc s d y hyc
      -- The part for 3
      have hP3 : T^[ν + J + d] y ≡ τ [MOD 3 ^ (f * Λn)] := by
        have h0 := hρ0 s y hyJ
        rw [e1] at h0
        have h1 : (2 ^ d * T^[ν + J + d] y + 1) % 3 ^ (f * Λn) = 0 :=
          mod_zero_of_dvd_of (pow_dvd_pow 3 (le_trans hΛfN hJ)) h0
        have h1' : (2 ^ d * τ + 1) % 3 ^ (f * Λn) = 0 :=
          mod_zero_of_dvd_of (pow_dvd_pow 3 hΛfN) h2dτ
        have h2 : 2 ^ d * T^[ν + J + d] y + 1 ≡ 2 ^ d * τ + 1 [MOD 3 ^ (f * Λn)] := by
          unfold Nat.ModEq; rw [h1, h1']
        exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow _ d (by decide))
          (Nat.ModEq.add_right_cancel' 1 h2)
      -- The part for o
      have hPo : T^[ν + J + d] y ≡ τ [MOD o ^ Λn] := by
        have hyy1 : y ≡ y1 [MOD 2 ^ (ν + J) * o ^ Λn] := by
          have hA : y ≡ y1 [MOD 2 ^ (ν + J)] := by unfold Nat.ModEq; rw [hyJ, hy1J]
          have hB : y ≡ y1 [MOD o ^ Λn] :=
            hyY.of_dvd (by rw [hkpow]; exact dvd_mul_left _ _)
          exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ ho2)).mp ⟨hA, hB⟩
        have h1 := T_iter_congr hyy1
        rw [e1, hTy1] at h1
        have e2 : o ^ Λj * o ^ (c + 1 + W) = o ^ Λn := by
          rw [← pow_add, hΛn]; ring_nf
        rw [e2] at hE
        have h2 : 2 ^ d * T^[ν + J + d] y ≡ 1 * T^[ν + J + d] y [MOD o ^ Λn] :=
          Nat.ModEq.mul_right _ (h2do.of_dvd (pow_dvd_pow o (by omega)))
        rw [one_mul] at h2
        exact h2.symm.trans (h1.trans hE)
      have hT : T^[ν + J + d] y ≡ τ [MOD k ^ Λn] := by
        rw [hkpow]
        exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ ho3)).mp ⟨hP3, hPo⟩
      rw [lw_congr hk (Nat.ModEq.mul_left (2 ^ l) hT)]
      exact hK l hl

/-- The version with waiting for even bases divisible by 3: `k = 3^f 2^g o` (`f ≥ 1`, `o` coprime to 6). An extension of a copy of `TopShort.final3_even`. -/
lemma final3_even_wait {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (heven : k % 2 = 0)
    {f g o : ℕ} (hf : 1 ≤ f) (hkf : k = 3 ^ f * (2 ^ g * o)) (ho2 : Nat.Coprime 2 o)
    (ho3 : Nat.Coprime 3 o) {K : ℕ} (hK1 : 1 ≤ K) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) {E : Set ℕ} (hE : UDZero E)
    (hD : DescWaitOff R K E) {P : ℕ → Prop} (hP : FamB k P) : ∃ y, P y ∧ GoodPt k A y := by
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
  -- The first class (a steps and J steps)
  obtain ⟨ρ0, hρ0lt, hρ0mod, hρ0⟩ := ascent_class a J 0 (A0 % 2 ^ a) (Nat.mod_lt _ (by positivity))
  simp only [add_zero, pow_zero, one_mul] at hρ0lt hρ0
  -- The point y0 fixing the lower o-part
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
  -- The second class (the following d steps)
  obtain ⟨ρ, hρlt, hρmod, hρ⟩ := class_even (a + J) d ρ0
  rw [Nat.mod_eq_of_lt hρ0lt] at hρmod
  set M := a + J + d with hM
  have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
    calc 2 ^ M * (k ^ (Λ + 1) + 1) ≤ 2 ^ (a + D) * (k ^ (Λ + 1) + 1) * 2 ^ J := by
          rw [mul_comm _ (2 ^ J), ← mul_assoc, ← pow_add]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 3 ^ J := hJ
  -- Combining the properties of the classes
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
  -- The lower word of the family (the part determined by the congruences)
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
  -- The free block z' = lw k L n, and a point outside the exceptions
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
    exact goodPt_of_ascent_wait hk hA htrans hK1 hD hKd (by omega) hbig hgrow
      (fun i h1 h2 => hev i (by omega) h2) hKy hEy)
  exact ⟨y, hPy, hG (fun i hi hiE => hyS ⟨i, hi, hiE⟩)⟩

/-- The version with waiting for odd bases divisible by 3: `k = 3^f o` (`f ≥ 1`, `o` coprime to 6). An extension of a copy of `TopShort.final3_odd`. -/
lemma final3_odd_wait {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {f o : ℕ} (hf : 1 ≤ f)
    (hkf : k = 3 ^ f * o) (ho2 : Nat.Coprime 2 o) (ho3 : Nat.Coprime 3 o) {K : ℕ} (hK1 : 1 ≤ K)
    {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) {E : Set ℕ} (hE : UDZero E)
    (hD : DescWaitOff R K E) {P : ℕ → Prop} (hP : FamB k P) : ∃ y, P y ∧ GoodPt k A y := by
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
  -- The lower word (the part determined by the congruences)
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
  -- The modulus of the super-block matching the 2-adic classes is fixed at 2^Mmax (so that the length bound of β does not depend on z')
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
    exact goodPt_of_ascent_wait hk hA htrans hK1 hD hKd0 (by omega) hbig hgrow
      (fun i h1 h2 => hev i (by omega) h2) hK (fun i hi => hEy i (by omega)))
  exact ⟨y, hPy, hG (fun i hi hiE => hyS ⟨i, hi, hiE⟩)⟩

end UU15b

/-- An extension of copies of `TopShort.final3_even`, `final3_odd`, `mak3` (the lower bound `d ≥ K`, the free block `z'`, `killK_uniform`,
`goodPt_of_ascent_wait`). The proof is an extension of the `TopShort` route (not a formalization of a separate written counting argument). -/
theorem finalE_wait_3 {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (hk3 : 3 ∣ k)
    {K : ℕ} (hK : 1 ≤ K) {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}
    (hA : RelRecognizedTop k R A) (htrans : ∀ x y z, R x y → R y z → R x z) {E : Set ℕ}
    (hE : UDZero E) (hD : DescWaitOff R K E) {P : ℕ → Prop} (hP : FamB k P) :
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
  · exact UU15b.final3_even_wait hk he hf hkf ho2 ho3 hK hA htrans hE hD hP
  · have hg : g = 0 := by
      by_contra hg
      have h2 : 2 ∣ k := by
        rw [hkf]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self 2 hg) _) _
      omega
    rw [hg, pow_zero, one_mul] at hkf
    exact UU15b.final3_odd_wait hk hf hkf ho2 ho3 hK hA htrans hE hD hP

/-- Main theorem. The proof is an assembly from `finalE_wait_3`, `finalE_wait_not3`, `famB_univ`, `famB_of_goodPt`,
`WellFounded.has_min`. -/
theorem densSUp_wait : densSUp_wait_stmt.{u} := by
  intro σ _ k hk K hK R A hA htrans hwf E hE hD
  have final : ∀ P, FamB k P → ∃ y, P y ∧ GoodPt k A y := fun P hP => by
    by_cases h3 : 3 ∣ k
    · exact finalE_wait_3 hk h3 hK hA htrans hE hD hP
    · exact finalE_wait_not3 hk ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3) hK hA
        htrans hE hD hP
  obtain ⟨y0, -, hy0⟩ := final _ (famB_univ hk)
  obtain ⟨x, hx, hmin⟩ := hwf.has_min {x | GoodPt k A x} ⟨y0, hy0⟩
  obtain ⟨y, hyx, hy⟩ := final _ (famB_of_goodPt hk hA hx)
  exact hmin y hy hyx

end Collatz.Buchi.R3.H4
