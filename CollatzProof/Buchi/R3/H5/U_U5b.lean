/-
Module `U_U5b` of H5. Proves the lemmas of this module without `sorry`.
Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H5.U5b`. Upstream modules: `U_U0`, `U_U1b`, `U_U3`.
Written proof: step 3 (windows in the exact zone), step 4 (windows in the tail for $e = 1$), and the first sentence of step 5 (good $s(p)$).
-/
import CollatzProof.Buchi.R3.H5.U_U0
import CollatzProof.Buchi.R3.H5.U_U1b
import CollatzProof.Buchi.R3.H5.U_U3

set_option autoImplicit false

namespace Collatz.Buchi.R3.H5

open Collatz.Buchi Collatz.Buchi.TopShort

namespace U5b

/-- Choice of the window position `g` ($g_t = \max(P_{\max}, \lceil\log_k\nu\rceil)$ of the written proof, in the form with denominator `D0 * k^g`). -/
lemma choose_g {k : ℕ} (hk : 2 ≤ k) (D0 ν P w L : ℕ) (hD0 : 0 < D0)
    (H1 : 4 * D0 * k ^ (P + w) ≤ ν * k ^ L) (H2 : w + 3 ≤ L) :
    ∃ g, P ≤ g ∧ ν ≤ D0 * k ^ g ∧ 4 * (D0 * k ^ g) * k ^ w ≤ ν * k ^ L := by
  classical
  have hex : ∃ g, P ≤ g ∧ ν ≤ D0 * k ^ g := by
    refine ⟨P + ν, by omega, ?_⟩
    have h1 : ν < k ^ ν := Nat.lt_pow_self (by omega)
    have h2 : k ^ ν ≤ k ^ (P + ν) := Nat.pow_le_pow_right (by omega) (by omega)
    calc ν ≤ 1 * k ^ (P + ν) := by omega
      _ ≤ D0 * k ^ (P + ν) := Nat.mul_le_mul_right _ hD0
  obtain ⟨hPg, hνg⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hPg, hνg, ?_⟩
  rcases Nat.eq_or_lt_of_le hPg with h | h
  · rw [← h]
    calc 4 * (D0 * k ^ P) * k ^ w = 4 * D0 * k ^ (P + w) := by rw [pow_add]; ring
      _ ≤ _ := H1
  · obtain ⟨g', hg'⟩ : ∃ g', Nat.find hex = g' + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin := Nat.find_min hex (show g' < Nat.find hex by omega)
    have hlt : D0 * k ^ g' < ν := by
      by_contra hc; exact hmin ⟨by omega, by omega⟩
    have hk4 : 4 * k ^ (w + 1) ≤ k ^ L := by
      have hk2' : 4 ≤ k ^ 2 := by nlinarith
      calc 4 * k ^ (w + 1) ≤ k ^ 2 * k ^ (w + 1) := Nat.mul_le_mul_right _ hk2'
        _ = k ^ (w + 3) := by rw [← pow_add]; ring_nf
        _ ≤ k ^ L := Nat.pow_le_pow_right (by omega) H2
    rw [hg']
    calc 4 * (D0 * k ^ (g' + 1)) * k ^ w = 4 * k ^ (w + 1) * (D0 * k ^ g') := by ring
      _ ≤ k ^ L * (D0 * k ^ g') := Nat.mul_le_mul_right _ hk4
      _ ≤ k ^ L * ν := Nat.mul_le_mul_left _ hlt.le
      _ = ν * k ^ L := mul_comm _ _

/-- Turn a count in natural numbers into the form with the rational $\varrho = 1 - k^{-\lambda}$. -/
lemma toQ {k : ℕ} (hk : 1 ≤ k) (lam q C L : ℕ)
    (h : C * k ^ (lam * q) ≤ 6 * k ^ L * (k ^ lam - 1) ^ q) :
    (C : ℚ) ≤ 6 * (k : ℚ) ^ L * rhoQ k lam ^ q := by
  have hpos : (0 : ℚ) < (k : ℚ) ^ (lam * q) := by
    have : (0 : ℚ) < k := by exact_mod_cast hk
    positivity
  have hcast : (C : ℚ) * (k : ℚ) ^ (lam * q) ≤ 6 * (k : ℚ) ^ L * ((k ^ lam - 1 : ℕ) : ℚ) ^ q := by
    exact_mod_cast h
  have hK : (0 : ℚ) < (k : ℚ) ^ lam := by
    have : (0 : ℚ) < k := by exact_mod_cast hk
    positivity
  have hrho : rhoQ k lam ^ q = ((k ^ lam - 1 : ℕ) : ℚ) ^ q / (k : ℚ) ^ (lam * q) := by
    unfold rhoQ
    rw [pow_mul, ← div_pow]
    congr 1
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one]
    field_simp
  rw [hrho, mul_div_assoc', le_div_iff₀ hpos]
  exact hcast

lemma pow_cmp {j n : ℕ} (h : j ≤ n) : 3 ^ j * 2 ^ n ≤ 2 ^ j * 3 ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_add]
  have : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by norm_num) d
  calc 3 ^ j * (2 ^ j * 2 ^ d) = 2 ^ j * 3 ^ j * 2 ^ d := by ring
    _ ≤ 2 ^ j * 3 ^ j * 3 ^ d := Nat.mul_le_mul_left _ this
    _ = 2 ^ j * (3 ^ j * 3 ^ d) := by ring

lemma rho_nonneg {k : ℕ} (hk : 1 ≤ k) (lam : ℕ) : 0 ≤ rhoQ k lam := by
  unfold rhoQ
  have : (1 : ℚ) ≤ (k : ℚ) ^ lam := one_le_pow₀ (by exact_mod_cast hk)
  have h2 : 1 / (k : ℚ) ^ lam ≤ 1 := by
    rw [div_le_one (by linarith)]; exact this
  linarith

end U5b

open U5b

/-- **Existence of a good $s$** (steps 3–5 of the written proof). -/
lemma good_s {k e kp : ℕ} (hk2 : 2 ≤ k) (hk : k = 2 ^ e * kp) (he : 1 ≤ e) (hkp : Odd kp)
    {u : List ℕ} (hu : u ≠ []) (hDu : Dig k u) (hcan : Canon u)
    {X a m L Bp t0 t1 p : ℕ} (W : ℕ → ℕ) (b : ℕ → ℕ) (hb : ∀ s, b s < k ^ Bp) (hL : 4 ≤ L)
    (hA : ∀ t, t0 ≤ t → t ≤ t1 → t ≤ e * (a + m) →
      1 ≤ W t ∧ W t + 3 ≤ L ∧ 4 * k ^ (Bp + W t) * 2 ^ t ≤ 3 ^ sig t (X + k ^ a * p))
    (hB : ∀ t, t0 ≤ t → t ≤ t1 → e * (a + m) < t →
      2 ^ t * k ^ (L + Bp + 6) ≤ 3 ^ sig (e * (a + m)) (X + k ^ a * p))
    (hQ4 : 3 ^ t1 ≤ 2 ^ t1 * k ^ (a + m + L + Bp))
    (hsum : 6 * (k : ℚ) ^ Bp *
          (∑ t ∈ (Finset.Icc t0 t1).filter (· ≤ e * (a + m)), rhoQ k u.length ^ (W t / u.length)) +
        6 * (k : ℚ) ^ Bp * ((t1 + 1 : ℕ) : ℚ) ^ 2 * rhoQ k u.length ^ ((L - 3) / u.length) < 1) :
    ∃ s < k ^ L, ∀ t, t0 ≤ t → t ≤ t1 →
      ∃ α β : List ℕ, Nat.digits k (T^[t] (X + k ^ a * (p + k ^ m * (s + k ^ L * b s)))) = α ++ u ++ β ∧
        a + m + L + Bp ≤ α.length := by
  classical
  set lam := u.length with hlam
  set Pm := a + m + L + Bp with hPm
  set τ := e * (a + m) with hτ
  set Y := X + k ^ a * p with hY
  have hkpos : 0 < k := by omega
  set x : ℕ → ℕ := fun s => X + k ^ a * (p + k ^ m * (s + k ^ L * b s)) with hxdef
  have hx : ∀ s, x s = Y + k ^ (a + m) * (s + k ^ L * b s) := by
    intro s; simp only [hxdef, hY]; rw [pow_add]; ring
  have hkam : k ^ (a + m) = 2 ^ τ * kp ^ (a + m) := by rw [hk, mul_pow, ← pow_mul]
  set Good : ℕ → ℕ → Prop := fun t s =>
    ∃ α β : List ℕ, Nat.digits k (T^[t] (x s)) = α ++ u ++ β ∧ Pm ≤ α.length with hGood
  have hwin : ∀ t s g w, Pm ≤ g → HasFactor u (wd k w (T^[t] (x s) / k ^ g % k ^ w)) → Good t s := by
    intro t s g w hg h
    obtain ⟨α, β, h1, h2⟩ := factor_of_window hk2 hu hcan h
    exact ⟨α, β, h1, le_trans hg h2⟩
  set TA := (Finset.Icc t0 t1).filter (· ≤ τ) with hTA
  set TB := (Finset.Icc t0 t1).filter (τ < ·) with hTB
  -- step 3: the exact zone
  have hAb : ∀ t β0 : ℕ, ∃ F : Finset ℕ, t ∈ TA →
      (∀ s, s < k ^ L → b s = β0 → ¬ Good t s → s ∈ F) ∧
      (F.card : ℚ) ≤ 6 * (k : ℚ) ^ L * rhoQ k lam ^ (W t / lam) := by
    intro t β0
    by_cases ht : t ∈ TA
    swap
    · exact ⟨∅, fun h => absurd h ht⟩
    have ht' := ht
    simp only [hTA, Finset.mem_filter, Finset.mem_Icc] at ht'
    obtain ⟨hW1, hW3, hA4⟩ := hA t ht'.1.1 ht'.1.2 ht'.2
    set σ := sig t Y with hσ
    set ν := 3 ^ σ * 2 ^ (τ - t) * kp ^ (a + m) with hν
    have hsplit : 2 ^ τ = 2 ^ t * 2 ^ (τ - t) := by rw [← pow_add, Nat.add_sub_cancel' ht'.2]
    have hν2 : ν * 2 ^ t = 3 ^ σ * k ^ (a + m) := by
      rw [hkam, hν, hsplit]; ring
    have hiter : ∀ U', T^[t] (Y + k ^ (a + m) * U') = T^[t] Y + ν * U' := by
      intro U'
      have e1 : Y + k ^ (a + m) * U' = Y + 2 ^ t * (2 ^ (τ - t) * kp ^ (a + m) * U') := by
        rw [hkam, hsplit]; ring
      rw [e1, iter_add, ← hσ, hν]; ring
    have H1 : 4 * 1 * k ^ (Pm + W t) ≤ ν * k ^ L := by
      have h2t : 0 < 2 ^ t := by positivity
      apply Nat.le_of_mul_le_mul_right _ h2t
      calc 4 * 1 * k ^ (Pm + W t) * 2 ^ t = (4 * k ^ (Bp + W t) * 2 ^ t) * k ^ (a + m + L) := by
            rw [hPm, show a + m + L + Bp + W t = (Bp + W t) + (a + m + L) by ring, pow_add]; ring
        _ ≤ 3 ^ σ * k ^ (a + m + L) := Nat.mul_le_mul_right _ hA4
        _ = ν * k ^ L * 2 ^ t := by
            rw [pow_add, ← mul_assoc, ← hν2]; ring
    obtain ⟨g, hg, hνg, h4g⟩ := choose_g hk2 1 ν Pm (W t) L one_pos H1 hW3
    set V : ℕ → ℕ := fun s => T^[t] Y + ν * (s + k ^ L * β0) with hV
    have hbw := badWindow_count hk2 hu hDu (c := T^[t] Y + ν * k ^ L * β0) (D := 1 * k ^ g)
      (L := L) (w := W t) (g := g) (by positivity) hνg h4g hW1 V (fun _ => 0)
      (fun _ => by positivity) (by intro s _; rw [hV, one_mul]; congr 1; ring)
    refine ⟨_, fun _ => ⟨?_, toQ (by omega) lam (W t / lam) _ L hbw⟩⟩
    intro s hs hbs hng
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hs, fun hf => hng (hwin t s g (W t) hg ?_)⟩
    have hval : T^[t] (x s) = V s := by rw [hx, hiter, hbs]
    rw [hval]; exact hf
  -- step 4: the tail
  have hBb : ∀ t j β0 : ℕ, ∃ F : Finset ℕ, t ∈ TB →
      (∀ s, s < k ^ L → b s = β0 → sig (t - τ) (T^[τ] (x s)) = j → ¬ Good t s → s ∈ F) ∧
      (F.card : ℚ) ≤ 6 * (k : ℚ) ^ L * rhoQ k lam ^ ((L - 3) / lam) := by
    intro t j β0
    by_cases ht : t ∈ TB
    swap
    · exact ⟨∅, fun h => absurd h ht⟩
    have ht' := ht
    simp only [hTB, Finset.mem_filter, Finset.mem_Icc] at ht'
    have hB6 := hB t ht'.1.1 ht'.1.2 ht'.2
    set t' := t - τ with ht'def
    set στ := sig τ Y with hστ
    set ντ := 3 ^ στ * kp ^ (a + m) with hντ
    have hiterτ : ∀ U', T^[τ] (Y + k ^ (a + m) * U') = T^[τ] Y + ντ * U' := by
      intro U'; rw [hkam, mul_assoc, iter_add, ← hστ, hντ]; ring
    set Aτ := T^[τ] Y with hAτ
    set y : ℕ → ℕ := fun s => T^[τ] (x s) with hydef
    have hy : ∀ s, y s = Aτ + ντ * (s + k ^ L * b s) := by
      intro s; rw [hydef]; simp only; rw [hx, hiterτ]
    have htt : ∀ s, T^[t] (x s) = T^[t'] (y s) := by
      intro s; rw [hydef]; simp only
      rw [← Function.iterate_add_apply, ht'def, Nat.sub_add_cancel ht'.2.le]
    set cf : ℕ → ℕ := fun z => 2 ^ t' * T^[t'] z - 3 ^ sig t' z * z with hcfdef
    have hcf : ∀ z, 2 ^ t' * T^[t'] z = 3 ^ sig t' z * z + cf z ∧
        2 ^ sig t' z * cf z + 2 ^ t' * 2 ^ sig t' z ≤ 2 ^ t' * 3 ^ sig t' z := by
      intro z
      obtain ⟨c, h1, h2⟩ := sw_plus t' z
      have : cf z = c := by rw [hcfdef]; simp only; omega
      rw [this]; exact ⟨h1, h2⟩
    set ν := 3 ^ j * ντ with hν
    set c0 := 3 ^ j * (Aτ + ντ * k ^ L * β0) with hc0
    set ee : ℕ → ℕ := fun s => if b s = β0 ∧ sig t' (y s) = j then cf (y s) else 0 with hee
    set V : ℕ → ℕ := fun s => (ν * s + c0 + ee s) / 2 ^ t' with hV
    have hντ_ge : 2 ^ t' * k ^ (Pm + 6) ≤ ντ := by
      have h2 : 0 < 2 ^ τ := by positivity
      apply Nat.le_of_mul_le_mul_right _ h2
      have htsplit : 2 ^ t = 2 ^ t' * 2 ^ τ := by
        rw [← pow_add, ht'def, Nat.sub_add_cancel ht'.2.le]
      calc 2 ^ t' * k ^ (Pm + 6) * 2 ^ τ = (2 ^ t * k ^ (L + Bp + 6)) * k ^ (a + m) := by
            rw [htsplit, hPm, show a + m + L + Bp + 6 = (L + Bp + 6) + (a + m) by ring, pow_add]; ring
        _ ≤ 3 ^ στ * k ^ (a + m) := Nat.mul_le_mul_right _ hB6
        _ = ντ * 2 ^ τ := by rw [hkam, hντ]; ring
    have H1 : 4 * 2 ^ t' * k ^ (Pm + (L - 3)) ≤ ν * k ^ L := by
      have h3 : ντ ≤ ν := by rw [hν]; exact Nat.le_mul_of_pos_left _ (by positivity)
      have hk9 : 4 ≤ k ^ 9 := by
        calc 4 ≤ 2 ^ 9 := by norm_num
          _ ≤ k ^ 9 := Nat.pow_le_pow_left hk2 9
      have hexp : 9 + (Pm + (L - 3)) = Pm + 6 + L := by omega
      calc 4 * 2 ^ t' * k ^ (Pm + (L - 3)) ≤ k ^ 9 * 2 ^ t' * k ^ (Pm + (L - 3)) := by
            gcongr
        _ = 2 ^ t' * k ^ (9 + (Pm + (L - 3))) := by rw [pow_add]; ring
        _ = 2 ^ t' * k ^ (Pm + 6) * k ^ L := by rw [hexp, pow_add]; ring
        _ ≤ ντ * k ^ L := Nat.mul_le_mul_right _ hντ_ge
        _ ≤ ν * k ^ L := Nat.mul_le_mul_right _ h3
    obtain ⟨g, hg, hνg, h4g⟩ := choose_g hk2 (2 ^ t') ν Pm (L - 3) L (by positivity) H1 (by omega)
    have heelt : ∀ s, ee s < 2 ^ t' * k ^ g := by
      intro s
      rw [hee]; simp only
      split_ifs with hc
      · obtain ⟨_, h2⟩ := hcf (y s)
        rw [hc.2] at h2
        have hj : j ≤ t1 := by
          rw [← hc.2]; exact (sig_le _ _).trans (by omega)
        have hlt : 2 ^ j * cf (y s) < 2 ^ t' * 3 ^ j := by
          have : 0 < 2 ^ t' * 2 ^ j := by positivity
          omega
        have hpc := pow_cmp hj
        have hcfl : cf (y s) < 2 ^ t' * k ^ Pm := by
          have hpos : 0 < 2 ^ j * 2 ^ t1 := by positivity
          apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ j * 2 ^ t1)
          calc cf (y s) * (2 ^ j * 2 ^ t1) = (2 ^ j * cf (y s)) * 2 ^ t1 := by ring
            _ < (2 ^ t' * 3 ^ j) * 2 ^ t1 := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
            _ = 2 ^ t' * (3 ^ j * 2 ^ t1) := by ring
            _ ≤ 2 ^ t' * (2 ^ j * 3 ^ t1) := Nat.mul_le_mul_left _ hpc
            _ ≤ 2 ^ t' * (2 ^ j * (2 ^ t1 * k ^ Pm)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ4)
            _ = 2 ^ t' * k ^ Pm * (2 ^ j * 2 ^ t1) := by ring
        exact lt_of_lt_of_le hcfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hkpos hg))
      · positivity
    have hbw := badWindow_count hk2 hu hDu (c := c0) (D := 2 ^ t' * k ^ g) (L := L) (w := L - 3)
      (g := g) (by positivity) hνg h4g (by omega) V ee heelt
      (by intro s _; rw [hV]; simp only; rw [Nat.div_div_eq_div_mul])
    refine ⟨_, fun _ => ⟨?_, toQ (by omega) lam ((L - 3) / lam) _ L hbw⟩⟩
    intro s hs hbs hsj hng
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hs, fun hf => hng (hwin t s g (L - 3) hg ?_)⟩
    have hval : T^[t] (x s) = V s := by
      have hsj' : sig t' (y s) = j := hsj
      have h1 := (hcf (y s)).1
      rw [hsj'] at h1
      have hees : ee s = cf (y s) := by rw [hee]; simp only [hbs, hsj', and_self, ↓reduceIte]
      rw [hV]; simp only
      rw [hees, htt]
      have : ν * s + c0 + cf (y s) = 2 ^ t' * T^[t'] (y s) := by
        rw [h1, hν, hc0, show 3 ^ j * y s = 3 ^ j * (Aτ + ντ * (s + k ^ L * β0)) by rw [hy s, hbs]]
        ring
      rw [this, Nat.mul_div_cancel_left _ (by positivity)]
    rw [hval]; exact hf
  -- step 5: counting
  choose FA hFA using hAb
  choose FB hFB using hBb
  suffices hex : ∃ s < k ^ L, ∀ t, t0 ≤ t → t ≤ t1 → Good t s by
    obtain ⟨s, hs, h⟩ := hex
    exact ⟨s, hs, h⟩
  by_contra hno
  set IA := TA ×ˢ Finset.range (k ^ Bp) with hIA
  set IB := (TB ×ˢ Finset.range (t1 + 1)) ×ˢ Finset.range (k ^ Bp) with hIB
  have hcov : Finset.range (k ^ L) ⊆
      IA.biUnion (fun q => FA q.1 q.2) ∪ IB.biUnion (fun q => FB q.1.1 q.1.2 q.2) := by
    intro s hs
    rw [Finset.mem_range] at hs
    have hns : ¬ ∀ t, t0 ≤ t → t ≤ t1 → Good t s := fun h => hno ⟨s, hs, h⟩
    simp only [not_forall] at hns
    obtain ⟨t, ht0, ht1, hng⟩ := hns
    rcases le_or_gt t τ with h | h
    · have htA : t ∈ TA := by
        rw [hTA, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨ht0, ht1⟩, h⟩
      apply Finset.mem_union_left
      rw [Finset.mem_biUnion]
      refine ⟨(t, b s), ?_, (hFA t (b s) htA).1 s hs rfl hng⟩
      rw [hIA, Finset.mem_product, Finset.mem_range]; exact ⟨htA, hb s⟩
    · have htB : t ∈ TB := by
        rw [hTB, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨ht0, ht1⟩, h⟩
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨((t, sig (t - τ) (T^[τ] (x s))), b s), ?_,
        (hFB t _ (b s) htB).1 s hs rfl rfl hng⟩
      rw [hIB, Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨htB, ?_⟩, hb s⟩
      show sig (t - τ) (T^[τ] (x s)) < t1 + 1
      have := sig_le (t - τ) (T^[τ] (x s))
      omega
  have hcard : k ^ L ≤ ∑ q ∈ IA, (FA q.1 q.2).card + ∑ q ∈ IB, (FB q.1.1 q.1.2 q.2).card := by
    have := Finset.card_le_card hcov
    rw [Finset.card_range] at this
    exact this.trans ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
  have hρ0 := rho_nonneg (k := k) (by omega) lam
  have hkL : (0 : ℚ) < (k : ℚ) ^ L := by
    have : (0 : ℚ) < k := by exact_mod_cast hkpos
    positivity
  have hsA : (∑ q ∈ IA, ((FA q.1 q.2).card : ℚ)) ≤
      (k : ℚ) ^ L * (6 * (k : ℚ) ^ Bp * ∑ t ∈ TA, rhoQ k lam ^ (W t / lam)) := by
    calc (∑ q ∈ IA, ((FA q.1 q.2).card : ℚ))
        ≤ ∑ q ∈ IA, 6 * (k : ℚ) ^ L * rhoQ k lam ^ (W q.1 / lam) := by
          apply Finset.sum_le_sum
          intro q hq
          rw [hIA, Finset.mem_product] at hq
          exact (hFA q.1 q.2 hq.1).2
      _ = (k : ℚ) ^ L * (6 * (k : ℚ) ^ Bp * ∑ t ∈ TA, rhoQ k lam ^ (W t / lam)) := by
          rw [hIA, Finset.sum_product]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          push_cast; ring
  have hTBc : (TB.card : ℚ) ≤ ((t1 + 1 : ℕ) : ℚ) := by
    have : TB.card ≤ t1 + 1 := by
      calc TB.card ≤ (Finset.Icc t0 t1).card := Finset.card_filter_le _ _
        _ = t1 + 1 - t0 := Nat.card_Icc t0 t1
        _ ≤ t1 + 1 := Nat.sub_le _ _
    exact_mod_cast this
  have hsB : (∑ q ∈ IB, ((FB q.1.1 q.1.2 q.2).card : ℚ)) ≤
      (k : ℚ) ^ L * (6 * (k : ℚ) ^ Bp * ((t1 + 1 : ℕ) : ℚ) ^ 2 * rhoQ k lam ^ ((L - 3) / lam)) := by
    calc (∑ q ∈ IB, ((FB q.1.1 q.1.2 q.2).card : ℚ))
        ≤ ∑ q ∈ IB, 6 * (k : ℚ) ^ L * rhoQ k lam ^ ((L - 3) / lam) := by
          apply Finset.sum_le_sum
          intro q hq
          rw [hIB, Finset.mem_product, Finset.mem_product] at hq
          exact (hFB q.1.1 q.1.2 q.2 hq.1.1).2
      _ = (IB.card : ℚ) * (6 * (k : ℚ) ^ L * rhoQ k lam ^ ((L - 3) / lam)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (TB.card : ℚ) * ((t1 + 1 : ℕ) : ℚ) * (k : ℚ) ^ Bp *
            (6 * (k : ℚ) ^ L * rhoQ k lam ^ ((L - 3) / lam)) := by
          rw [hIB, Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
          push_cast; ring
      _ ≤ ((t1 + 1 : ℕ) : ℚ) * ((t1 + 1 : ℕ) : ℚ) * (k : ℚ) ^ Bp *
            (6 * (k : ℚ) ^ L * rhoQ k lam ^ ((L - 3) / lam)) := by
          have h0 : (0 : ℚ) ≤ ((t1 + 1 : ℕ) : ℚ) * (k : ℚ) ^ Bp *
              (6 * (k : ℚ) ^ L * rhoQ k lam ^ ((L - 3) / lam)) := by positivity
          nlinarith
      _ = (k : ℚ) ^ L * (6 * (k : ℚ) ^ Bp * ((t1 + 1 : ℕ) : ℚ) ^ 2 * rhoQ k lam ^ ((L - 3) / lam)) := by
          ring
  have hQ : ((k ^ L : ℕ) : ℚ) ≤
      ∑ q ∈ IA, ((FA q.1 q.2).card : ℚ) + ∑ q ∈ IB, ((FB q.1.1 q.1.2 q.2).card : ℚ) := by
    exact_mod_cast hcard
  have hlt : (k : ℚ) ^ L *
      (6 * (k : ℚ) ^ Bp * (∑ t ∈ TA, rhoQ k lam ^ (W t / lam)) +
        6 * (k : ℚ) ^ Bp * ((t1 + 1 : ℕ) : ℚ) ^ 2 * rhoQ k lam ^ ((L - 3) / lam)) < (k : ℚ) ^ L * 1 :=
    mul_lt_mul_of_pos_left hsum hkL
  push_cast at hQ
  nlinarith

end Collatz.Buchi.R3.H5
