/-
Lean proof for even bases that are not powers of 2 (`autoWF_even`), and the corollary `autoWF_all` covering every base.
Written with AI assistance and checked by the Lean kernel.

If `k ≥ 2` is even and not a power of 2 (`k = 2^a k'`, `a ≥ 1`, `k' ≥ 3` odd), there is no transitive well-founded relation `R`
that is automatic in base `k` (its pair words are recognized by a finite automaton in the sense of `RelRecognizedBy`)
such that `R (T n) n` for all `n > 2`.

Ideas of the proof:
* As for odd bases (`autoWF_odd`): let `G := {x | ↓x is infinite}`; if `G = ∅`, apply `lemmaB_order`; otherwise pump
  only inside the down-set of a minimal element `x0` of `G`. The fact needed about rational points with odd denominator (bounded upward drift on every
  window forces an eventually periodic orbit) is `no_bounded_upward_drift`.
* The pumping scheme used for odd bases carries over to even bases that are not powers of 2.
* Even if the limit cycle is `{0}`, the ratio `u = k'^(pd') 3^δ'` of the update family is at least 3,
  so the contradiction already appears at the first stage.

Structure:
1. If `G = ∅`, apply `lemmaB_order` (as in `autoWF_odd` of `AutoWFOdd.lean`).
2. Let `x0` be a minimal element of `G`; pump on the side where `x0` is padded with zeros to obtain a family `f (t+1) = f t + β k^(p t)`
   (`pump_pad_val`, `AutoWFOdd.lean`). The points of the family have finite down-sets, so the excursions of their orbits are at most `k^c k`.
3. With `b = k^p - 1` (odd), `b f (t+1) = A + 2^(h t) (β₀ w^t)` (`h = a p`, `w = k'^p ≥ 3` odd).
4. Family lemma `family_even` (a modified copy of `family_bound` in `AutoWF2e.lean`): the climb is bounded on every window,
   so by the drift theorem (`Drift2.no_bounded_upward_drift`) the orbit of `A / b` is eventually periodic. At the points of the period
   the update family is `b z_r = γ + β₁ u^r` with `u = 3^(h δ) w^d ≥ 3` odd (`δ = 0` is allowed). The family with even indices covers
   a 2-adic ball (`cover`), which yields a point with a long climb, contradicting the excursion bound.

Parts adapted from existing files:
* The proof of `family_even` is a copy of `family_bound` in `AutoWF2e.lean`. The changes: the coefficient of the family is `β₀ w^t`
  (`g = 0`), the ratio of the update family is `u = 3^(h δ) w^d`, and the branch for a period without odd steps (`δ = 0`) is
  removed (since `w ≥ 3`, always `u ≥ 3`).
* The first part of `autoWF_even` (the case split on `G`, the minimal element, an element of the down-set with many digits, `pump_pad_val`) is a copy of
  `autoWF_odd` in `AutoWFOdd.lean`.
-/
import CollatzProof.Buchi.AutoWF2e

namespace Collatz.Buchi
namespace AutoWFEven

open AutoWF AutoWF2e

/-- **Family lemma (even base)** (Lemma 5.14): let `b` be odd, and let `b f t = a + 2^(h t) (β₀ w^t)` (`h ≥ 1`, `β₀ > 0`, `w ≥ 3` odd) with `f t ≥ 2^(h t)` be a family.
It cannot happen that all points `T^J (f t)` reached while the orbit stays above 2 have excursion at most `C`. -/
theorem family_even (C b : ℕ) (hbodd : b % 2 = 1) (a : ℤ) (β₀ w : ℕ) (hβ : 0 < β₀)
    (hw3 : 3 ≤ w) (hwodd : w % 2 = 1)
    (h : ℕ) (hh : 1 ≤ h) (f : ℕ → ℕ)
    (hfam : ∀ t, (b : ℤ) * (f t : ℤ) = a + 2 ^ (h * t) * ((β₀ : ℤ) * (w : ℤ) ^ t))
    (hlow : ∀ t, 2 ^ (h * t) ≤ f t)
    (hB : ∀ t J, (∀ m < J, 2 < T^[m] (f t)) →
      ∀ i, T^[i] (T^[J] (f t)) ≤ C * (T^[J] (f t) + 1)) : False := by
  have hbz : (b : ℤ) % 2 = 1 := by omega
  have hbpos : (0 : ℤ) < b := by omega
  -- lower bound on the orbit
  have horb : ∀ t m, m ≤ h * t → 2 ^ (h * t - m) ≤ T^[m] (f t) := by
    intro t m hm
    have h1 := le_two_pow_T_iter m (f t)
    have h2 := hlow t
    have h3 : 2 ^ (h * t) = 2 ^ m * 2 ^ (h * t - m) := by
      rw [← pow_add]; congr 1; omega
    rw [h3] at h2
    exact Nat.le_of_mul_le_mul_left (le_trans h2 h1) (by positivity)
  -- parity agreement
  have hqa : ∀ t m, m ≤ h * t → Drift2.q (f t : ℤ) 1 m = Drift2.q a b m := by
    intro t m hm
    rw [← Drift2.q_mul (b : ℤ) hbz (f t) m, hfam t]
    exact Drift2.q_agree (b : ℤ) hbz a ((β₀ : ℤ) * (w : ℤ) ^ t) (h * t) m hm
  -- the climb is bounded on every window
  have hdrift : ∀ i j, i ≤ j → 3 ^ (Drift2.q a b j - Drift2.q a b i) ≤ (2 * C) * 2 ^ (j - i) := by
    intro i j hij
    have hEt : j + 2 ≤ h * (j + 2) := by nlinarith
    have hgt : ∀ m < i, 2 < T^[m] (f (j + 2)) := by
      intro m hm
      have h1 := horb (j + 2) m (by omega)
      have h4 : 2 ^ 2 ≤ 2 ^ (h * (j + 2) - m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hz4 : 4 ≤ T^[i] (f (j + 2)) := by
      have h1 := horb (j + 2) i (by omega)
      have h4 : 2 ^ 2 ≤ 2 ^ (h * (j + 2) - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hbd := hB (j + 2) i hgt (j - i)
    have hqz : Drift2.q ((T^[i] (f (j + 2)) : ℕ) : ℤ) 1 (j - i) = Drift2.q a b j - Drift2.q a b i := by
      have h1 := Drift2.q_add (f (j + 2) : ℤ) 1 i (j - i)
      rw [Drift2.num_nat, show i + (j - i) = j by omega, hqa (j + 2) j (by omega),
        hqa (j + 2) i (by omega)] at h1
      omega
    obtain ⟨z, hz⟩ : ∃ z, T^[i] (f (j + 2)) = z := ⟨_, rfl⟩
    rw [hz] at hqz hbd hz4
    have hid := Drift2.identity (z : ℤ) 1 (by norm_num) (j - i)
    rw [Drift2.num_nat, hqz] at hid
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Drift2.q a b j - Drift2.q a b i = Δ := ⟨_, rfl⟩
    rw [hΔ] at hid ⊢
    have hge : 3 ^ Δ * z ≤ 2 ^ (j - i) * T^[j - i] z := by
      have h0 : (0:ℤ) ≤ 1 * (Drift2.S (z:ℤ) 1 (j - i) : ℤ) := by positivity
      have : ((3 ^ Δ * z : ℕ) : ℤ) ≤ ((2 ^ (j - i) * T^[j - i] z : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have h1 : 3 ^ Δ * z ≤ 2 ^ (j - i) * (C * (z + 1)) := le_trans hge (Nat.mul_le_mul_left _ hbd)
    have h2 : 2 ^ (j - i) * (C * (z + 1)) ≤ (2 * C) * 2 ^ (j - i) * z := by
      calc 2 ^ (j - i) * (C * (z + 1)) ≤ 2 ^ (j - i) * (C * (2 * z)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = (2 * C) * 2 ^ (j - i) * z := by ring
    exact Nat.le_of_mul_le_mul_right (le_trans h1 h2) (by omega)
  -- drift theorem: eventually periodic
  obtain ⟨s, t', hst, heq⟩ : ∃ s t', s < t' ∧ Drift2.num a b s = Drift2.num a b t' := by
    by_contra hcon
    exact Drift2.no_bounded_upward_drift a b hbz hbpos (2 * C) (fun i t hit => hdrift i t hit)
      (fun s t hst heq => hcon ⟨s, t, hst, heq⟩)
  obtain ⟨d, rfl⟩ : ∃ d, t' = s + d := ⟨t' - s, by omega⟩
  have hd : 1 ≤ d := by omega
  obtain ⟨γ, hγ⟩ : ∃ γ, Drift2.num a b s = γ := ⟨_, rfl⟩
  have hγd : Drift2.num γ b d = γ := by rw [← hγ, ← Drift2.num_add]; exact heq.symm
  obtain ⟨δ, hδ⟩ : ∃ δ, Drift2.q γ b d = δ := ⟨_, rfl⟩
  have hper : ∀ m, Drift2.num a b (s + d * m) = γ ∧
      Drift2.q a b (s + d * m) = Drift2.q a b s + m * δ := by
    intro m
    induction m with
    | zero => simpa using hγ
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rw [show s + d * (m + 1) = (s + d * m) + d by ring, Drift2.num_add, ih1, hγd,
        Drift2.q_add, ih2, ih1, hδ]
      exact ⟨rfl, by ring⟩
  -- the update family (even if the period has no odd step, the ratio is at least 3 since w ≥ 3)
  have hhs : s + 1 ≤ h * (s + 1) := by nlinarith
  obtain ⟨L0, hL0⟩ : ∃ L0, h * (s + 1) - s = L0 := ⟨_, rfl⟩
  have hL01 : 1 ≤ L0 := by omega
  have hEJ : ∀ r, h * (s + 1 + d * r) = (s + d * (h * r)) + L0 := by
    intro r
    have : h * (s + 1 + d * r) = h * (s + 1) + d * (h * r) := by ring
    omega
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ → ℕ, ∀ r, z r = T^[s + d * (h * r)] (f (s + 1 + d * r)) :=
    ⟨_, fun r => rfl⟩
  have hzB : ∀ r i, T^[i] (z r) ≤ C * (z r + 1) := by
    intro r
    rw [hzdef]
    apply hB
    intro m hm
    have h1 := horb (s + 1 + d * r) m (by rw [hEJ]; omega)
    have h4 : 2 ^ 2 ≤ 2 ^ (h * (s + 1 + d * r) - m) :=
      Nat.pow_le_pow_right (by norm_num) (by rw [hEJ]; omega)
    omega
  obtain ⟨u, hu⟩ : ∃ u, 3 ^ (h * δ) * w ^ d = u := ⟨_, rfl⟩
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁, 3 ^ Drift2.q a b s * 2 ^ L0 * β₀ * w ^ (s + 1) = β₁ := ⟨_, rfl⟩
  have hzval : ∀ r, (b : ℤ) * (z r : ℤ) = γ + (β₁ : ℤ) * (u : ℤ) ^ r := by
    intro r
    have h1 := Drift2.num_mul (b : ℤ) hbz (f (s + 1 + d * r)) (s + d * (h * r))
    rw [hfam, hEJ r, pow_add, mul_assoc, Drift2.shadow (b : ℤ) hbz] at h1
    obtain ⟨hp1, hp2⟩ := hper (h * r)
    rw [hp1, hp2] at h1
    rw [hzdef, ← h1, ← hβ₁, ← hu]
    push_cast
    ring
  have hu3 : 3 ≤ u := by
    rw [← hu]
    have h1 : 1 ≤ 3 ^ (h * δ) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : w ≤ w ^ d := Nat.le_self_pow (by omega) w
    nlinarith
  have huodd : u % 2 = 1 := by
    rw [← hu, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod w, hwodd]; norm_num
  obtain ⟨v1, hv1⟩ : ∃ v1, u ^ 2 = v1 + 1 :=
    ⟨u ^ 2 - 1, by have : 1 ≤ u ^ 2 := Nat.one_le_pow _ _ (by omega); omega⟩
  have hv4 : (v1 + 1) % 4 = 1 := by
    obtain ⟨j, hj⟩ : ∃ j, u = 2 * j + 1 := ⟨u / 2, by omega⟩
    have : (2 * j + 1) ^ 2 = 4 * (j * j + j) + 1 := by ring
    rw [← hv1, hj, this]; omega
  have hv1pos : 8 ≤ v1 := by nlinarith
  have hzeven : ∀ r', b * z (2 * r') = b * z 0 + (β₁ * v1) * gs (v1 + 1) r' := by
    intro r'
    have h1 := hzval (2 * r')
    have h0 := hzval 0
    have hg := pow_eq_one_add_gs v1 r'
    have hv1z : ((u : ℤ) ^ 2) = (v1 : ℤ) + 1 := by exact_mod_cast hv1
    have hgz : ((v1 : ℤ) + 1) ^ r' = 1 + (v1 : ℤ) * (gs (v1 + 1) r' : ℤ) := by exact_mod_cast hg
    have : ((b * z (2 * r') : ℕ) : ℤ) = ((b * z 0 + (β₁ * v1) * gs (v1 + 1) r' : ℕ) : ℤ) := by
      push_cast
      rw [h1, h0, pow_mul, hv1z, hgz]
      ring
    exact_mod_cast this
  have hβ₁pos : 0 < β₁ := by
    rw [← hβ₁]
    have : 0 < w := by omega
    positivity
  have hW0 : β₁ * v1 ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  obtain ⟨ρ, W', hW'odd, hWeq⟩ := Nat.exists_eq_two_pow_mul_odd hW0
  have hW'1 : W' % 2 = 1 := Nat.odd_iff.mp hW'odd
  obtain ⟨e', he'⟩ := T_iter_add ρ (z 0)
  obtain ⟨K, -, hKbig⟩ := exists_three_pow_gt (C * 2 ^ ρ)
  have ha : (3 ^ e' * W') % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, hW'1]; simp
  obtain ⟨r', -, Q', hQ'⟩ := cover (v1 + 1) hv4 (3 ^ e' * W') (b * (T^[ρ] (z 0) + 1)) ha K 0
  have hzzB := hzB (2 * r')
  have hev := hzeven r'
  rw [hWeq] at hev
  obtain ⟨G, hG⟩ : ∃ G, gs (v1 + 1) r' = G := ⟨_, rfl⟩
  rw [hG] at hev hQ'
  obtain ⟨zz, hzz⟩ : ∃ zz, z (2 * r') = zz := ⟨_, rfl⟩
  rw [hzz] at hev hzzB
  have hge : z 0 ≤ zz := by
    by_contra hlt
    push Not at hlt
    have : b * zz < b * z 0 := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    omega
  have hcop2 : ∀ n, Nat.Coprime (2 ^ n) b := fun n =>
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  have hsub : b * (zz - z 0) = 2 ^ ρ * (W' * G) := by
    have h1 : b * (zz - z 0) + b * z 0 = b * zz := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hge]
    rw [show 2 ^ ρ * (W' * G) = 2 ^ ρ * W' * G by ring]
    omega
  obtain ⟨M, hM⟩ : 2 ^ ρ ∣ zz - z 0 :=
    (hcop2 ρ).dvd_of_dvd_mul_left ⟨W' * G, hsub⟩
  have hzzeq : zz = z 0 + 2 ^ ρ * M := by omega
  have hbM : b * M = W' * G := by
    rw [hM] at hsub
    have : 2 ^ ρ * (b * M) = 2 ^ ρ * (W' * G) := by rw [← hsub]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hTρ : T^[ρ] zz = T^[ρ] (z 0) + 3 ^ e' * M := by rw [hzzeq, he']
  have hdvd2 : 2 ^ K ∣ b * (T^[ρ] zz + 1) := by
    refine ⟨Q', ?_⟩
    rw [hTρ, ← hQ']
    calc b * (T^[ρ] (z 0) + 3 ^ e' * M + 1) = 3 ^ e' * (b * M) + b * (T^[ρ] (z 0) + 1) := by ring
      _ = 3 ^ e' * W' * G + b * (T^[ρ] (z 0) + 1) := by rw [hbM]; ring
  obtain ⟨Q, hQ⟩ := (hcop2 K).dvd_of_dvd_mul_left hdvd2
  have hQ1 : 1 ≤ Q := by
    rcases Nat.eq_zero_or_pos Q with h0 | h0
    · rw [h0] at hQ; simp at hQ
    · exact h0
  have hTρ' : T^[ρ] zz = 2 ^ K * Q - 1 := by omega
  have hTK : T^[K + ρ] zz = 3 ^ K * Q - 1 := by
    rw [Function.iterate_add_apply, hTρ', T_iter_mersenne_mul K Q hQ1 K le_rfl]
    simp
  have hzle := le_two_pow_T_iter ρ zz
  have hz1 : zz + 1 ≤ 2 ^ ρ * (2 ^ K * Q) := by
    have h1 : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
    calc zz + 1 ≤ 2 ^ ρ * T^[ρ] zz + 2 ^ ρ := by omega
      _ = 2 ^ ρ * (T^[ρ] zz + 1) := by ring
      _ = 2 ^ ρ * (2 ^ K * Q) := by rw [hQ]
  have hbd := hzzB (K + ρ)
  rw [hTK] at hbd
  have hb1 : C * (zz + 1) ≤ C * 2 ^ ρ * 2 ^ K * Q := by
    calc C * (zz + 1) ≤ C * (2 ^ ρ * (2 ^ K * Q)) := Nat.mul_le_mul_left _ hz1
      _ = C * 2 ^ ρ * 2 ^ K * Q := by ring
  have hb2 : C * 2 ^ ρ * 2 ^ K * Q < (3 ^ K - 1) * Q :=
    Nat.mul_lt_mul_of_pos_right hKbig (by omega)
  have hb3 : (3 ^ K - 1) * Q = 3 ^ K * Q - Q := by rw [Nat.sub_mul, one_mul]
  omega

/-- A point with a finite down-set has excursion at most `k^c k` (`c` is the number of states). Once the orbit drops to 2 or below, it stays in `{0, 1, 2}`. -/
lemma exc_of_fin {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    {z : ℕ} (hfin : {y | R y z}.Finite) :
    ∀ i, T^[i] z ≤ (k ^ Fintype.card τ * k) * (z + 1) := by
  have hC2 : 2 ≤ k ^ Fintype.card τ * k := by
    have : 1 ≤ k ^ Fintype.card τ := Nat.one_le_pow _ _ (by omega)
    nlinarith
  intro i
  by_cases hsmall : T^[i] z ≤ 2
  · have : 2 ≤ (k ^ Fintype.card τ * k) * (z + 1) := by nlinarith
    omega
  · push Not at hsmall
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simp only [Function.iterate_zero, id_eq]
      nlinarith
    · have hJ : ∀ m, m < i → 2 < T^[m] z := by
        intro m hm
        by_contra hle
        push Not at hle
        have := iter_small (T^[m] z) hle (i - m)
        rw [← Function.iterate_add_apply, show i - m + m = i by omega] at this
        omega
      have hrel := rel_iter_chain htrans hdesc z i hJ i hpos le_rfl
      have hval := lt_of_len_le hk (len_le_of_rel_fin hk hN hfin hrel)
      have : k ^ Fintype.card τ * (k * z + 1) ≤ (k ^ Fintype.card τ * k) * (z + 1) := by
        have : k * z + 1 ≤ k * (z + 1) := by nlinarith
        calc k ^ Fintype.card τ * (k * z + 1) ≤ k ^ Fintype.card τ * (k * (z + 1)) :=
              Nat.mul_le_mul_left _ this
          _ = (k ^ Fintype.card τ * k) * (z + 1) := by ring
      omega

end AutoWFEven

open AutoWF AutoWF2e AutoWFEven in
/-- **Theorem 5.15 (even bases that are not powers of 2)**: if `k ≥ 2` is even and not a power of 2, there is no transitive well-founded relation `R`, automatic in base `k`,
such that `R (T n) n` for all `n > 2`. -/
theorem autoWF_even {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (hev : k % 2 = 0)
    (hnp : ¬ ∃ e, k = 2 ^ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n := by
  intro hdesc
  by_cases hG : ∀ x, {y | R y x}.Finite
  · -- all down-sets finite: the order form, Theorem 3.7 (Φ = id)
    exact lemmaB_order hk (id_graphRecognized hk) hN
      (fun x hx => @WellFounded.asymmetric _ _ hwf x x hx hx) htrans hG
      (fun n hn => hdesc n hn)
  · -- an R-minimal element among those with an infinite down-set
    push Not at hG
    obtain ⟨x0, hx0G, hmin⟩ := hwf.has_min {x | ¬ {y | R y x}.Finite} hG
    have hbelow : ∀ y, R y x0 → {w | R w y}.Finite := by
      intro y hy
      by_contra h
      exact hmin y h hy
    have hinf : {y | R y x0}.Infinite := hx0G
    -- an element of the down-set with many digits
    obtain ⟨y, hy, hybig⟩ :=
      hinf.exists_gt (k ^ ((Nat.digits k x0).length + Fintype.card τ))
    have hylen : (Nat.digits k x0).length + Fintype.card τ < (Nat.digits k y).length := by
      by_contra h
      push Not at h
      have h1 := Nat.lt_base_pow_length_digits (b := k) (m := y) (by omega)
      have h2 := Nat.pow_le_pow_right (n := k) (by omega) h
      omega
    -- pumping with the value formula
    obtain ⟨f, β, p, hβ, hp, hf, hrec⟩ := pump_pad_val hk N ((hN y x0).mpr hy) hylen
    have hfR : ∀ t, R (f t) x0 := fun t => (hN (f t) x0).mp (hf t)
    set c := Fintype.card τ with hc
    -- the points of the family (and the points of their orbits staying above 2) have excursion at most k^c k
    have hB : ∀ t J, (∀ m < J, 2 < T^[m] (f (t + 1))) →
        ∀ i, T^[i] (T^[J] (f (t + 1))) ≤ (k ^ c * k) * (T^[J] (f (t + 1)) + 1) := by
      intro t J hJ
      have hfin0 := hbelow _ (hfR (t + 1))
      apply exc_of_fin hk hN htrans hdesc
      rcases Nat.eq_zero_or_pos J with h0 | hpos
      · subst h0; exact hfin0
      · have hrel := rel_iter_chain htrans hdesc (f (t + 1)) J hJ J hpos le_rfl
        apply hfin0.subset
        intro w hw
        exact htrans _ _ _ hw hrel
    -- decomposition of the base: k = 2^a k'
    obtain ⟨ea, k', hk'odd, hkeq⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
    have hk'1 : k' % 2 = 1 := Nat.odd_iff.mp hk'odd
    have hea : 1 ≤ ea := by
      by_contra h0
      have : ea = 0 := by omega
      rw [this, pow_zero, one_mul] at hkeq
      omega
    have hk'3 : 3 ≤ k' := by
      by_contra hlt
      have : k' = 1 := by omega
      exact hnp ⟨ea, by rw [hkeq, this, mul_one]⟩
    -- b = k^p - 1 is odd
    have hkp2 : 2 ≤ k ^ p := by
      calc 2 ≤ k := hk
        _ = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ p := Nat.pow_le_pow_right (by omega) hp
    have hkpev : k ^ p % 2 = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
      rw [hj, pow_succ, Nat.mul_mod, hev]; simp
    obtain ⟨b, hb⟩ : ∃ b, k ^ p - 1 = b := ⟨_, rfl⟩
    have hbodd : b % 2 = 1 := by omega
    have hbz : (b : ℤ) = (k : ℤ) ^ p - 1 := by
      rw [← hb]; push_cast [show 1 ≤ k ^ p by omega]; ring
    -- linear formula for the values: b f t = b f 0 + β (k^(p t) - 1)
    have hlin : ∀ t, (b : ℤ) * (f t : ℤ) = b * f 0 + β * ((k : ℤ) ^ (p * t) - 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [hrec]
        push_cast
        rw [mul_add, ih, hbz, show p * (t + 1) = p * t + p by ring, pow_add]
        ring
    set h := ea * p with hh
    have hh1 : 1 ≤ h := Nat.mul_pos hea hp
    set w := k' ^ p with hw
    have hw3 : 3 ≤ w := by
      calc 3 ≤ k' := hk'3
        _ = k' ^ 1 := (pow_one k').symm
        _ ≤ k' ^ p := Nat.pow_le_pow_right (by omega) hp
    have hwodd : w % 2 = 1 := by rw [hw, Nat.pow_mod, hk'1]; simp
    have hkpow : ∀ n, (k : ℤ) ^ (p * n) = 2 ^ (h * n) * (w : ℤ) ^ n := by
      intro n
      rw [hkeq, hh, hw]
      push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]
    have hfam : ∀ t, (b : ℤ) * (f (t + 1) : ℤ) =
        ((b : ℤ) * f 0 - β) + 2 ^ (h * t) * (((β * 2 ^ h * w : ℕ) : ℤ) * (w : ℤ) ^ t) := by
      intro t
      rw [hlin, hkpow]
      push_cast
      rw [show h * (t + 1) = h * t + h by ring, pow_add, pow_succ]
      ring
    have hlow : ∀ t, 2 ^ (h * t) ≤ f (t + 1) := by
      intro t
      rw [hrec]
      have h1 : k ^ (p * t) = 2 ^ (h * t) * w ^ t := by
        have := hkpow t
        exact_mod_cast this
      have h2 : 1 ≤ w ^ t := Nat.one_le_pow _ _ (by omega)
      have h3 : 2 ^ (h * t) ≤ k ^ (p * t) := by rw [h1]; exact Nat.le_mul_of_pos_right _ h2
      have h4 : k ^ (p * t) ≤ β * k ^ (p * t) := Nat.le_mul_of_pos_left _ hβ
      omega
    exact family_even (k ^ c * k) b hbodd ((b : ℤ) * f 0 - β) (β * 2 ^ h * w) w
      (by positivity) hw3 hwodd h hh1 (fun t => f (t + 1)) hfam hlow hB

/-- **Theorem A = Theorem 5.16 (every base)**: for every base `k ≥ 2`, there is no transitive well-founded relation `R`, automatic in base `k`, such that
`R (T n) n` for all `n > 2` (the combination of `autoWF_even` and `autoWF_odd_or_pow2`). -/
theorem autoWF_all {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n := by
  by_cases hodd : k % 2 = 1
  · exact autoWF_odd_or_pow2 (Or.inl ⟨by omega, hodd⟩) hN htrans hwf
  · by_cases hp : ∃ e, k = 2 ^ e
    · obtain ⟨e, rfl⟩ := hp
      have he : 1 ≤ e := by
        by_contra h0
        have : e = 0 := by omega
        rw [this, pow_zero] at hk
        omega
      exact autoWF_odd_or_pow2 (Or.inr ⟨e, he, rfl⟩) hN htrans hwf
    · exact autoWF_even hk (by omega) hp hN htrans hwf

end Collatz.Buchi

#print axioms Collatz.Buchi.autoWF_even
#print axioms Collatz.Buchi.autoWF_all
