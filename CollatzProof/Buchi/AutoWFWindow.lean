import CollatzProof.Buchi.AutoWFAcc

/-!
# Auxiliary lemmas for the barrier for bounded waiting rules (placed before the fixed statements)

Written with AI assistance and checked by the Lean kernel.
The statements in the namespace `Collatz.Buchi.AutoWFWindow` at the end of this file were fixed before the proofs were written and have not been changed
(the SHA-256 of the file that fixed them begins with `42ff4d69b4af0752`).

The descent hypothesis (`hdesc`) is: if the `r + 1` points `T^[0] x, …, T^[r] x` from `x` on are all above `B`, then `T^[d] x ≺ x` for some
`1 ≤ d ≤ r`. The proof copies the proof for return maps in `AutoWFAcc.lean` (where the descent holds only at `D`-points), with the `D`-points
replaced by the "good times" `s` (those with `s = 0` or `T^[s] z ≺ z`).

1. Chain (`chainW`): if `T^[0] z, …, T^[J] z` are all above `B`, there is a good time `s` in `(J - r, J]`
   (wait `d ≤ r` steps to reach the next good time, and connect by transitivity). The written proof uses the sequence of these good times; here it is replaced by
   induction on the time `J` (no sequence is built with a choice function).
2. Boundedness of orbits (`orbit_hitsW`, `bdd_of_hits`): by well-foundedness, every orbit takes a value at most `B`. As for `orbit_bdd_X0`
   in `AutoWF2eX0.lean` (with `X0 = B + 1`), the pigeonhole principle makes every orbit eventually periodic. Let `K'` bound the orbits of the numbers at most `B`.
3. Transfer of the excursion bound (`excW`, the counterpart of `excT` in `AutoWFAcc`): if the excursion at the good times is at most `C`, then at every time it is
   at most `C 2^r + K'` (if the orbit takes a value at most `B` by time `J`, the bound is `K'`; otherwise go back from a good time `s` in `(J - r, J]`
   using `n ≤ 2^i T^[i] n`).
4. Bases `2^e`: KEY (`key_W`), the orbits of long elements (`long_orbit_W`), EXC (`exc_step_W`, `C* = 2^r k^(2|τ|+2) + K_M + K'`).
   Between good times the values are bounded by `T^[j] v + 1 ≤ 2^j (v + 1)` (`iter_le_pow`), in place of the bound `2 v + 1` within one return in `AutoWFAcc`.
5. Odd bases and even bases that are not powers of 2: the excursion of a point with a finite down-set (`exc_of_fin_W`, constant `2^r k^|τ| k + K'`),
   `contra_allfin_W`, and `core_odd_W`, `core_even_W` (copies of `core_odd` and `core_even` in `AutoWFAcc`).
-/

namespace Collatz.Buchi.AutoWFWindowAux

open Collatz.Buchi AutoWF AutoWF2e

/-! ### Elementary lemmas on the dynamics -/

lemma iter_succ_le (j : ℕ) : ∀ v, T^[j] v + 1 ≤ 2 ^ j * (v + 1) := by
  induction j with
  | zero => intro v; simp
  | succ j ih =>
    intro v
    rw [Function.iterate_succ_apply']
    have h1 := AutoWFAccAux.T_le_two_mul_add_one (T^[j] v)
    have h2 := ih v
    calc T (T^[j] v) + 1 ≤ 2 * (T^[j] v + 1) := by omega
      _ ≤ 2 * (2 ^ j * (v + 1)) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (j + 1) * (v + 1) := by ring

lemma iter_le_pow (j r : ℕ) (hj : j ≤ r) (v : ℕ) : T^[j] v + 1 ≤ 2 ^ r * (v + 1) :=
  le_trans (iter_succ_le j v) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hj))

/-- If every orbit returns below `X0` (hence infinitely often), every orbit is bounded (a copy of `AutoWF2eX0.orbit_bdd_X0`). -/
lemma bdd_of_hits (X0 : ℕ) (hhit : ∀ z, ∃ j, T^[j] z < X0) : ∀ z, ∃ K, ∀ m, T^[m] z ≤ K := by
  intro z
  have hinf : {m | T^[m] z < X0}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨j, hj⟩ := hhit (T^[a + 1] z)
    refine ⟨j + (a + 1), ?_, by omega⟩
    show T^[j + (a + 1)] z < X0
    rw [Function.iterate_add_apply]; exact hj
  have hmaps : Set.MapsTo (fun m => T^[m] z) {m | T^[m] z < X0} (Set.Iio X0) :=
    fun m hm => hm
  obtain ⟨m1, -, m2, -, hne, heq⟩ :=
    hinf.exists_ne_map_eq_of_mapsTo hmaps (Set.finite_Iio X0)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_, AutoWF2eX0.bdd_of_repeat z m1 m2 h heq⟩
  · exact ⟨_, AutoWF2eX0.bdd_of_repeat z m2 m1 h heq.symm⟩

/-! ### From the window descent hypothesis: chains of good times and boundedness of orbits -/

section window

variable {R : ℕ → ℕ → Prop} {B r : ℕ}

/-- **Chain**: if `T^[0] z, …, T^[J] z` are all above `B`, there is a good time (`s = 0` or `T^[s] z ≺ z`) in `(J - r, J]`. -/
lemma chainW (htrans : ∀ x y z, R x y → R y z → R x z) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x) (z : ℕ) :
    ∀ J, (∀ m, m ≤ J → B < T^[m] z) → ∃ s, s ≤ J ∧ J < s + r ∧ (s = 0 ∨ R (T^[s] z) z) := by
  intro J
  induction J with
  | zero => intro _; exact ⟨0, le_rfl, by omega, Or.inl rfl⟩
  | succ J ih =>
    intro h
    obtain ⟨s, hsJ, hJs, hg⟩ := ih (fun m hm => h m (by omega))
    by_cases hc : J + 1 < s + r
    · exact ⟨s, by omega, hc, hg⟩
    · obtain ⟨d, hd1, hdr, hR⟩ := hdesc (T^[s] z) (fun i hi => by
        rw [← Function.iterate_add_apply]; exact h (i + s) (by omega))
      refine ⟨d + s, by omega, by omega, Or.inr ?_⟩
      rw [Function.iterate_add_apply]
      rcases hg with h0 | hg
      · subst h0; simpa using hR
      · exact htrans _ _ _ hR hg

/-- Every orbit takes a value at most `B` (by well-foundedness and the window descent). -/
lemma orbit_hitsW (hwf : WellFounded R)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x) :
    ∀ z, ∃ j, T^[j] z < B + 1 := by
  intro z
  refine WellFounded.induction hwf (C := fun z => ∃ j, T^[j] z < B + 1) z ?_
  intro z ih
  by_cases hw : ∀ i, i ≤ r → B < T^[i] z
  · obtain ⟨d, -, -, hR⟩ := hdesc z hw
    obtain ⟨j, hj⟩ := ih _ hR
    exact ⟨j + d, by rw [Function.iterate_add_apply]; exact hj⟩
  · push Not at hw
    obtain ⟨i, -, hi⟩ := hw
    exact ⟨i, by omega⟩

/-- **Transfer of the excursion bound**: if the excursion of `z` at its good times is at most `C`, then it is at most `C 2^r + K'` at every point of the orbit of `z`. -/
lemma excW (htrans : ∀ x y z, R x y → R y z → R x z) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K') (C z : ℕ)
    (h : ∀ s, (s = 0 ∨ R (T^[s] z) z) → ∀ i, T^[i] (T^[s] z) ≤ C * (T^[s] z + 1)) :
    ∀ J i, T^[i] (T^[J] z) ≤ (C * 2 ^ r + K') * (T^[J] z + 1) := by
  intro J i
  by_cases hd : ∃ m, m ≤ J ∧ T^[m] z ≤ B
  · obtain ⟨m, hmJ, hmB⟩ := hd
    have h1 := hK' _ hmB (i + (J - m))
    rw [Function.iterate_add_apply, ← Function.iterate_add_apply T (J - m) m z,
      show J - m + m = J by omega] at h1
    have h2 : K' ≤ (C * 2 ^ r + K') * (T^[J] z + 1) :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  · push Not at hd
    obtain ⟨s, hsJ, hJs, hg⟩ := chainW htrans hr hdesc z J (fun m hm => hd m hm)
    have h1 := h s hg (i + (J - s))
    rw [Function.iterate_add_apply, ← Function.iterate_add_apply T (J - s) s z,
      show J - s + s = J by omega] at h1
    have h2 := le_two_pow_T_iter (J - s) (T^[s] z)
    rw [← Function.iterate_add_apply, show J - s + s = J by omega] at h2
    have h3 : 2 ^ (J - s) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : T^[s] z + 1 ≤ 2 ^ r * (T^[J] z + 1) := by
      have h5 : 2 ^ (J - s) * T^[J] z ≤ 2 ^ r * T^[J] z := Nat.mul_le_mul_right _ h3
      have h6 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have h7 : 2 ^ r * (T^[J] z + 1) = 2 ^ r * T^[J] z + 2 ^ r := by ring
      omega
    calc T^[i] (T^[J] z) ≤ C * (T^[s] z + 1) := h1
      _ ≤ C * (2 ^ r * (T^[J] z + 1)) := Nat.mul_le_mul_left _ h4
      _ = (C * 2 ^ r) * (T^[J] z + 1) := by ring
      _ ≤ (C * 2 ^ r + K') * (T^[J] z + 1) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-! ### Bases `2^e`: KEY, orbits of long elements, EXC -/

/-- **KEY** (a copy of `AutoWFAccAux.key_acc`; the only change is how the excursion bound `hB` for the orbits of the points of the family is obtained: by `excW`). -/
theorem key_W {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K')
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    3 ^ Drift2.q (y : ℤ) 1 (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1))) <
      (2 ^ e) ^ Fintype.card τ := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  obtain ⟨f, l, p, P, Bv, Cv, hp1, hpc, hl, hCv, hacc, hf1, hval, hlow⟩ :=
    pump_top_val hk N ((hN y x).mpr hy) hlen
  have hfR : ∀ t, R (f t) x := fun t => (hN (f t) x).mp (hacc t)
  have hpow : ∀ n, (2 ^ e) ^ n = 2 ^ (e * n) := fun n => by rw [← pow_mul]
  have hep : 1 ≤ e * p := Nat.mul_pos he hp1
  have hkp : 2 ≤ (2 ^ e) ^ p := by
    rw [hpow]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (e * p) := Nat.pow_le_pow_right (by norm_num) hep
  obtain ⟨bN, hbN⟩ : ∃ bN, (2 ^ e) ^ p - 1 = bN := ⟨_, rfl⟩
  rw [hbN] at hval
  have hbN1 : bN + 1 = (2 ^ e) ^ p := by omega
  have hbodd : bN % 2 = 1 := by
    have : (2 ^ e) ^ p % 2 = 0 := by
      rw [hpow]
      obtain ⟨j, hj⟩ : ∃ j, e * p = j + 1 := ⟨e * p - 1, by omega⟩
      rw [hj, pow_succ]; simp
    omega
  have hbz : (bN : ℤ) % 2 = 1 := by omega
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, Bv + bN * Cv = β₀ := ⟨_, rfl⟩
  rw [hβ₀] at hval
  have hβ : 0 < β₀ := by
    rw [← hβ₀]
    have : 1 ≤ bN := by omega
    have : 1 ≤ bN * Cv := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  set a : ℤ := (bN : ℤ) * P - 2 ^ (e * l) * Bv with ha
  have hfam : ∀ t, (bN : ℤ) * (f t : ℤ) = a + 2 ^ (e * l + e * p * t) * (β₀ : ℤ) := by
    intro t
    have h1 := hval t
    rw [hpow, hpow] at h1
    have h2 : ((bN * f t + 2 ^ (e * l) * Bv : ℕ) : ℤ) =
        ((bN * P + 2 ^ (e * (l + p * t)) * β₀ : ℕ) : ℤ) := by rw [h1]
    push_cast at h2
    rw [ha, show e * l + e * p * t = e * (l + p * t) by ring]
    linarith
  have hlow' : ∀ t, 2 ^ (e * l + e * p * t) ≤ f t := by
    intro t
    have := hlow t
    rwa [hpow, show e * (l + p * t) = e * l + e * p * t by ring] at this
  -- every point of the orbits of the points of the family has excursion at most `C 2^r + K'` (`excW`)
  have hB : ∀ t J, (∀ m < J, 2 < T^[m] (f t)) →
      ∀ i, T^[i] (T^[J] (f t)) ≤ (C * 2 ^ r + K') * (T^[J] (f t) + 1) := by
    intro t J _
    refine excW htrans hr hdesc K' hK' C (f t) ?_ J
    intro s hg
    apply hx
    rcases hg with h0 | hg
    · subst h0; exact hfR t
    · exact htrans _ _ _ hg (hfR t)
  obtain ⟨Q, hQ3, hQle⟩ :=
    family_bound (C * 2 ^ r + K') bN hbodd a β₀ hβ (e * l) (e * p) hep f hfam hlow' hB
  have hqy : ∀ m, m ≤ e * l + e * p * 1 → Drift2.q (f 1 : ℤ) 1 m = Drift2.q a bN m := by
    intro m hm
    rw [← Drift2.q_mul (bN : ℤ) hbz (f 1) m, hfam 1]
    exact Drift2.q_agree _ hbz _ _ _ _ hm
  rw [hf1] at hqy
  have hm : e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)) ≤ e * l + e * p * 1 := by
    have h1 : (Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1) ≤ l := by omega
    have h2 := Nat.mul_le_mul_left e h1
    omega
  rw [hqy _ hm]
  calc 3 ^ Drift2.q a bN (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)))
      ≤ 3 ^ Q := Nat.pow_le_pow_right (by norm_num) (hQle _)
    _ ≤ bN := hQ3
    _ < (2 ^ e) ^ p := by omega
    _ ≤ (2 ^ e) ^ Fintype.card τ := Nat.pow_le_pow_right (by omega) hpc

/-- Bound on the orbits of long elements (a copy of `AutoWFAccAux.long_orbit_acc`, with `key_acc` replaced by `key_W`). -/
theorem long_orbit_W {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K')
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    ∀ m, T^[m] y ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) + KM := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hkey := key_W he hN htrans hr hdesc K' hK' C x hx y hy hlen
  obtain ⟨L0, hL0⟩ : ∃ L0, e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)) = L0 :=
    ⟨_, rfl⟩
  rw [hL0] at hkey
  obtain ⟨Q, hQ⟩ : ∃ Q, Drift2.q (y : ℤ) 1 L0 = Q := ⟨_, rfl⟩
  rw [hQ] at hkey
  have hm_le : ∀ m, m ≤ L0 → 2 ^ m * T^[m] y ≤ 3 ^ Q * (y + 2 ^ m) := by
    intro m hm
    have hid := Drift2.identity (y : ℤ) 1 (by norm_num) m
    rw [Drift2.num_nat] at hid
    have hS := Drift2.S_le (y : ℤ) 1 m
    have h3 : 3 ^ Drift2.q (y : ℤ) 1 m ≤ 3 ^ Q := by
      rw [← hQ]; exact Nat.pow_le_pow_right (by norm_num) (Drift2.q_mono _ _ hm)
    have heq : 2 ^ m * T^[m] y = 3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m := by
      have : ((2 ^ m * T^[m] y : ℕ) : ℤ) =
          ((3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    rw [heq]
    calc 3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m
        ≤ 3 ^ Drift2.q (y : ℤ) 1 m * y + 3 ^ Drift2.q (y : ℤ) 1 m * 2 ^ m := by omega
      _ = 3 ^ Drift2.q (y : ℤ) 1 m * (y + 2 ^ m) := by ring
      _ ≤ 3 ^ Q * (y + 2 ^ m) := Nat.mul_le_mul_right _ h3
  intro m
  by_cases hm : m ≤ L0
  · have h1 := hm_le m hm
    have h2 : y + 2 ^ m ≤ 2 ^ m * (y + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      nlinarith
    have h3 : 2 ^ m * T^[m] y ≤ 2 ^ m * (3 ^ Q * (y + 1)) := by
      calc 2 ^ m * T^[m] y ≤ 3 ^ Q * (y + 2 ^ m) := h1
        _ ≤ 3 ^ Q * (2 ^ m * (y + 1)) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ m * (3 ^ Q * (y + 1)) := by ring
    have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
    have h5 : 3 ^ Q * (y + 1) ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) :=
      Nat.mul_le_mul_right _ hkey.le
    omega
  · have h1 := hm_le L0 le_rfl
    have hy_lt : y < 2 ^ L0 * (2 ^ e) ^ (Fintype.card τ + 1) := by
      have h := Nat.lt_base_pow_length_digits (b := 2 ^ e) (m := y) (by omega)
      have : (2 ^ e) ^ (Nat.digits (2 ^ e) y).length = 2 ^ L0 * (2 ^ e) ^ (Fintype.card τ + 1) := by
        rw [← hL0, pow_mul, ← pow_add]; congr 1; omega
      omega
    have h2 : 3 ^ Q * (y + 2 ^ L0) < 2 ^ L0 * (3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) := by
      have : y + 2 ^ L0 < 2 ^ L0 * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) := by
        rw [mul_add, mul_one]; omega
      calc 3 ^ Q * (y + 2 ^ L0) < 3 ^ Q * (2 ^ L0 * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) :=
            Nat.mul_lt_mul_of_pos_left this (by positivity)
        _ = 2 ^ L0 * (3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) := by ring
    have h3 : T^[L0] y < 3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
    have h4 : 3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) ≤
        (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) :=
      Nat.mul_le_mul_right _ hkey.le
    have := hKM (T^[L0] y) (by omega) (m - L0)
    rw [← Function.iterate_add_apply, show m - L0 + L0 = m by omega] at this
    omega

/-- **EXC** (a copy of `AutoWFAccAux.exc_step_acc`, adapted to good times and the threshold `B`): if every element of the down-set of `x` has excursion
at most `C* = 2^r k^(2|τ|+2) + K_M + K'`, then so does `x`. -/
theorem exc_step_W {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K') (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (x : ℕ)
    (hx : ∀ z, R z x → ∀ i,
      T^[i] z ≤ (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (z + 1)) :
    ∀ i, T^[i] x ≤ (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) := by
  classical
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hshort : ∀ j, (Nat.digits (2 ^ e) (T^[j] x)).length ≤
      (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 →
      T^[j] x < (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) := by
    intro j hj
    exact lt_of_len_le hk (by omega)
  have hkx : 2 ^ e * x + 1 ≤ 2 ^ e * (x + 1) := by nlinarith
  have hkpow : (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) ≤
      (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by
    have h2 : (2 ^ e) ^ (Fintype.card τ + 1) * 2 ^ e ≤ (2 ^ e) ^ (2 * Fintype.card τ + 2) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1)
        ≤ (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * (x + 1)) := Nat.mul_le_mul_left _ hkx
      _ = ((2 ^ e) ^ (Fintype.card τ + 1) * 2 ^ e) * (x + 1) := by ring
      _ ≤ (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := Nat.mul_le_mul_right _ h2
  have hKMx : KM ≤ KM * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hK'x : K' ≤ K' * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
  intro i
  -- if the orbit takes a value at most `B` by time `i`, all later values are at most `K'`
  by_cases hsm : ∃ m, m ≤ i ∧ T^[m] x ≤ B
  · obtain ⟨m, hmi, hmB⟩ := hsm
    have h1 := hK' _ hmB (i - m)
    rw [← Function.iterate_add_apply, show i - m + m = i by omega] at h1
    have h2 : K' * (x + 1) ≤ (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  push Not at hsm
  by_cases hex : ∃ j, j ≤ i ∧ 1 ≤ j ∧ R (T^[j] x) x ∧
      (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 < (Nat.digits (2 ^ e) (T^[j] x)).length
  · obtain ⟨hj0i, hj01, hj0R, hj0long⟩ := Nat.find_spec hex
    obtain ⟨j0, hj0⟩ : ∃ j0, Nat.find hex = j0 := ⟨_, rfl⟩
    rw [hj0] at hj0i hj01 hj0R hj0long
    have hmin : ∀ j < j0, 1 ≤ j → R (T^[j] x) x → (Nat.digits (2 ^ e) (T^[j] x)).length ≤
        (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 := by
      intro j hj hj1 hjR
      have := Nat.find_min hex (hj0 ▸ hj)
      by_contra hcon
      exact this ⟨by omega, hj1, hjR, by omega⟩
    -- the point at the preceding good time is short
    obtain ⟨s, hs, hjs, hg⟩ := chainW htrans hr hdesc x (j0 - 1) (fun m hm => hsm m (by omega))
    have hsshort : (Nat.digits (2 ^ e) (T^[s] x)).length ≤
        (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 := by
      rcases Nat.eq_zero_or_pos s with h0 | hpos
      · subst h0; rw [Function.iterate_zero_apply]; omega
      · exact hmin s (by omega) hpos (hg.resolve_left (by omega))
    have hprev : T^[s] x + 1 ≤ (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) := hshort s hsshort
    have hstep : T^[j0] x + 1 ≤ 2 ^ r * (T^[s] x + 1) := by
      have := iter_le_pow (j0 - s) r (by omega) (T^[s] x)
      rwa [← Function.iterate_add_apply, show j0 - s + s = j0 by omega] at this
    have hlo := long_orbit_W he hN htrans hr hdesc K' hK' _ x hx KM hKM (T^[j0] x) hj0R
      (by omega) (i - j0)
    rw [← Function.iterate_add_apply, show i - j0 + j0 = i by omega] at hlo
    have hfin : (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1) ≤
        2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by
      calc (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1)
          ≤ (2 ^ e) ^ Fintype.card τ *
              (2 ^ r * ((2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1))) :=
            Nat.mul_le_mul_left _ (le_trans hstep (Nat.mul_le_mul_left _ hprev))
        _ = 2 ^ r * ((2 ^ e) ^ (2 * Fintype.card τ + 1) * (2 ^ e * x + 1)) := by ring
        _ ≤ 2 ^ r * ((2 ^ e) ^ (2 * Fintype.card τ + 1) * (2 ^ e * (x + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkx)
        _ = 2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by ring
    calc T^[i] x ≤ (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1) + KM := hlo
      _ ≤ 2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) + KM * (x + 1) := by omega
      _ ≤ (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) := by
          rw [add_mul, add_mul]; omega
  · -- no long point at a good time up to `i`: bound from the preceding good time
    push Not at hex
    obtain ⟨s, hs, his, hg⟩ := chainW htrans hr hdesc x i hsm
    have hsshort : (Nat.digits (2 ^ e) (T^[s] x)).length ≤
        (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 := by
      rcases Nat.eq_zero_or_pos s with h0 | hpos
      · subst h0; rw [Function.iterate_zero_apply]; omega
      · exact hex s hs hpos (hg.resolve_left (by omega))
    have hprev : T^[s] x + 1 ≤ (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) := hshort s hsshort
    have hstep : T^[i] x + 1 ≤ 2 ^ r * (T^[s] x + 1) := by
      have := iter_le_pow (i - s) r (by omega) (T^[s] x)
      rwa [← Function.iterate_add_apply, show i - s + s = i by omega] at this
    have h3 : 2 ^ r * (T^[s] x + 1) ≤ 2 ^ r * ((2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1)) :=
      Nat.mul_le_mul_left _ (le_trans hprev hkpow)
    have h4 : 2 ^ r * ((2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1)) ≤
        (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    omega

/-- **Core of the proof for bases `2^e`**. -/
theorem core_pow2_W {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x) : False := by
  have hbdd := bdd_of_hits (B + 1) (orbit_hitsW hwf hdesc)
  obtain ⟨KM, hKM⟩ := AutoWF2eX0.orbit_bdd_upto_of hbdd
    ((2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1))
  obtain ⟨K', hK'⟩ := AutoWF2eX0.orbit_bdd_upto_of hbdd B
  have hall : ∀ x i,
      T^[i] x ≤ (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) := by
    intro x
    refine WellFounded.induction hwf
      (C := fun x => ∀ i,
        T^[i] x ≤ (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1)) x ?_
    intro x ih
    exact exc_step_W he hN htrans hr hdesc K' hK' KM hKM x ih
  generalize hCs : 2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K' = Cs at hall
  obtain ⟨a, -, hbig⟩ := exists_three_pow_gt Cs
  have h := hall (2 ^ a - 1) a
  rw [T_iter_mersenne a a le_rfl] at h
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  rw [Nat.sub_self, pow_zero, mul_one, Nat.sub_add_cancel h1] at h
  omega

/-! ### Odd bases, and even bases that are not powers of 2 -/

/-- A point `z` with a finite down-set has excursion at most `2^r k^|τ| k + K'` (the points at good times are `≺ z`, so their numbers of digits are bounded;
between good times, `iter_le_pow`). -/
lemma exc_of_fin_W {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K')
    {z : ℕ} (hfin : {y | R y z}.Finite) :
    ∀ i, T^[i] z ≤ (2 ^ r * k ^ Fintype.card τ * k + K') * (z + 1) := by
  intro i
  by_cases hd : ∃ m, m ≤ i ∧ T^[m] z ≤ B
  · obtain ⟨m, hmi, hmB⟩ := hd
    have h1 := hK' _ hmB (i - m)
    rw [← Function.iterate_add_apply, show i - m + m = i by omega] at h1
    have h2 : K' ≤ (2 ^ r * k ^ Fintype.card τ * k + K') * (z + 1) :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  · push Not at hd
    obtain ⟨s, hs, his, hg⟩ := chainW htrans hr hdesc z i hd
    have hkc : 1 ≤ k ^ Fintype.card τ := Nat.one_le_pow _ _ (by omega)
    have hv : T^[s] z + 1 ≤ k ^ Fintype.card τ * (k * z + 1) := by
      rcases hg with h0 | hg
      · subst h0
        rw [Function.iterate_zero_apply]
        have : z + 1 ≤ k * z + 1 := by nlinarith
        calc z + 1 ≤ k * z + 1 := this
          _ ≤ k ^ Fintype.card τ * (k * z + 1) := Nat.le_mul_of_pos_left _ hkc
      · have := lt_of_len_le hk (len_le_of_rel_fin hk hN hfin hg)
        omega
    have hstep : T^[i] z + 1 ≤ 2 ^ r * (T^[s] z + 1) := by
      have := iter_le_pow (i - s) r (by omega) (T^[s] z)
      rwa [← Function.iterate_add_apply, show i - s + s = i by omega] at this
    have h3 : 2 ^ r * (k ^ Fintype.card τ * (k * z + 1)) ≤
        2 ^ r * k ^ Fintype.card τ * k * (z + 1) := by
      have : k * z + 1 ≤ k * (z + 1) := by nlinarith
      calc 2 ^ r * (k ^ Fintype.card τ * (k * z + 1))
          ≤ 2 ^ r * (k ^ Fintype.card τ * (k * (z + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
        _ = 2 ^ r * k ^ Fintype.card τ * k * (z + 1) := by ring
    have h4 : 2 ^ r * (T^[s] z + 1) ≤ 2 ^ r * (k ^ Fintype.card τ * (k * z + 1)) :=
      Nat.mul_le_mul_left _ hv
    have h5 : 2 ^ r * k ^ Fintype.card τ * k * (z + 1) ≤
        (2 ^ r * k ^ Fintype.card τ * k + K') * (z + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    omega

/-- If every down-set is finite, a contradiction (the climb of `2^a - 1`). -/
lemma contra_allfin_W {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K')
    (hG : ∀ x, {y | R y x}.Finite) : False := by
  obtain ⟨a, ha, hbig⟩ := exists_three_pow_gt (2 ^ r * k ^ Fintype.card τ * k + K')
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h := exc_of_fin_W hk hN htrans hr hdesc K' hK' (hG (2 ^ a - 1)) a
  rw [T_iter_mersenne a a le_rfl] at h
  rw [Nat.sub_self, pow_zero, mul_one, Nat.sub_add_cancel h1] at h
  omega

/-- **Core of the proof for odd bases** (a copy of `AutoWFAccAux.core_odd`). -/
theorem core_odd_W {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hoddk : k % 2 = 1)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K') : False := by
  have hk : 2 ≤ k := by omega
  by_cases hG : ∀ x, {y | R y x}.Finite
  · exact contra_allfin_W hk hN htrans hr hdesc K' hK' hG
  · push Not at hG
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
    -- restrict to even t: f (2 s) = f 0 + γ gs u s
    set u := k ^ (2 * p) with hu
    set γ := β * (1 + k ^ p) with hγ
    have hz : ∀ s, f (2 * s) = f 0 + γ * gs u s := by
      intro s
      induction s with
      | zero => simp [gs]
      | succ s ih =>
        have h2 : 2 * (s + 1) = (2 * s + 1) + 1 := by ring
        rw [h2, hrec, hrec, ih, gs]
        have e1 : k ^ (p * (2 * s)) = u ^ s := by rw [hu, ← pow_mul]; congr 1; ring
        have e2 : k ^ (p * (2 * s + 1)) = k ^ p * u ^ s := by
          rw [hu, ← pow_mul, ← pow_add]; congr 1; ring
        rw [e1, e2, hγ]; ring
    have hu4 : u % 4 = 1 := by
      have hkp : k ^ p % 2 = 1 := by rw [Nat.pow_mod, hoddk]; simp
      obtain ⟨j, hj⟩ : ∃ j, k ^ p = 2 * j + 1 := ⟨k ^ p / 2, by omega⟩
      have : u = 4 * (j * j + j) + 1 := by rw [hu, pow_mul', hj]; ring
      omega
    -- γ = 2^ρ γ'
    have hγ0 : γ ≠ 0 := by
      rw [hγ]; exact Nat.mul_ne_zero (by omega) (by positivity)
    obtain ⟨ρ, γ', hγ'odd, hγeq⟩ := Nat.exists_eq_two_pow_mul_odd hγ0
    have hγ'1 : γ' % 2 = 1 := Nat.odd_iff.mp hγ'odd
    obtain ⟨e, he⟩ := T_iter_add ρ (f 0)
    -- length K of the climb
    set C0 := 2 ^ r * k ^ Fintype.card τ * k + K' with hC0
    obtain ⟨K, hK2, hKbig⟩ := exists_three_pow_gt (C0 * 2 ^ ρ)
    -- by the 2-adic covering, a point that is -1 mod 2^K after ρ steps
    have ha : (3 ^ e * γ') % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hγ'1]; simp
    obtain ⟨s, -, q, hq⟩ := cover u hu4 (3 ^ e * γ') (T^[ρ] (f 0) + 1) ha K 0
    set z := f (2 * s) with hzdef
    have hzR : R z x0 := hfR _
    have hzfin := hbelow z hzR
    have hzval : z = f 0 + 2 ^ ρ * (γ' * gs u s) := by
      rw [hzdef, hz, hγeq]; ring
    have hTρ : T^[ρ] z = T^[ρ] (f 0) + 3 ^ e * (γ' * gs u s) := by
      rw [hzval, he]
    have hm : T^[ρ] z + 1 = 2 ^ K * q := by
      rw [hTρ, ← hq]; ring
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0] at hm; simp at hm
      · exact h0
    have hTρ' : T^[ρ] z = 2 ^ K * q - 1 := by omega
    have hTK : T^[K + ρ] z = 3 ^ K * q - 1 := by
      rw [Function.iterate_add_apply, hTρ', T_iter_mersenne_mul K q hq1 K le_rfl]
      simp
    -- excursion bound for `z`, whose down-set is finite
    have hval := exc_of_fin_W hk hN htrans hr hdesc K' hK' hzfin (K + ρ)
    rw [hTK, ← hC0] at hval
    have hzle := le_two_pow_T_iter ρ z
    have hz1 : z + 1 ≤ 2 ^ ρ * (2 ^ K * q) := by
      have h1 : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
      calc z + 1 ≤ 2 ^ ρ * T^[ρ] z + 2 ^ ρ := by omega
        _ = 2 ^ ρ * (T^[ρ] z + 1) := by ring
        _ = 2 ^ ρ * (2 ^ K * q) := by rw [hm]
    have hb1 : C0 * (z + 1) ≤ C0 * 2 ^ ρ * 2 ^ K * q := by
      calc C0 * (z + 1) ≤ C0 * (2 ^ ρ * (2 ^ K * q)) := Nat.mul_le_mul_left _ hz1
        _ = C0 * 2 ^ ρ * 2 ^ K * q := by ring
    have hb2 : C0 * 2 ^ ρ * 2 ^ K * q < (3 ^ K - 1) * q :=
      Nat.mul_lt_mul_of_pos_right hKbig (by omega)
    have hb3 : (3 ^ K - 1) * q = 3 ^ K * q - q := by rw [Nat.sub_mul, one_mul]
    omega

/-- **Core of the proof for even bases that are not powers of 2** (a copy of `AutoWFAccAux.core_even`). -/
theorem core_even_W {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (hev : k % 2 = 0)
    (hnp : ¬ ∃ e, k = 2 ^ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K') : False := by
  by_cases hG : ∀ x, {y | R y x}.Finite
  · exact contra_allfin_W hk hN htrans hr hdesc K' hK' hG
  · push Not at hG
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
    -- excursion at every point of the orbits of the points of the family (`exc_of_fin_W` at good times, `excW` in between)
    have hB : ∀ t J, (∀ m < J, 2 < T^[m] (f (t + 1))) →
        ∀ i, T^[i] (T^[J] (f (t + 1))) ≤
          ((2 ^ r * k ^ c * k + K') * 2 ^ r + K') * (T^[J] (f (t + 1)) + 1) := by
      intro t J _
      have hfin0 := hbelow _ (hfR (t + 1))
      refine excW htrans hr hdesc K' hK' (2 ^ r * k ^ c * k + K') (f (t + 1)) ?_ J
      intro s hg
      apply exc_of_fin_W hk hN htrans hr hdesc K' hK'
      rcases hg with h0 | hg
      · subst h0; exact hfin0
      · exact hfin0.subset (fun w hw => htrans _ _ _ hw hg)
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
    exact AutoWFEven.family_even ((2 ^ r * k ^ c * k + K') * 2 ^ r + K') b hbodd
      ((b : ℤ) * f 0 - β) (β * 2 ^ h * w) w (by positivity) hw3 hwodd h hh1 (fun t => f (t + 1))
      hfam hlow hB

/-- **Core of the proof for every base** (the same case split as in `autoWF_all`). -/
theorem window_core {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x) : False := by
  have hbdd := bdd_of_hits (B + 1) (orbit_hitsW hwf hdesc)
  obtain ⟨K', hK'⟩ := AutoWF2eX0.orbit_bdd_upto_of hbdd B
  by_cases hoddk : k % 2 = 1
  · exact core_odd_W (by omega) hoddk hN htrans hwf hr hdesc K' hK'
  · by_cases hp : ∃ e, k = 2 ^ e
    · obtain ⟨e, rfl⟩ := hp
      have he : 1 ≤ e := by
        by_contra h0
        have : e = 0 := by omega
        rw [this, pow_zero] at hk
        omega
      exact core_pow2_W he hN htrans hwf hr hdesc
    · exact core_even_W hk (by omega) hp hN htrans hwf hr hdesc K' hK'

end window

end Collatz.Buchi.AutoWFWindowAux

/-!
# Bounded waiting rules, in every base

The statements in this namespace were fixed before the proofs were written and have not been changed. `R y x` means `y ≺ x`. The base-2 form corresponds to
Theorem 1 of Mangano (2026, unrefereed) (low alignment), through the equivalence between the standard automatic relations and the reading that pads the shorter word with a blank symbol.

* `autoWF_window`: in every base `k ≥ 2`, for every transitive well-founded relation `R` that is automatic in base `k`, every `B` and every `r ≥ 1`,
  there is `x` with `T^[i] x > B` for all `0 ≤ i ≤ r` and `¬ R (T^[d] x) x` for all `1 ≤ d ≤ r`.
* `autoWF_X0_all`: in every base, there is no such relation `R` with `R (T n) n` for all `n ≥ X0` (`X0` arbitrary).
* Forms for restricted classes of bases (kept as a record in case the form for every base had not been completed in time): `autoWF_window_pow2`, `autoWF_window_odd`.
-/

namespace Collatz.Buchi.AutoWFWindow

open Collatz.Buchi

/-- **Theorem 6.18 (bounded waiting rules, every base)**. -/
theorem autoWF_window {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    (B r : ℕ) (hr : 1 ≤ r) :
    ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x := by
  by_contra hne
  refine AutoWFWindowAux.window_core (B := B) hk hN htrans hwf hr (fun x hx => ?_)
  by_contra hd
  exact hne ⟨x, hx, fun d hd1 hdr hR => hd ⟨d, hd1, hdr, hR⟩⟩

/-- **Corollary 6.19 (descent required only from `X0` on, every base)**. -/
theorem autoWF_X0_all {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (X0 : ℕ) :
    ¬ ∀ n, X0 ≤ n → R (T n) n := by
  intro hdesc
  obtain ⟨x, hx, hnd⟩ := autoWF_window hk hN htrans hwf X0 1 le_rfl
  have h0 : X0 < x := hx 0 (Nat.zero_le _)
  exact hnd 1 le_rfl le_rfl (hdesc x h0.le)

/-- Form for a restricted class of bases: `k = 2^e`. -/
theorem autoWF_window_pow2 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    (B r : ℕ) (hr : 1 ≤ r) :
    ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  exact autoWF_window hk hN htrans hwf B r hr

/-- Form for a restricted class of bases: odd bases `k ≥ 3`. -/
theorem autoWF_window_odd {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hodd_k : k % 2 = 1)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    (B r : ℕ) (hr : 1 ≤ r) :
    ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x := by
  exact autoWF_window (by omega) hN htrans hwf B r hr

end Collatz.Buchi.AutoWFWindow
