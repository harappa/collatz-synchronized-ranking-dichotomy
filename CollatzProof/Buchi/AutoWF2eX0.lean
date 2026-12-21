/-
Lean proof of the version of `autoWF_pow2` (base `k = 2^e`) in which the descent is required only from `X0` on.
Written with AI assistance and checked by the Lean kernel.

For `k = 2^e` (`e ≥ 1`), there is no transitive well-founded relation `R` that is automatic in base `k` (its pair words are recognized
by a finite automaton in the sense of `RelRecognizedBy`) such that `R (T n) n` for all `n ≥ X0` (`X0` arbitrary).

The proof follows `autoWF_pow2` in `AutoWF2e.lean`, with three changes:
1. Orbits of numbers below `X0` are bounded (`K'`): a stretch of an orbit that stays at or above `X0` is finite by well-foundedness, so every orbit returns to `[0, X0)`
   infinitely often; by the pigeonhole principle a value repeats and the orbit is eventually periodic (`orbit_bdd_X0`). The finiteness of `K_M` follows from the same lemma.
2. EXC (`exc_step_X0`): if the orbit goes below `X0` by time `i`, all later values are at most `K'`. Otherwise the argument is
   the same as for `exc_step` in `AutoWF2e.lean` (the transitivity chain uses only points at or above `X0`). `C* := 2 k^(2|τ|+2) + K_M + K'`.
   Two cases suffice: whether or not the orbit goes below `X0` by time `i`.
3. KEY (`key_X0`): the excursion bound for the points `T^J (f t)` on the orbits of the family is obtained by splitting according to whether the orbit
   goes below `X0` before time `J` (if so, the bound is `K'`; if not, the transitivity chain puts the point in the down-set of `x`). The constant is `C + K'`. In this way
   the family lemma `family_bound` of `AutoWF2e.lean` (whose hypothesis concerns orbits staying above 2) applies unchanged. No argument that the points lie at or above `X0`
   for large `t` and `s` is needed.

Parts adapted from existing files (`AutoWF2e.lean`, namespace `Collatz.Buchi.AutoWF2e`):
* `key_X0`, `long_orbit_X0`, `exc_step_X0` and `autoWF_pow2_X0` are modified copies of `key`, `long_orbit`, `exc_step` and
  `autoWF_pow2`, respectively. `orbit_bdd_upto_of` is a copy of `orbit_bdd_upto` (with boundedness of orbits as the hypothesis).
* `rel_iter_chain_X0` is a copy of `rel_iter_chain` in `AutoWFOdd.lean` (with the range of the descent changed to `X0 ≤ n`).
* `pump_top_val` and `family_bound` (`AutoWF2e.lean`), and `lt_of_len_le`, `T_iter_mersenne` and `exists_three_pow_gt`
  (`LemmaB.lean`) are used as they are.
-/
import CollatzProof.Buchi.AutoWF2e

namespace Collatz.Buchi
namespace AutoWF2eX0

open AutoWF AutoWF2e

/-- While the orbit stays at or above `X0`, transitivity gives `T^[j] z ≺ z` (a copy of `rel_iter_chain`). -/
lemma rel_iter_chain_X0 {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z) (X0 : ℕ)
    (hdesc : ∀ n, X0 ≤ n → R (T n) n) (z J : ℕ) (hJ : ∀ i, i < J → X0 ≤ T^[i] z) :
    ∀ j, 1 ≤ j → j ≤ J → R (T^[j] z) z := by
  intro j hj1 hjJ
  induction j with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hstep := hdesc _ (hJ j (by omega))
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simpa using hstep
    · exact htrans _ _ _ hstep (ih hpos (by omega))

/-! ### Boundedness of orbits (from well-foundedness and the pigeonhole principle) -/

/-- Every orbit takes a value below `X0`. -/
lemma orbit_hits_X0 {R : ℕ → ℕ → Prop} (hwf : WellFounded R) (X0 : ℕ)
    (hdesc : ∀ n, X0 ≤ n → R (T n) n) : ∀ z, ∃ j, T^[j] z < X0 := by
  intro z
  refine WellFounded.induction hwf (C := fun z => ∃ j, T^[j] z < X0) z ?_
  intro z ih
  by_cases hz : z < X0
  · exact ⟨0, hz⟩
  · obtain ⟨j, hj⟩ := ih (T z) (hdesc z (by omega))
    exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

/-- An orbit in which a value repeats is bounded by its values up to the time of the repetition. -/
lemma bdd_of_repeat (z m1 m2 : ℕ) (h12 : m1 < m2) (heq : T^[m1] z = T^[m2] z) :
    ∀ m, T^[m] z ≤ (Finset.range m2).sup (fun i => T^[i] z) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < m2
    · exact Finset.le_sup (f := fun i => T^[i] z) (Finset.mem_range.mpr hm)
    · have e1 : T^[m] z = T^[m - m2 + m1] z := by
        rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply,
          show m - m2 + m2 = m by omega]
      rw [e1]
      exact ih _ (by omega)

/-- **Change 1**: even if the descent holds only from `X0` on, every orbit is bounded (it returns below `X0` infinitely often, and a value repeats). -/
lemma orbit_bdd_X0 {R : ℕ → ℕ → Prop} (hwf : WellFounded R) (X0 : ℕ)
    (hdesc : ∀ n, X0 ≤ n → R (T n) n) : ∀ z, ∃ B, ∀ m, T^[m] z ≤ B := by
  intro z
  have hinf : {m | T^[m] z < X0}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨j, hj⟩ := orbit_hits_X0 hwf X0 hdesc (T^[a + 1] z)
    refine ⟨j + (a + 1), ?_, by omega⟩
    show T^[j + (a + 1)] z < X0
    rw [Function.iterate_add_apply]; exact hj
  have hmaps : Set.MapsTo (fun m => T^[m] z) {m | T^[m] z < X0} (Set.Iio X0) :=
    fun m hm => hm
  obtain ⟨m1, -, m2, -, hne, heq⟩ :=
    hinf.exists_ne_map_eq_of_mapsTo hmaps (Set.finite_Iio X0)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_, bdd_of_repeat z m1 m2 h heq⟩
  · exact ⟨_, bdd_of_repeat z m2 m1 h heq.symm⟩

/-- A copy of `orbit_bdd_upto` (`AutoWF2e.lean`), with boundedness of orbits as the hypothesis. -/
lemma orbit_bdd_upto_of (hbdd : ∀ z, ∃ B, ∀ m, T^[m] z ≤ B) :
    ∀ M, ∃ K, ∀ z, z ≤ M → ∀ m, T^[m] z ≤ K := by
  intro M
  induction M with
  | zero =>
    obtain ⟨B, hB⟩ := hbdd 0
    exact ⟨B, fun z hz m => by obtain rfl : z = 0 := by omega
                               exact hB m⟩
  | succ M ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨B, hB⟩ := hbdd (M + 1)
    refine ⟨max K B, fun z hz m => ?_⟩
    rcases Nat.lt_or_ge z (M + 1) with h | h
    · exact le_trans (hK z (by omega) m) (le_max_left _ _)
    · obtain rfl : z = M + 1 := by omega
      exact le_trans (hB m) (le_max_right _ _)

/-! ### Key lemma (KEY), version for `X0` -/

/-- **Key lemma (version for `X0`)**: if every element of the down-set of `x` has excursion at most `C`, then for `y ≺ x` with `|y| ≥ |x| + |τ| + 1`,
the number `o` of odd steps among the first `e (|y| - |τ| - 1)` steps of `y` satisfies `3^o < k^|τ|` (`k = 2^e`).
A copy of `key` (`AutoWF2e.lean`); the only change is how the excursion bound `hB` for the orbits of the family is obtained (**change 3**). -/
theorem key_X0 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (X0 : ℕ) (hdesc : ∀ n, X0 ≤ n → R (T n) n)
    (K' : ℕ) (hK' : ∀ z, z < X0 → ∀ m, T^[m] z ≤ K')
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
  -- change 3: if the orbit goes below `X0` before time `J`, the bound is `K'`; otherwise the transitivity chain puts the point in the down-set of `x`
  have hB : ∀ t J, (∀ m < J, 2 < T^[m] (f t)) →
      ∀ i, T^[i] (T^[J] (f t)) ≤ (C + K') * (T^[J] (f t) + 1) := by
    intro t J _ i
    by_cases hsm : ∃ m, m < J ∧ T^[m] (f t) < X0
    · obtain ⟨m, hm, hmX⟩ := hsm
      have h1 := hK' _ hmX (i + (J - m))
      rw [Function.iterate_add_apply, ← Function.iterate_add_apply T (J - m) m (f t),
        show J - m + m = J by omega] at h1
      have h2 : K' ≤ (C + K') * (T^[J] (f t) + 1) := by nlinarith
      omega
    · push Not at hsm
      have hR : R (T^[J] (f t)) x := by
        rcases Nat.eq_zero_or_pos J with h0 | hpos
        · subst h0; exact hfR t
        · exact htrans _ _ _ (rel_iter_chain_X0 htrans X0 hdesc (f t) J hsm J hpos le_rfl) (hfR t)
      have h1 := hx _ hR i
      have h2 : C * (T^[J] (f t) + 1) ≤ (C + K') * (T^[J] (f t) + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  obtain ⟨Q, hQ3, hQle⟩ :=
    family_bound (C + K') bN hbodd a β₀ hβ (e * l) (e * p) hep f hfam hlow' hB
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

/-- Bound on the orbits of long elements (a copy of `long_orbit`, with `key` replaced by `key_X0`). -/
theorem long_orbit_X0 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (X0 : ℕ) (hdesc : ∀ n, X0 ≤ n → R (T n) n)
    (K' : ℕ) (hK' : ∀ z, z < X0 → ∀ m, T^[m] z ≤ K')
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    ∀ m, T^[m] y ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) + KM := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hkey := key_X0 he hN htrans X0 hdesc K' hK' C x hx y hy hlen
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

/-! ### Uniform excursion bound (EXC), version for `X0` -/

/-- **EXC (version for `X0`, change 2)**: if every element of the down-set of `x` has excursion at most `C* = 2 k^(2|τ|+2) + K_M + K'`,
then so does `x`. A copy of `exc_step` (`AutoWF2e.lean`) with the case added in which the orbit goes below `X0` by time `i`. -/
theorem exc_step_X0 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (X0 : ℕ) (hdesc : ∀ n, X0 ≤ n → R (T n) n)
    (K' : ℕ) (hK' : ∀ z, z < X0 → ∀ m, T^[m] z ≤ K') (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (x : ℕ)
    (hx : ∀ z, R z x → ∀ i,
      T^[i] z ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (z + 1)) :
    ∀ i, T^[i] x ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) := by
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
  -- change 2: if the orbit goes below `X0` by time `i`, all later values are at most `K'`
  by_cases hsm : ∃ m, m ≤ i ∧ T^[m] x < X0
  · obtain ⟨m, hmi, hmX⟩ := hsm
    have h1 := hK' _ hmX (i - m)
    rw [← Function.iterate_add_apply, show i - m + m = i by omega] at h1
    have h2 : K' * (x + 1) ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  push Not at hsm
  by_cases hex : ∃ j, j ≤ i ∧
      (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 < (Nat.digits (2 ^ e) (T^[j] x)).length
  · obtain ⟨hj0i, hj0long⟩ := Nat.find_spec hex
    obtain ⟨j0, hj0⟩ : ∃ j0, Nat.find hex = j0 := ⟨_, rfl⟩
    rw [hj0] at hj0i hj0long
    have hmin : ∀ j < j0, (Nat.digits (2 ^ e) (T^[j] x)).length ≤
        (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 := by
      intro j hj
      have := Nat.find_min hex (hj0 ▸ hj)
      push Not at this
      exact this (by omega)
    have hj0pos : 1 ≤ j0 := by
      by_contra h
      have h0 : j0 = 0 := by omega
      rw [h0, Function.iterate_zero_apply] at hj0long
      omega
    have hgt : ∀ j < j0, X0 ≤ T^[j] x := fun j hj => hsm j (by omega)
    have hrel : R (T^[j0] x) x := rel_iter_chain_X0 htrans X0 hdesc x j0 hgt j0 hj0pos le_rfl
    have hprev := hshort (j0 - 1) (hmin (j0 - 1) (by omega))
    have hstep : T^[j0] x ≤ 2 * T^[j0 - 1] x := by
      have : T^[j0] x = T (T^[j0 - 1] x) := by
        rw [← Function.iterate_succ_apply' T (j0 - 1) x]; congr 1; omega
      rw [this]; unfold T; split_ifs <;> omega
    have hlo := long_orbit_X0 he hN htrans X0 hdesc K' hK' _ x hx KM hKM (T^[j0] x) hrel
      (by omega) (i - j0)
    rw [← Function.iterate_add_apply, show i - j0 + j0 = i by omega] at hlo
    have hy1 : T^[j0] x + 1 ≤ 2 * ((2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1)) := by omega
    have hfin : (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1) ≤
        2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by
      calc (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1)
          ≤ (2 ^ e) ^ Fintype.card τ * (2 * ((2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1))) :=
            Nat.mul_le_mul_left _ hy1
        _ = 2 * ((2 ^ e) ^ (2 * Fintype.card τ + 1) * (2 ^ e * x + 1)) := by ring
        _ ≤ 2 * ((2 ^ e) ^ (2 * Fintype.card τ + 1) * (2 ^ e * (x + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkx)
        _ = 2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by ring
    calc T^[i] x ≤ (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1) + KM := hlo
      _ ≤ 2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) + KM * (x + 1) := by omega
      _ ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) := by
          rw [add_mul, add_mul]; omega
  · push Not at hex
    have h1 := hshort i (by have := hex i le_rfl; omega)
    have h2 : (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) ≤
        (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

end AutoWF2eX0

open AutoWF2e AutoWF2eX0 in
/-- **Theorem (base `k = 2^e`, descent from `X0` on)**: for `k = 2^e` (`e ≥ 1`), there is no transitive well-founded relation `R`, automatic in base `k`,
such that `R (T n) n` for all `n ≥ X0` (`X0` arbitrary). -/
theorem autoWF_pow2_X0 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (X0 : ℕ) :
    ¬ ∀ n, X0 ≤ n → R (T n) n := by
  intro hdesc
  have hbdd := orbit_bdd_X0 hwf X0 hdesc
  obtain ⟨KM, hKM⟩ := orbit_bdd_upto_of hbdd
    ((2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1))
  obtain ⟨K', hK'⟩ := orbit_bdd_upto_of hbdd X0
  have hK'lt : ∀ z, z < X0 → ∀ m, T^[m] z ≤ K' := fun z hz m => hK' z hz.le m
  have hall : ∀ x, ∀ i,
      T^[i] x ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) := by
    intro x
    refine WellFounded.induction hwf
      (C := fun x => ∀ i, T^[i] x ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1))
      x ?_
    intro x ih
    exact exc_step_X0 he hN htrans X0 hdesc K' hK'lt KM hKM x ih
  generalize hCs : 2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K' = Cs at hall
  obtain ⟨a, -, hbig⟩ := exists_three_pow_gt Cs
  have h := hall (2 ^ a - 1) a
  rw [T_iter_mersenne a a le_rfl] at h
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  rw [Nat.sub_self, pow_zero, mul_one, Nat.sub_add_cancel h1] at h
  omega

end Collatz.Buchi

#print axioms Collatz.Buchi.autoWF_pow2_X0
