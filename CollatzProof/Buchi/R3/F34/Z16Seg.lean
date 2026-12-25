/-
Lean check of the segment form of `z16_tv` and of the (Seg′) form of the least-significant-digit theorem `paper_thm_A`
(accompanying paper).

* `z16SegP` (statement `z16SegP_stmt`): a well-founded relation on `ℕ²` recognized with least-significant-digit alignment on four tracks does not
  satisfy (`F34.Seg4P`). Transitivity is not assumed. A copy of the proof in `TimeVarying.lean`, with the places that use transitivity (`long_point`,
  `fam_bound_of_PC`, `orbit_hits4`, which go through `rel_chain4`) replaced by the segment descent (`F34.Seg4P`). The induction predicate is
  `l3b_PCstar C t x`: "`P_C(t + J, T^J x)` for every `J` with `T^J x > 2`". At the times at which the destination is at most 2,
  `P_C` is trivial for `C ≥ 2`, so the bound on the excursion of the family points follows without transitivity.
* `z16Seg` (statement `z16Seg_stmt`): its corollary ((Seg4) ⟹ (`F34.Seg4P`)).
* `autoWFSegP` (statement `autoWFSegP_stmt`): from a least-significant-digit `R`, build a machine recognizing `(τ, y) ≺ (t, x) :⟺ R y x` on four tracks
  (the machine `l3b_padClose`, which ignores trailing `(0, 0)`, on the `(y, x)` tracks), and reduce to `z16SegP`.
-/
import CollatzProof.Buchi.R3.F34.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.F34

open Collatz.Buchi TimeVarying AutoWF AutoWF2e

universe u

/-! ## The induction predicate, and parts that do not use transitivity -/

/-- The induction predicate `P*_C(t, x)`: `P_C(t + J, T^J x)` at every time `J` at which the destination exceeds 2. -/
def l3b_PCstar (C t x : ℕ) : Prop := ∀ J, 2 < T^[J] x → PC C (t + J) (T^[J] x)

/-- If `C ≥ 2`, then `P_C(t, x)` follows from `P*_C(t, x)` (if `x ≤ 2`, the orbit stays at most 2). -/
lemma l3b_PC_of_PCstar {C t x : ℕ} (hC : 2 ≤ C) (h : l3b_PCstar C t x) : PC C t x := by
  by_cases hx : 2 < x
  · have h0 := h 0 (by simpa using hx)
    simpa using h0
  · intro i
    have h1 := iter_small x (by omega) i
    have h2 : 1 ≤ max x (t + i) + 1 := by omega
    nlinarith

/-- Bound on the excursion of the family points (replacing `fam_bound_of_PC`; no transitivity, no intermediate condition, `C ≥ 2`). -/
lemma l3b_fam_bound {R : ℕ × ℕ → ℕ × ℕ → Prop} {C t x τ : ℕ} (hC : 2 ≤ C)
    (ih : ∀ τ' z, R (τ', z) (t, x) → l3b_PCstar C τ' z) {z : ℕ} (hz : R (τ, z) (t, x)) (J : ℕ) :
    ∀ i, T^[i] (T^[J] z) ≤ C * (max (T^[J] z) (τ + J + i) + 1) := by
  intro i
  by_cases hJ : 2 < T^[J] z
  · exact ih τ z hz J hJ i
  · have h1 := iter_small (T^[J] z) (by omega) i
    have h2 : 1 ≤ max (T^[J] z) (τ + J + i) + 1 := by omega
    nlinarith

/-- The point at the first long time (replacing `long_point`): the destination has at least 3 digits, so it exceeds 2 and lies below by (`F34.Seg4P`). -/
lemma l3b_long_point {R : ℕ × ℕ → ℕ × ℕ → Prop} (hseg : Seg4P R) {k N t x j0 : ℕ} (hk : 2 ≤ k)
    (hj0 : 1 ≤ j0)
    (hlong : (Nat.digits k (max x (t + j0))).length + N + 2 ≤ (Nat.digits k (T^[j0] x)).length) :
    R (t + j0, T^[j0] x) (t, x) ∧
      (Nat.digits k (t + j0)).length + N + 1 ≤ (Nat.digits k (T^[j0] x)).length ∧
      (Nat.digits k t).length + N + 1 ≤ (Nat.digits k (T^[j0] x)).length ∧
      (Nat.digits k x).length + N + 1 ≤ (Nat.digits k (T^[j0] x)).length := by
  have hW1 : 1 ≤ (Nat.digits k (max x (t + j0))).length := by
    have : max x (t + j0) ≠ 0 := by omega
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr this)
  have hlong3 : 3 ≤ (Nat.digits k (T^[j0] x)).length := by omega
  have hne : T^[j0] x ≠ 0 := by
    intro h0; rw [h0] at hlong3; simp at hlong3
  have h1 := Nat.base_pow_length_digits_le k (T^[j0] x) (by omega) hne
  have h2 : k ^ 3 ≤ k ^ (Nat.digits k (T^[j0] x)).length :=
    Nat.pow_le_pow_right (by omega) hlong3
  have h3 : k ^ 3 = k * (k * k) := by ring
  have h4 : 4 ≤ k * k := by nlinarith
  have h5 : k * (k * k) ≤ k * T^[j0] x := by omega
  have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
  have g1 := Nat.le_length_digits_le k (t + j0) (max x (t + j0)) (le_max_right _ _)
  have g2 := Nat.le_length_digits_le k t (max x (t + j0)) (le_trans (by omega) (le_max_right _ _))
  have g3 := Nat.le_length_digits_le k x (max x (t + j0)) (le_max_left _ _)
  exact ⟨hseg t x j0 hj0 (by omega), by omega, by omega, by omega⟩

/-- The orbit reaches a value at most 2 (replacing `orbit_hits4`): one step if `T x ≤ 2`, otherwise (`F34.Seg4P`) with `J = 1`. -/
lemma l3b_orbit_hits {R : ℕ × ℕ → ℕ × ℕ → Prop} (hwf : WellFounded R) (hseg : Seg4P R) :
    ∀ z, ∃ j, T^[j] z ≤ 2 := by
  intro z
  have key : ∀ p : ℕ × ℕ, ∃ j, T^[j] p.2 ≤ 2 := by
    intro p
    refine WellFounded.induction hwf (C := fun p : ℕ × ℕ => ∃ j, T^[j] p.2 ≤ 2) p ?_
    intro p ih
    by_cases hz : p.2 ≤ 2
    · exact ⟨0, hz⟩
    · by_cases h1 : T p.2 ≤ 2
      · exact ⟨1, by simpa using h1⟩
      · have hR : R (p.1 + 1, T^[1] p.2) p := hseg p.1 p.2 1 le_rfl (by simpa using (show 2 < T p.2 by omega))
        obtain ⟨j, hj⟩ := ih _ hR
        refine ⟨j + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        simpa using hj
  exact key (0, z)

/-- The induction step: from `P*_C` at the lower points and `P_C` at this point, `P*_C` at this point (`J ≥ 1` by (`F34.Seg4P`) and the induction hypothesis). -/
lemma l3b_PCstar_of_step {R : ℕ × ℕ → ℕ × ℕ → Prop} (hseg : Seg4P R) {C t x : ℕ}
    (ih : ∀ τ' z, R (τ', z) (t, x) → l3b_PCstar C τ' z) (hstep : PC C t x) :
    l3b_PCstar C t x := by
  intro J hJ
  rcases Nat.eq_zero_or_pos J with h0 | hpos
  · subst h0
    simpa using hstep
  · have h := ih (t + J) (T^[J] x) (hseg t x J hpos hJ) 0 (by simpa using hJ)
    simpa using h

/-! ## Copied bodies (even bases that are not powers of 2, base `2^e`)

Copies of `TimeVarying.no_long_even`, `key_tv`, `step_pow2`. The only changes: the hypotheses `htrans`, `hdesc`, `ih` are replaced
by the bound `hfb` on the excursion of the family points (in the form given by `l3b_fam_bound`), and the calls of `long_point` and `key_tv`. -/

lemma l3b_no_long_even {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (hev : k % 2 = 0)
    (hnp : ¬ ∃ e, k = 2 ^ e)
    {R : ℕ × ℕ → ℕ × ℕ → Prop} {A : DFA (ℕ × ℕ × ℕ × ℕ) σ} (hA : RelRecognized4 k R A)
    {C t x : ℕ}
    (hfb : ∀ τ' z, R (τ', z) (t, x) → ∀ J i, T^[i] (T^[J] z) ≤ C * (max (T^[J] z) (τ' + J + i) + 1))
    {τ y : ℕ} (hy : R (τ, y) (t, x))
    (hτ : (Nat.digits k τ).length + Fintype.card σ + 1 ≤ (Nat.digits k y).length)
    (ht : (Nat.digits k t).length + Fintype.card σ + 1 ≤ (Nat.digits k y).length)
    (hx : (Nat.digits k x).length + Fintype.card σ + 1 ≤ (Nat.digits k y).length) : False := by
  obtain ⟨f, l, p, P, Bv, Cv, hp, -, -, hCv, hacc, -, hval, -⟩ :=
    pump4 hk A ((hA τ y t x).mpr hy) hτ ht hx
  obtain ⟨β, hβ, hrec⟩ := pump_rec hk hp hCv hval
  have hfR : ∀ s, R (τ, f s) (t, x) := fun s => (hA τ (f s) t x).mp (hacc s)
  have hB : ∀ s J, (∀ m < J, 2 < T^[m] (f (s + 1))) →
      ∀ i, T^[i] (T^[J] (f (s + 1))) ≤ C * (max (T^[J] (f (s + 1))) (τ + J + i) + 1) :=
    fun s J _ => hfb τ (f (s + 1)) (hfR (s + 1)) J
  -- Factor the base as k = 2^a k'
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
  -- The linear formula for the values: b f t = b f 0 + β (k^(p t) - 1)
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
  exact family_even_tv C b hbodd ((b : ℤ) * f 0 - β) (β * 2 ^ h * w) w
    (by positivity) hw3 hwodd h hh1 (fun t => f (t + 1)) hfam hlow τ hB


theorem l3b_key_tv {σ : Type*} [Fintype σ] {e : ℕ} (he : 1 ≤ e) {R : ℕ × ℕ → ℕ × ℕ → Prop}
    {A : DFA (ℕ × ℕ × ℕ × ℕ) σ} (hA : RelRecognized4 (2 ^ e) R A)
    (C t x : ℕ)
    (hfb : ∀ τ' z, R (τ', z) (t, x) → ∀ J i, T^[i] (T^[J] z) ≤ C * (max (T^[J] z) (τ' + J + i) + 1))
    (τ y : ℕ) (hy : R (τ, y) (t, x))
    (hτ : (Nat.digits (2 ^ e) τ).length + Fintype.card σ + 1 ≤ (Nat.digits (2 ^ e) y).length)
    (ht : (Nat.digits (2 ^ e) t).length + Fintype.card σ + 1 ≤ (Nat.digits (2 ^ e) y).length)
    (hx : (Nat.digits (2 ^ e) x).length + Fintype.card σ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    3 ^ Drift2.q (y : ℤ) 1 (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card σ + 1))) <
      (2 ^ e) ^ Fintype.card σ := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  obtain ⟨f, l, p, P, Bv, Cv, hp1, hpc, hl, hCv, hacc, hf1, hval, hlow⟩ :=
    pump4 hk A ((hA τ y t x).mpr hy) hτ ht hx
  have hfR : ∀ s, R (τ, f s) (t, x) := fun s => (hA τ (f s) t x).mp (hacc s)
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
  have hB : ∀ s J, (∀ m < J, 2 < T^[m] (f s)) →
      ∀ i, T^[i] (T^[J] (f s)) ≤ C * (max (T^[J] (f s)) (τ + J + i) + 1) :=
    fun s J _ => hfb τ (f s) (hfR s) J
  obtain ⟨Q, hQ3, hQle⟩ :=
    family_bound_tv C bN hbodd a β₀ hβ (e * l) (e * p) hep f hfam hlow' τ hB
  have hqy : ∀ m, m ≤ e * l + e * p * 1 → Drift2.q (f 1 : ℤ) 1 m = Drift2.q a bN m := by
    intro m hm
    rw [← Drift2.q_mul (bN : ℤ) hbz (f 1) m, hfam 1]
    exact Drift2.q_agree _ hbz _ _ _ _ hm
  rw [hf1] at hqy
  have hm : e * ((Nat.digits (2 ^ e) y).length - (Fintype.card σ + 1)) ≤ e * l + e * p * 1 := by
    have h1 : (Nat.digits (2 ^ e) y).length - (Fintype.card σ + 1) ≤ l := by omega
    have h2 := Nat.mul_le_mul_left e h1
    omega
  rw [hqy _ hm]
  calc 3 ^ Drift2.q a bN (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card σ + 1)))
      ≤ 3 ^ Q := Nat.pow_le_pow_right (by norm_num) (hQle _)
    _ ≤ bN := hQ3
    _ < (2 ^ e) ^ p := by omega
    _ ≤ (2 ^ e) ^ Fintype.card σ := Nat.pow_le_pow_right (by omega) hpc



lemma l3b_step_pow2 {σ : Type*} [Fintype σ] {e : ℕ} (he : 1 ≤ e) {R : ℕ × ℕ → ℕ × ℕ → Prop}
    {A : DFA (ℕ × ℕ × ℕ × ℕ) σ} (hA : RelRecognized4 (2 ^ e) R A)
    (hseg : Seg4P R)
    (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card σ * ((2 ^ e) ^ (Fintype.card σ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    {t x : ℕ}
    (ih : ∀ τ' z, R (τ', z) (t, x) → l3b_PCstar (2 * (2 ^ e) ^ (2 * Fintype.card σ + 2) + KM) τ' z) :
    PC (2 * (2 ^ e) ^ (2 * Fintype.card σ + 2) + KM) t x := by
  set N := Fintype.card σ with hN
  set C := 2 * (2 ^ e) ^ (2 * N + 2) + KM with hC
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hCk : (2 ^ e) ^ (N + 2) ≤ C := by
    have : (2 ^ e) ^ (N + 2) ≤ (2 ^ e) ^ (2 * N + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine step_generic (N := N) hk hCk ?_
  intro j0 hj0 hgt hmin hlong i hi
  obtain ⟨hrel, hτ, ht, hx⟩ := l3b_long_point (k := 2 ^ e) (N := N) hseg hk hj0 hlong
  have hkey := l3b_key_tv he hA C t x (fun τ' z hz => l3b_fam_bound (by have := Nat.one_le_pow (2 * N + 2) (2 ^ e) (by positivity); omega) ih hz) (t + j0) (T^[j0] x) hrel hτ ht hx
  have hlo := long_orbit_of_key he KM hKM (T^[j0] x) (by omega) hkey (i - j0)
  rw [← Function.iterate_add_apply, show i - j0 + j0 = i by omega] at hlo
  set W := max x (t + i) with hW
  have hW' : max x (t + (j0 - 1)) ≤ W := max_le_max le_rfl (by omega)
  have hprev := lt_of_len_le hk (show (Nat.digits (2 ^ e) (T^[j0 - 1] x)).length ≤
    (Nat.digits (2 ^ e) (max x (t + (j0 - 1)))).length + (N + 1) by
      have := hmin (j0 - 1) (by omega); omega)
  have hstep : T^[j0] x ≤ 2 * T^[j0 - 1] x := by
    have : T^[j0] x = T (T^[j0 - 1] x) := by
      rw [← Function.iterate_succ_apply' T (j0 - 1) x]; congr 1; omega
    rw [this]; unfold T; split_ifs <;> omega
  have hkx : 2 ^ e * max x (t + (j0 - 1)) + 1 ≤ 2 ^ e * (W + 1) := by
    have := Nat.mul_le_mul_left (2 ^ e) hW'
    nlinarith
  have hy1 : T^[j0] x + 1 ≤ 2 * ((2 ^ e) ^ (N + 1) * (2 ^ e * (W + 1))) := by
    have := Nat.mul_le_mul_left ((2 ^ e) ^ (N + 1)) hkx
    omega
  have hfin : (2 ^ e) ^ N * (T^[j0] x + 1) ≤ 2 * (2 ^ e) ^ (2 * N + 2) * (W + 1) := by
    calc (2 ^ e) ^ N * (T^[j0] x + 1)
        ≤ (2 ^ e) ^ N * (2 * ((2 ^ e) ^ (N + 1) * (2 ^ e * (W + 1)))) := Nat.mul_le_mul_left _ hy1
      _ = 2 * (2 ^ e) ^ (2 * N + 2) * (W + 1) := by ring
  have hKMW : KM ≤ KM * (W + 1) := Nat.le_mul_of_pos_right _ (by omega)
  calc T^[i] x ≤ (2 ^ e) ^ N * (T^[j0] x + 1) + KM := hlo
    _ ≤ 2 * (2 ^ e) ^ (2 * N + 2) * (W + 1) + KM * (W + 1) := by omega
    _ = C * (W + 1) := by rw [hC]; ring



/-! ## Well-founded induction and the main theorem -/

/-- There is `C ≥ 2` such that `P*_C` holds at every point (replacing `exists_PC`; no transitivity). -/
lemma l3b_exists_PCstar {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ × ℕ → ℕ × ℕ → Prop} {A : DFA (ℕ × ℕ × ℕ × ℕ) σ} (hA : RelRecognized4 k R A)
    (hwf : WellFounded R) (hseg : Seg4P R) :
    ∃ C, 2 ≤ C ∧ ∀ p : ℕ × ℕ, l3b_PCstar C p.1 p.2 := by
  have hkC : 2 ≤ k ^ (Fintype.card σ + 2) := le_trans hk (Nat.le_self_pow (by omega) k)
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · by_cases hp2 : ∃ e, k = 2 ^ e
    · -- Base 2^e
      obtain ⟨e, rfl⟩ := hp2
      have he : 1 ≤ e := by
        by_contra h
        have : e = 0 := by omega
        subst this; simp at hk
      obtain ⟨KM, hKM⟩ := orbit_bdd_upto_tv (l3b_orbit_hits hwf hseg)
        ((2 ^ e) ^ Fintype.card σ * ((2 ^ e) ^ (Fintype.card σ + 1) + 1))
      have hC2 : 2 ≤ 2 * (2 ^ e) ^ (2 * Fintype.card σ + 2) + KM := by
        have := Nat.one_le_pow (2 * Fintype.card σ + 2) (2 ^ e) (by positivity)
        omega
      refine ⟨2 * (2 ^ e) ^ (2 * Fintype.card σ + 2) + KM, hC2, fun p => ?_⟩
      refine WellFounded.induction hwf
        (C := fun p : ℕ × ℕ =>
          l3b_PCstar (2 * (2 ^ e) ^ (2 * Fintype.card σ + 2) + KM) p.1 p.2) p ?_
      rintro ⟨t, x⟩ ih
      have ih' := fun τ' z (hz : R (τ', z) (t, x)) => ih (τ', z) hz
      exact l3b_PCstar_of_step hseg ih' (l3b_step_pow2 he hA hseg KM hKM ih')
    · -- Even bases that are not powers of 2
      refine ⟨k ^ (Fintype.card σ + 2), hkC, fun p => ?_⟩
      refine WellFounded.induction hwf
        (C := fun p : ℕ × ℕ => l3b_PCstar (k ^ (Fintype.card σ + 2)) p.1 p.2) p ?_
      rintro ⟨t, x⟩ ih
      have ih' := fun τ' z (hz : R (τ', z) (t, x)) => ih (τ', z) hz
      refine l3b_PCstar_of_step hseg ih' ?_
      refine step_generic (N := Fintype.card σ) hk le_rfl ?_
      intro j0 hj0 _ _ hlong
      obtain ⟨hrel, hτ, ht, hx⟩ := l3b_long_point hseg hk hj0 hlong
      exact (l3b_no_long_even hk hev hp2 hA (fun τ' z hz => l3b_fam_bound hkC ih' hz)
        hrel hτ ht hx).elim
  · -- Odd bases
    have hk3 : 3 ≤ k := by omega
    refine ⟨k ^ (Fintype.card σ + 2), hkC, fun p => ?_⟩
    refine WellFounded.induction hwf
      (C := fun p : ℕ × ℕ => l3b_PCstar (k ^ (Fintype.card σ + 2)) p.1 p.2) p ?_
    rintro ⟨t, x⟩ ih
    have ih' := fun τ' z (hz : R (τ', z) (t, x)) => ih (τ', z) hz
    refine l3b_PCstar_of_step hseg ih' ?_
    refine step_generic (N := Fintype.card σ) hk le_rfl ?_
    intro j0 hj0 _ _ hlong
    obtain ⟨hrel, hτ, ht, hx⟩ := l3b_long_point hseg hk hj0 hlong
    exact (no_long_odd hk3 hodd hA (fun τ' z hz => l3b_PC_of_PCstar hkC (ih' τ' z hz))
      hrel hτ ht hx).elim

/-- **The (`F34.Seg4P`) form of `z16_tv`**: a well-founded relation on `ℕ²` recognized with least-significant-digit alignment on four tracks does not satisfy
(`F34.Seg4P`) (every base `k ≥ 2`, no transitivity). -/
theorem z16SegP : z16SegP_stmt.{u} := by
  intro σ _ k hk R A hA hwf hseg
  obtain ⟨C, hC2, hC⟩ := l3b_exists_PCstar hk hA hwf hseg
  obtain ⟨a, ha2, hbig⟩ := exists_three_pow_gt C
  have h := l3b_PC_of_PCstar hC2 (hC (0, 2 ^ a - 1)) a
  change T^[a] (2 ^ a - 1) ≤ C * (max (2 ^ a - 1) (0 + a) + 1) at h
  rw [T_iter_mersenne a a le_rfl] at h
  have hlt : a < 2 ^ a := Nat.lt_two_pow_self
  rw [max_eq_left (by omega)] at h
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  rw [Nat.sub_self, pow_zero, mul_one, Nat.sub_add_cancel h1] at h
  omega

/-- **Corollary of `z16SegP` (the (Seg4) form)**. -/
theorem z16Seg : z16Seg_stmt.{u} :=
  fun hk _ _ hA hwf h4 => z16SegP hk hA hwf (seg4P_of_seg4 h4)

/-! ## Lifting a least-significant-digit relation to four tracks -/

/-- The machine ignoring trailing `(0, 0)`: the first component of the state is the current state of `N`, the second is the state of `N` just after
reading the last letter other than `(0, 0)`. It accepts if the second component is an accepting state of `N`. -/
def l3b_padClose {τ : Type*} (N : DFA (ℕ × ℕ) τ) : DFA (ℕ × ℕ) (τ × τ) where
  step q a := (N.step q.1 a, if a = (0, 0) then q.2 else N.step q.1 a)
  start := (N.start, N.start)
  accept := {q | q.2 ∈ N.accept}

lemma l3b_padClose_fst {τ : Type*} (N : DFA (ℕ × ℕ) τ) :
    ∀ (w : List (ℕ × ℕ)) (q : τ × τ), ((l3b_padClose N).evalFrom q w).1 = N.evalFrom q.1 w := by
  intro w
  induction w with
  | nil => intro q; rfl
  | cons a w ih =>
    intro q
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons, ih]
    rfl

lemma l3b_padClose_zeros {τ : Type*} (N : DFA (ℕ × ℕ) τ) :
    ∀ (m : ℕ) (q : τ × τ),
      ((l3b_padClose N).evalFrom q (List.replicate m (0, 0))).2 = q.2 := by
  intro m
  induction m with
  | zero => intro q; rfl
  | succ m ih =>
    intro q
    rw [List.replicate_succ, DFA.evalFrom_cons, ih]
    simp [l3b_padClose]

lemma l3b_padClose_last {τ : Type*} (N : DFA (ℕ × ℕ) τ) (w : List (ℕ × ℕ)) (a : ℕ × ℕ)
    (ha : a ≠ (0, 0)) (q : τ × τ) :
    ((l3b_padClose N).evalFrom q (w ++ [a])).2 = N.evalFrom q.1 (w ++ [a]) := by
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, DFA.evalFrom_singleton,
    DFA.evalFrom_singleton]
  show (if a = (0, 0) then _ else N.step ((l3b_padClose N).evalFrom q w).1 a) = _
  split_ifs with h0
  · exact absurd h0 ha
  · rw [l3b_padClose_fst]

/-- A digit word followed by `r` zeros is not a word ending in 0 when there is no padding (`r = 0`). -/
lemma l3b_digits_pad_ne {k : ℕ} (n r : ℕ) (l : List ℕ)
    (hl : Nat.digits k n ++ List.replicate r 0 = l ++ [0]) (hr : r = 0) : False := by
  subst hr
  rw [List.replicate_zero, List.append_nil] at hl
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hl
  have h := Nat.getLast_digit_ne_zero k hn
  simp only [hl, List.getLast_append_singleton] at h
  exact h rfl

/-- A pair word is empty or its last letter is not `(0, 0)`. -/
lemma l3b_encPair_last (k y x : ℕ) :
    encPair k y x = [] ∨ ∃ w a, encPair k y x = w ++ [a] ∧ a ≠ (0, 0) := by
  rcases List.eq_nil_or_concat (encPair k y x) with h | ⟨w, a, h⟩
  · exact Or.inl h
  · rw [List.concat_eq_append] at h
    refine Or.inr ⟨w, a, h, ?_⟩
    rintro rfl
    have h1 := map_fst_encPair k y x
    have h2 := map_snd_encPair k y x
    rw [h, List.map_append] at h1 h2
    simp only [List.map_cons, List.map_nil] at h1 h2
    rcases le_total (Nat.digits k x).length (Nat.digits k y).length with hle | hle
    · exact l3b_digits_pad_ne y _ _ h1.symm (by omega)
    · exact l3b_digits_pad_ne x _ _ h2.symm (by omega)

/-- The `(y, x)` tracks of a four-track word are the pair word followed by `(0, 0)`s. -/
lemma l3b_proj (k τ y t x : ℕ) :
    (encQuad k τ y t x).map (fun p => (p.2.1, p.2.2.2)) =
      encPair k y x ++ List.replicate (len4 k τ y t x -
        max (Nat.digits k y).length (Nat.digits k x).length) (0, 0) := by
  rw [← List.zip_map' (f := fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) (g := fun p => p.2.2.2),
    encQuad_track_y, encQuad_track_x]
  set M := max (Nat.digits k y).length (Nat.digits k x).length with hM
  obtain ⟨d, hd⟩ : ∃ d, len4 k τ y t x = M + d := ⟨len4 k τ y t x - M, by unfold len4; omega⟩
  rw [hd, Nat.add_sub_cancel_left, padTo_add M d _ (le_max_left _ _),
    padTo_add M d _ (le_max_right _ _),
    List.zip_append (by rw [length_padTo, length_padTo]; omega), List.zip_replicate']
  rfl

/-- The four-track machine: reads only the `(y, x)` tracks, with `l3b_padClose N`. -/
def l3b_lift4 {τ : Type*} (N : DFA (ℕ × ℕ) τ) : DFA (ℕ × ℕ × ℕ × ℕ) (τ × τ) where
  step q p := (l3b_padClose N).step q (p.2.1, p.2.2.2)
  start := (l3b_padClose N).start
  accept := (l3b_padClose N).accept

lemma l3b_lift4_evalFrom {τ : Type*} (N : DFA (ℕ × ℕ) τ) :
    ∀ (w : List (ℕ × ℕ × ℕ × ℕ)) (q : τ × τ),
      (l3b_lift4 N).evalFrom q w = (l3b_padClose N).evalFrom q (w.map (fun p => (p.2.1, p.2.2.2))) := by
  intro w
  induction w with
  | nil => intro q; rfl
  | cons p w ih =>
    intro q
    rw [DFA.evalFrom_cons, List.map_cons, DFA.evalFrom_cons, ih]
    rfl

/-- If `R` is recognized by `N` with least-significant-digit alignment, then `(τ, y) ≺ (t, x) :⟺ R y x` is recognized by `l3b_lift4 N` on four tracks. -/
lemma l3b_lift4_recognized {τ : Type*} {k : ℕ} {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}
    (hN : RelRecognizedBy k R N) :
    RelRecognized4 k (fun a b => R a.2 b.2) (l3b_lift4 N) := by
  intro τ' y t x
  show _ ↔ R y x
  rw [← hN y x, DFA.mem_accepts, DFA.mem_accepts]
  unfold DFA.eval
  rw [l3b_lift4_evalFrom, l3b_proj, DFA.evalFrom_of_append]
  show ((l3b_padClose N).evalFrom ((l3b_padClose N).evalFrom (N.start, N.start) (encPair k y x))
      (List.replicate _ (0, 0))).2 ∈ N.accept ↔ N.evalFrom N.start (encPair k y x) ∈ N.accept
  rw [l3b_padClose_zeros]
  rcases l3b_encPair_last k y x with h | ⟨w, a, h, ha⟩
  · rw [h]
    rfl
  · rw [h, l3b_padClose_last N w a ha]

/-- **The (Seg′) form of the least-significant-digit theorem**: a well-founded relation recognized in base `k ≥ 2` with least-significant-digit
alignment does not satisfy (Seg′) (every base `k ≥ 2`, no transitivity). Feed `(τ, y) ≺' (t, x) :⟺ y ≺ x` into `z16SegP`. -/
theorem autoWFSegP : autoWFSegP_stmt.{u} := by
  intro τ _ k hk R N hN hwf hP
  refine z16SegP.{u} hk (l3b_lift4_recognized hN)
    (InvImage.wf (fun p : ℕ × ℕ => p.2) hwf) ?_
  intro t z J hJ h2
  exact hP z J hJ h2

end Collatz.Buchi.R3.F34
