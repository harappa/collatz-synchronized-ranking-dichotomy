import CollatzProof.Buchi.R3.H7.U_L
import CollatzProof.Buchi.R3.H7.U_W

/-!
# Implementation of the module `U_B0` of `H7`

Writes `dense2`, `UB0.wv_of_fract2`, `b0_exists`, without `sorry`.
The imports are the upstream modules `U_L` (which includes `Defs`) and `U_W`.

* The `private` lemmas of `UB0`, `dense2` and `UB0.wv_of_fract2`: moved over unchanged (copies of the `private` lemmas of `F2.lean` of `F12`).
* `b0_exists` (its counterpart in the written proof): apply `dense2` with $\gamma = -1/e$, $K = e$ to get an interval $(a, a')$ and
  $p^{(r)}$ ($r < e$); apply `land_L` with $A = s = b = \alpha = 1$, $\kappa = 3$, $E = e$, $c = e(a + a')/2$, $\eta = e(a' - a)/2$;
  $N_0 := 3j_* + B + P + 1$ ($P := \sum_r p^{(r)}$). $b_0 := 1 + 3v$. Goodness is `good_of_reach` of `F12` ($b = 1$, $n_b = 0$).
  $\log_k(2^rb_0) = r/e + \log_kb_0$ (`UB0.logb_pow2`); from the window to the word by `UB0.wv_of_fract2`;
  recurrence by `topSt_wv` of `F12` and `UB0.rec_dsteps` (states reachable from a recurrent state are recurrent).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H7

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.F12

/-! ## Copies of the `private` lemmas of `F2.lean` of `F12` (only `wlo`, `whi` replaced by `mlo`, `mhi` of `Defs`) -/

namespace UB0

/-- Bounds on the number of digits of $p \ge 1$: $k^{\lvert p\rvert - 1} \le p < k^{\lvert p\rvert}$, $\lvert p\rvert \ge 1$. -/
private lemma nd_bounds {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    1 ≤ nd k p ∧ k ^ (nd k p - 1) ≤ p ∧ p < k ^ nd k p := by
  have hk1 : 1 < k := by omega
  have hD : 1 ≤ nd k p := by
    unfold nd
    rw [Nat.digits_def' hk1 (by omega)]; simp
  refine ⟨hD, ?_, Nat.lt_base_pow_length_digits hk1⟩
  exact (Nat.lt_digits_length_iff hk1 p (k := nd k p - 1)).mp (by unfold nd at hD ⊢; omega)

/-- Determining the number of digits: if $k^{n} \le p < k^{n+1}$, then $\lvert p\rvert = n + 1$. -/
private lemma nd_eq {k p n : ℕ} (hk : 2 ≤ k) (h1 : k ^ n ≤ p) (h2 : p < k ^ (n + 1)) :
    nd k p = n + 1 := by
  have hk1 : 1 < k := by omega
  apply le_antisymm
  · unfold nd; exact (Nat.digits_length_le_iff hk1 p).mpr h2
  · unfold nd; exact (Nat.lt_digits_length_iff hk1 p).mpr h1

/-- The window lies in $[0, 1]$ and is nonempty. -/
private lemma win_unit {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    0 ≤ mlo k p ∧ mlo k p < mhi k p ∧ mhi k p ≤ 1 := by
  obtain ⟨hD, hlo, hhi⟩ := nd_bounds hk hp
  have hkR : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0R : (0 : ℝ) < k := by linarith
  have hp0R : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hDR : ((nd k p - 1 : ℕ) : ℝ) = (nd k p : ℝ) - 1 := by
    rw [Nat.cast_sub hD]; simp
  refine ⟨?_, ?_, ?_⟩
  · unfold mlo
    have h1 : ((k ^ (nd k p - 1) : ℕ) : ℝ) ≤ p := by exact_mod_cast hlo
    have h2 := Real.logb_le_logb_of_le hkR (by positivity) h1
    rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hkR, mul_one, hDR] at h2
    linarith
  · unfold mlo mhi
    have := Real.logb_lt_logb hkR hp0R (by linarith : (p : ℝ) < p + 1)
    linarith
  · unfold mhi
    have h1 : (p : ℝ) + 1 ≤ ((k ^ nd k p : ℕ) : ℝ) := by exact_mod_cast hhi
    have h2 := Real.logb_le_logb_of_le hkR (by linarith) h1
    rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hkR, mul_one] at h2
    linarith

/-- The fractional part of a point in the interior of the window shifted by an integer $z$ lies in the interior of the window. -/
private lemma fract_of_win {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) {z : ℤ} {θ : ℝ}
    (h1 : z + mlo k p < θ) (h2 : θ < z + mhi k p) :
    mlo k p < Int.fract θ ∧ Int.fract θ < mhi k p := by
  obtain ⟨h0, -, h3⟩ := win_unit hk hp
  have hfl : ⌊θ⌋ = z := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  rw [← Int.self_sub_floor, hfl]
  constructor <;> linarith

/-- Extending the prefix down shrinks the window: for $p = \omega(p_0)$, $[\mathrm{lo}_p, \mathrm{hi}_p] \subseteq [\mathrm{lo}_{p_0}, \mathrm{hi}_{p_0}]$. -/
private lemma win_ext {τ : Type*} {k : ℕ} (hk : 2 ≤ k) (N : DFA (ℕ × ℕ) τ) {w : List ℕ} (hw : Dig k w)
    {p0 : ℕ} (hp0 : 1 ≤ p0) :
    mlo k p0 ≤ mlo k (wv k w p0) ∧ mhi k (wv k w p0) ≤ mhi k p0 := by
  have hkR : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0R : (0 : ℝ) < k := by linarith
  have hp0R : (0 : ℝ) < p0 := by exact_mod_cast (by omega : 0 < p0)
  have hnd := (topSt_wv hk N hw hp0).2
  have hlt : Nat.ofDigits k w < k ^ w.length := Nat.ofDigits_lt_base_pow_length (by omega) hw
  have hkm : (0 : ℝ) < (k : ℝ) ^ w.length := by positivity
  have e : ∀ x : ℝ, 0 < x → Real.logb k ((k : ℝ) ^ w.length * x) = w.length + Real.logb k x := by
    intro x hx
    rw [Real.logb_mul hkm.ne' hx.ne', Real.logb_pow, Real.logb_self_eq_one hkR, mul_one]
  have hwv : ((wv k w p0 : ℕ) : ℝ) = (k : ℝ) ^ w.length * p0 + ((Nat.ofDigits k w : ℕ) : ℝ) := by
    simp only [wv, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  have hltR : ((Nat.ofDigits k w : ℕ) : ℝ) + 1 ≤ (k : ℝ) ^ w.length := by exact_mod_cast hlt
  have hof0 : (0 : ℝ) ≤ ((Nat.ofDigits k w : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold mlo mhi
  rw [hnd, Nat.cast_add]
  constructor
  · have h1 : (k : ℝ) ^ w.length * p0 ≤ (wv k w p0 : ℝ) := by rw [hwv]; linarith
    have h2 := Real.logb_le_logb_of_le hkR (by positivity) h1
    rw [e _ hp0R] at h2
    linarith
  · have h1 : (wv k w p0 : ℝ) + 1 ≤ (k : ℝ) ^ w.length * (p0 + 1) := by
      rw [hwv]; nlinarith
    have h2 := Real.logb_le_logb_of_le hkR (by positivity) h1
    rw [e _ (by linarith)] at h2
    linarith

/-- Every open interval contains a small window shifted by an integer. -/
private lemma small_win {k : ℕ} (hk : 2 ≤ k) {a b : ℝ} (hab : a < b) :
    ∃ p0 : ℕ, 1 ≤ p0 ∧ ∃ z : ℤ, a < z + mlo k p0 ∧ z + mhi k p0 < b := by
  have hkR : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0R : (0 : ℝ) < k := by linarith
  set ε := b - a with hε
  have hε0 : 0 < ε := by linarith
  set c := (a + b) / 2 with hc
  set z := ⌊c⌋ with hz
  set y := Int.fract c with hy
  have hy0 : 0 ≤ y := Int.fract_nonneg c
  have hy1 : y < 1 := Int.fract_lt_one c
  have hcz : c = z + y := by rw [hy, ← Int.self_sub_floor]; ring
  have hkε : 1 < (k : ℝ) ^ (ε / 2) := Real.one_lt_rpow hkR (by linarith)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ((k : ℝ) ^ (ε / 2) - 1))
  have hkN0 : N0 < k ^ N0 := Nat.lt_pow_self (by omega)
  have hkN0R : (N0 : ℝ) < (k : ℝ) ^ N0 := by exact_mod_cast hkN0
  set X : ℝ := (k : ℝ) ^ ((N0 : ℝ) + y) with hX
  have hXlo : (k : ℝ) ^ N0 ≤ X := by
    rw [hX, Real.rpow_add hk0R, Real.rpow_natCast]
    have : 1 ≤ (k : ℝ) ^ y := Real.one_le_rpow hkR.le hy0
    nlinarith [(by positivity : (0 : ℝ) < (k : ℝ) ^ N0)]
  have hXhi : X < (k : ℝ) ^ (N0 + 1) := by
    rw [hX, ← Real.rpow_natCast]
    apply Real.rpow_lt_rpow_of_exponent_lt hkR
    push_cast; linarith
  set p0 := ⌊X⌋₊ with hp0
  have hX0 : 0 ≤ X := by positivity
  have hp0X : (p0 : ℝ) ≤ X := Nat.floor_le hX0
  have hXp0 : X < (p0 : ℝ) + 1 := Nat.lt_floor_add_one X
  have hp0lo : k ^ N0 ≤ p0 := Nat.le_floor (by exact_mod_cast hXlo)
  have hp0hi : p0 < k ^ (N0 + 1) := by
    have : (p0 : ℝ) < ((k ^ (N0 + 1) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hp01 : 1 ≤ p0 := le_trans (Nat.one_le_pow _ _ (by omega)) hp0lo
  have hp0R : (0 : ℝ) < p0 := by exact_mod_cast (by omega : 0 < p0)
  have hnd := nd_eq hk hp0lo hp0hi
  have hlo : mlo k p0 ≤ y := by
    unfold mlo; rw [hnd]; push_cast
    have h1 := Real.logb_le_logb_of_le hkR hp0R hp0X
    rw [hX, Real.logb_rpow hk0R hkR.ne'] at h1
    linarith
  have hhi : y < mhi k p0 := by
    unfold mhi; rw [hnd]; push_cast
    have h1 := Real.logb_lt_logb hkR (by positivity) hXp0
    rw [hX, Real.logb_rpow hk0R hkR.ne'] at h1
    linarith
  have hwidth : mhi k p0 - mlo k p0 < ε / 2 := by
    unfold mhi mlo
    have e : Real.logb k ((p0 : ℝ) + 1) - ((nd k p0 : ℝ) - 1) - (Real.logb k p0 - ((nd k p0 : ℝ) - 1))
        = Real.logb k (1 + 1 / (p0 : ℝ)) := by
      rw [show (1 : ℝ) + 1 / p0 = ((p0 : ℝ) + 1) / p0 by field_simp]
      rw [Real.logb_div (by linarith) hp0R.ne']; ring
    rw [e]
    have hbig : 1 / ((k : ℝ) ^ (ε / 2) - 1) < p0 := by
      have : ((k ^ N0 : ℕ) : ℝ) ≤ p0 := by exact_mod_cast hp0lo
      push_cast at this; linarith
    have h1 : 1 + 1 / (p0 : ℝ) < (k : ℝ) ^ (ε / 2) := by
      have hd : 0 < (k : ℝ) ^ (ε / 2) - 1 := by linarith
      have : 1 / (p0 : ℝ) < (k : ℝ) ^ (ε / 2) - 1 := by
        rw [div_lt_iff₀ hp0R]
        rw [div_lt_iff₀ hd] at hbig
        linarith
      linarith
    have h2 := Real.logb_lt_logb hkR (by positivity) h1
    rwa [Real.logb_rpow hk0R hkR.ne'] at h2
  refine ⟨p0, hp01, z, ?_, ?_⟩
  · have : c = a + ε / 2 := by rw [hc, hε]; ring
    linarith
  · have : c = b - ε / 2 := by rw [hc, hε]; ring
    linarith

/-- Every open interval contains the window (shifted by an integer) of a prefix reaching a recurrent state. -/
private lemma rec_win {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (N : DFA (ℕ × ℕ) τ) {a b : ℝ}
    (hab : a < b) :
    ∃ p : ℕ, 1 ≤ p ∧ Recurrent (dstep N) (fun d => d < k) (topSt N k p) ∧
      ∃ z : ℤ, a < z + mlo k p ∧ z + mhi k p < b := by
  obtain ⟨p0, hp0, z, h1, h2⟩ := small_win hk hab
  obtain ⟨s', ⟨n, w', hw'A, -, hw'⟩, hrec⟩ := exists_recurrent (dstep N) (fun d => d < k) (topSt N k p0)
  have hw : Dig k w'.reverse := fun d hd => hw'A d (List.mem_reverse.mp hd)
  have hst := (topSt_wv hk N hw hp0).1
  have hext := win_ext hk N hw hp0
  refine ⟨wv k w'.reverse p0, ?_, ?_, z, by linarith [hext.1], by linarith [hext.2]⟩
  · unfold wv
    have : 1 ≤ k ^ w'.reverse.length := Nat.one_le_pow _ _ (by omega)
    have : 1 ≤ k ^ w'.reverse.length * p0 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  · rw [hst, List.reverse_reverse]
    unfold dsteps; rw [hw']; exact hrec

/-- The body of `F12.f2_dense`: shrink the interval $K$ times. -/
private lemma dense_aux2 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (N : DFA (ℕ × ℕ) τ) (γ : ℝ) :
    ∀ K : ℕ, ∃ a b : ℝ, a < b ∧ ∀ j, j < K → ∃ pj, 1 ≤ pj ∧
      Recurrent (dstep N) (fun d => d < k) (topSt N k pj) ∧
      ∀ x : ℝ, a < x → x < b → mlo k pj < Int.fract (x - j * γ) ∧ Int.fract (x - j * γ) < mhi k pj := by
  intro K
  induction K with
  | zero => exact ⟨0, 1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ K ih =>
    obtain ⟨a, b, hab, hj⟩ := ih
    obtain ⟨p, hp, hrec, z, h1, h2⟩ := rec_win hk N (a := a - K * γ) (b := b - K * γ) (by linarith)
    obtain ⟨-, hlh, -⟩ := win_unit hk hp
    refine ⟨z + mlo k p + K * γ, z + mhi k p + K * γ, by linarith, fun j hjK => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjK with hjl | hje
    · obtain ⟨pj, hpj, hrj, hwj⟩ := hj j hjl
      exact ⟨pj, hpj, hrj, fun x hx1 hx2 => hwj x (by linarith) (by linarith)⟩
    · subst hje
      refine ⟨p, hp, hrec, fun x hx1 hx2 => fract_of_win hk hp (z := z) ?_ ?_⟩ <;> linarith

/-- If $pk^m \le u < (p+1)k^m$, then $u = \omega(p)$ with $\lvert\omega\rvert = m$. -/
private lemma wv_of_bounds {k p m u : ℕ} (hk : 2 ≤ k) (h1 : p * k ^ m ≤ u)
    (h2 : u < (p + 1) * k ^ m) : ∃ w, Dig k w ∧ w.length = m ∧ u = wv k w p := by
  refine ⟨lw k m (u - p * k ^ m), lw_dig (by omega) _ _, lw_length _ _ _, ?_⟩
  unfold wv
  rw [lw_length, ofDigits_lw hk, Nat.mod_eq_of_lt (by rw [add_mul, one_mul] at h2; omega)]
  rw [mul_comm]; omega

/-- From the mantissa window to a word: if $X \ge p + 1$ and $\{\log_k X\}$ is in the interior of the window of $p$, then $X = \omega(p)$ and
$X < (p+1)k^{\lvert\omega\rvert}$. -/
theorem wv_of_fract2 {k p X : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hX : p + 1 ≤ X)
    (h1 : mlo k p < Int.fract (Real.logb k X)) (h2 : Int.fract (Real.logb k X) < mhi k p) :
    ∃ w, Dig k w ∧ X = wv k w p ∧ X < (p + 1) * k ^ w.length := by
  have hkR : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0R : (0 : ℝ) < k := by linarith
  have hp0R : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hXR : ((p : ℝ) + 1) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  set Z := ⌊Real.logb k (X : ℝ)⌋ with hZ
  have hlog : Real.logb k (X : ℝ) = Z + Int.fract (Real.logb k (X : ℝ)) := by
    rw [← Int.self_sub_floor]; ring
  set mz : ℤ := Z - nd k p + 1 with hmz
  have hlo : Real.logb k (p : ℝ) < Real.logb k (X : ℝ) - mz := by
    unfold mlo at h1; rw [hmz]; push_cast; linarith
  have hhi : Real.logb k (X : ℝ) - mz < Real.logb k ((p : ℝ) + 1) := by
    unfold mhi at h2; rw [hmz]; push_cast; linarith
  have hkmz : (0 : ℝ) < (k : ℝ) ^ (mz : ℝ) := Real.rpow_pos_of_pos hk0R _
  have hval : (k : ℝ) ^ (Real.logb k (X : ℝ) - mz) = X / (k : ℝ) ^ (mz : ℝ) := by
    rw [Real.rpow_sub hk0R, Real.rpow_logb hk0R hkR.ne' hX0]
  have hA : (p : ℝ) < X / (k : ℝ) ^ (mz : ℝ) := by
    rw [← hval]
    calc (p : ℝ) = (k : ℝ) ^ Real.logb k (p : ℝ) := (Real.rpow_logb hk0R hkR.ne' hp0R).symm
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hkR hlo
  have hB : X / (k : ℝ) ^ (mz : ℝ) < (p : ℝ) + 1 := by
    rw [← hval]
    calc _ < (k : ℝ) ^ Real.logb k ((p : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt hkR hhi
      _ = (p : ℝ) + 1 := Real.rpow_logb hk0R hkR.ne' (by linarith)
  rw [lt_div_iff₀ hkmz] at hA
  rw [div_lt_iff₀ hkmz] at hB
  have hmz0 : 0 ≤ mz := by
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have hle : (mz : ℝ) ≤ -1 := by exact_mod_cast (by omega : mz ≤ -1)
    have h3 : (k : ℝ) ^ (mz : ℝ) ≤ (k : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hkR.le hle
    rw [Real.rpow_neg_one] at h3
    have h4 : (k : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact_mod_cast hk
    have : (X : ℝ) < (p + 1) * (1 / 2) := by nlinarith
    linarith
  set m := mz.toNat with hm
  have hmR : ((m : ℕ) : ℝ) = (mz : ℝ) := by rw [hm]; exact_mod_cast Int.toNat_of_nonneg hmz0
  rw [← hmR, Real.rpow_natCast] at hA hB
  have hA' : p * k ^ m ≤ X := by
    have : ((p * k ^ m : ℕ) : ℝ) < X := by push_cast; linarith
    exact_mod_cast this.le
  have hB' : X < (p + 1) * k ^ m := by
    have : (X : ℝ) < (((p + 1) * k ^ m : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨w, hw, hwl, hXw⟩ := wv_of_bounds hk hA' hB'
  exact ⟨w, hw, hXw, by rw [hwl]; exact hB'⟩

end UB0

open UB0

/-- A public copy of the `private` `dense_aux` of `F12` (step 1 of the written proof; $\gamma$ may also be rational). -/
theorem dense2 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (N : DFA (ℕ × ℕ) τ) (γ : ℝ) :
    ∀ K : ℕ, ∃ a b : ℝ, a < b ∧ ∀ j, j < K → ∃ pj, 1 ≤ pj ∧
      Recurrent (dstep N) (fun d => d < k) (topSt N k pj) ∧
      ∀ x : ℝ, a < x → x < b → mlo k pj < Int.fract (x - j * γ) ∧ Int.fract (x - j * γ) < mhi k pj :=
  dense_aux2 hk N γ

namespace UB0

/-- States reachable from a recurrent state (by words of digits less than `k`) are recurrent (the components are closed). -/
lemma rec_dsteps {τ : Type*} {k : ℕ} (N : DFA (ℕ × ℕ) τ) {s : Set τ}
    (hs : Recurrent (dstep N) (fun d => d < k) s) {w : List ℕ} (hw : Dig k w) :
    Recurrent (dstep N) (fun d => d < k) (dsteps N s w) := by
  have hr : Reach (dstep N) (fun d => d < k) s (dsteps N s w) := ⟨w.length, w, hw, rfl, rfl⟩
  intro s' hs'
  exact f0a_reach_trans (dstep N) (fun d => d < k) (hs s' (f0a_reach_trans (dstep N) _ hr hs')) hr

/-- The logarithm to base $k = 2^e$: $\log_k y = \log_2 y / e$. -/
lemma logb_pow2 {k e : ℕ} (he : 1 ≤ e) (hk : k = 2 ^ e) (y : ℝ) :
    Real.logb k y = Real.logb 2 y / e := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hkR : ((k : ℕ) : ℝ) = (2 : ℝ) ^ e := by rw [hk]; push_cast; ring
  unfold Real.logb
  rw [hkR, Real.log_pow]
  field_simp

end UB0

/-- **The lemma `b0_exists`** (written proof). Base $k = 2^e$ ($e \ge 1$). A good $b_0$ with $3 \nmid b_0$ such that $s(2^rb_0)$ is recurrent
for all $r < e$. -/
theorem b0_exists {τ : Type*} [Fintype τ] {k e : ℕ} (he : 1 ≤ e) (hk : k = 2 ^ e)
    (N : DFA (ℕ × ℕ) τ) (B : ℕ) :
    ∃ b0, Good B b0 ∧ ¬ 3 ∣ b0 ∧
      ∀ r, r < e → Recurrent (dstep N) (fun d => d < k) (topSt N k (2 ^ r * b0)) := by
  have hk2 : 2 ≤ k := by
    rw [hk]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  -- Step 1: nested intervals (`dense2` with $\gamma = -1/e$, $K = e$)
  obtain ⟨a, a', haa, hwin⟩ := dense2 hk2 N (-(1 / (e : ℝ))) e
  have hwin' : ∀ r, ∃ pr, r < e → (1 ≤ pr ∧ Recurrent (dstep N) (fun d => d < k) (topSt N k pr) ∧
      ∀ x : ℝ, a < x → x < a' →
        mlo k pr < Int.fract (x - r * (-(1 / (e : ℝ)))) ∧
          Int.fract (x - r * (-(1 / (e : ℝ)))) < mhi k pr) := by
    intro r
    by_cases hr : r < e
    · obtain ⟨pr, h1, h2, h3⟩ := hwin r hr
      exact ⟨pr, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose pf hpf using hwin'
  set P := ∑ r ∈ Finset.range e, pf r with hP
  have hPr : ∀ r, r < e → pf r ≤ P := fun r hr =>
    Finset.single_le_sum (f := pf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
  -- Step 2: the landing lemma with $A = s = b = \alpha = 1$, $\kappa = 3$, $E = e$
  obtain ⟨jstar, hL⟩ := land_L 1 1 1 1 3 e le_rfl (by norm_num) (by norm_num) he
    ((e : ℝ) * (a + a') / 2) ((e : ℝ) * (a' - a) / 2) (by
      have : 0 < a' - a := by linarith
      exact div_pos (mul_pos heR this) two_pos)
  obtain ⟨v, j, F, hj, hF, hT, z, hz⟩ := hL (3 * jstar + B + P + 1)
  set b0 := 1 + 3 ^ 1 * v with hb0
  have hT' : T^[j] b0 = 2 ^ F * 1 := hT
  have hb03 : ¬ 3 ∣ b0 := by rw [hb0]; omega
  have hb01 : 1 ≤ b0 := by rw [hb0]; omega
  -- $b_0 \ge 2^{F - j}$
  have hbig : 2 ^ (F - j) ≤ b0 := by
    have h1 := h7_T_iter_le j b0
    rw [hT', mul_one] at h1
    have h2 : 2 ^ F = 2 ^ j * 2 ^ (F - j) := by rw [← pow_add]; congr 1; omega
    rw [h2] at h1
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hPb : P + 1 ≤ b0 := by
    have h1 : P + 1 < 2 ^ (P + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (P + 1) ≤ 2 ^ (F - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- good
  have hgood : Good B b0 := by
    apply good_of_reach (b := 1) (nb := 0) (f := F) (t := j) (C := jstar) le_rfl (Nat.zero_le _)
      rfl hT' hj (by omega)
    have h1 : B < 2 ^ B := Nat.lt_two_pow_self
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨b0, hgood, hb03, fun r hr => ?_⟩
  obtain ⟨hp1, hrec, hw⟩ := hpf r hr
  -- Logarithms: $\log_k b_0 - z \in (a, a')$
  have hb0R : ((b0 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * (v : ℝ) := by
    rw [hb0]; push_cast; ring
  rw [← hb0R, abs_lt] at hz
  have hlk := UB0.logb_pow2 he hk (b0 : ℝ)
  set lam0 := Real.logb k (b0 : ℝ) - z with hlam0
  have hlam1 : a < lam0 := by
    rw [hlam0, hlk, lt_sub_iff_add_lt, lt_div_iff₀ heR]
    nlinarith [hz.1]
  have hlam2 : lam0 < a' := by
    rw [hlam0, hlk, sub_lt_iff_lt_add, div_lt_iff₀ heR]
    nlinarith [hz.2]
  have hfr := hw lam0 hlam1 hlam2
  have hX : Real.logb k (((2 ^ r * b0 : ℕ) : ℕ) : ℝ) = lam0 - r * (-(1 / (e : ℝ))) + z := by
    have hb0pos : (0 : ℝ) < (b0 : ℝ) := by exact_mod_cast hb01
    rw [Nat.cast_mul, Nat.cast_pow, Real.logb_mul (by positivity) hb0pos.ne', Real.logb_pow,
      Nat.cast_ofNat, UB0.logb_pow2 he hk 2, Real.logb_self_eq_one (by norm_num), hlam0]
    ring
  rw [show lam0 - r * (-(1 / (e : ℝ))) = Real.logb k (((2 ^ r * b0 : ℕ) : ℕ) : ℝ) - z by rw [hX]; ring,
    Int.fract_sub_intCast] at hfr
  have hXp : pf r + 1 ≤ 2 ^ r * b0 := by
    have h1 := hPr r hr
    have h2 : b0 ≤ 2 ^ r * b0 := Nat.le_mul_of_pos_left b0 (by positivity)
    omega
  obtain ⟨w, hwd, hXw, -⟩ := UB0.wv_of_fract2 hk2 hp1 hXp hfr.1 hfr.2
  rw [hXw, (topSt_wv hk2 N hwd hp1).1]
  exact UB0.rec_dsteps N hrec (fun d hd => hwd d (List.mem_reverse.mp hd))

end Collatz.Buchi.R3.H7
