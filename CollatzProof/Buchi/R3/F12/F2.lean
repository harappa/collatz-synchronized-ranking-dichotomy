import CollatzProof.Buchi.R3.F12.F0E

/-!
# Module `F12.F2` of `R3/F12` (`thm2sharp`)

Proves `F12.thm2sharp`.

Outline of the proof:
* `F12.f2_dense`: instead of an intersection of open dense sets (Baire), an induction that shrinks an interval $K$ times. Every open interval contains
  the window (shifted by an integer) of a prefix reaching a recurrent state (the window of a sufficiently long prefix is small, and extending the prefix
  downward shrinks the window; the extending word is taken by `F12.exists_recurrent`).
* `F12.f2_climb`: stage 2 (an arithmetic progression with $3^{n+1} \mid 2^f + 1$, and rotation; `F12.good_of_reach`).
* thm2sharp: stage 0 (`F12.chain12`), stage 3 (minimal elements of a finite window), stage 4 (CL, `F12.target`, `F12.pres`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F12

open Collatz.Buchi Collatz.Buchi.TopShort

/-- The lower end of the window, $\log_k p - (\lvert p\rvert - 1)$. -/
private noncomputable def wlo (k p : ℕ) : ℝ := Real.logb k p - ((nd k p : ℝ) - 1)

/-- The upper end of the window, $\log_k (p + 1) - (\lvert p\rvert - 1)$. -/
private noncomputable def whi (k p : ℕ) : ℝ := Real.logb k ((p : ℝ) + 1) - ((nd k p : ℝ) - 1)

/-- Bounds on the number of digits of $p \ge 1$: $k^{\lvert p\rvert - 1} \le p < k^{\lvert p\rvert}$ and $\lvert p\rvert \ge 1$. -/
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
    0 ≤ wlo k p ∧ wlo k p < whi k p ∧ whi k p ≤ 1 := by
  obtain ⟨hD, hlo, hhi⟩ := nd_bounds hk hp
  have hkR : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0R : (0 : ℝ) < k := by linarith
  have hp0R : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hDR : ((nd k p - 1 : ℕ) : ℝ) = (nd k p : ℝ) - 1 := by
    rw [Nat.cast_sub hD]; simp
  refine ⟨?_, ?_, ?_⟩
  · unfold wlo
    have h1 : ((k ^ (nd k p - 1) : ℕ) : ℝ) ≤ p := by exact_mod_cast hlo
    have h2 := Real.logb_le_logb_of_le hkR (by positivity) h1
    rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hkR, mul_one, hDR] at h2
    linarith
  · unfold wlo whi
    have := Real.logb_lt_logb hkR hp0R (by linarith : (p : ℝ) < p + 1)
    linarith
  · unfold whi
    have h1 : (p : ℝ) + 1 ≤ ((k ^ nd k p : ℕ) : ℝ) := by exact_mod_cast hhi
    have h2 := Real.logb_le_logb_of_le hkR (by linarith) h1
    rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hkR, mul_one] at h2
    linarith

/-- The fractional part of an interior point of the window shifted by an integer $z$ lies in the interior of the window. -/
private lemma fract_of_win {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) {z : ℤ} {θ : ℝ}
    (h1 : z + wlo k p < θ) (h2 : θ < z + whi k p) :
    wlo k p < Int.fract θ ∧ Int.fract θ < whi k p := by
  obtain ⟨h0, -, h3⟩ := win_unit hk hp
  have hfl : ⌊θ⌋ = z := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  rw [← Int.self_sub_floor, hfl]
  constructor <;> linarith

/-- Extending the prefix downward shrinks the window: if $p = \omega(p_0)$, then $[\mathrm{lo}_p, \mathrm{hi}_p] \subseteq [\mathrm{lo}_{p_0}, \mathrm{hi}_{p_0}]$. -/
private lemma win_ext {τ : Type*} {k : ℕ} (hk : 2 ≤ k) (N : DFA (ℕ × ℕ) τ) {w : List ℕ} (hw : Dig k w)
    {p0 : ℕ} (hp0 : 1 ≤ p0) :
    wlo k p0 ≤ wlo k (wv k w p0) ∧ whi k (wv k w p0) ≤ whi k p0 := by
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
  unfold wlo whi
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
    ∃ p0 : ℕ, 1 ≤ p0 ∧ ∃ z : ℤ, a < z + wlo k p0 ∧ z + whi k p0 < b := by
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
  have hlo : wlo k p0 ≤ y := by
    unfold wlo; rw [hnd]; push_cast
    have h1 := Real.logb_le_logb_of_le hkR hp0R hp0X
    rw [hX, Real.logb_rpow hk0R hkR.ne'] at h1
    linarith
  have hhi : y < whi k p0 := by
    unfold whi; rw [hnd]; push_cast
    have h1 := Real.logb_lt_logb hkR (by positivity) hXp0
    rw [hX, Real.logb_rpow hk0R hkR.ne'] at h1
    linarith
  have hwidth : whi k p0 - wlo k p0 < ε / 2 := by
    unfold whi wlo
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
      ∃ z : ℤ, a < z + wlo k p ∧ z + whi k p < b := by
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
private lemma dense_aux {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (N : DFA (ℕ × ℕ) τ) (γ : ℝ) :
    ∀ K : ℕ, ∃ a b : ℝ, a < b ∧ ∀ j, j < K → ∃ pj, 1 ≤ pj ∧
      Recurrent (dstep N) (fun d => d < k) (topSt N k pj) ∧
      ∀ x : ℝ, a < x → x < b → wlo k pj < Int.fract (x - j * γ) ∧ Int.fract (x - j * γ) < whi k pj := by
  intro K
  induction K with
  | zero => exact ⟨0, 1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ K ih =>
    obtain ⟨a, b, hab, hj⟩ := ih
    obtain ⟨p, hp, hrec, z, h1, h2⟩ := rec_win hk N (a := a - K * γ) (b := b - K * γ) (by linarith)
    obtain ⟨-, hlh, -⟩ := win_unit hk hp
    refine ⟨z + wlo k p + K * γ, z + whi k p + K * γ, by linarith, fun j hjK => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjK with hjl | hje
    · obtain ⟨pj, hpj, hrj, hwj⟩ := hj j hjl
      exact ⟨pj, hpj, hrj, fun x hx1 hx2 => hwj x (by linarith) (by linarith)⟩
    · subst hje
      refine ⟨p, hp, hrec, fun x hx1 hx2 => fract_of_win hk hp (z := z) ?_ ?_⟩ <;> linarith

/-- **`F12.f2_dense`** (stage 1, part A of this module): the union $U$ of the windows of prefixes reaching recurrent states is open and dense, so
$V = \bigcap_{j<K}(U + j\gamma)$ is nonempty. Its point $\mu^*$, a margin $\eta$, and for each $j$ a prefix $p_j$:
if $\theta$ is within $\eta$ of $\mu^* - j\gamma$, then $\{\theta\}$ lies in the interior of the window $I_{p_j}$ of $p_j$. -/
theorem f2_dense {τ : Type*} [Fintype τ] {k : ℕ} (hk : NotPowTwo k) (N : DFA (ℕ × ℕ) τ) (K : ℕ) :
    ∃ μ η : ℝ, 0 < η ∧ ∀ j, j < K → ∃ pj, 1 ≤ pj ∧
      Recurrent (dstep N) (fun d => d < k) (topSt N k pj) ∧
      ∀ θ : ℝ, |θ - (μ - j * Real.logb k 2)| < η →
        Real.logb k pj - ((nd k pj : ℝ) - 1) < Int.fract θ ∧
          Int.fract θ < Real.logb k (pj + 1) - ((nd k pj : ℝ) - 1) := by
  obtain ⟨a, b, hab, hj⟩ := dense_aux hk.1 N (Real.logb k 2) K
  refine ⟨(a + b) / 2, (b - a) / 2, by linarith, fun j hjK => ?_⟩
  obtain ⟨pj, hpj, hrj, hwj⟩ := hj j hjK
  refine ⟨pj, hpj, hrj, fun θ hθ => ?_⟩
  rw [abs_lt] at hθ
  have := hwj (θ + j * Real.logb k 2) (by linarith) (by linarith)
  rw [add_sub_cancel_right] at this
  exact this

/-- If $pk^m \le u < (p+1)k^m$, then $u = \omega(p)$ with $\lvert\omega\rvert = m$. -/
private lemma wv_of_bounds {k p m u : ℕ} (hk : 2 ≤ k) (h1 : p * k ^ m ≤ u)
    (h2 : u < (p + 1) * k ^ m) : ∃ w, Dig k w ∧ w.length = m ∧ u = wv k w p := by
  refine ⟨lw k m (u - p * k ^ m), lw_dig (by omega) _ _, lw_length _ _ _, ?_⟩
  unfold wv
  rw [lw_length, ofDigits_lw hk, Nat.mod_eq_of_lt (by rw [add_mul, one_mul] at h2; omega)]
  rw [mul_comm]; omega

/-- From the mantissa window to a word: if $X \ge p + 1$ and $\{\log_k X\}$ lies in the interior of the window of $p$, then $X = \omega(p)$ and
$X < (p+1)k^{\lvert\omega\rvert}$. -/
private lemma wv_of_fract {k p X : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hX : p + 1 ≤ X)
    (h1 : wlo k p < Int.fract (Real.logb k X)) (h2 : Int.fract (Real.logb k X) < whi k p) :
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
    unfold wlo at h1; rw [hmz]; push_cast; linarith
  have hhi : Real.logb k (X : ℝ) - mz < Real.logb k ((p : ℝ) + 1) := by
    unfold whi at h2; rw [hmz]; push_cast; linarith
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

private lemma T_le_two_mul (y : ℕ) : T y ≤ 2 * y := by
  unfold T; split_ifs <;> omega

private lemma T_iter_le (i : ℕ) : ∀ y, T^[i] y ≤ 2 ^ i * y := by
  induction i with
  | zero => intro y; simp
  | succ i ih =>
    intro y
    rw [Function.iterate_succ_apply']
    calc T (T^[i] y) ≤ 2 * T^[i] y := T_le_two_mul _
      _ ≤ 2 * (2 ^ i * y) := Nat.mul_le_mul_left _ (ih y)
      _ = 2 ^ (i + 1) * y := by ring

/-- $T^{i}(2^fb) = 2^{f-i}b$ ($i \le f$). -/
private lemma T_iter_two_pow_mul' {f i : ℕ} (hi : i ≤ f) (b : ℕ) : T^[i] (2 ^ f * b) = 2 ^ (f - i) * b := by
  have : 2 ^ f * b = 2 ^ i * (2 ^ (f - i) * b) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [this, T_iter_two_pow_mul]

/-- **`F12.f2_climb`** (stages 1 and 2; built in part B of this module from `F12.f2_dense`): for a deadline $K$ and a machine `N`, there are a good $x$ ($3 \nmid x$) and
$n \ge K$ such that $x \to 2^f$ is eligible, for each $j < K$ there are a prefix $p_j$ with recurrent state $s(p_j)$ and a word $\omega_j$ with
$T^j(2^f) = \omega_j(p_j)$, and $T^ix < k^{\lvert\omega_j\rvert}$ for $i < K$.
(The open dense set of stage 1; $3^{n+1} \mid 2^f + 1$ and the rotation of stage 2.) -/
theorem f2_climb {τ : Type*} [Fintype τ] {k : ℕ} (hk : NotPowTwo k) (N : DFA (ℕ × ℕ) τ) (B K : ℕ)
    (hK : 1 ≤ K) :
    ∃ x n f, Good B x ∧ ¬ 3 ∣ x ∧ T^[n] x = 2 ^ f ∧ Eligible B K x n ∧
      ∀ j, j < K → ∃ pj wj, 1 ≤ pj ∧ Dig k wj ∧
        Recurrent (dstep N) (fun d => d < k) (topSt N k pj) ∧ T^[j] (2 ^ f) = wv k wj pj ∧
        ∀ i, i < K → T^[i] x < k ^ wj.length := by
  have hk2 : 2 ≤ k := hk.1
  obtain ⟨μ, η, hη, hwin⟩ := f2_dense hk N K
  have hwin' : ∀ j, ∃ pj, j < K → (1 ≤ pj ∧ Recurrent (dstep N) (fun d => d < k) (topSt N k pj) ∧
      ∀ θ : ℝ, |θ - (μ - j * Real.logb k 2)| < η → wlo k pj < Int.fract θ ∧ Int.fract θ < whi k pj) := by
    intro j
    by_cases hj : j < K
    · obtain ⟨pj, h1, h2, h3⟩ := hwin j hj
      exact ⟨pj, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose pf hpf using hwin'
  set P := ∑ j ∈ Finset.range K, pf j with hP
  have hPj : ∀ j, j < K → pf j ≤ P := fun j hj =>
    Finset.single_le_sum (f := pf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  -- the length n of the climb
  obtain ⟨n, hnK, hn⟩ := exists_J' (2 ^ (2 * K) * (P + 1)) K
  -- 3^(n+1) ∣ 2^f0 + 1
  have hv1 : padicValNat 3 1 = 0 := padicValNat_one_right 3
  obtain ⟨i0, -, hi0⟩ := exists_pow_neg_one 1 (n + 1) 2 one_ne_zero (by rw [hv1]; omega)
    (by rw [hv1]; norm_num)
  set f0 := 2 * i0 + 1 with hf0
  have hf0e : (2 ^ f0 + 1) % 3 ^ (n + 1) = 0 := by
    have : 2 ^ f0 = (4 ^ 1) ^ i0 * 2 := by rw [hf0, pow_succ, pow_mul]; norm_num
    rw [this]; exact hi0
  set Ω := Nat.totient (3 ^ (n + 1)) with hΩ
  have hΩ1 : 1 ≤ Ω := Nat.totient_pos.mpr (by positivity)
  have hper : ∀ t, (2 ^ (f0 + Ω * t) + 1) % 3 ^ (n + 1) = 0 := by
    intro t
    have h1 : 2 ^ Ω ≡ 1 [MOD 3 ^ (n + 1)] :=
      Nat.ModEq.pow_totient (Nat.Coprime.pow_right _ (by norm_num))
    have h2 : 2 ^ (f0 + Ω * t) ≡ 2 ^ f0 [MOD 3 ^ (n + 1)] := by
      rw [pow_add 2 f0, pow_mul]
      calc 2 ^ f0 * (2 ^ Ω) ^ t ≡ 2 ^ f0 * 1 ^ t [MOD 3 ^ (n + 1)] :=
            Nat.ModEq.mul_left _ (Nat.ModEq.pow t h1)
        _ = 2 ^ f0 := by rw [one_pow, mul_one]
    have h3 := Nat.ModEq.add_right 1 h2
    unfold Nat.ModEq at h3
    rw [h3, hf0e]
  -- rotation
  have hγ : Irrational (Real.logb k 2) := irr_logb_two hk
  have hα : Irrational ((Ω : ℝ) * Real.logb k 2) := hγ.natCast_mul (by omega)
  set γ := Real.logb k 2 with hγdef
  set c := (f0 : ℝ) * γ - μ + η with hc
  obtain ⟨t, ht0, htw⟩ := rot hα c 0 (min (2 * η) 1) le_rfl (lt_min (by linarith) one_pos)
    (min_le_right _ _) (3 * n + B + K + P + 2)
  set f := f0 + Ω * t with hf
  have htf : t ≤ f := by
    have : t ≤ Ω * t := Nat.le_mul_of_pos_left t (by omega)
    omega
  -- the fractional part of 2^f
  set Z := ⌊c + t * ((Ω : ℝ) * γ)⌋ with hZ
  have hfγ : (f : ℝ) * γ - Z - μ = Int.fract (c + t * ((Ω : ℝ) * γ)) - η := by
    rw [← Int.self_sub_floor, ← hZ, hc, hf]; push_cast; ring
  have hfr1 := htw.1
  have hfr2 : Int.fract (c + t * ((Ω : ℝ) * γ)) < 2 * η := lt_of_lt_of_le htw.2 (min_le_left _ _)
  -- x
  have hdv : 3 ^ (n + 1) ∣ 2 ^ f + 1 := Nat.dvd_of_mod_eq_zero (hper t)
  obtain ⟨v, hv⟩ : 3 ^ n ∣ 2 ^ f + 1 := (pow_dvd_pow 3 (by omega)).trans hdv
  have hv3 : 3 ∣ v := by
    rw [hv, pow_succ] at hdv
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) hdv
  have hv1' : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h, mul_zero] at hv; exact absurd hv (Nat.succ_ne_zero _)
    · exact h
  set x := 2 ^ n * v - 1 with hx
  have hx1 : 1 ≤ 2 ^ n * v := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hTn : T^[n] x = 2 ^ f := by
    rw [hx, AutoWF.T_iter_mersenne_mul n v hv1' n le_rfl, Nat.sub_self, pow_zero, mul_one, ← hv]
    exact Nat.add_sub_cancel _ _
  have hx3 : ¬ 3 ∣ x := by
    intro h
    have : 3 ∣ x + 1 := by rw [hx, Nat.sub_add_cancel hx1]; exact Dvd.dvd.mul_left hv3 _
    omega
  -- good
  have hgood : ∀ i, i ≤ n → Good B (T^[i] x) := by
    intro i hi
    apply good_of_reach (b := 1) (nb := 0) (f := f) (t := n - i) (C := n) le_rfl (Nat.zero_le _)
      rfl _ (Nat.sub_le _ _) (by omega)
    · have h1 : B < 2 ^ B := Nat.lt_two_pow_self
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi, hTn, mul_one]
  refine ⟨x, n, f, hgood 0 (Nat.zero_le _), hx3, hTn, ⟨hnK, hgood⟩, fun j hj => ?_⟩
  obtain ⟨hpj1, hrec, hθ⟩ := hpf j hj
  have hjf : j ≤ f := by omega
  have hfr := hθ (((f - j : ℕ) : ℝ) * γ - Z) (by
    rw [Nat.cast_sub hjf]
    have : ((f : ℝ) - j) * γ - Z - (μ - j * γ) = (f : ℝ) * γ - Z - μ := by ring
    rw [this, hfγ, abs_lt]; constructor <;> linarith)
  rw [Int.fract_sub_intCast] at hfr
  have hlog : Real.logb k (((2 ^ (f - j) : ℕ) : ℕ) : ℝ) = ((f - j : ℕ) : ℝ) * γ := by
    rw [Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat, ← hγdef]
  rw [← hlog] at hfr
  have hXp : pf j + 1 ≤ 2 ^ (f - j) := by
    have h1 : f - j < 2 ^ (f - j) := Nat.lt_two_pow_self
    have h2 := hPj j hj
    omega
  obtain ⟨w, hw, hXw, hXlt⟩ := wv_of_fract hk2 hpj1 hXp hfr.1 hfr.2
  refine ⟨pf j, w, hpj1, hw, hrec, ?_, fun i hi => ?_⟩
  · rw [T_iter_two_pow hjf]; exact hXw
  · -- T^i x < k^|w|
    have h1 : T^[i] x ≤ 2 ^ i * x := T_iter_le i x
    have h2 : 3 ^ n * x < 2 ^ n * (2 ^ f + 1) := by
      rw [hv]
      have : x < 2 ^ n * v := by omega
      calc 3 ^ n * x < 3 ^ n * (2 ^ n * v) := Nat.mul_lt_mul_of_pos_left this (by positivity)
        _ = 2 ^ n * (3 ^ n * v) := by ring
    have h3 : 2 ^ f + 1 ≤ 2 * 2 ^ f := by
      have : 1 ≤ 2 ^ f := Nat.one_le_two_pow
      omega
    have h4 : 2 ^ f = 2 ^ (f - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
    have h5 : 2 ^ (i + 1 + j) ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 : 2 ^ (f - j) < (P + 1) * k ^ w.length := by
      have := hPj j hj
      calc 2 ^ (f - j) < (pf j + 1) * k ^ w.length := hXlt
        _ ≤ (P + 1) * k ^ w.length := Nat.mul_le_mul_right _ (by omega)
    -- T^i x * 3^n < 2^(i+1+j) * 2^n * 2^(f-j)
    have h7 : T^[i] x * 3 ^ n < 2 ^ (i + 1 + j) * 2 ^ n * 2 ^ (f - j) := by
      calc T^[i] x * 3 ^ n ≤ 2 ^ i * x * 3 ^ n := Nat.mul_le_mul_right _ h1
        _ = 2 ^ i * (3 ^ n * x) := by ring
        _ < 2 ^ i * (2 ^ n * (2 ^ f + 1)) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ ≤ 2 ^ i * (2 ^ n * (2 * 2 ^ f)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
        _ = 2 ^ (i + 1 + j) * 2 ^ n * 2 ^ (f - j) := by rw [h4]; ring
    have h8 : T^[i] x * 3 ^ n * (P + 1) < 3 ^ n * ((P + 1) * k ^ w.length) := by
      calc T^[i] x * 3 ^ n * (P + 1) < 2 ^ (i + 1 + j) * 2 ^ n * 2 ^ (f - j) * (P + 1) :=
            Nat.mul_lt_mul_of_pos_right h7 (by omega)
        _ ≤ 2 ^ (2 * K) * 2 ^ n * 2 ^ (f - j) * (P + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h5))
        _ = (2 ^ (2 * K) * (P + 1) * 2 ^ n) * 2 ^ (f - j) := by ring
        _ ≤ 3 ^ n * 2 ^ (f - j) := Nat.mul_le_mul_right _ hn.le
        _ < 3 ^ n * ((P + 1) * k ^ w.length) := Nat.mul_lt_mul_of_pos_left h6 (by positivity)
    have h9 : T^[i] x * (3 ^ n * (P + 1)) < k ^ w.length * (3 ^ n * (P + 1)) := by
      calc T^[i] x * (3 ^ n * (P + 1)) = T^[i] x * 3 ^ n * (P + 1) := by ring
        _ < 3 ^ n * ((P + 1) * k ^ w.length) := h8
        _ = k ^ w.length * (3 ^ n * (P + 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_right h9

/-- Concatenation $(\alpha\omega)(u) = \omega(\alpha(u))$ (`ω ++ α` in Lean). -/
private lemma wv_append (k : ℕ) (ω α : List ℕ) (u : ℕ) : wv k (ω ++ α) u = wv k ω (wv k α u) := by
  unfold wv
  rw [List.length_append, Nat.ofDigits_append, pow_add]
  ring

private lemma le_wv (k : ℕ) (hk : 1 ≤ k) (w : List ℕ) (u : ℕ) : u ≤ wv k w u := by
  unfold wv
  have : u ≤ k ^ w.length * u := Nat.le_mul_of_pos_left u (Nat.pow_pos (by omega))
  omega

universe u in
/-- Assembly of `thm2sharp` (part C of this module). -/
theorem thm2sharp : thm2sharp_stmt.{u} := by
  intro τ _ k hk R N hN htrans hirr B K hK
  have hk2 : 2 ≤ k := hk.1
  by_contra hcon
  have hdesc : ∀ Z, Good B Z → ∃ d, 1 ≤ d ∧ d ≤ K ∧ R (T^[d] Z) Z := by
    intro Z hZ
    by_contra h
    apply hcon
    refine ⟨Z, hZ, fun j hj1 hjK hR => h ⟨j, hj1, hjK, hR⟩⟩
  -- stage 2 (the climb)
  obtain ⟨x, n, f, hxg, hx3, hTn, hel, hclimb⟩ := f2_climb hk N B K hK
  -- stage 3 (minimal elements of a finite window)
  let r : Fin K → Fin K → Prop := fun i i' => R (T^[i.val] x) (T^[i'.val] x)
  have : IsTrans (Fin K) r := ⟨fun a b c hab hbc => htrans _ _ _ hab hbc⟩
  have : Std.Irrefl r := ⟨fun a => hirr _⟩
  obtain ⟨i0, -, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
    ⟨⟨0, hK⟩, Set.mem_univ _⟩
  set X := T^[i0.val] x with hX
  have hXmin : ∀ l, l < K → ¬ R (T^[l] x) X := fun l hl => hmin ⟨l, hl⟩ (Set.mem_univ _)
  have hX1 : 1 ≤ X := (hel.2 i0.val (by have := hel.1; have := i0.isLt; omega)).1.1
  obtain ⟨j, hj, hRj⟩ := chain12 htrans hdesc hel i0.val i0.isLt
  rw [hTn] at hRj
  obtain ⟨pj, wj, hpj, hwj, hrec, hTj, hlt⟩ := hclimb j hj
  rw [hTj] at hRj
  have hXw : X < k ^ wj.length := hlt i0.val i0.isLt
  -- stage 4 (pulling back)
  set q := topSt N k pj with hq
  obtain ⟨g, hg⟩ := common_length (dstep N) (fun d => d < k) ⟨0, by omega⟩ hrec
  obtain ⟨Λ, -, hΛ⟩ := hg.2.2 q ⟨0, [], by simp, rfl, rfl⟩ 0
  let ι := {σ : Set τ // ∃ m, g ∣ m ∧ ReachIn (dstep N) (fun d => d < k) q m σ}
  have : Finite ι := Subtype.finite
  have : Nonempty ι := ⟨⟨q, 0, dvd_zero g, [], by simp, rfl, rfl⟩⟩
  have hρ : ∀ σ : ι, ∃ ρ : List ℕ, (∀ a ∈ ρ, a < k) ∧ ρ.length = Λ ∧ ρ.foldl (dstep N) σ.1 = q :=
    fun σ => hΛ σ.1 σ.2
  choose ρ hρ using hρ
  have hωd : ∀ σ : ι, Dig k (wj ++ (ρ σ).reverse) := fun σ =>
    Dig.append hwj (fun d hd => (hρ σ).1 d (List.mem_reverse.mp hd))
  have hωl : ∀ σ : ι, (wj ++ (ρ σ).reverse).length = wj.length + Λ := fun σ => by
    rw [List.length_append, List.length_reverse, (hρ σ).2.1]
  have hxb : 1 ≤ x := hxg.1.1
  obtain ⟨nx, hnx, hTnx⟩ := hxg.1.2
  obtain ⟨C, hC⟩ := target hk (fun σ : ι => wj ++ (ρ σ).reverse) hωd hωl (ν := nd k pj) hpj hg.1 hxb hx3
  obtain ⟨f', u, hf', ⟨w0, hw0, hu⟩, hnd, hTC⟩ := hC (3 * C + nx + B + K + 1)
  -- the state of u lies in the cyclic class of q
  obtain ⟨hstu, hndu⟩ := topSt_wv hk2 N hw0 hpj
  rw [← hu] at hstu hndu
  have hgw0 : g ∣ w0.length := by
    have h1 : nd k pj + w0.length ≡ nd k pj + 0 [MOD g] := by
      rw [← hndu, add_zero]; exact hnd
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ h1)
  have hσ : ∃ m, g ∣ m ∧ ReachIn (dstep N) (fun d => d < k) q m (topSt N k u) :=
    ⟨w0.length, hgw0, w0.reverse, fun d hd => hw0 d (List.mem_reverse.mp hd), List.length_reverse,
      by rw [hstu]; rfl⟩
  set σ : ι := ⟨topSt N k u, hσ⟩ with hσdef
  have hu1 : 1 ≤ u := le_trans hpj (by rw [hu]; exact le_wv k (by omega) w0 pj)
  set u' := wv k (ρ σ).reverse u with hu'
  have hdigρ : Dig k (ρ σ).reverse := fun d hd => (hρ σ).1 d (List.mem_reverse.mp hd)
  have hstu' : topSt N k u' = q := by
    rw [hu', (topSt_wv hk2 N hdigρ hu1).1, List.reverse_reverse]
    unfold dsteps; exact (hρ σ).2.2
  have hu'1 : 1 ≤ u' := le_trans hu1 (le_wv k (by omega) _ u)
  set z := wv k wj u' with hz
  have hRz : R z X := (pres hk2 hN hwj hu'1 hpj hX1 hXw hstu').mpr hRj
  have hzT : T^[C] z = 2 ^ f' * x := by
    rw [hz, hu', ← wv_append]; exact hTC σ
  -- the path z → 2^f' x → x is eligible
  have hfC : 3 * C + nx ≤ f' := by omega
  have hBf : B < 2 ^ (f' - 3 * C - nx) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have helz : Eligible B K z (f' + C) := by
    refine ⟨by omega, fun i hi => ?_⟩
    by_cases hiC : i ≤ C
    · apply good_of_reach (b := x) (nb := nx) (f := f') (t := C - i) (C := C) hxb hnx hTnx _
        (Nat.sub_le _ _) hfC hBf
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hiC, hzT]
    · have e : T^[i] z = 2 ^ (f' - (i - C)) * x := by
        rw [show i = (i - C) + C by omega, Function.iterate_add_apply, hzT,
          T_iter_two_pow_mul' (by omega)]
        congr 2; omega
      rw [e]; exact good_two_pow_mul hxg _
  obtain ⟨l, hl, hRl⟩ := chain12 htrans hdesc helz 0 (by omega)
  have hzx : T^[f' + C] z = x := by
    rw [Function.iterate_add_apply, hzT, T_iter_two_pow_mul]
  rw [hzx, Function.iterate_zero_apply] at hRl
  exact hXmin l hl (htrans _ _ _ hRl hRz)

end Collatz.Buchi.R3.F12
