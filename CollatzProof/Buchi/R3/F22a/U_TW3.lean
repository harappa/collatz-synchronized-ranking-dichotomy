/-
Module `U_TW3` of `R3/F22a`: the proof (the orbit).
-/
import CollatzProof.Buchi.R3.F22a.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.F22a

open Collatz.Buchi

namespace UTW3

/-- The orbit of `2^W M - 1`: after `t ≤ W` steps it is `3^t 2^(W-t) M - 1` (the existing `T_iter_mersenne` with `M`). -/
lemma orbit_form (W M : ℕ) (hM : 1 ≤ M) :
    ∀ t, t ≤ W → T^[t] (2 ^ W * M - 1) = 3 ^ t * 2 ^ (W - t) * M - 1 := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hP : 1 ≤ 3 ^ j * 2 ^ (W - (j + 1)) * M :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsplit : 3 ^ j * 2 ^ (W - j) * M = 2 * (3 ^ j * 2 ^ (W - (j + 1)) * M) := by
      have : W - j = (W - (j + 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    have hgoal : 3 ^ (j + 1) * 2 ^ (W - (j + 1)) * M = 3 * (3 ^ j * 2 ^ (W - (j + 1)) * M) := by ring
    rw [hsplit, hgoal]
    set P := 3 ^ j * 2 ^ (W - (j + 1)) * M
    unfold T
    split_ifs <;> omega

/-- An element of $\mathcal E_W$ in the form `2^W M - 1` (`k = 2 k₂`). -/
lemma EW_form {k W x : ℕ} (hev : Even k) (hx : x ∈ EW k W) :
    ∃ k₂ H, k = 2 * k₂ ∧ 1 ≤ k₂ ^ W * H ∧ x = 2 ^ W * (k₂ ^ W * H) - 1 ∧ x + 1 = k ^ W * H := by
  obtain ⟨k₂, hk₂⟩ := hev
  obtain ⟨H, hH⟩ := hx.2
  refine ⟨k₂, H, by omega, ?_, ?_, hH⟩
  · rcases Nat.eq_zero_or_pos (k₂ ^ W * H) with h0 | h0
    · exfalso
      have : k ^ W * H = 2 ^ W * (k₂ ^ W * H) := by rw [hk₂, show k₂ + k₂ = 2 * k₂ by ring, mul_pow]; ring
      rw [this, h0] at hH; omega
    · exact h0
  · have : k ^ W * H = 2 ^ W * (k₂ ^ W * H) := by rw [hk₂, show k₂ + k₂ = 2 * k₂ by ring, mul_pow]; ring
    omega

end UTW3

open UTW3

/-- The property of $t_1$: if $t \ge t_1$ then $(k^q + 1)2^t \le 3^t$. -/
theorem t1_spec (k q : ℕ) {t : ℕ} (ht : t1 k q ≤ t) : (k ^ q + 1) * 2 ^ t ≤ 3 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => exact Nat.find_spec (t1_exists k q)
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    calc (k ^ q + 1) * (2 ^ n * 2) = ((k ^ q + 1) * 2 ^ n) * 2 := by ring
      _ ≤ 3 ^ n * 2 := Nat.mul_le_mul_right _ ih
      _ ≤ 3 ^ n * 3 := Nat.mul_le_mul_left _ (by norm_num)

theorem one_le_t1 {k : ℕ} (hk : 1 ≤ k) (q : ℕ) : 1 ≤ t1 k q := by
  unfold t1
  rw [Nat.one_le_iff_ne_zero, ne_eq, Nat.find_eq_zero]
  have : 1 ≤ k ^ q := Nat.one_le_pow _ _ hk
  simp only [pow_zero, mul_one]
  omega

/-- The written proof's $T^t(Hk^W - 1) + 1 = 3^tH2^{W-t}(k/2)^W$ ($t \le W$; $k$ even, in the form $e = 1$), without division. -/
theorem orbit_eq {k : ℕ} (hev : Even k) {W x : ℕ} (hx : x ∈ EW k W) :
    ∀ t, t ≤ W → 2 ^ t * (T^[t] x + 1) = 3 ^ t * (x + 1) := by
  intro t ht
  obtain ⟨k₂, H, -, hM, hxe, -⟩ := EW_form hev hx
  have hform := orbit_form W (k₂ ^ W * H) hM t ht
  rw [← hxe] at hform
  rw [hform]
  have h1 : 1 ≤ 3 ^ t * 2 ^ (W - t) * (k₂ ^ W * H) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 1 ≤ 2 ^ W * (k₂ ^ W * H) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.sub_add_cancel h1, hxe, Nat.sub_add_cancel h2]
  have : 2 ^ W = 2 ^ t * 2 ^ (W - t) := by rw [← pow_add]; congr 1; omega
  rw [this]; ring

/-- If $t \le W - q$ then $T^t(x) \equiv -1 \pmod{k^q}$. -/
theorem orbit_dvd {k : ℕ} (hev : Even k) {W x q t : ℕ} (hx : x ∈ EW k W) (hqW : q ≤ W) (ht : t ≤ W - q) :
    k ^ q ∣ T^[t] x + 1 := by
  obtain ⟨k₂, H, hk, hM, hxe, -⟩ := EW_form hev hx
  have hform := orbit_form W (k₂ ^ W * H) hM t (by omega)
  rw [← hxe] at hform
  rw [hform]
  have h1 : 1 ≤ 3 ^ t * 2 ^ (W - t) * (k₂ ^ W * H) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.sub_add_cancel h1, hk, mul_pow]
  have d1 : 2 ^ q ∣ 2 ^ (W - t) := pow_dvd_pow 2 (by omega)
  have d2 : k₂ ^ q ∣ k₂ ^ W := pow_dvd_pow k₂ hqW
  have : 3 ^ t * 2 ^ (W - t) * (k₂ ^ W * H) = (2 ^ (W - t) * k₂ ^ W) * (3 ^ t * H) := by ring
  rw [this]
  exact Dvd.dvd.mul_right (Nat.mul_dvd_mul d1 d2) _

/-- For $t \le W$ the orbit increases. -/
theorem orbit_mono {k : ℕ} (hev : Even k) {W x t : ℕ} (hx : x ∈ EW k W) (ht : t ≤ W) : x ≤ T^[t] x := by
  have h := orbit_eq hev hx t ht
  have h23 : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by norm_num) t
  by_contra hlt
  rw [not_le] at hlt
  have : 2 ^ t * (T^[t] x + 1) < 2 ^ t * (x + 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have : 2 ^ t * (x + 1) ≤ 3 ^ t * (x + 1) := Nat.mul_le_mul_right _ h23
  omega

/-- If $t_1 \le t \le W$ then $\ell(T^t x) \ge \ell(x) + q$. -/
theorem orbit_ell {k : ℕ} (hk : 2 ≤ k) (hev : Even k) {W x q t : ℕ} (hx : x ∈ EW k W) (ht1 : t1 k q ≤ t)
    (ht : t ≤ W) : ell k x + q ≤ ell k (T^[t] x) := by
  have h := orbit_eq hev hx t ht
  have hs := t1_spec k q ht1
  have hbig : (k ^ q + 1) * (x + 1) ≤ T^[t] x + 1 := by
    have h1 : 2 ^ t * ((k ^ q + 1) * (x + 1)) ≤ 2 ^ t * (T^[t] x + 1) := by
      rw [h]
      calc 2 ^ t * ((k ^ q + 1) * (x + 1)) = ((k ^ q + 1) * 2 ^ t) * (x + 1) := by ring
        _ ≤ 3 ^ t * (x + 1) := Nat.mul_le_mul_right _ hs
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hxpos : 0 < x := hx.1
  have hlx : 1 ≤ ell k x := by
    unfold ell
    have := (Nat.lt_digits_length_iff (b := k) (k := 0) (by omega) x).mpr (by rw [pow_zero]; exact hxpos)
    omega
  have hxlow : k ^ (ell k x - 1) ≤ x :=
    (Nat.lt_digits_length_iff (by omega) x).mp (by unfold ell at hlx ⊢; omega)
  have hTlow : k ^ (ell k x + q - 1) ≤ T^[t] x := by
    have : k ^ (ell k x + q - 1) = k ^ q * k ^ (ell k x - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    calc k ^ q * k ^ (ell k x - 1) ≤ k ^ q * x := Nat.mul_le_mul_left _ hxlow
      _ ≤ T^[t] x := by nlinarith
  have := (Nat.lt_digits_length_iff (by omega) (T^[t] x)).mpr hTlow
  unfold ell at this ⊢
  omega

/-- The width grows by at most 1 per step ($T(n) \le 2n \le kn$). -/
theorem ell_iter_le {k : ℕ} (hk : 2 ≤ k) (x i : ℕ) : ell k (T^[i] x) ≤ ell k x + i := by
  have hstep : ∀ n, ell k (T n) ≤ ell k n + 1 := by
    intro n
    have hT : T n ≤ 2 * n := by unfold T; split_ifs <;> omega
    have hn : n < k ^ ell k n := Nat.lt_base_pow_length_digits (by omega)
    have : T n < k ^ (ell k n + 1) := by
      rw [pow_succ]
      calc T n ≤ 2 * n := hT
        _ < 2 * k ^ ell k n := by omega
        _ ≤ k ^ ell k n * k := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hk
    exact (Nat.digits_length_le_iff (by omega) _).mpr this
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := hstep (T^[i] x)
    omega

/-- The elements of $\mathcal E_W$ have at least $W$ digits. -/
theorem ell_ge_of_EW {k W x : ℕ} (hk : 2 ≤ k) (hx : x ∈ EW k W) : W ≤ ell k x := by
  by_contra hlt
  rw [not_le] at hlt
  have hlt' : (Nat.digits k x).length ≤ W - 1 := by unfold ell at hlt; omega
  have h1 : x < k ^ (W - 1) := (Nat.digits_length_le_iff (by omega) x).mp hlt'
  have h2 : k ^ W ≤ x + 1 := Nat.le_of_dvd (by omega) hx.2
  have h3 : k ^ (W - 1) < k ^ W := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

end Collatz.Buchi.R3.F22a
