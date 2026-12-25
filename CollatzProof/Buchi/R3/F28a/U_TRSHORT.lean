/-
Implementation of module `U_TRSHORT` of `R3/F28a`.

Source: parts (1)–(4) of the proof of the lemma of module `U_TRSHORT` in the written proof,
and $0 \le c \le 2^{s-q}(3^q - 2^q)$ from the paragraph before it.
`terras_bound` is proved by induction on $s$, with the invariant $c + 2^s \le 2^{s-q}3^q$ (of the form $= 2^{s-q}(3^q - 2^q) + 2^s$)
(the naive invariant $c < 2^{s-q}3^q$ does not close at an odd step).
Lemmas of the base used: `isChain_lower` and `firstLong_win` (U_ChainA).
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.TransCh.U_ChainB
import CollatzProof.Buchi.AutoWF2e

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a.UTRSHORT

open Collatz.Buchi

/-- One step of $T$: $2T(z) = z$ if $z$ is even, and $2T(z) = 3z + 1$ if $z$ is odd. -/
theorem two_mul_T (z : ℕ) : (z % 2 = 0 ∧ 2 * T z = z) ∨ (z % 2 = 1 ∧ 2 * T z = 3 * z + 1) := by
  unfold T
  split_ifs <;> omega

/-- The inductive form of `terras_bound`: $q + e = s$, $2^sT^s(y) = 3^qy + c$, $c + 2^s \le 2^e3^q$. -/
theorem terras_aux (y : ℕ) : ∀ s : ℕ, ∃ q e c : ℕ, q + e = s ∧ 2 ^ s * T^[s] y = 3 ^ q * y + c ∧
    c + 2 ^ s ≤ 2 ^ e * 3 ^ q := by
  intro s
  induction s with
  | zero => exact ⟨0, 0, 0, rfl, by simp, by simp⟩
  | succ s ih =>
    obtain ⟨q, e, c, hqe, heq, hc⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases two_mul_T (T^[s] y) with ⟨-, h2⟩ | ⟨-, h2⟩
    · -- even step: $q$ stays, $e$ increases by 1
      refine ⟨q, e + 1, c, by omega, ?_, ?_⟩
      · calc 2 ^ (s + 1) * T (T^[s] y) = 2 ^ s * (2 * T (T^[s] y)) := by ring
          _ = 3 ^ q * y + c := by rw [h2, heq]
      · calc c + 2 ^ (s + 1) = (c + 2 ^ s) + 2 ^ s := by ring
          _ ≤ 2 * (c + 2 ^ s) := by omega
          _ ≤ 2 * (2 ^ e * 3 ^ q) := Nat.mul_le_mul_left 2 hc
          _ = 2 ^ (e + 1) * 3 ^ q := by ring
    · -- odd step: $q$ increases by 1, and $c$ becomes $3c + 2^s$
      refine ⟨q + 1, e, 3 * c + 2 ^ s, by omega, ?_, ?_⟩
      · calc 2 ^ (s + 1) * T (T^[s] y) = 2 ^ s * (2 * T (T^[s] y)) := by ring
          _ = 2 ^ s * (3 * T^[s] y + 1) := by rw [h2]
          _ = 3 * (2 ^ s * T^[s] y) + 2 ^ s := by ring
          _ = 3 ^ (q + 1) * y + (3 * c + 2 ^ s) := by rw [heq]; ring
      · calc 3 * c + 2 ^ s + 2 ^ (s + 1) = 3 * (c + 2 ^ s) := by ring
          _ ≤ 3 * (2 ^ e * 3 ^ q) := Nat.mul_le_mul_left 3 hc
          _ = 2 ^ e * 3 ^ (q + 1) := by ring

/-- (3) of `U_TRSHORT`: if $a, a'$ are odd, $a' < 9a$, and $q \ge 2$, then $\lvert a'2^{s+m'} - 3^qa2^m\rvert \ge 2^m$. -/
theorem gap_two_pow {a a' q s m m' : ℕ} (ha : Odd a) (_ha' : Odd a') (haa' : a' < 9 * a) (hq : 2 ≤ q) :
    a' * 2 ^ (s + m') + 2 ^ m ≤ 3 ^ q * a * 2 ^ m ∨ 3 ^ q * a * 2 ^ m + 2 ^ m ≤ a' * 2 ^ (s + m') := by
  have ha1 : 1 ≤ a := ha.pos
  have h9 : 9 ≤ 3 ^ q := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have h9a : 9 * a ≤ 3 ^ q * a := Nat.mul_le_mul_right a h9
  by_cases hcase : m ≤ s + m'
  · obtain ⟨e, he⟩ : ∃ e, s + m' = m + e := ⟨s + m' - m, by omega⟩
    rw [he, pow_add]
    have hne : a' * 2 ^ e ≠ 3 ^ q * a := by
      intro h
      cases e with
      | zero =>
        rw [pow_zero, mul_one] at h
        omega
      | succ e =>
        have hodd : Odd (3 ^ q * a) := (Odd.pow (by decide : Odd 3)).mul ha
        have heven : Even (a' * 2 ^ (e + 1)) :=
          Nat.even_mul.mpr (Or.inr ((Nat.even_pow' (by omega)).mpr (by decide)))
        rw [h] at heven
        exact (Nat.not_even_iff_odd.mpr hodd) heven
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left
      calc a' * (2 ^ m * 2 ^ e) + 2 ^ m = (a' * 2 ^ e + 1) * 2 ^ m := by ring
        _ ≤ (3 ^ q * a) * 2 ^ m := Nat.mul_le_mul_right _ hlt
    · right
      calc 3 ^ q * a * 2 ^ m + 2 ^ m = (3 ^ q * a + 1) * 2 ^ m := by ring
        _ ≤ (a' * 2 ^ e) * 2 ^ m := Nat.mul_le_mul_right _ hgt
        _ = a' * (2 ^ m * 2 ^ e) := by ring
  · left
    obtain ⟨e, he⟩ : ∃ e, m = s + m' + 1 + e := ⟨m - (s + m' + 1), by omega⟩
    have hf : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have h1 : a' ≤ 9 * a * 2 ^ e := le_trans (by omega) (Nat.le_mul_of_pos_right (9 * a) hf)
    have h2 : 2 * 2 ^ e ≤ 9 * a * 2 ^ e := Nat.mul_le_mul_right (2 ^ e) (by omega)
    have h3 : 9 * a * 2 ^ e * 2 ≤ 3 ^ q * a * 2 * 2 ^ e := by
      calc 9 * a * 2 ^ e * 2 = (9 * a) * (2 * 2 ^ e) := by ring
        _ ≤ (3 ^ q * a) * (2 * 2 ^ e) := Nat.mul_le_mul_right _ h9a
        _ = 3 ^ q * a * 2 * 2 ^ e := by ring
    have hin : a' + 2 * 2 ^ e ≤ 3 ^ q * a * 2 * 2 ^ e := by omega
    rw [he]
    calc a' * 2 ^ (s + m') + 2 ^ (s + m' + 1 + e) = (a' + 2 * 2 ^ e) * 2 ^ (s + m') := by ring
      _ ≤ (3 ^ q * a * 2 * 2 ^ e) * 2 ^ (s + m') := Nat.mul_le_mul_right _ hin
      _ = 3 ^ q * a * 2 ^ (s + m' + 1 + e) := by ring

/-! The real-number steps (the second half of (1), (2), and (4) of `U_TRSHORT`). To keep the context small, they are split into lemmas with the quantities as variables.
Notation: $u = 2^s$, $v = 3^q$, $w = 2^m$, $w' = 2^{m'}$, $Y = y_k$, $Y' = y_{k+1}$, $X = x + 1$, $P = D^k$. -/

/-- Second half of (1): $3^q > 4$ ($2^sD(Y+1) \le 2^sY' = 3^qY + c < 2\cdot3^qY$). -/
theorem four_lt_v {u v Y Y' c D : ℝ} (hu : 1 ≤ u) (hY : 0 < Y) (hD : 8 ≤ D)
    (heq : u * Y' = v * Y + c) (hcY : c ≤ Y * v) (hY' : D * (Y + 1) ≤ Y') : 4 < v := by
  have h1 : u * (D * (Y + 1)) ≤ u * Y' := mul_le_mul_of_nonneg_left hY' (by linarith)
  have h2 : u * D * Y < 2 * v * Y := by
    have : 0 < u * D := by positivity
    nlinarith
  have h3 : u * D < 2 * v := lt_of_mul_lt_mul_right h2 hY.le
  have h4 : 8 ≤ u * D := by nlinarith
  linarith

/-- Second half of (1): $3^q \le 2D2^s$ (from $2Y' + 2 \le 3D(Y+1)$ of lemma `F28a.win_stmt` and $Y \ge 3$). -/
theorem v_le {u v Y Y' c D : ℝ} (hu : 0 < u) (hY : 3 ≤ Y) (hD : 0 ≤ D)
    (heq : u * Y' = v * Y + c) (hc : 0 ≤ c) (hw : 2 * Y' + 2 ≤ 3 * D * (Y + 1)) : v ≤ 2 * D * u := by
  have h1 : v * Y ≤ u * Y' := by linarith
  have h2 : u * (2 * Y') ≤ u * (3 * D * (Y + 1)) := mul_le_mul_of_nonneg_left (by linarith) hu.le
  have h3 : u * (3 * D * (Y + 1)) ≤ u * (4 * D * Y) := by
    have : 3 * D * (Y + 1) ≤ 4 * D * Y := by nlinarith
    exact mul_le_mul_of_nonneg_left this hu.le
  have h4 : v * Y ≤ (2 * D * u) * Y := by linarith
  exact le_of_mul_le_mul_right h4 (by linarith)

/-- (2)(3): $2^m \le \lvert L\rvert \le 3^qb X + c + 2^sbX$ ($L = a'2^{s+m'} - 3^qa2^m = 3^qr + c - 2^sr'$). -/
theorem w_le {u v w w' Y Y' X a a' b c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (heq : u * Y' = v * Y + c)
    (hgap : a' * u * w' + w ≤ v * a * w ∨ v * a * w + w ≤ a' * u * w')
    (hm : |Y - a * w| ≤ b * X) (hm' : |Y' - a' * w'| ≤ b * X) :
    w ≤ v * (b * X) + c + u * (b * X) := by
  obtain ⟨hr1, hr2⟩ := abs_le.mp hm
  obtain ⟨hr1', hr2'⟩ := abs_le.mp hm'
  have hb3 : v * (Y - a * w) ≤ v * (b * X) := mul_le_mul_of_nonneg_left hr2 hv
  have hb3' : v * (-(b * X)) ≤ v * (Y - a * w) := mul_le_mul_of_nonneg_left hr1 hv
  have hb2 : u * (Y' - a' * w') ≤ u * (b * X) := mul_le_mul_of_nonneg_left hr2' hu
  have hb2' : u * (-(b * X)) ≤ u * (Y' - a' * w') := mul_le_mul_of_nonneg_left hr1' hu
  rcases hgap with h | h
  · linarith
  · linarith

/-- End of (2): $3^qbX + c + 2^sbX \le 2^{2s}(2D+1)(b+1)X$ ($3^q \le 2D2^s$, $c \le 2^s3^q$). -/
theorem q_le {u v X b c D : ℝ} (hu : 1 ≤ u) (hX : 1 ≤ X) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hv : v ≤ 2 * D * u) (hc : c ≤ u * v) :
    v * (b * X) + c + u * (b * X) ≤ u * u * ((2 * D + 1) * (b + 1)) * X := by
  have hbX0 : 0 ≤ b * X := mul_nonneg hb (by linarith)
  have hu0 : 0 ≤ u := by linarith
  have e1 : v * (b * X) ≤ 2 * D * u * (b * X) := mul_le_mul_of_nonneg_right hv hbX0
  have e2 : c ≤ u * (2 * D * u) := le_trans hc (mul_le_mul_of_nonneg_left hv hu0)
  have huu : u ≤ u * u := by nlinarith
  have e3 : 2 * D * u * (b * X) ≤ 2 * D * (u * u) * (b * X) := by
    have : 0 ≤ 2 * D * (b * X) := by positivity
    nlinarith
  have e4 : u * (b * X) ≤ (u * u) * (b * X) := mul_le_mul_of_nonneg_right huu hbX0
  have e5 : u * (2 * D * u) ≤ u * u * (2 * D) * X := by
    have : 0 ≤ u * u * (2 * D) := by positivity
    nlinarith
  have e6 : 0 ≤ u * u * X := by positivity
  nlinarith

/-- (4): $D^k(x+1) \le 2a2^m$ ($b \le D/2$, $D(x+1) \le y_k$, $D^k(x+1) \le y_k$). -/
theorem P_le {w Y X a b D P : ℝ} (hX : 1 ≤ X) (hbD : b ≤ D / 2) (hDX : D * X ≤ Y) (hPX : P * X ≤ Y)
    (hm : |Y - a * w| ≤ b * X) : P * X ≤ 2 * (a * w) := by
  obtain ⟨-, hr2⟩ := abs_le.mp hm
  have : b * X ≤ D / 2 * X := mul_le_mul_of_nonneg_right hbD (by linarith)
  linarith

/-- Summary: $D^k \le 2^{2s}\cdot2a(2D+1)(b+1)$. -/
theorem final_le {u w X a b D P Q : ℝ} (hX : 1 ≤ X) (ha : 0 ≤ a)
    (h1 : P * X ≤ 2 * (a * w)) (h2 : w ≤ Q) (h3 : Q ≤ u * u * ((2 * D + 1) * (b + 1)) * X) :
    P ≤ u * u * (2 * a * (2 * D + 1) * (b + 1)) := by
  have h4 : a * w ≤ a * (u * u * ((2 * D + 1) * (b + 1)) * X) :=
    mul_le_mul_of_nonneg_left (le_trans h2 h3) ha
  have h5 : P * X ≤ (u * u * (2 * a * (2 * D + 1) * (b + 1))) * X := by nlinarith
  exact le_of_mul_le_mul_right h5 (by linarith)

end Collatz.Buchi.R3.F28a.UTRSHORT

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

/-- A precise form of part (a) of the identity lemma of the accompanying paper: $2^sT^s(y) = 3^qy + c$, $0 \le c < 2^{s-q}3^q$ ($q$ is the number of odd steps among the first $s$ steps). -/
theorem terras_bound (y s : ℕ) :
    ∃ q c : ℕ, q ≤ s ∧ 2 ^ s * T^[s] y = 3 ^ q * y + c ∧ c < 2 ^ (s - q) * 3 ^ q := by
  obtain ⟨q, e, c, hqe, heq, hc⟩ := UTRSHORT.terras_aux y s
  refine ⟨q, c, by omega, heq, ?_⟩
  have he : s - q = e := by omega
  rw [he]
  have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  omega

theorem trShort_thm : trShort_stmt := by
  intro D b hD hb0 hbD a a' ha ha' haa' x t y hy k hk1 hkt m m' hm hm' s hys hlong hshort
  have ha1 : 1 ≤ a := ha.pos
  -- properties of the points of the chain
  have hYlow : D ^ k * (x + 1) ≤ y k := isChain_lower hy k hk1 (by omega)
  have hFL : Y2U.FirstLong D (y (k + 1)) (y k) := hy.2 k (by omega)
  have hwin : 2 * y (k + 1) + 2 ≤ 3 * D * (y k + 1) := firstLong_win (by omega) hFL
  have hY'low : D * (y k + 1) ≤ y (k + 1) := by rw [hys]; exact hlong
  have hDk : D ≤ D ^ k := Nat.le_self_pow (by omega) D
  have hDX : D * (x + 1) ≤ y k := le_trans (Nat.mul_le_mul_right _ hDk) hYlow
  have hY8 : 8 ≤ y k := by
    have : D ≤ D * (x + 1) := Nat.le_mul_of_pos_right D (by omega)
    omega
  obtain ⟨q, c, hqs, heq, hc⟩ := terras_bound (y k) s
  rw [← hys] at heq
  -- reduce the goal to $D^k \le 2^{2s}\cdot2a(2D+1)(b+1)$
  have hPpos : (0 : ℝ) < 2 * a * (2 * D + 1) * (b + 1) := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    positivity
  have hP1 : (1 : ℝ) ≤ 2 * a * (2 * D + 1) * (b + 1) := by
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have h2 : (8 : ℝ) ≤ D := by exact_mod_cast hD
    have h3 : (1 : ℝ) ≤ 2 * a * (2 * D + 1) := by nlinarith
    nlinarith
  suffices hmain : (D : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * s) * (2 * a * (2 * D + 1) * (b + 1)) by
    have hDpos : (0 : ℝ) < (D : ℝ) ^ k := by
      have : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
      positivity
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hDpos hmain
    rw [Real.logb_pow, Real.logb_mul (by positivity) hPpos.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
    push_cast at hlog
    linarith
  -- quantities over the reals
  have hX : (1 : ℝ) ≤ (x : ℝ) + 1 := by
    have : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    linarith
  have hu1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have h4s : (2 : ℝ) ^ (2 * s) = (2 : ℝ) ^ s * (2 : ℝ) ^ s := by rw [two_mul, pow_add]
  by_cases hcase : y k < 2 ^ (s - q)
  · -- (1): if $2^{s-q} > y_k$, then $D^k \le y_k < 2^s \le 2^{2s}$
    have hnat : D ^ k < 2 ^ (2 * s) := by
      have h1 : D ^ k ≤ D ^ k * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : 2 ^ (s - q) ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hreal : (D : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * s) := by exact_mod_cast hnat.le
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * s) := by positivity
    nlinarith
  · push Not at hcase
    -- transfer to the reals
    have hYR : (D : ℝ) ^ k * ((x : ℝ) + 1) ≤ (y k : ℝ) := by exact_mod_cast hYlow
    have hDXR : (D : ℝ) * ((x : ℝ) + 1) ≤ (y k : ℝ) := by exact_mod_cast hDX
    have hY8R : (8 : ℝ) ≤ (y k : ℝ) := by exact_mod_cast hY8
    have hwinR : 2 * (y (k + 1) : ℝ) + 2 ≤ 3 * (D : ℝ) * ((y k : ℝ) + 1) := by exact_mod_cast hwin
    have hY'R : (D : ℝ) * ((y k : ℝ) + 1) ≤ (y (k + 1) : ℝ) := by exact_mod_cast hY'low
    have heqR : (2 : ℝ) ^ s * (y (k + 1) : ℝ) = (3 : ℝ) ^ q * (y k : ℝ) + (c : ℝ) := by
      exact_mod_cast heq
    have hD8 : (8 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    -- $c < 2^{s-q}3^q \le y_k3^q$ and $c \le 2^s3^q$
    have hcY : (c : ℝ) ≤ (y k : ℝ) * (3 : ℝ) ^ q := by
      have : c ≤ y k * 3 ^ q := le_trans hc.le (Nat.mul_le_mul_right _ hcase)
      exact_mod_cast this
    have hcu : (c : ℝ) ≤ (2 : ℝ) ^ s * (3 : ℝ) ^ q := by
      have : c ≤ 2 ^ s * 3 ^ q :=
        le_trans hc.le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
      exact_mod_cast this
    have hYpos : (0 : ℝ) < (y k : ℝ) := by linarith
    have hupos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    -- second half of (1): $q \ge 2$
    have hq2 : 2 ≤ q := by
      have h5 : (4 : ℝ) < (3 : ℝ) ^ q := UTRSHORT.four_lt_v hu1 hYpos hD8 heqR hcY hY'R
      have h6 : 4 < 3 ^ q := by exact_mod_cast h5
      by_contra hlt
      push Not at hlt
      have : 3 ^ q ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    -- $3^q \le 2D2^s$
    have h3q : (3 : ℝ) ^ q ≤ 2 * (D : ℝ) * (2 : ℝ) ^ s :=
      UTRSHORT.v_le hupos (by linarith) (by linarith) heqR hc0 hwinR
    -- (3): $\lvert L\rvert \ge 2^m$ (from the natural-number form)
    have hgap := UTRSHORT.gap_two_pow (s := s) (m := m) (m' := m') ha ha' haa' hq2
    have hgapR : (a' : ℝ) * (2 : ℝ) ^ s * (2 : ℝ) ^ m' + (2 : ℝ) ^ m ≤ (3 : ℝ) ^ q * a * (2 : ℝ) ^ m ∨
        (3 : ℝ) ^ q * a * (2 : ℝ) ^ m + (2 : ℝ) ^ m ≤ (a' : ℝ) * (2 : ℝ) ^ s * (2 : ℝ) ^ m' := by
      rw [mul_assoc (a' : ℝ), ← pow_add]
      rcases hgap with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    -- (2)(4) and the summary
    have hw := UTRSHORT.w_le hupos.le (by positivity) hc0 heqR hgapR hm hm'
    have hQ := UTRSHORT.q_le hu1 hX hb0 (by linarith) h3q hcu
    have hP := UTRSHORT.P_le hX hbD hDXR hYR hm
    rw [h4s]
    exact UTRSHORT.final_le hX (Nat.cast_nonneg a) hP hw hQ

end Collatz.Buchi.R3.F28a
