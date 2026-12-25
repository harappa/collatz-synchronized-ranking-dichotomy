/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_A3a`.
Written proof: the explicit form of `LexMax.aff_lb2` (in the corrected form; a different derivation using the mode of $\mathrm{Bin}(J, 3/4)$).
Route: $B := \log(N+2)$, $J := \lceil (B+2)/0.1305\rceil$, $a := \lfloor 3(J+1)/4\rfloor$.
(1) $2^Je^B < 3^a$ (raising to the fourth power, $16^Je^{4B} < 27^J \le 3^{4a}$, $e^{0.522} \le 27/16$).
(2) From $4^J \le (J+1)\binom Ja3^a$ (`choose_mode`), $\Pr(S_J > B) \ge 2^J/((J+1)3^a)$ (`tail_ge_choose`).
(3) $3^a \le 37\cdot2^Je^{1.0073B}$ (raising to the fourth power, $3^{4a} \le 27^{J+1}$, $27/16 \le e^{0.524}$, $e^9 \le 3^9$).
(4) $J(J+1) \le (7.7B + 17.4)^2$.
The main one is `aff_lb2_explicit_pos` (from `aff_lb2_pos`); the earlier form is the bridge `aff_lb2_explicit_of_pos`.
-/
import CollatzProof.Buchi.R3.LexMax.U_A2
import CollatzProof.Buchi.R3.LexMax.U_B2

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax.UA3a

/-- The binomial term $\binom Ja3^a$ is at most the next term if $4a + 1 \le 3J$. -/
theorem step_up (J a : ℕ) (h : 4 * a + 1 ≤ 3 * J) :
    J.choose a * 3 ^ a ≤ J.choose (a + 1) * 3 ^ (a + 1) := by
  have key := Nat.choose_succ_right_eq J a
  have ha : a + 1 ≤ 3 * (J - a) := by omega
  have h2 : J.choose a * 3 ^ a * (a + 1) ≤ J.choose (a + 1) * 3 ^ (a + 1) * (a + 1) := by
    calc J.choose a * 3 ^ a * (a + 1) ≤ J.choose a * 3 ^ a * (3 * (J - a)) :=
          Nat.mul_le_mul_left _ ha
      _ = J.choose (a + 1) * (a + 1) * 3 ^ (a + 1) := by rw [key]; ring
      _ = J.choose (a + 1) * 3 ^ (a + 1) * (a + 1) := by ring
  exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos a)

/-- The binomial term $\binom Ja3^a$ is at least the next term if $3J \le 4a$. -/
theorem step_down (J a : ℕ) (h : 3 * J ≤ 4 * a) :
    J.choose (a + 1) * 3 ^ (a + 1) ≤ J.choose a * 3 ^ a := by
  have key := Nat.choose_succ_right_eq J a
  have ha : 3 * (J - a) ≤ a + 1 := by omega
  have h2 : J.choose (a + 1) * 3 ^ (a + 1) * (a + 1) ≤ J.choose a * 3 ^ a * (a + 1) := by
    calc J.choose (a + 1) * 3 ^ (a + 1) * (a + 1) = J.choose a * 3 ^ a * (3 * (J - a)) := by
          rw [show J.choose (a + 1) * 3 ^ (a + 1) * (a + 1) = J.choose (a + 1) * (a + 1) * 3 ^ (a + 1) by ring,
            key]; ring
      _ ≤ J.choose a * 3 ^ a * (a + 1) := Nat.mul_le_mul_left _ ha
  exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos a)

/-- Ascending: if `a + d = s` and `s ≤ ⌊3(J+1)/4⌋`, then $\binom Ja3^a \le \binom Js3^s$. -/
theorem up_chain (J s : ℕ) (hs : s ≤ 3 * (J + 1) / 4) :
    ∀ d a, a + d = s → J.choose a * 3 ^ a ≤ J.choose s * 3 ^ s := by
  intro d
  induction d with
  | zero => intro a h; subst h; simp
  | succ d ih =>
    intro a h
    have h1 : J.choose a * 3 ^ a ≤ J.choose (a + 1) * 3 ^ (a + 1) := step_up J a (by omega)
    exact h1.trans (ih (a + 1) (by omega))

/-- Descending: if `s ≥ ⌊3(J+1)/4⌋` (hence $3J \le 4s$), then $\binom J{s+d}3^{s+d} \le \binom Js3^s$. -/
theorem down_chain (J s : ℕ) (hs : 3 * J ≤ 4 * s) :
    ∀ d, J.choose (s + d) * 3 ^ (s + d) ≤ J.choose s * 3 ^ s := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : J.choose (s + d + 1) * 3 ^ (s + d + 1) ≤ J.choose (s + d) * 3 ^ (s + d) :=
      step_down J (s + d) (by omega)
    rw [show s + (d + 1) = s + d + 1 by ring]
    exact h1.trans ih

/-- $\binom Ja3^a$ is maximal at the mode $a^* = \lfloor 3(J+1)/4\rfloor$. -/
theorem mode_max (J a : ℕ) :
    J.choose a * 3 ^ a ≤ J.choose (3 * (J + 1) / 4) * 3 ^ (3 * (J + 1) / 4) := by
  rcases le_total a (3 * (J + 1) / 4) with h | h
  · exact up_chain J _ le_rfl (3 * (J + 1) / 4 - a) a (by omega)
  · have := down_chain J (3 * (J + 1) / 4) (by omega) (a - 3 * (J + 1) / 4)
    rwa [show 3 * (J + 1) / 4 + (a - 3 * (J + 1) / 4) = a by omega] at this

end Collatz.Buchi.R3.LexMax.UA3a

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-- The probability of the mode of the binomial distribution $\mathrm{Bin}(J, 3/4)$ is $\ge 1/(J+1)$. -/
theorem choose_mode (J : ℕ) :
    3 * (J + 1) / 4 ≤ J ∧ 3 * J ≤ 4 * (3 * (J + 1) / 4) ∧
      4 ^ J ≤ (J + 1) * (J.choose (3 * (J + 1) / 4) * 3 ^ (3 * (J + 1) / 4)) := by
  refine ⟨by omega, by omega, ?_⟩
  have h4 : 4 ^ J = ∑ m ∈ Finset.range (J + 1), J.choose m * 3 ^ m := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, add_pow]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [one_pow, mul_one, mul_comm, Nat.cast_id]
  rw [h4]
  have := Finset.sum_le_card_nsmul (Finset.range (J + 1)) (fun m => J.choose m * 3 ^ m)
    (J.choose (3 * (J + 1) / 4) * 3 ^ (3 * (J + 1) / 4)) (fun m _ => UA3a.mode_max J m)
  simpa [Finset.card_range, smul_eq_mul] using this

theorem tail_ge_choose (J a : ℕ) (ha : a ≤ J) (t : ℝ) (h : (2 : ℝ) ^ J * Real.exp t < (3 : ℝ) ^ a) :
    (J.choose a : ℝ) / (2 : ℝ) ^ J ≤ tailPr J t := by
  unfold tailPr
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hmem : a ∈ Finset.range (J + 1) := Finset.mem_range.mpr (by omega)
  have := Finset.single_le_sum (s := Finset.range (J + 1))
    (f := fun a' => if (2 : ℝ) ^ J * Real.exp t < (3 : ℝ) ^ a' then (J.choose a' : ℝ) else 0)
    (fun i _ => by split_ifs <;> positivity) hmem
  simpa [h] using this

end Collatz.Buchi.R3.LexMax

namespace Collatz.Buchi.R3.LexMax.UA3a

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax

/-- $e^{0.522} \le 27/16$ (Taylor upper bound, 5 terms). -/
theorem exp_0522 : Real.exp ((261 / 500) : ℝ) ≤ 27 / 16 := by
  refine (Real.exp_bound' (x := ((261 / 500) : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- $27/16 \le e^{0.524}$ (Taylor partial sum, 5 terms). -/
theorem exp_0524 : (27 / 16 : ℝ) ≤ Real.exp ((131 / 250) : ℝ) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := ((131 / 250) : ℝ)) (by norm_num) 5)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- $e^9 \le 3^9$. -/
theorem exp_nine : Real.exp (9 : ℝ) ≤ 3 ^ 9 := by
  have h1 : Real.exp (9 : ℝ) = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 9

/-- Basic estimates for the number of steps $J := \lceil (B+2)/0.1305\rceil$. -/
theorem J_bounds (B : ℝ) (hB : 0 ≤ B) :
    (B + 2) / (261 / 2000) ≤ (⌈(B + 2) / (261 / 2000)⌉₊ : ℝ) ∧ (⌈(B + 2) / (261 / 2000)⌉₊ : ℝ) < (B + 2) / (261 / 2000) + 1 := by
  refine ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

/-- (1): $2^Je^B < 3^a$. -/
theorem tail_cond (B : ℝ) (J a : ℕ) (hJ : (B + 2) / (261 / 2000) ≤ (J : ℝ))
    (ha : 3 * J ≤ 4 * a) : (2 : ℝ) ^ J * Real.exp B < (3 : ℝ) ^ a := by
  have hy : (0 : ℝ) ≤ (3 : ℝ) ^ a := by positivity
  refine lt_of_pow_lt_pow_left₀ 4 hy ?_
  have hx4 : ((2 : ℝ) ^ J * Real.exp B) ^ 4 = (16 : ℝ) ^ J * Real.exp (4 * B) := by
    rw [mul_pow, ← pow_mul, show (4 : ℝ) * B = (4 : ℕ) * B by norm_num, Real.exp_nat_mul]
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, mul_comm 4 J]
  have hy4 : (27 : ℝ) ^ J ≤ ((3 : ℝ) ^ a) ^ 4 := by
    rw [← pow_mul, show (27 : ℝ) = 3 ^ 3 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h27 : (27 : ℝ) ^ J = (16 : ℝ) ^ J * (27 / 16 : ℝ) ^ J := by
    rw [← mul_pow]; norm_num
  have hE : Real.exp (4 * B) < Real.exp ((261 / 500) * J) := by
    rw [Real.exp_lt_exp]
    have : ((261 / 500) : ℝ) * ((B + 2) / (261 / 2000)) = 4 * (B + 2) := by ring
    nlinarith
  have hE2 : Real.exp ((261 / 500) * J) ≤ (27 / 16 : ℝ) ^ J := by
    rw [show ((261 / 500) : ℝ) * J = (J : ℝ) * (261 / 500) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_0522 J
  rw [hx4]
  calc (16 : ℝ) ^ J * Real.exp (4 * B) < (16 : ℝ) ^ J * (27 / 16 : ℝ) ^ J := by
        apply mul_lt_mul_of_pos_left (hE.trans_le hE2) (by positivity)
    _ = (27 : ℝ) ^ J := h27.symm
    _ ≤ _ := hy4

/-- (3): $3^a \le 37\cdot 2^J e^{1.0073B}$. -/
theorem pow3_le (B : ℝ) (hB : 0 ≤ B) (J a : ℕ) (hJ : (J : ℝ) < (B + 2) / (261 / 2000) + 1)
    (ha : 4 * a ≤ 3 * (J + 1)) :
    (3 : ℝ) ^ a ≤ 37 * (2 : ℝ) ^ J * Real.exp (10073 / 10000 * B) := by
  have hb : (0 : ℝ) ≤ 37 * (2 : ℝ) ^ J * Real.exp (10073 / 10000 * B) := by positivity
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hb ?_
  have hy4 : ((3 : ℝ) ^ a) ^ 4 ≤ 27 * (27 : ℝ) ^ J := by
    rw [← pow_mul, show (27 : ℝ) * 27 ^ J = 3 ^ (3 * (J + 1)) by
      rw [pow_mul, show (3 : ℝ) ^ 3 = 27 by norm_num, pow_succ]; ring]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hb4 : (37 * (2 : ℝ) ^ J * Real.exp (10073 / 10000 * B)) ^ 4 =
      37 ^ 4 * (16 : ℝ) ^ J * Real.exp (4 * (10073 / 10000) * B) := by
    rw [mul_pow, mul_pow, ← pow_mul, show (4 : ℝ) * (10073 / 10000) * B = (4 : ℕ) * (10073 / 10000 * B) by
      push_cast; ring, Real.exp_nat_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, mul_comm 4 J]
  have h27 : (27 : ℝ) ^ J = (16 : ℝ) ^ J * (27 / 16 : ℝ) ^ J := by
    rw [← mul_pow]; norm_num
  have hE1 : (27 / 16 : ℝ) ^ J ≤ Real.exp ((131 / 250) * J) := by
    rw [show ((131 / 250) : ℝ) * J = (J : ℝ) * (131 / 250) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_0524 J
  have hE2 : Real.exp ((131 / 250) * J) ≤ Real.exp 9 * Real.exp (4 * (10073 / 10000) * B) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have e1 : (B + 2) / (261 / 2000) = (B + 2) * (2000 / 261) := by ring
    rw [e1] at hJ
    have : ((131 / 250) : ℝ) * ((B + 2) * (2000 / 261) + 1) ≤ 9 + 4 * (10073 / 10000) * B := by
      nlinarith
    nlinarith
  have h9 := exp_nine
  rw [hb4]
  calc ((3 : ℝ) ^ a) ^ 4 ≤ 27 * (27 : ℝ) ^ J := hy4
    _ = 27 * (16 : ℝ) ^ J * (27 / 16 : ℝ) ^ J := by rw [h27]; ring
    _ ≤ 27 * (16 : ℝ) ^ J * (Real.exp 9 * Real.exp (4 * (10073 / 10000) * B)) := by
        apply mul_le_mul_of_nonneg_left (hE1.trans hE2) (by positivity)
    _ ≤ 27 * (16 : ℝ) ^ J * (3 ^ 9 * Real.exp (4 * (10073 / 10000) * B)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right h9 (by positivity)
    _ ≤ 37 ^ 4 * (16 : ℝ) ^ J * Real.exp (4 * (10073 / 10000) * B) := by
        have h0 : (0 : ℝ) ≤ (16 : ℝ) ^ J * Real.exp (4 * (10073 / 10000) * B) := by positivity
        nlinarith

/-- (4): $J(J+1) \le (7.7B + 17.4)^2$. -/
theorem J_sq (B : ℝ) (hB : 0 ≤ B) (J : ℕ) (hJ : (J : ℝ) < (B + 2) / (261 / 2000) + 1) :
    (J : ℝ) * ((J : ℝ) + 1) ≤ (77 / 10 * B + 87 / 5) ^ 2 := by
  have h1 : (J : ℝ) + 1 ≤ 77 / 10 * B + 87 / 5 := by
    have : (B + 2) / (261 / 2000) + 2 ≤ 77 / 10 * B + 87 / 5 := by
      have e1 : (B + 2) / (261 / 2000) = (B + 2) * (2000 / 261) := by ring
      rw [e1]; nlinarith
    linarith
  have h0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  nlinarith

/-- The numerical core of the explicit form: for `B ≥ 0`, there is `J ≥ 1` such that the expression on the right-hand side is at most $\Pr(S_J > B)/J$. -/
theorem explicit_core (B : ℝ) (hB : 0 ≤ B) :
    ∃ J : ℕ, 1 ≤ J ∧
      Real.exp (-(10073 / 10000 : ℝ) * B) / (37 * (77 / 10 * B + 87 / 5) ^ 2) ≤ tailPr J B / (J : ℝ) := by
  set J := ⌈(B + 2) / (261 / 2000)⌉₊ with hJdef
  obtain ⟨hJ1, hJ2⟩ := J_bounds B hB
  rw [← hJdef] at hJ1 hJ2
  set a := 3 * (J + 1) / 4 with hadef
  obtain ⟨haJ, ha3, hmode⟩ := choose_mode J
  rw [← hadef] at haJ ha3 hmode
  have hJpos : (1 : ℝ) ≤ (J : ℝ) := by
    have : (1 : ℝ) ≤ (B + 2) / (261 / 2000) := by rw [le_div_iff₀ (by norm_num)]; linarith
    linarith
  have hJ1n : 1 ≤ J := by exact_mod_cast hJpos
  refine ⟨J, hJ1n, ?_⟩
  have hT : (J.choose a : ℝ) / (2 : ℝ) ^ J ≤ tailPr J B :=
    tail_ge_choose J a haJ B (tail_cond B J a hJ1 ha3)
  have hQ := pow3_le B hB J a hJ2 (by omega)
  have hX := J_sq B hB J hJ2
  have hC : ((2 : ℝ) ^ J) * (2 : ℝ) ^ J ≤ ((J : ℝ) + 1) * ((J.choose a : ℝ) * (3 : ℝ) ^ a) := by
    have : ((4 ^ J : ℕ) : ℝ) ≤ (((J + 1) * (J.choose a * 3 ^ a) : ℕ) : ℝ) := by exact_mod_cast hmode
    push_cast at this
    rw [← mul_pow]; norm_num; linarith
  -- Notation
  set P : ℝ := (2 : ℝ) ^ J with hP
  set Q : ℝ := (3 : ℝ) ^ a with hQdef
  set C : ℝ := (J.choose a : ℝ) with hCdef
  set X : ℝ := 77 / 10 * B + 87 / 5 with hXdef
  set e : ℝ := Real.exp (-(10073 / 10000 : ℝ) * B) with hedef
  have hPpos : 0 < P := by positivity
  have hQpos : 0 < Q := by positivity
  have hepos : 0 < e := Real.exp_pos _
  have hXpos : 0 < X := by rw [hXdef]; positivity
  have heQ : e * Q ≤ 37 * P := by
    have h1 : e * Real.exp (10073 / 10000 * B) = 1 := by
      rw [hedef, ← Real.exp_add]; simp
    calc e * Q ≤ e * (37 * P * Real.exp (10073 / 10000 * B)) := mul_le_mul_of_nonneg_left hQ hepos.le
      _ = 37 * P * (e * Real.exp (10073 / 10000 * B)) := by ring
      _ = 37 * P := by rw [h1, mul_one]
  have hJr : (0 : ℝ) < (J : ℝ) := by linarith
  -- e/(37 X^2) ≤ C/(P J)
  have hmain : e / (37 * X ^ 2) ≤ C / P / (J : ℝ) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    -- e * (P * J) ≤ C * (37 * X^2)
    have h1 : e * Q * (P * J) ≤ 37 * P * (P * J) := mul_le_mul_of_nonneg_right heQ (by positivity)
    have h2 : P * P * (J : ℝ) ≤ (J : ℝ) * ((J : ℝ) + 1) * (C * Q) := by
      have := mul_le_mul_of_nonneg_left hC hJr.le
      linarith
    have h3 : (J : ℝ) * ((J : ℝ) + 1) * (C * Q) ≤ X ^ 2 * (C * Q) :=
      mul_le_mul_of_nonneg_right hX (by positivity)
    have h4 : e * (P * J) * Q ≤ C * (37 * X ^ 2) * Q := by nlinarith
    exact le_of_mul_le_mul_right h4 hQpos
  calc e / (37 * X ^ 2) ≤ C / P / (J : ℝ) := hmain
    _ ≤ tailPr J B / (J : ℝ) := div_le_div_of_nonneg_right hT hJr.le

end Collatz.Buchi.R3.LexMax.UA3a

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

theorem aff_lb2_explicit_pos : aff_lb2_explicit_pos_stmt.{0} := by
  intro m α β τ hα σ _ M R hM hR
  set N' : ℝ := (Fintype.card σ : ℝ) + 2 with hN'
  have hN'pos : 0 < N' := by positivity
  have hB : 0 ≤ Real.log N' := Real.log_nonneg (by rw [hN']; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)])
  obtain ⟨J, hJ, hcore⟩ := UA3a.explicit_core (Real.log N') hB
  have h2 := aff_lb2_pos m α β τ hα M R hM hR J hJ
  refine LDGeR_mono _ _ _ ?_ h2
  rw [Real.rpow_def_of_pos hN'pos]
  convert hcore using 3
  ring

theorem aff_lb2_explicit : aff_lb2_explicit_stmt.{0} :=
  aff_lb2_explicit_of_pos aff_lb2_explicit_pos

end Collatz.Buchi.R3.LexMax
