/-
Implementation of the module `U_ENT` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family).
Source: the numerics of the proof of proposition `Z41.z41_2` in the written proof.

Route (differences from the written proof):
* `choose_le_exp_binEntropy`: one term of the binomial theorem, $\binom{n}{a}p^a(1-p)^{n-a} \le 1$ ($p = a/n$).
* `z2_sum_small`: a term is at most $e^{nf(a/n)}$, $f(x) = x\ln x - (1-x)\ln(1-x)$. For $12a \le n$,
  $f(x) \le x\ln x + x$ gives term $\le (3a/n)^a \le (12/n)2^{-a}$. For $12a > n$, the convexity of $f$ on $[0, 1/2]$
  (monotonicity of the derivative $\ln(x(1-x)) + 2$), $f(0) = f(1/2) = 0$ and $f(1/4) < 0$ ($16 < 27$) give, by the chord,
  $f(x) \le -L\min(x, 1/2 - x)$, $L := -4f(1/4)$. Instead of the written proof's "$e^{nf(1/2-\varepsilon)}$",
  the chord bound $-L\min(1/12, \varepsilon)$ is used (the exponent is weaker than in the written proof, but enough for the claimed $O_\varepsilon(1/n)$).
* `z2_sum_two`: from one term of the trinomial expansion, $\binom{n}{a}\binom{n-a}{b}x^ay^bz^c \le 1$, a term is $\le x^ay^b/z^c$;
  with $x, y \le 3/5$, $z^c \ge e^{c - n/5}5^{-c}$ ($\ln(5z) \ge 1 - 1/(5z)$) and $c \le n/5$, the exponent is
  $-\kappa n$, $\kappa = (3\ln 5 - 4\ln 3)/5 \approx 0.087$ (weaker than the written proof's $-0.29$, but enough for $O(1/n)$).
-/
import CollatzProof.Buchi.R3.Z41.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

namespace UENT

/-- One term of the binomial theorem: $\binom{m}{k}x^ky^{m-k} \le (x+y)^m$. -/
theorem choose_mul_pow_le (m k : ℕ) (hk : k ≤ m) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (m.choose k : ℝ) * x ^ k * y ^ (m - k) ≤ (x + y) ^ m := by
  rw [add_pow]
  have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
  calc (m.choose k : ℝ) * x ^ k * y ^ (m - k) = x ^ k * y ^ (m - k) * (m.choose k : ℝ) := by ring
    _ ≤ ∑ j ∈ Finset.range (m + 1), x ^ j * y ^ (m - j) * (m.choose j : ℝ) :=
      Finset.single_le_sum (f := fun j => x ^ j * y ^ (m - j) * (m.choose j : ℝ))
        (fun j _ => by positivity) hmem

end UENT

open UENT in
/-- $\binom{n}{a} \le e^{nH(a/n)}$ ($H$ is the binary entropy with natural logarithms). -/
theorem choose_le_exp_binEntropy (n a : ℕ) (ha : a ≤ n) :
    (n.choose a : ℝ) ≤ Real.exp (n * Real.binEntropy ((a : ℝ) / n)) := by
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; simp
  rcases eq_or_lt_of_le ha with h1 | h1
  · subst h1
    have hn : (a : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    simp [div_self hn]
  set p : ℝ := (a : ℝ) / n with hp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) h1)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast h0
  have han : (a : ℝ) < n := by exact_mod_cast h1
  have hp0 : 0 < p := div_pos ha0 hn0
  have hp1 : p < 1 := (div_lt_one hn0).2 han
  have hq0 : 0 < 1 - p := by linarith
  have hnp : (n : ℝ) * p = a := by rw [hp]; field_simp
  have hE : Real.exp (n * Real.binEntropy p) = (p⁻¹) ^ a * ((1 - p)⁻¹) ^ (n - a) := by
    have hsplit : (n : ℝ) * Real.binEntropy p =
        (a : ℝ) * Real.log p⁻¹ + ((n - a : ℕ) : ℝ) * Real.log (1 - p)⁻¹ := by
      unfold Real.binEntropy
      rw [Nat.cast_sub ha]
      generalize Real.log p⁻¹ = L1
      generalize Real.log (1 - p)⁻¹ = L2
      have : (n : ℝ) * (p * L1 + (1 - p) * L2) = (n * p) * L1 + (n - n * p) * L2 := by ring
      rw [this, hnp]
    rw [hsplit, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (inv_pos.2 hp0),
      Real.exp_log (inv_pos.2 hq0)]
  have hkey := choose_mul_pow_le n a ha p (1 - p) hp0.le hq0.le
  rw [show p + (1 - p) = 1 by ring, one_pow] at hkey
  have hpos : 0 < p ^ a * (1 - p) ^ (n - a) := by positivity
  rw [hE]
  have hid : (p⁻¹) ^ a * ((1 - p)⁻¹) ^ (n - a) * (p ^ a * (1 - p) ^ (n - a)) = 1 := by
    rw [inv_pow, inv_pow]
    field_simp
  refine le_of_mul_le_mul_right ?_ hpos
  rw [hid]
  calc (n.choose a : ℝ) * (p ^ a * (1 - p) ^ (n - a)) = (n.choose a : ℝ) * p ^ a * (1 - p) ^ (n - a) := by ring
    _ ≤ 1 := hkey

namespace UENT

/-- The $f(x) = x\ln x - (1-x)\ln(1-x)$ of the written proof (the exponent in $\binom{n}{a}(a/n)^{2a} \le e^{nf(a/n)}$). -/
noncomputable def fz (x : ℝ) : ℝ := x * Real.log x - (1 - x) * Real.log (1 - x)

theorem hasDerivAt_fz {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt fz (Real.log x + Real.log (1 - x) + 2) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have h1 := Real.hasDerivAt_mul_log hx0
  have h2 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y)) ((Real.log (1 - x) + 1) * (-1)) x := by
    have hin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    exact (Real.hasDerivAt_mul_log hx1).comp x hin
  have h3 := h1.sub h2
  unfold fz
  convert h3 using 1
  ring

theorem fz_convex : ConvexOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) fz := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · have h1 : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
    have h2 : Continuous fun x : ℝ => (1 - x) * Real.log (1 - x) :=
      h1.comp (continuous_const.sub continuous_id)
    exact (h1.sub h2).continuousOn
  · rw [interior_Icc]
    intro x hx
    exact (hasDerivAt_fz hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_fz hx).deriv, (hasDerivAt_fz hy).deriv]
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hy0 : 0 < y := hy.1
    have hy1 : 0 < 1 - y := by linarith [hy.2]
    have hm : x * (1 - x) ≤ y * (1 - y) := by nlinarith [hx.2, hy.2]
    have hl := Real.log_le_log (mul_pos hx0 hx1) hm
    rw [Real.log_mul hx0.ne' hx1.ne', Real.log_mul hy0.ne' hy1.ne'] at hl
    linarith

theorem fz_zero : fz 0 = 0 := by simp [fz]

theorem fz_half : fz (1 / 2) = 0 := by
  unfold fz
  norm_num

/-- $4f(1/4) = \ln(1/4) - \ln(27/64) < 0$ ($16 < 27$). -/
theorem fz_quarter_neg : fz (1 / 4) < 0 := by
  unfold fz
  have h : (3 : ℝ) * Real.log (3 / 4) = Real.log ((3 / 4) ^ 3) := by
    rw [Real.log_pow]; norm_num
  have hlt : Real.log (1 / 4 : ℝ) < Real.log ((3 / 4) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  norm_num at h hlt ⊢
  linarith

/-- The chord bound: for $x \in [0, 1/2]$, $f(x) \le 4f(1/4)\min(x, 1/2 - x)$. -/
theorem fz_le_chord (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    fz x ≤ 4 * fz (1 / 4) * min x (1 / 2 - x) := by
  have hq := fz_quarter_neg
  rcases le_total x (1 / 4) with h | h
  · -- $x = (4x)\cdot\frac14 + (1-4x)\cdot 0$
    have hc := fz_convex.2 (show (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) from ⟨by norm_num, by norm_num⟩)
      (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) from ⟨le_refl _, by norm_num⟩)
      (show (0 : ℝ) ≤ 4 * x by linarith) (show (0 : ℝ) ≤ 1 - 4 * x by linarith) (by ring)
    simp only [smul_eq_mul] at hc
    rw [show 4 * x * (1 / 4) + (1 - 4 * x) * 0 = x by ring, fz_zero, mul_zero, add_zero] at hc
    have hmin : x ≤ 1 / 2 - x := by linarith
    rw [min_eq_left hmin]
    linarith
  · -- $x = (2 - 4x)\cdot\frac14 + (4x - 1)\cdot\frac12$
    have hc := fz_convex.2 (show (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) from ⟨by norm_num, by norm_num⟩)
      (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) from ⟨by norm_num, le_refl _⟩)
      (show (0 : ℝ) ≤ 2 - 4 * x by linarith) (show (0 : ℝ) ≤ 4 * x - 1 by linarith) (by ring)
    simp only [smul_eq_mul] at hc
    rw [show (2 - 4 * x) * (1 / 4) + (4 * x - 1) * (1 / 2) = x by ring, fz_half, mul_zero,
      add_zero] at hc
    rcases le_total x (1 / 2 - x) with h' | h'
    · rw [min_eq_left h']
      have : x = 1 / 4 := by linarith
      subst this
      linarith [show 4 * fz (1 / 4) * (1 / 4) = fz (1 / 4) by ring,
        show (2 - 4 * (1 / 4 : ℝ)) * fz (1 / 4) = fz (1 / 4) by ring]
    · rw [min_eq_right h']
      nlinarith

/-- Small $x$: $f(x) \le x\ln x + x$ ($x \in [0, 1)$). -/
theorem fz_le_small (x : ℝ) (hx1 : x < 1) : fz x ≤ x * Real.log x + x := by
  unfold fz
  have hq : 0 < 1 - x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hq
  have h2 : (1 - x) * (1 - (1 - x)⁻¹) ≤ (1 - x) * Real.log (1 - x) :=
    mul_le_mul_of_nonneg_left h hq.le
  have h3 : (1 - x) * (1 - (1 - x)⁻¹) = -x := by field_simp; ring
  rw [h3] at h2
  linarith

/-- An upper bound for a term: for $1 \le a \le n$, $\binom{n}{a}(a/n)^{2a} \le e^{nf(a/n)}$. -/
theorem term_le_exp (n a : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ n) :
    (n.choose a : ℝ) * ((a : ℝ) / n) ^ (2 * a) ≤ Real.exp (n * fz ((a : ℝ) / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le ha1 ha)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  set p : ℝ := (a : ℝ) / n with hp
  have hp0 : 0 < p := div_pos ha0 hn0
  have hnp : (n : ℝ) * p = a := by rw [hp]; field_simp
  have hc := choose_le_exp_binEntropy n a ha
  rw [← hp] at hc
  have hpow : p ^ (2 * a) = Real.exp ((2 * a : ℕ) * Real.log p) := by
    rw [Real.exp_nat_mul, Real.exp_log hp0]
  have hsum : (n : ℝ) * Real.binEntropy p + ((2 * a : ℕ) : ℝ) * Real.log p = n * fz p := by
    unfold Real.binEntropy fz
    rw [Real.log_inv, Real.log_inv]
    push_cast
    rw [← hnp]
    ring
  calc (n.choose a : ℝ) * p ^ (2 * a) ≤ Real.exp (n * Real.binEntropy p) * p ^ (2 * a) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = Real.exp (n * fz p) := by rw [hpow, ← Real.exp_add, hsum]

/-- Polynomial against exponential: $(n+1)^2e^{-\eta n} \le (24/\eta^3)/n$. -/
theorem poly_exp_le (η : ℝ) (hη : 0 < η) (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ 2 * Real.exp (-(η * n)) ≤ (24 / η ^ 3) / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx := Real.pow_div_factorial_le_exp (x := η * n) (by positivity) 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at hx
  have hE : 0 < Real.exp (η * n) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hE hn0, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have h4 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
  calc ((n : ℝ) + 1) ^ 2 * n * η ^ 3 ≤ 4 * (n : ℝ) ^ 2 * n * η ^ 3 := by
        have : 0 ≤ (n : ℝ) * η ^ 3 := by positivity
        nlinarith
    _ = 24 * ((η * n) ^ 3 / 6) := by ring
    _ ≤ 24 * Real.exp (η * n) := by linarith


/-- $e \le 3$ ($e^{-1/6} \ge 5/6$ by `Real.add_one_le_exp`, so $e \le (6/5)^6 < 3$; `ExponentialBounds` is not
used). -/
theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := Real.add_one_le_exp (-(1 / 6 : ℝ))
  rw [Real.exp_neg] at h
  have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have h3 : (5 / 6 : ℝ) ≤ (Real.exp (1 / 6 : ℝ))⁻¹ := by linarith
    rw [le_inv_comm₀ (by norm_num) hpos] at h3
    linarith
  have h4 : Real.exp 1 = Real.exp (1 / 6 : ℝ) ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h4]
  calc Real.exp (1 / 6 : ℝ) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ hpos.le h2 6
    _ ≤ 3 := by norm_num

/-- Small $a$ ($12a \le n$): term $\le (3a/n)^a \le (12/n)2^{-a}$. -/
theorem small_term (n a : ℕ) (ha1 : 1 ≤ a) (h12 : 12 * a ≤ n) :
    (n.choose a : ℝ) * ((a : ℝ) / n) ^ (2 * a) ≤ (12 / n) * (1 / (2 : ℝ)) ^ a := by
  have ha : a ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have h12r : (12 : ℝ) * a ≤ n := by exact_mod_cast h12
  have h1 := term_le_exp n a ha1 ha
  set p : ℝ := (a : ℝ) / n with hp
  have hp0 : 0 < p := div_pos ha0 hn0
  have hp12 : 12 * p ≤ 1 := by
    rw [hp, ← mul_div_assoc, div_le_one hn0]; exact h12r
  have hnp : (n : ℝ) * p = a := by rw [hp]; field_simp
  have h2 : (n : ℝ) * fz p ≤ (a : ℝ) * Real.log p + (a : ℝ) * 1 := by
    have h := mul_le_mul_of_nonneg_left (fz_le_small p (by linarith)) hn0.le
    calc (n : ℝ) * fz p ≤ n * (p * Real.log p + p) := h
      _ = (n * p) * Real.log p + (n * p) * 1 := by ring
      _ = _ := by rw [hnp]
  have h3 : Real.exp ((a : ℝ) * Real.log p + (a : ℝ) * 1) = p ^ a * (Real.exp 1) ^ a := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp0]
  have h4 : p ^ a * (Real.exp 1) ^ a ≤ (3 * p) ^ a := by
    rw [mul_pow, mul_comm ((3 : ℝ) ^ a)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three a) (by positivity)
  have h5 : (3 * p) ^ a ≤ (12 * p) * (1 / 4 : ℝ) ^ a := by
    rw [show 3 * p = (12 * p) * (1 / 4) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) hp12 (by omega))
      (by positivity)
  have h6 : (a : ℝ) * (1 / 4 : ℝ) ^ a ≤ (1 / (2 : ℝ)) ^ a := by
    have hlt : (a : ℝ) < 2 ^ a := by exact_mod_cast Nat.lt_two_pow_self
    have h7 : (a : ℝ) * (1 / (2 : ℝ)) ^ a ≤ 1 := by
      rw [div_pow, one_pow, ← div_eq_mul_one_div, div_le_one (by positivity)]; exact hlt.le
    calc (a : ℝ) * (1 / 4 : ℝ) ^ a = ((a : ℝ) * (1 / (2 : ℝ)) ^ a) * (1 / (2 : ℝ)) ^ a := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ 1 * (1 / (2 : ℝ)) ^ a := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = _ := one_mul _
  calc (n.choose a : ℝ) * p ^ (2 * a) ≤ Real.exp (n * fz p) := h1
    _ ≤ Real.exp ((a : ℝ) * Real.log p + (a : ℝ) * 1) := Real.exp_le_exp.2 h2
    _ = p ^ a * (Real.exp 1) ^ a := h3
    _ ≤ (3 * p) ^ a := h4
    _ ≤ (12 * p) * (1 / 4 : ℝ) ^ a := h5
    _ = (12 / n) * ((a : ℝ) * (1 / 4 : ℝ) ^ a) := by rw [hp]; ring
    _ ≤ (12 / n) * (1 / (2 : ℝ)) ^ a := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- Middle $a$ ($n < 12a$, $a \le (1/2-\varepsilon)n$): term $\le e^{-\eta n}$, $\eta = L\min(1/12, \varepsilon)$,
$L = -4f(1/4)$. -/
theorem mid_term (ε : ℝ) (hε : 0 < ε) (n a : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ n) (h12 : n < 12 * a)
    (hae : (a : ℝ) ≤ (1 / 2 - ε) * n) :
    (n.choose a : ℝ) * ((a : ℝ) / n) ^ (2 * a) ≤
      Real.exp (-((-(4 * fz (1 / 4)) * min (1 / 12) ε) * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le ha1 ha)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have h12r : (n : ℝ) < 12 * a := by exact_mod_cast h12
  have h1 := term_le_exp n a ha1 ha
  set p : ℝ := (a : ℝ) / n with hp
  have hp0 : 0 < p := div_pos ha0 hn0
  have hp12 : 1 / 12 < p := by
    rw [hp, lt_div_iff₀ hn0]; linarith
  have hpe : p ≤ 1 / 2 - ε := by
    rw [hp, div_le_iff₀ hn0]; exact hae
  have hch := fz_le_chord p hp0.le (by linarith)
  have hm : min (1 / 12) ε ≤ min p (1 / 2 - p) :=
    min_le_min hp12.le (by linarith)
  have hq := fz_quarter_neg
  have h2 : fz p ≤ 4 * fz (1 / 4) * min (1 / 12) ε :=
    le_trans hch (mul_le_mul_of_nonpos_left hm (by linarith))
  refine le_trans h1 (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left h2 hn0.le
  linarith

/-- A part of the bound from one term of the trinomial expansion: $z^c \ge e^{c - n/5 - c\ln 5}$ ($z = c/n$). -/
theorem zc_lower (n c : ℕ) (hn : 1 ≤ n) :
    Real.exp ((c : ℝ) - n / 5 - c * Real.log 5) ≤ ((c : ℝ) / n) ^ c := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0
    simp only [Nat.cast_zero, pow_zero, zero_sub, zero_mul, sub_zero]
    rw [Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ n / 5 := by positivity
    linarith
  have hc0 : (0 : ℝ) < c := by exact_mod_cast h0
  set z : ℝ := (c : ℝ) / n with hz
  have hz0 : 0 < z := div_pos hc0 hn0
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 5 * z by positivity)
  rw [Real.log_mul (by norm_num) hz0.ne'] at h1
  have h2 : (c : ℝ) * (5 * z)⁻¹ = n / 5 := by
    rw [hz]; field_simp
  have h3 : (c : ℝ) - n / 5 - c * Real.log 5 ≤ c * Real.log z := by
    have := mul_le_mul_of_nonneg_left h1 hc0.le
    rw [mul_sub, mul_one, h2, mul_add] at this
    linarith
  calc Real.exp ((c : ℝ) - n / 5 - c * Real.log 5) ≤ Real.exp (c * Real.log z) := Real.exp_le_exp.2 h3
    _ = z ^ c := by rw [Real.exp_nat_mul, Real.exp_log hz0]

/-- The exponent of the second sum: $\kappa = (3\ln 5 - 4\ln 3)/5$. -/
noncomputable def kap2 : ℝ := (3 * Real.log 5 - 4 * Real.log 3) / 5

theorem kap2_pos : 0 < kap2 := by
  unfold kap2
  have h : Real.log ((3 : ℝ) ^ 4) < Real.log ((5 : ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- A term of the second sum: for $a, b > 2n/5$, $a + b \le n$, term $\le e^{-\kappa n}$. -/
theorem two_term_le (n a b : ℕ) (hn : 1 ≤ n) (hab : a + b ≤ n) (ha : (2 / 5 : ℝ) * n < a)
    (hb : (2 / 5 : ℝ) * n < b) :
    (n.choose a : ℝ) * ((n - a).choose b : ℝ) * ((a : ℝ) / n) ^ (2 * a) * ((b : ℝ) / n) ^ (2 * b) ≤
      Real.exp (-(kap2 * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have han : a ≤ n := by omega
  have hbn : b ≤ n - a := by omega
  set c : ℕ := n - a - b with hcdef
  have hcsum : c + a + b = n := by omega
  have hcr : (c : ℝ) + a + b = n := by exact_mod_cast hcsum
  set x : ℝ := (a : ℝ) / n with hx
  set y : ℝ := (b : ℝ) / n with hy
  set z : ℝ := (c : ℝ) / n with hz
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hxyz : x + (y + z) = 1 := by
    rw [hx, hy, hz]; field_simp; linarith
  have key1 := choose_mul_pow_le n a han x (y + z) hx0 (by positivity)
  rw [hxyz, one_pow] at key1
  have key2 := choose_mul_pow_le (n - a) b hbn y z hy0 hz0
  have hM : (n.choose a : ℝ) * ((n - a).choose b : ℝ) * x ^ a * y ^ b * z ^ c ≤ 1 := by
    calc (n.choose a : ℝ) * ((n - a).choose b : ℝ) * x ^ a * y ^ b * z ^ c
        = ((n.choose a : ℝ) * x ^ a) * (((n - a).choose b : ℝ) * y ^ b * z ^ (n - a - b)) := by
          rw [hcdef]; ring
      _ ≤ ((n.choose a : ℝ) * x ^ a) * (y + z) ^ (n - a) :=
          mul_le_mul_of_nonneg_left key2 (by positivity)
      _ = (n.choose a : ℝ) * x ^ a * (y + z) ^ (n - a) := by ring
      _ ≤ 1 := key1
  have hx35 : x ≤ 3 / 5 := by
    rw [hx, div_le_iff₀ hn0]
    have : (a : ℝ) + b ≤ n := by exact_mod_cast hab
    linarith
  have hy35 : y ≤ 3 / 5 := by
    rw [hy, div_le_iff₀ hn0]
    have : (a : ℝ) + b ≤ n := by exact_mod_cast hab
    linarith
  set T : ℝ := (n.choose a : ℝ) * ((n - a).choose b : ℝ) * x ^ (2 * a) * y ^ (2 * b) with hT
  have hT0 : 0 ≤ T := by positivity
  have hTz : T * z ^ c ≤ (3 / 5 : ℝ) ^ (a + b) := by
    calc T * z ^ c = ((n.choose a : ℝ) * ((n - a).choose b : ℝ) * x ^ a * y ^ b * z ^ c) *
          (x ^ a * y ^ b) := by rw [hT, two_mul, two_mul, pow_add, pow_add]; ring
      _ ≤ 1 * (x ^ a * y ^ b) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = x ^ a * y ^ b := one_mul _
      _ ≤ (3 / 5 : ℝ) ^ a * (3 / 5 : ℝ) ^ b :=
          mul_le_mul (pow_le_pow_left₀ hx0 hx35 a) (pow_le_pow_left₀ hy0 hy35 b) (by positivity)
            (by positivity)
      _ = (3 / 5 : ℝ) ^ (a + b) := (pow_add _ _ _).symm
  have hW := zc_lower n c hn
  have hWpos : 0 < Real.exp ((c : ℝ) - n / 5 - c * Real.log 5) := Real.exp_pos _
  have hT1 : T * Real.exp ((c : ℝ) - n / 5 - c * Real.log 5) ≤ (3 / 5 : ℝ) ^ (a + b) :=
    le_trans (mul_le_mul_of_nonneg_left hW hT0) hTz
  have hT2 : T ≤ (3 / 5 : ℝ) ^ (a + b) * Real.exp (-((c : ℝ) - n / 5 - c * Real.log 5)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hWpos]; exact hT1
  have h35 : (3 / 5 : ℝ) ^ (a + b) = Real.exp (((a + b : ℕ) : ℝ) * Real.log (3 / 5)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h35, ← Real.exp_add] at hT2
  refine le_trans hT2 (Real.exp_le_exp.2 ?_)
  -- Comparison of exponents
  have hl35 : Real.log (3 / 5 : ℝ) = Real.log 3 - Real.log 5 := Real.log_div (by norm_num) (by norm_num)
  have hK : 1 < 2 * Real.log 5 - Real.log 3 := by
    have h1 : (1 : ℝ) < Real.log (25 / 3) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [exp_one_le_three]
    rw [Real.log_div (by norm_num) (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.log_pow] at h1
    push_cast at h1
    linarith
  have hc5 : (c : ℝ) ≤ n / 5 := by linarith
  have hab' : ((a + b : ℕ) : ℝ) = n - c := by push_cast; linarith
  rw [hab', hl35]
  unfold kap2
  have hprod : 0 ≤ ((n : ℝ) / 5 - c) * (2 * Real.log 5 - Real.log 3 - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hid : -((3 * Real.log 5 - 4 * Real.log 3) / 5 * n) -
      (((n : ℝ) - c) * (Real.log 3 - Real.log 5) + -((c : ℝ) - n / 5 - c * Real.log 5)) =
      ((n : ℝ) / 5 - c) * (2 * Real.log 5 - Real.log 3 - 1) := by ring
  linarith

end UENT

/-- The first sum of proposition `Z41.z41_2`: for $\varepsilon \in (0, 0.1]$, $\sum_{1 \le a \le (1/2-\varepsilon)n}\binom{n}{a}(a/n)^{2a} = O_\varepsilon(1/n)$
(the term $a = 1$ is $1/n$; the middle terms are $e^{nf(a/n)}$, with $f(x) = H(x) + 2x\ln x < 0$ on $(0, 1/2)$). -/
theorem z2_sum_small (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => (a : ℝ) ≤ (1 / 2 - ε) * n),
      (n.choose a : ℝ) * ((a : ℝ) / n) ^ (2 * a) ≤ C / n := by
  have hq := UENT.fz_quarter_neg
  set η : ℝ := (-(4 * UENT.fz (1 / 4))) * min (1 / 12) ε with hη
  have hη0 : 0 < η := mul_pos (by linarith) (lt_min (by norm_num) hε)
  refine ⟨24 + 24 / η ^ 3, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hterm : ∀ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => (a : ℝ) ≤ (1 / 2 - ε) * n),
      (n.choose a : ℝ) * ((a : ℝ) / n) ^ (2 * a) ≤ (12 / n) * (1 / (2 : ℝ)) ^ a + Real.exp (-(η * n)) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    obtain ⟨⟨ha1, han⟩, hae⟩ := ha
    rcases le_or_gt (12 * a) n with h12 | h12
    · have h1 := UENT.small_term n a ha1 h12
      have h2 : 0 ≤ Real.exp (-(η * n)) := (Real.exp_pos _).le
      linarith
    · have h1 := UENT.mid_term ε hε n a ha1 han h12 hae
      have h2 : 0 ≤ (12 / n) * (1 / (2 : ℝ)) ^ a := by positivity
      rw [← hη] at h1
      linarith
  have hsub : (Finset.Icc 1 n).filter (fun a : ℕ => (a : ℝ) ≤ (1 / 2 - ε) * n) ⊆ Finset.range (n + 1) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Finset.mem_range]; omega
  have hgeo := sum_geometric_two_le (n + 1)
  have hpe := UENT.poly_exp_le η hη0 n hn
  have hE0 : 0 ≤ Real.exp (-(η * n)) := (Real.exp_pos _).le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => (a : ℝ) ≤ (1 / 2 - ε) * n),
        (n.choose a : ℝ) * ((a : ℝ) / n) ^ (2 * a)
      ≤ ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => (a : ℝ) ≤ (1 / 2 - ε) * n),
        ((12 / n) * (1 / (2 : ℝ)) ^ a + Real.exp (-(η * n))) := Finset.sum_le_sum hterm
    _ ≤ ∑ a ∈ Finset.range (n + 1), ((12 / n) * (1 / (2 : ℝ)) ^ a + Real.exp (-(η * n))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => by positivity)
    _ = (12 / n) * ∑ a ∈ Finset.range (n + 1), (1 / (2 : ℝ)) ^ a + ((n : ℝ) + 1) * Real.exp (-(η * n)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (12 / n) * 2 + ((n : ℝ) + 1) ^ 2 * Real.exp (-(η * n)) := by
        have h1 : (12 / (n : ℝ)) * ∑ a ∈ Finset.range (n + 1), (1 / (2 : ℝ)) ^ a ≤ (12 / n) * 2 :=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
        have h2 : ((n : ℝ) + 1) * Real.exp (-(η * n)) ≤ ((n : ℝ) + 1) ^ 2 * Real.exp (-(η * n)) := by
          apply mul_le_mul_of_nonneg_right _ hE0
          nlinarith
        linarith
    _ ≤ 24 / n + (24 / η ^ 3) / n := by
        have : (12 / (n : ℝ)) * 2 = 24 / n := by ring
        linarith
    _ = (24 + 24 / η ^ 3) / n := by ring

/-- The second sum of proposition `Z41.z41_2` (two distinct closed sets whose odd parts both exceed $0.4n$): $O(1/n)$ (the written proof
uses the exponent $-0.29$; the proof here uses $-\kappa n$ with $\kappa = (3\ln 5 - 4\ln 3)/5 \approx 0.087$, see `UENT.kap2`). -/
theorem z2_sum_two : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∑ a ∈ (Finset.range (n + 1)).filter (fun a : ℕ => (2 / 5 : ℝ) * n < a),
      ∑ b ∈ (Finset.range (n + 1 - a)).filter (fun b : ℕ => (2 / 5 : ℝ) * n < b),
        (n.choose a : ℝ) * ((n - a).choose b : ℝ) * ((a : ℝ) / n) ^ (2 * a) * ((b : ℝ) / n) ^ (2 * b) ≤ C / n := by
  refine ⟨24 / UENT.kap2 ^ 3, fun n hn => ?_⟩
  set E : ℝ := Real.exp (-(UENT.kap2 * n)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hinner : ∀ a ∈ (Finset.range (n + 1)).filter (fun a : ℕ => (2 / 5 : ℝ) * n < a),
      ∑ b ∈ (Finset.range (n + 1 - a)).filter (fun b : ℕ => (2 / 5 : ℝ) * n < b),
        (n.choose a : ℝ) * ((n - a).choose b : ℝ) * ((a : ℝ) / n) ^ (2 * a) * ((b : ℝ) / n) ^ (2 * b)
        ≤ ((n : ℝ) + 1) * E := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    calc ∑ b ∈ (Finset.range (n + 1 - a)).filter (fun b : ℕ => (2 / 5 : ℝ) * n < b),
          (n.choose a : ℝ) * ((n - a).choose b : ℝ) * ((a : ℝ) / n) ^ (2 * a) * ((b : ℝ) / n) ^ (2 * b)
        ≤ ∑ b ∈ (Finset.range (n + 1 - a)).filter (fun b : ℕ => (2 / 5 : ℝ) * n < b), E := by
          apply Finset.sum_le_sum
          intro b hb
          rw [Finset.mem_filter, Finset.mem_range] at hb
          exact UENT.two_term_le n a b hn (by omega) ha.2 hb.2
      _ = (((Finset.range (n + 1 - a)).filter (fun b : ℕ => (2 / 5 : ℝ) * n < b)).card : ℝ) * E := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * E := by
          apply mul_le_mul_of_nonneg_right _ hE0
          have h1 := Finset.card_filter_le (Finset.range (n + 1 - a)) (fun b : ℕ => (2 / 5 : ℝ) * n < b)
          rw [Finset.card_range] at h1
          have h2 : n + 1 - a ≤ n + 1 := Nat.sub_le _ _
          exact_mod_cast le_trans h1 h2
  calc _ ≤ ∑ a ∈ (Finset.range (n + 1)).filter (fun a : ℕ => (2 / 5 : ℝ) * n < a), ((n : ℝ) + 1) * E :=
        Finset.sum_le_sum hinner
    _ = (((Finset.range (n + 1)).filter (fun a : ℕ => (2 / 5 : ℝ) * n < a)).card : ℝ) * (((n : ℝ) + 1) * E) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * E) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h1 := Finset.card_filter_le (Finset.range (n + 1)) (fun a : ℕ => (2 / 5 : ℝ) * n < a)
        rw [Finset.card_range] at h1
        exact_mod_cast h1
    _ = ((n : ℝ) + 1) ^ 2 * E := by ring
    _ ≤ (24 / UENT.kap2 ^ 3) / n := UENT.poly_exp_le UENT.kap2 UENT.kap2_pos n hn

end Collatz.Buchi.R3.Z41
