/-
Module `U_U5a` of H5 (no `sorry`).
Written proof: the choice of constants ($t_0, L, m, J, P_0, M'$ and (Q1)–(Q5)), the estimate of the sum in step 3, and the sizes in step 7 (i)(ii).
The $\ln$ formulas of the written proof are redone in natural numbers (the table at the start of the proof of `constants_exist` below).
Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H5.U5a`. Of the upstream modules, only `U_U2` (`binomB_up`, `binomB_down`) is used.
-/
import CollatzProof.Buchi.R3.H5.U_U2

set_option autoImplicit false

namespace Collatz.Buchi.R3.H5

open Collatz.Buchi Collatz.Buchi.TopShort

namespace U5a

/-! ## Small comparisons of exponents (in place of $\gamma = \log_k(3/2)$) -/

/-- $2^{2X}X \le 3^{2X}$ ($(9/4)^X \ge 2^X \ge X$). -/
lemma base_le (X : ℕ) : 2 ^ (2 * X) * X ≤ 3 ^ (2 * X) := by
  have h1 : X ≤ 2 ^ X := Nat.lt_two_pow_self.le
  calc 2 ^ (2 * X) * X ≤ 2 ^ (2 * X) * 2 ^ X := Nat.mul_le_mul_left _ h1
    _ = 8 ^ X := by rw [← pow_add, show 2 * X + X = 3 * X by ring, pow_mul]; norm_num
    _ ≤ 9 ^ X := Nat.pow_le_pow_left (by norm_num) _
    _ = 3 ^ (2 * X) := by rw [pow_mul]; norm_num

/-- From the one-step ratio $2^cK \le 3^c$, $K^{\lfloor s/c\rfloor}2^s \le 3^s$. -/
lemma step_pow {c K : ℕ} (h : 2 ^ c * K ≤ 3 ^ c) (s : ℕ) : K ^ (s / c) * 2 ^ s ≤ 3 ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, q = s / c := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = s % c := ⟨_, rfl⟩
  have hs : s = c * q + r := by rw [hq, hr]; exact (Nat.div_add_mod s c).symm
  rw [← hq, hs, pow_add, pow_add, pow_mul, pow_mul]
  calc K ^ q * ((2 ^ c) ^ q * 2 ^ r) = (2 ^ c * K) ^ q * 2 ^ r := by rw [mul_pow]; ring
    _ ≤ (3 ^ c) ^ q * 3 ^ r :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h q) (Nat.pow_le_pow_left (by norm_num) r)

/-- $2^{2kE_1 + 2E_2}k^{E_1}2^{E_2} \le 3^{2kE_1 + 2E_2}$. -/
lemma pow_lin (k E1 E2 : ℕ) : 2 ^ (2 * k * E1 + 2 * E2) * (k ^ E1 * 2 ^ E2) ≤ 3 ^ (2 * k * E1 + 2 * E2) := by
  have h1 : (2 ^ (2 * k) * k) ^ E1 ≤ (3 ^ (2 * k)) ^ E1 := Nat.pow_le_pow_left (base_le k) _
  have h2 : (2 ^ 2 * 2) ^ E2 ≤ (3 ^ 2) ^ E2 := Nat.pow_le_pow_left (by norm_num) _
  calc 2 ^ (2 * k * E1 + 2 * E2) * (k ^ E1 * 2 ^ E2)
      = (2 ^ (2 * k) * k) ^ E1 * (2 ^ 2 * 2) ^ E2 := by
        rw [pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ (3 ^ (2 * k)) ^ E1 * (3 ^ 2) ^ E2 := Nat.mul_le_mul h1 h2
    _ = 3 ^ (2 * k * E1 + 2 * E2) := by rw [← pow_mul, ← pow_mul, ← pow_add]

lemma mono_exp {J0 J X : ℕ} (h : 2 ^ J0 * X ≤ 3 ^ J0) (hJ : J0 ≤ J) : 2 ^ J * X ≤ 3 ^ J := by
  have e : J = J0 + (J - J0) := by omega
  rw [e, pow_add, pow_add]
  calc 2 ^ J0 * 2 ^ (J - J0) * X = 2 ^ (J - J0) * (2 ^ J0 * X) := by ring
    _ ≤ 3 ^ (J - J0) * 3 ^ J0 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) h
    _ = 3 ^ J0 * 3 ^ (J - J0) := by ring

lemma add_le_mul_two_pow {x D : ℕ} (hx : 1 ≤ x) : x + D ≤ x * 2 ^ D := by
  have h1 : x * (D + 1) ≤ x * 2 ^ D := Nat.mul_le_mul_left x Nat.lt_two_pow_self
  nlinarith

lemma pow_le_two_pow (k n : ℕ) : k ^ n ≤ 2 ^ (k * n) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n

/-! ## Logarithmic growth (in place of $L, J = O(\log N)$) -/

lemma growth_aux {C q : ℕ} (h : 4 * C ≤ q) : C * (q + 1) ≤ 2 ^ q := by
  obtain ⟨n, hn⟩ : ∃ n, n = q / 2 := ⟨_, rfl⟩
  have hn1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hsq : (n + 1) * (n + 1) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hn1 hn1
  rcases Nat.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hr' : q = 2 * n := by omega
    have e : 2 ^ q = 2 ^ n * 2 ^ n := by rw [hr', two_mul, pow_add]
    rw [e]
    have : 2 * C ≤ n := by omega
    nlinarith
  · have hr' : q = 2 * n + 1 := by omega
    have e : 2 ^ q = 2 * (2 ^ n * 2 ^ n) := by rw [hr', pow_succ, two_mul, pow_add]; ring
    rw [e]
    have : 2 * C ≤ n := by omega
    nlinarith

/-- If $2^{4C} \le N$, then $C(\lfloor\log_2N\rfloor + 1) \le N$. -/
lemma growth (C N : ℕ) (h : 2 ^ (4 * C) ≤ N) : C * (Nat.log 2 N + 1) ≤ N := by
  have hN : N ≠ 0 := by have := Nat.one_le_two_pow (n := 4 * C); omega
  have h1 : 4 * C ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h
  exact (growth_aux h1).trans (Nat.pow_log_le_self 2 hN)

/-! ## Rational estimates ($\varrho = 1 - k^{-\lambda}$) -/

section Rho

variable {K : ℕ} {r : ℚ}

lemma rho_pow_le (hK : 1 ≤ K) (hr : r = 1 - 1 / (K : ℚ)) (m : ℕ) : r ^ (K * m) * 2 ^ m ≤ 1 := by
  have hKq : (1 : ℚ) ≤ K := by exact_mod_cast hK
  set x : ℚ := 1 / (K : ℚ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by linarith)]; exact hKq
  have hKx : (K : ℚ) * x = 1 := by rw [hx]; field_simp
  have hb : 1 + (K : ℚ) * x ≤ (1 + x) ^ K := one_add_mul_le_pow (by linarith) K
  have hprod : (1 - x) ^ K * (1 + x) ^ K ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hr0 : 0 ≤ 1 - x := by linarith
  have hrK : r ^ K * 2 ≤ 1 := by
    rw [hr]
    calc (1 - x) ^ K * 2 = (1 - x) ^ K * (1 + (K : ℚ) * x) := by rw [hKx]; norm_num
      _ ≤ (1 - x) ^ K * (1 + x) ^ K := mul_le_mul_of_nonneg_left hb (pow_nonneg hr0 _)
      _ ≤ 1 := hprod
  have hrK0 : 0 ≤ r ^ K := by rw [hr]; exact pow_nonneg hr0 _
  calc r ^ (K * m) * 2 ^ m = (r ^ K * 2) ^ m := by rw [pow_mul, mul_pow]
    _ ≤ 1 := pow_le_one₀ (by positivity) hrK

lemma rho_nonneg (hK : 1 ≤ K) (hr : r = 1 - 1 / (K : ℚ)) : 0 ≤ r := by
  have hKq : (1 : ℚ) ≤ K := by exact_mod_cast hK
  rw [hr, sub_nonneg, div_le_one (by linarith)]; exact hKq

lemma rho_le_one (hK : 1 ≤ K) (hr : r = 1 - 1 / (K : ℚ)) : r ≤ 1 := by
  have hKq : (1 : ℚ) ≤ K := by exact_mod_cast hK
  rw [hr]; have : 0 ≤ 1 / (K : ℚ) := by positivity
  linarith

lemma geom_le (hK : 1 ≤ K) (hr : r = 1 - 1 / (K : ℚ)) (n : ℕ) :
    ∑ q ∈ Finset.range n, r ^ q ≤ K := by
  have hKq : (1 : ℚ) ≤ K := by exact_mod_cast hK
  have h0 := rho_nonneg hK hr
  have e := geom_sum_mul_neg r n
  have h1 : 1 - r = 1 / (K : ℚ) := by rw [hr]; ring
  rw [h1] at e
  have hs : 0 ≤ ∑ q ∈ Finset.range n, r ^ q := Finset.sum_nonneg (fun _ _ => pow_nonneg h0 _)
  have hpow : 0 ≤ r ^ n := pow_nonneg h0 _
  have hKpos : (0 : ℚ) < K := by linarith
  have : (∑ q ∈ Finset.range n, r ^ q) * (1 / (K : ℚ)) ≤ 1 := by linarith
  rw [mul_one_div, div_le_one hKpos] at this
  exact this

lemma sum_div_eq (c : ℕ) (hc : 0 < c) (n : ℕ) :
    ∑ s ∈ Finset.range (c * n), r ^ (s / c) = c * ∑ q ∈ Finset.range n, r ^ q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_congr rfl (fun x hx => by
      rw [Nat.mul_add_div hc, Nat.div_eq_of_lt (Finset.mem_range.1 hx), Nat.add_zero])]
    simp

lemma sum_div_le (hK : 1 ≤ K) (hr : r = 1 - 1 / (K : ℚ)) {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    ∑ s ∈ Finset.range n, r ^ (s / c) ≤ c * K := by
  have h0 := rho_nonneg hK hr
  calc ∑ s ∈ Finset.range n, r ^ (s / c) ≤ ∑ s ∈ Finset.range (c * n), r ^ (s / c) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (Nat.le_mul_of_pos_left n hc))
          (fun _ _ _ => pow_nonneg h0 _)
    _ = c * ∑ q ∈ Finset.range n, r ^ q := sum_div_eq c hc n
    _ ≤ c * K := mul_le_mul_of_nonneg_left (geom_le hK hr n) (by positivity)

lemma pow_min_le (h0 : 0 ≤ r) (x y : ℕ) : r ^ min x y ≤ r ^ x + r ^ y := by
  rcases le_total x y with h | h
  · rw [Nat.min_eq_left h]; have := pow_nonneg h0 y; linarith
  · rw [Nat.min_eq_right h]; have := pow_nonneg h0 x; linarith

end Rho

/-! ## (Q3) and (Q4) of step 7 -/

lemma q4_aux (t0 v : ℕ) : 3 ^ (5 * t0 + v + 2 * t0) ≤ 2 ^ (5 * t0 + v + 2 * t0) * 2 ^ (5 * t0 + v) := by
  have h1 : 3 ^ (7 * t0) ≤ 2 ^ (12 * t0) := by
    rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have h2 : 3 ^ v ≤ 2 ^ (2 * v) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  calc 3 ^ (5 * t0 + v + 2 * t0) = 3 ^ v * 3 ^ (7 * t0) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (2 * v) * 2 ^ (12 * t0) := Nat.mul_le_mul h2 h1
    _ = 2 ^ (5 * t0 + v + 2 * t0) * 2 ^ (5 * t0 + v) := by
        rw [← pow_add, ← pow_add]; congr 1; ring

/-- (Q4): $(3/2)^{t_1} \le k^{P_{\max}}$. -/
lemma q4 {k : ℕ} (hk : 2 ≤ k) (N Bp t0 : ℕ) (h : 5 * t0 ≤ N) :
    3 ^ (N + Bp + 2 * t0) ≤ 2 ^ (N + Bp + 2 * t0) * k ^ (N + Bp) := by
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show 5 * t0 ≤ N + Bp by omega)
  have e1 : N + Bp + 2 * t0 = 5 * t0 + v + 2 * t0 := by omega
  rw [e1, hv]
  exact (q4_aux t0 v).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))

/-- (Q3). -/
lemma q3 {k : ℕ} (hk : 2 ≤ k) {x N : ℕ} (h : x ≤ N) : x < k ^ N :=
  calc x < 2 ^ x := Nat.lt_two_pow_self
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) h
    _ ≤ k ^ N := Nat.pow_le_pow_left hk N

/-! ## Step 7 (i)(ii): sizes -/

/-- $2^{A + B\ell} \le N^{B+1}$ ($2^\ell \le 2N$, $2^{A+B} \le N$). -/
lemma exp_poly {A Bq ℓ N : ℕ} (h2ℓ : 2 ^ ℓ ≤ 2 * N) (hN : 2 ^ (A + Bq) ≤ N) :
    2 ^ (A + Bq * ℓ) ≤ N ^ (Bq + 1) := by
  calc 2 ^ (A + Bq * ℓ) = 2 ^ A * (2 ^ ℓ) ^ Bq := by rw [pow_add, mul_comm Bq ℓ, pow_mul]
    _ ≤ 2 ^ A * (2 * N) ^ Bq := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2ℓ _)
    _ = 2 ^ (A + Bq) * N ^ Bq := by rw [mul_pow, pow_add]; ring
    _ ≤ N * N ^ Bq := Nat.mul_le_mul_right _ hN
    _ = N ^ (Bq + 1) := by rw [pow_succ]; ring

/-- Step 7: $(k/2)^N\binom N{k_N}M'2^{P_0} \le N^d\binom{M'}{k_{M'}}k^m$ ($M' = P_0 - J$).
`hQ` has the form $4\cdot8^{a+L+J}\cdot2^\ell2^{B'+2t_0}\cdot2^{B'+2t_0}\cdot2^{k(a+L)} \le N^d$. -/
lemma size_bound {k h : ℕ} (hk2 : k = 2 * h) (hk0 : 0 < k) {N m a L J P0 Bp t0 ℓ d : ℕ}
    (hamL : a + m + L = N) (hP0m : m ≤ P0) (hP0t1 : P0 ≤ N + Bp + 2 * t0) (hmJ : J + 1 ≤ m)
    (hS : 101 * (a + L + J) + 400 ≤ N) (hNlt : N < 2 ^ ℓ)
    (hQ : 2 ^ (2 + 3 * (a + L + J) + ℓ + (Bp + 2 * t0) + (Bp + 2 * t0) + k * (a + L)) ≤ N ^ d) :
    (k / 2) ^ N * N.choose (kn N) * (P0 - J) * 2 ^ P0 ≤
      N ^ d * ((P0 - J).choose (kn (P0 - J)) * k ^ m) := by
  have hh : k / 2 = h := by omega
  rw [hh]
  set M' := P0 - J with hM'
  set S := a + L + J with hS'
  -- comparison of binomial coefficients (`binomB_up`)
  have hbin : N.choose (kn N) ≤ 4 * 8 ^ S * M'.choose (kn M') := by
    rcases le_or_gt M' N with hle | hlt
    · have hj : N - M' ≤ S := by omega
      have h1 := binomB_up M' (N - M') (by omega) (by omega)
      rw [show M' + (N - M') = N by omega] at h1
      calc N.choose (kn N) ≤ 4 * 8 ^ (N - M') * M'.choose (kn M') := h1
        _ ≤ 4 * 8 ^ S * M'.choose (kn M') :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj))
    · have h1 := binomB_down M' (M' - N) (by omega)
      rw [show M' - (M' - N) = N by omega] at h1
      calc N.choose (kn N) ≤ M'.choose (kn M') := h1
        _ = 1 * 1 * M'.choose (kn M') := by ring
        _ ≤ 4 * 8 ^ S * M'.choose (kn M') :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) (Nat.one_le_pow _ _ (by norm_num)))
  -- $2^{P_0} \le 2^N2^{B'+2t_0}$
  have hP0 : 2 ^ P0 ≤ 2 ^ N * 2 ^ (Bp + 2 * t0) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  -- $M' \le 2^\ell2^{B'+2t_0}$
  have hM'le : M' ≤ 2 ^ ℓ * 2 ^ (Bp + 2 * t0) :=
    calc M' ≤ 2 ^ ℓ + (Bp + 2 * t0) := by omega
      _ ≤ 2 ^ ℓ * 2 ^ (Bp + 2 * t0) := add_le_mul_two_pow Nat.one_le_two_pow
  have hQ' : 4 * 8 ^ S * M' * 2 ^ (Bp + 2 * t0) * k ^ (a + L) ≤ N ^ d := by
    refine le_trans ?_ hQ
    have e1 : 2 ^ (2 + 3 * S + ℓ + (Bp + 2 * t0) + (Bp + 2 * t0) + k * (a + L)) =
        4 * 8 ^ S * (2 ^ ℓ * 2 ^ (Bp + 2 * t0)) * 2 ^ (Bp + 2 * t0) * 2 ^ (k * (a + L)) := by
      rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul]; norm_num; ring
    rw [e1]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hM'le) le_rfl)
      (pow_le_two_pow k (a + L))
  -- $k^N = 2^Nh^N = k^mk^{a+L}$
  have hkN : k ^ m * k ^ (a + L) = 2 ^ N * h ^ N := by
    rw [← pow_add, show m + (a + L) = N by omega, hk2, mul_pow]
  have hkpos : 0 < k ^ (a + L) := pow_pos hk0 _
  apply Nat.le_of_mul_le_mul_right _ hkpos
  calc h ^ N * N.choose (kn N) * M' * 2 ^ P0 * k ^ (a + L)
      ≤ h ^ N * (4 * 8 ^ S * M'.choose (kn M')) * M' * (2 ^ N * 2 ^ (Bp + 2 * t0)) * k ^ (a + L) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ hbin)) hP0)
    _ = (h ^ N * 2 ^ N * M'.choose (kn M')) * (4 * 8 ^ S * M' * 2 ^ (Bp + 2 * t0) * k ^ (a + L)) := by
        ring
    _ ≤ (h ^ N * 2 ^ N * M'.choose (kn M')) * N ^ d := Nat.mul_le_mul_left _ hQ'
    _ = N ^ d * (M'.choose (kn M') * (k ^ m * k ^ (a + L))) := by rw [hkN]; ring
    _ = N ^ d * (M'.choose (kn M') * k ^ m) * k ^ (a + L) := by ring

/-! ## Width of the windows of step 3 (from the hypothesis on σ) -/

/-- Zone A ($t \le e(a+m)$): $4k^{B' + W(t)}2^t \le 3^{\sigma}$. -/
lemma window_A {k lam Bp e a t0 i0 j0 c K K1 jL J E1 E2 s t : ℕ}
    (hk1 : 1 ≤ k) (hK : K = k ^ lam) (ht0 : t0 = e * a + i0)
    (hK1 : K1 = 4 * k ^ (Bp + lam * j0) * 2 ^ (e * a)) (hbase : 2 ^ i0 * K1 ≤ 3 ^ i0)
    (hcstep : 2 ^ c * K ≤ 3 ^ c) (hF5 : 2 ^ J * (k ^ E1 * 2 ^ E2) ≤ 3 ^ J)
    (hE1 : Bp + lam * jL ≤ E1) (hE2 : 2 + e * a ≤ E2) (ht : t0 ≤ t)
    (hσ : 3 ^ min (t - e * a) J * 2 ^ (t - e * a - J) ≤ 3 ^ s) :
    4 * k ^ (Bp + lam * min jL (j0 + (t - t0) / c)) * 2 ^ t ≤ 3 ^ s := by
  rcases le_or_gt (t - e * a) J with hiJ | hiJ
  · rw [Nat.min_eq_left hiJ, show t - e * a - J = 0 by omega, pow_zero, mul_one] at hσ
    refine le_trans ?_ hσ
    obtain ⟨u, hu⟩ : ∃ u, u = t - t0 := ⟨_, rfl⟩
    have ht' : t = e * a + i0 + u := by omega
    have hi : t - e * a = i0 + u := by omega
    rw [hi, ← hu]
    have hW : k ^ (Bp + lam * min jL (j0 + u / c)) ≤ k ^ (Bp + lam * j0) * K ^ (u / c) := by
      rw [hK, ← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right hk1
      have := Nat.mul_le_mul_left lam (min_le_right jL (j0 + u / c))
      rw [mul_add] at this; omega
    have hstep := step_pow hcstep u
    calc 4 * k ^ (Bp + lam * min jL (j0 + u / c)) * 2 ^ t
        ≤ 4 * (k ^ (Bp + lam * j0) * K ^ (u / c)) * 2 ^ t := by gcongr
      _ = (2 ^ i0 * K1) * (K ^ (u / c) * 2 ^ u) := by rw [ht', hK1, pow_add, pow_add]; ring
      _ ≤ 3 ^ i0 * 3 ^ u := Nat.mul_le_mul hbase hstep
      _ = 3 ^ (i0 + u) := by rw [pow_add]
  · rw [Nat.min_eq_right hiJ.le] at hσ
    refine le_trans ?_ hσ
    have hW : k ^ (Bp + lam * min jL (j0 + (t - t0) / c)) ≤ k ^ E1 := by
      apply Nat.pow_le_pow_right hk1
      have := Nat.mul_le_mul_left lam (min_le_left jL (j0 + (t - t0) / c)); omega
    have h4 : 4 * 2 ^ (e * a) ≤ 2 ^ E2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) hE2
    have ht' : 2 ^ t = 2 ^ (e * a) * 2 ^ J * 2 ^ (t - e * a - J) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc 4 * k ^ (Bp + lam * min jL (j0 + (t - t0) / c)) * 2 ^ t
        ≤ 4 * k ^ E1 * 2 ^ t := by gcongr
      _ = (2 ^ J * (k ^ E1 * (4 * 2 ^ (e * a)))) * 2 ^ (t - e * a - J) := by rw [ht']; ring
      _ ≤ (2 ^ J * (k ^ E1 * 2 ^ E2)) * 2 ^ (t - e * a - J) := by gcongr
      _ ≤ 3 ^ J * 2 ^ (t - e * a - J) := Nat.mul_le_mul_right _ hF5

/-- Zone B ($e(a+m) < t \le t_1$). -/
lemma window_B {k L Bp J E1 E2 x y s t : ℕ} (hk1 : 1 ≤ k)
    (hF5 : 2 ^ J * (k ^ E1 * 2 ^ E2) ≤ 3 ^ J) (hE1 : L + Bp + 6 ≤ E1) (hE2 : y ≤ E2)
    (ht : t ≤ x + J + y) (hσ : 3 ^ J * 2 ^ x ≤ 3 ^ s) :
    2 ^ t * k ^ (L + Bp + 6) ≤ 3 ^ s := by
  refine le_trans ?_ hσ
  calc 2 ^ t * k ^ (L + Bp + 6) ≤ 2 ^ (x + J + y) * k ^ E1 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ht) (Nat.pow_le_pow_right hk1 hE1)
    _ = 2 ^ x * (2 ^ J * (k ^ E1 * 2 ^ y)) := by rw [pow_add, pow_add]; ring
    _ ≤ 2 ^ x * (2 ^ J * (k ^ E1 * 2 ^ E2)) := by gcongr
    _ ≤ 2 ^ x * 3 ^ J := Nat.mul_le_mul_left _ hF5
    _ = 3 ^ J * 2 ^ x := by ring

/-! ## The sum of step 3 (rational numbers) -/

lemma sum_bound {k lam Bp t0 t1 j0 c jL K X0 mL : ℕ} (hk : 2 ≤ k) (hK : K = k ^ lam) (hK1 : 1 ≤ K)
    (hc1 : 1 ≤ c) (hX0 : X0 = 24 * k ^ Bp * c * K) (hj0 : j0 = K * X0)
    (hXL : 48 * k ^ Bp * (t1 + 1) ^ 2 ≤ 2 ^ mL) (hjL : jL = K * mL) (p : ℕ → Prop) [DecidablePred p] :
    6 * (k : ℚ) ^ Bp *
        (∑ t ∈ (Finset.Icc t0 t1).filter p, rhoQ k lam ^ min jL (j0 + (t - t0) / c)) +
      6 * (k : ℚ) ^ Bp * ((t1 + 1 : ℕ) : ℚ) ^ 2 * rhoQ k lam ^ jL < 1 := by
  set ρ := rhoQ k lam with hρdef
  have hρ : ρ = 1 - 1 / (K : ℚ) := by rw [hρdef, rhoQ, hK]; push_cast; rfl
  have hρ0 : 0 ≤ ρ := rho_nonneg hK1 hρ
  set kB : ℚ := (k : ℚ) ^ Bp with hkB
  have hkB0 : 0 ≤ kB := by positivity
  set T : ℚ := ((t1 + 1 : ℕ) : ℚ) with hT
  have hT1 : 1 ≤ T := by rw [hT]; exact_mod_cast Nat.le_add_left 1 t1
  have hTT : T ≤ T ^ 2 := by nlinarith
  set ε := ρ ^ jL with hε
  have hε0 : 0 ≤ ε := pow_nonneg hρ0 _
  set A := ρ ^ j0 with hA
  have hA0 : 0 ≤ A := pow_nonneg hρ0 _
  -- $24k^{B'}cK\varrho^{j_0} \le 1$
  have hF1 : 24 * kB * c * K * A ≤ 1 := by
    have h1 := rho_pow_le hK1 hρ X0
    have h2 : (X0 : ℚ) ≤ 2 ^ X0 := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3 : (X0 : ℚ) = 24 * kB * c * K := by rw [hX0, hkB]; push_cast; ring
    rw [hA, hj0, ← h3]
    calc (X0 : ℚ) * ρ ^ (K * X0) ≤ 2 ^ X0 * ρ ^ (K * X0) :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hρ0 _)
      _ = ρ ^ (K * X0) * 2 ^ X0 := by ring
      _ ≤ 1 := h1
  -- $48k^{B'}(t_1+1)^2\varrho^{j_L} \le 1$
  have hF2 : 48 * kB * T ^ 2 * ε ≤ 1 := by
    have h1 := rho_pow_le hK1 hρ mL
    have h2 : (48 * kB * T ^ 2 : ℚ) ≤ 2 ^ mL := by
      rw [hkB, hT]; exact_mod_cast hXL
    rw [hε, hjL]
    calc 48 * kB * T ^ 2 * ρ ^ (K * mL) ≤ 2 ^ mL * ρ ^ (K * mL) :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hρ0 _)
      _ = ρ ^ (K * mL) * 2 ^ mL := by ring
      _ ≤ 1 := h1
  -- estimate of the sum
  have hsum : ∑ t ∈ (Finset.Icc t0 t1).filter p, ρ ^ min jL (j0 + (t - t0) / c) ≤
      A * (c * K) + T * ε := by
    calc ∑ t ∈ (Finset.Icc t0 t1).filter p, ρ ^ min jL (j0 + (t - t0) / c)
        ≤ ∑ t ∈ Finset.Icc t0 t1, ρ ^ min jL (j0 + (t - t0) / c) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => pow_nonneg hρ0 _)
      _ ≤ ∑ t ∈ Finset.Icc t0 t1, (ρ ^ (j0 + (t - t0) / c) + ε) :=
          Finset.sum_le_sum (fun t _ => by
            have := pow_min_le hρ0 jL (j0 + (t - t0) / c); rw [hε]; linarith)
      _ = A * ∑ s ∈ Finset.range (t1 + 1 - t0), ρ ^ (s / c) + (t1 + 1 - t0 : ℕ) * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [Nat.add_sub_cancel_left, pow_add]
      _ ≤ A * (c * K) + T * ε := by
          have h1 := sum_div_le hK1 hρ hc1 (t1 + 1 - t0)
          have h2 : ((t1 + 1 - t0 : ℕ) : ℚ) ≤ T := by
            rw [hT]; exact_mod_cast Nat.sub_le _ _
          have := mul_le_mul_of_nonneg_left h1 hA0
          have := mul_le_mul_of_nonneg_right h2 hε0
          linarith
  have h6 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℚ) ≤ 6 * kB)
  have h7 : kB * T * ε ≤ kB * T ^ 2 * ε := by
    have := mul_le_mul_of_nonneg_left hTT hkB0
    exact mul_le_mul_of_nonneg_right this hε0
  have e1 : 6 * kB * (A * (c * K) + T * ε) = (24 * kB * c * K * A) / 4 + 6 * (kB * T * ε) := by ring
  have e2 : 6 * kB * T ^ 2 * ε = (48 * kB * T ^ 2 * ε) / 8 := by ring
  have e3 : kB * T ^ 2 * ε = (48 * kB * T ^ 2 * ε) / 48 := by ring
  rw [e2]
  rw [e1] at h6
  rw [e3] at h7
  linarith

end U5a

open U5a in
/-- **Existence of the constants** (the widths of the windows from the gain of step 2, the sum of step 3, the sizes of step 7).
`lam` is the length $\lambda$ of the guard, `Bp` is $B'$, `a` is $\lvert lu\rvert$, and `B` is the cutoff. $t_1 = N + B' + 2t_0$,
$P_{\max} = N + B'$, $M' = P_0 - J$. `σ` plays the role of $t \mapsto S_t(X + k^ap)$ (only the lower bound of step 2 is assumed).
`W t` plays the role of the window width $w_t$ of step 3 (chosen independently of $\sigma$).

Choices (in place of the $\ln$ formulas of the written proof; $K := k^\lambda$, $\ell := \lfloor\log_2N\rfloor + 1$):
$c := 2K$ ($2^cK \le 3^c$), $j_0 := K\cdot 24k^{B'}cK$ ($\varrho^{j_0}\cdot 24k^{B'}cK \le 1$),
$t_0 := ea + 2K_1$, $K_1 := 4k^{B' + \lambda j_0}2^{ea}$ ($2^{t_0 - ea}K_1 \le 3^{t_0 - ea}$),
$j_L := K(c_L + 2\ell)$ ($\varrho^{j_L}\cdot 48k^{B'}(t_1+1)^2 \le 1$), $L := 3 + \lambda j_L$, $m := N - a - L$,
$J := 2kE_1 + 2E_2$ ($E_1 := B' + \lambda j_L + L + B' + 6$, $E_2 := 2 + ea + a + L + B' + 2t_0$, $2^Jk^{E_1}2^{E_2} \le 3^J$),
$P_0 := \min(t_1, e(a+m)) - ea$, $W(t) := \lambda\min(j_L, j_0 + \lfloor(t - t_0)/c\rfloor)$. -/
lemma constants_exist {k e : ℕ} (hk : 2 ≤ k) (he : 1 ≤ e) (hek : 2 ^ e ∣ k) (hodd : Odd (k / 2 ^ e))
    (lam Bp a B : ℕ) (hlam : 1 ≤ lam) :
    ∃ t0 d0 N0 : ℕ, 1 ≤ t0 ∧ e * a ≤ t0 ∧ ∀ N, N0 ≤ N →
      ∃ (L m J P0 : ℕ) (W : ℕ → ℕ),
        a + m + L = N ∧ 1 ≤ m ∧ 4 ≤ L ∧ J + 1 ≤ P0 ∧ P0 ≤ e * m ∧
        e * a + P0 = min (N + Bp + 2 * t0) (e * (a + m)) ∧
        B * 2 ^ (e * a) < k ^ N ∧
        3 ^ (N + Bp + 2 * t0) ≤ 2 ^ (N + Bp + 2 * t0) * k ^ (N + Bp) ∧
        (k / 2) ^ N * N.choose (kn N) * (P0 - J) * 2 ^ P0 ≤
          N ^ d0 * ((P0 - J).choose (kn (P0 - J)) * k ^ m) ∧
        ∀ σ : ℕ → ℕ,
          (∀ t, e * a ≤ t → t ≤ e * a + P0 → 3 ^ min (t - e * a) J * 2 ^ (t - e * a - J) ≤ 3 ^ σ t) →
          (∀ t, t0 ≤ t → t ≤ N + Bp + 2 * t0 → t ≤ e * (a + m) →
              1 ≤ W t ∧ W t + 3 ≤ L ∧ 4 * k ^ (Bp + W t) * 2 ^ t ≤ 3 ^ σ t) ∧
          (∀ t, t0 ≤ t → t ≤ N + Bp + 2 * t0 → e * (a + m) < t →
              2 ^ t * k ^ (L + Bp + 6) ≤ 3 ^ σ (e * (a + m))) ∧
          6 * (k : ℚ) ^ Bp *
              (∑ t ∈ (Finset.Icc t0 (N + Bp + 2 * t0)).filter (· ≤ e * (a + m)),
                rhoQ k lam ^ (W t / lam)) +
            6 * (k : ℚ) ^ Bp * ((N + Bp + 2 * t0 + 1 : ℕ) : ℚ) ^ 2 * rhoQ k lam ^ ((L - 3) / lam) < 1 := by
  have hk1 : 1 ≤ k := by omega
  have hkpos : 0 < k := by omega
  -- constants (independent of $N$)
  obtain ⟨K, hK⟩ : ∃ K, K = k ^ lam := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by rw [hK]; exact hk.trans (Nat.le_self_pow (by omega) k)
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * K := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by omega
  have hcstep : 2 ^ c * K ≤ 3 ^ c := hc ▸ base_le K
  obtain ⟨X0, hX0⟩ : ∃ X0, X0 = 24 * k ^ Bp * c * K := ⟨_, rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 = K * X0 := ⟨_, rfl⟩
  have hX01 : 1 ≤ X0 := by
    rw [hX0]; have := Nat.one_le_pow Bp k hkpos
    have h24 : 24 ≤ 24 * k ^ Bp := by omega
    calc 1 ≤ 24 * 1 * 1 := by norm_num
      _ ≤ 24 * k ^ Bp * c * K := Nat.mul_le_mul (Nat.mul_le_mul h24 hc1) (by omega)
  have hj01 : 1 ≤ j0 := by rw [hj0]; exact Nat.mul_le_mul (by omega : 1 ≤ K) hX01
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = 4 * k ^ (Bp + lam * j0) * 2 ^ (e * a) := ⟨_, rfl⟩
  have hK1pos : 4 ≤ K1 := by
    rw [hK1]; have := Nat.one_le_pow (Bp + lam * j0) k hkpos
    have := Nat.one_le_two_pow (n := e * a)
    calc 4 = 4 * 1 * 1 := by norm_num
      _ ≤ 4 * k ^ (Bp + lam * j0) * 2 ^ (e * a) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl ‹_›) this
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 = 2 * K1 := ⟨_, rfl⟩
  have hbase : 2 ^ i0 * K1 ≤ 3 ^ i0 := hi0 ▸ base_le K1
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = e * a + i0 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = Bp + 2 * t0 + 1 := ⟨_, rfl⟩
  obtain ⟨cL, hcL⟩ : ∃ cL, cL = 6 + k * Bp + 2 * D := ⟨_, rfl⟩
  -- coefficients of linear forms
  obtain ⟨AL, hAL⟩ : ∃ AL, AL = 3 + lam * K * cL := ⟨_, rfl⟩
  obtain ⟨BL, hBL⟩ : ∃ BL, BL = 2 * lam * K := ⟨_, rfl⟩
  obtain ⟨AJ, hAJ⟩ : ∃ AJ, AJ = 2 * k * (2 * Bp + 6 + lam * K * cL + AL) +
      2 * (2 + e * a + a + Bp + 2 * t0 + AL) := ⟨_, rfl⟩
  obtain ⟨BJ, hBJ⟩ : ∃ BJ, BJ = 2 * k * (2 * BL) + 2 * BL := ⟨_, rfl⟩
  obtain ⟨AS, hAS⟩ : ∃ AS, AS = a + AL + AJ := ⟨_, rfl⟩
  obtain ⟨BS, hBS⟩ : ∃ BS, BS = BL + BJ := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = 101 * AS + 400 + 101 * BS := ⟨_, rfl⟩
  obtain ⟨Aq, hAq⟩ : ∃ Aq, Aq = 2 + 3 * AS + 2 * (Bp + 2 * t0) + k * (a + AL) := ⟨_, rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ Bq, Bq = 3 * BS + 1 + k * BL := ⟨_, rfl⟩
  refine ⟨t0, Bq + 1, 2 ^ (4 * C2) + B * 2 ^ (e * a) + 5 * t0 + 2 ^ (Aq + Bq), by omega, by omega, ?_⟩
  intro N hN
  obtain ⟨hNa, hNb, hNc, hNd⟩ : 2 ^ (4 * C2) ≤ N ∧ B * 2 ^ (e * a) ≤ N ∧ 5 * t0 ≤ N ∧
      2 ^ (Aq + Bq) ≤ N := by
    generalize 2 ^ (4 * C2) = p1 at hN ⊢
    generalize B * 2 ^ (e * a) = p2 at hN ⊢
    generalize 2 ^ (Aq + Bq) = p4 at hN ⊢
    omega
  clear hN
  -- quantities depending on $N$
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Nat.log 2 N + 1 := ⟨_, rfl⟩
  obtain ⟨jL, hjL⟩ : ∃ jL, jL = K * (cL + 2 * ℓ) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 3 + lam * jL := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = N - a - L := ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ E1, E1 = (Bp + lam * jL) + (L + Bp + 6) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = 2 + e * a + (a + L + Bp + 2 * t0) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = 2 * k * E1 + 2 * E2 := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0, P0 = min (N + Bp + 2 * t0) (e * (a + m)) - e * a := ⟨_, rfl⟩
  refine ⟨L, m, J, P0, fun t => lam * min jL (j0 + (t - t0) / c), ?_⟩
  -- linear forms
  have hℓ1 : 1 ≤ ℓ := by omega
  have hLeq : L = AL + BL * ℓ := by rw [hL, hjL, hAL, hBL]; ring
  have hJeq : J = AJ + BJ * ℓ := by
    rw [hJ, hE1, hE2, hL, hjL, hAJ, hBJ, hAL, hBL]; ring
  have hSeq : a + L + J = AS + BS * ℓ := by rw [hLeq, hJeq, hAS, hBS]; ring
  have hgrow : C2 * ℓ ≤ N := by
    rw [hℓ]; exact growth C2 N hNa
  have hS : 101 * (a + L + J) + 400 ≤ N := by
    have h1 : 101 * AS + 400 ≤ (101 * AS + 400) * ℓ := Nat.le_mul_of_pos_right _ hℓ1
    rw [hSeq]; rw [hC2] at hgrow; linarith only [h1, hgrow]
  have hNpos : N ≠ 0 := by omega
  have hNlt : N < 2 ^ ℓ := by rw [hℓ]; exact Nat.lt_pow_succ_log_self (by norm_num) N
  have h2ℓ : 2 ^ ℓ ≤ 2 * N := by
    rw [hℓ, pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hNpos)
  have hjL1 : 1 ≤ jL := by rw [hjL]; exact Nat.mul_le_mul (by omega : 1 ≤ K) (by omega : 1 ≤ cL + 2 * ℓ)
  have hlamjL : 1 ≤ lam * jL := Nat.mul_le_mul hlam hjL1
  have hamL : a + m + L = N := by omega
  have hmJ : J + 1 ≤ m := by omega
  have hem : m ≤ e * m := Nat.le_mul_of_pos_left m he
  have hema : e * (a + m) = e * a + e * m := mul_add e a m
  have hmin_ge : e * a + m ≤ min (N + Bp + 2 * t0) (e * (a + m)) := le_min (by omega) (by omega)
  have hP0def : e * a + P0 = min (N + Bp + 2 * t0) (e * (a + m)) := by omega
  have hP0m : m ≤ P0 := by omega
  have hP0em : P0 ≤ e * m := by have := min_le_right (N + Bp + 2 * t0) (e * (a + m)); omega
  have hP0t1 : P0 ≤ N + Bp + 2 * t0 := by
    have := min_le_left (N + Bp + 2 * t0) (e * (a + m)); omega
  -- $2^Jk^{E_1}2^{E_2} \le 3^J$
  have hF5 : 2 ^ J * (k ^ E1 * 2 ^ E2) ≤ 3 ^ J := by rw [hJ]; exact pow_lin k E1 E2
  refine ⟨hamL, by omega, by omega, by omega, hP0em, hP0def, ?_, ?_, ?_, ?_⟩
  · -- (Q3)
    exact q3 hk hNb
  · -- (Q4)
    exact q4 hk N Bp t0 hNc
  · -- step 7: sizes
    obtain ⟨h, hk2⟩ : ∃ h, k = 2 * h := by
      obtain ⟨q, hq⟩ := hek
      exact ⟨2 ^ (e - 1) * q, by rw [hq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he]⟩
    refine size_bound hk2 hkpos hamL hP0m hP0t1 hmJ hS hNlt ?_
    have hEq : 2 + 3 * (a + L + J) + ℓ + (Bp + 2 * t0) + (Bp + 2 * t0) + k * (a + L) =
        Aq + Bq * ℓ := by
      rw [hSeq, hLeq, hAq, hBq, hBS, hAS]; ring
    rw [hEq]
    exact exp_poly h2ℓ hNd
  · intro σ hσ
    refine ⟨?_, ?_, ?_⟩
    · intro t ht0' ht1' hte
      have hP : t ≤ e * a + P0 := by rw [hP0def]; exact le_min ht1' hte
      have hσt := hσ t (by omega) hP
      show 1 ≤ lam * min jL (j0 + (t - t0) / c) ∧ lam * min jL (j0 + (t - t0) / c) + 3 ≤ L ∧
        4 * k ^ (Bp + lam * min jL (j0 + (t - t0) / c)) * 2 ^ t ≤ 3 ^ σ t
      refine ⟨?_, ?_, ?_⟩
      · exact Nat.mul_le_mul hlam (le_min hjL1 (le_trans hj01 (Nat.le_add_right _ _)))
      · have := Nat.mul_le_mul_left lam (min_le_left jL (j0 + (t - t0) / c))
        generalize lam * min jL (j0 + (t - t0) / c) = w at this ⊢
        omega
      · exact window_A hk1 hK ht0 hK1 hbase hcstep hF5 (by omega) (by omega) ht0' hσt
    · intro t ht0' ht1' hgt
      have hmineq : min (N + Bp + 2 * t0) (e * (a + m)) = e * (a + m) :=
        Nat.min_eq_right (show e * (a + m) ≤ N + Bp + 2 * t0 by omega)
      have hP : e * (a + m) ≤ e * a + P0 := by rw [hP0def, hmineq]
      have hE1' : L + Bp + 6 ≤ E1 := by clear * - hE1; omega
      have hE2' : a + L + Bp + 2 * t0 ≤ E2 := by clear * - hE2; omega
      have hJem : J ≤ e * m := by clear * - hmJ hem; omega
      have htx : t ≤ (e * m - J) + J + (a + L + Bp + 2 * t0) := by
        clear * - ht1' hamL hem hJem; omega
      have hsub : e * (a + m) - e * a = e * m := by clear * - hema; omega
      have hle : e * a ≤ e * (a + m) := by clear * - hema; omega
      have hσt := hσ (e * (a + m)) hle hP
      rw [hsub, Nat.min_eq_right hJem] at hσt
      exact window_B hk1 hF5 hE1' hE2' htx hσt
    · have hWdiv : ∀ t, lam * min jL (j0 + (t - t0) / c) / lam = min jL (j0 + (t - t0) / c) :=
        fun t => Nat.mul_div_cancel_left _ (by omega)
      have hL3 : (L - 3) / lam = jL := by
        rw [show L - 3 = lam * jL by omega]; exact Nat.mul_div_cancel_left _ (by omega)
      simp only [hWdiv, hL3]
      have hXL : 48 * k ^ Bp * (N + Bp + 2 * t0 + 1) ^ 2 ≤ 2 ^ (cL + 2 * ℓ) := by
        have h1 : 48 ≤ 2 ^ 6 := by norm_num
        have h2 : k ^ Bp ≤ 2 ^ (k * Bp) := pow_le_two_pow k Bp
        have h3 : N + Bp + 2 * t0 + 1 ≤ 2 ^ ℓ * 2 ^ D := by
          calc N + Bp + 2 * t0 + 1 ≤ 2 ^ ℓ + D := by omega
            _ ≤ 2 ^ ℓ * 2 ^ D := add_le_mul_two_pow Nat.one_le_two_pow
        have e1 : 2 ^ (cL + 2 * ℓ) = 2 ^ 6 * 2 ^ (k * Bp) * (2 ^ ℓ * 2 ^ D) ^ 2 := by
          rw [hcL, mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
        rw [e1]
        exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.pow_le_pow_left h3 2)
      exact sum_bound hk hK (by omega) hc1 hX0 hj0 hXL hjL _

end Collatz.Buchi.R3.H5
