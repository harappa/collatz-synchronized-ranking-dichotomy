/-
Implementation of the module `U_MLam` (no markers of unproved parts).
Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.Z01.UMLam` (of the auxiliary lemmas of the modules `U_MQ` and Lam,
the ones needed (natural-number division and floors, words read from the top, periodicity of runs) are placed here again).

Steps 1 (the shadow of one step) and 3 (denominators that are powers of 3) of the argument reading from the top in the written proof.
* `inLamM_back`: if $\theta \notin \Lambda^{\mathrm M}$, segments of the same letter of $\tau^{\mathrm M}(\theta)$ are shorter than $a + P$
  (the output of the run is periodic with period $P$ from position $a$). For a large $K$ with $\theta_K = 1$ (it exists since $\theta$ is not dyadic), let
  $n = \lfloor\theta2^K\rfloor$ (odd). With $\varphi = \mathcal N(3\theta)$, $3\theta = \varphi2^s$, $k = K - 1 + s$,
  $T(n) \in \{\lfloor\varphi2^k\rfloor, \lfloor\varphi2^k\rfloor + 1\}$ (module `U_MQ`). In either case, the letters of the word read from the top at positions
  $i \le k - d_\varphi$ ($d_\varphi$ is the denominator of $\varphi$) equal the digits of $\varphi$: if $2^j > d_\varphi$, then
  $\lfloor(\lfloor\varphi2^k\rfloor + 1)/2^j\rfloor = \lfloor\varphi2^{k-j}\rfloor$ (the remark of the written proof that "$+1$ changes only the final run of 1s and
  the digit just before it", in the form bounding the number of changed digits by the denominator). Hence $\lambda(Tn) \ge k + 1 - d_\varphi - e > \lambda(n)$,
  contradicting (MON) ($J = 1$).
* `inLamM_chain`: $\theta_\mu = \mathcal N(\theta_0/3^\mu)$ lies in $[1,2)$, is not dyadic (otherwise $\theta_0$ would be dyadic), and
  $\mathcal N(3\theta_{\mu+1}) = \theta_\mu$. By induction $\theta_\mu \in \Lambda^{\mathrm M}$. Denominators: $\theta_0 = 3^da_1/(2^{t_0}3^cb_0)$
  ($3 \nmid a_1$, $3 \nmid b_0$, $b_0$ odd); for $\mu \ge d$, $\theta_\mu = 2^ja_1/(2^{t_0}3^{\mu+c-d}b_0)$, and the reduced denominator is
  $2^{t'}3^{\mu+c-d}b_0$ (the supplement to step 3 of the written proof, $D_\mu = 3^{\mu - v_3(A_0)}b$, $b = 3^cb_0$).
-/
import CollatzProof.Buchi.R3.Z01.Defs
import CollatzProof.Buchi.R3.Z01.U_MQ
import CollatzProof.Buchi.R3.Z01.U_Runs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UMLam

/-! ### Natural-number division and floors (auxiliary lemmas of the module `U_MQ`, placed here again) -/

theorem floor_natdiv (x d : ℕ) (hd : 0 < d) : ⌊(x : ℚ) / d⌋₊ = x / d := by
  rw [Nat.floor_eq_iff (by positivity)]
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  constructor
  · rw [le_div_iff₀ hdq]
    exact_mod_cast Nat.div_mul_le_self x d
  · rw [div_lt_iff₀ hdq]
    have h1 := Nat.lt_div_mul_add (a := x) hd
    have h2 : ((x : ℕ) : ℚ) < ((x / d * d + d : ℕ) : ℚ) := by exact_mod_cast h1
    push_cast at h2
    linarith

theorem eq_num_div {θ : ℚ} (h0 : 0 ≤ θ) : θ = (θ.num.toNat : ℚ) / θ.den := by
  have h : (θ.num.toNat : ℤ) = θ.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr h0)
  have h' : (θ.num.toNat : ℚ) = (θ.num : ℚ) := by exact_mod_cast h
  rw [h', Rat.num_div_den]

theorem floor_pow_mul {θ : ℚ} (h0 : 0 ≤ θ) (i : ℕ) :
    ⌊(2 : ℚ) ^ i * θ⌋₊ = 2 ^ i * θ.num.toNat / θ.den := by
  have e : (2 : ℚ) ^ i * θ = ((2 ^ i * θ.num.toNat : ℕ) : ℚ) / (θ.den : ℕ) := by
    conv_lhs => rw [eq_num_div h0]
    push_cast
    ring
  rw [e, floor_natdiv _ _ θ.den_pos]

theorem mdig_eq {θ : ℚ} (h0 : 0 ≤ θ) (i : ℕ) :
    mdig θ i = decide (⌊(2 : ℚ) ^ i * θ⌋₊ % 2 = 1) := by
  unfold mdig
  rw [← Int.natCast_floor_eq_floor (by positivity)]
  have h : ∀ n : ℕ, ((n : ℤ) % 2 ≠ 0) ↔ (n % 2 = 1) := by intro n; omega
  exact decide_eq_decide.mpr (h _)

theorem div_pow_sub (x d : ℕ) {j K : ℕ} (hj : j ≤ K) : 2 ^ K * x / d / 2 ^ (K - j) = 2 ^ j * x / d := by
  obtain ⟨m, rfl⟩ : ∃ m, K = j + m := ⟨K - j, by omega⟩
  rw [show j + m - j = m by omega, Nat.div_div_eq_div_mul, pow_add,
    show 2 ^ j * 2 ^ m * x = 2 ^ j * x * 2 ^ m by ring,
    Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ m)]

/-- The carry of $+1$: if $2^j > d$, then $\lfloor(\lfloor 2^kN/d\rfloor + 1)/2^j\rfloor = \lfloor 2^{k-j}N/d\rfloor$. -/
theorem succ_div_pow (N d : ℕ) {j k : ℕ} (hj : j ≤ k) (hd : 0 < d) (hdj : d < 2 ^ j) :
    (2 ^ k * N / d + 1) / 2 ^ j = 2 ^ (k - j) * N / d := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + j := ⟨k - j, by omega⟩
  rw [show m + j - j = m by omega, pow_add, mul_comm (2 ^ m) (2 ^ j), mul_assoc]
  generalize 2 ^ m * N = x
  generalize hP : 2 ^ j = P at hdj
  have hP0 : 0 < P := by rw [← hP]; positivity
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < d ∧ x = d * q + r :=
    ⟨x / d, x % d, Nat.mod_lt _ hd, (Nat.div_add_mod x d).symm⟩
  have hR : (d * q + r) / d = q := by
    rw [show d * q + r = r + d * q by ring, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr,
      Nat.zero_add]
  have hL1 : P * (d * q + r) / d = P * r / d + P * q := by
    rw [show P * (d * q + r) = P * r + d * (P * q) by ring, Nat.add_mul_div_left _ _ hd]
  have hm : P * r + P ≤ P * d := by
    have := Nat.mul_le_mul_left P (show r + 1 ≤ d by omega)
    rw [mul_add, mul_one] at this
    exact this
  have hlt : P * r < (P - 1) * d := by
    rw [Nat.sub_mul, one_mul]
    omega
  have hlt2 : P * r / d < P - 1 := (Nat.div_lt_iff_lt_mul hd).mpr hlt
  rw [hR, hL1, show P * r / d + P * q + 1 = (P * r / d + 1) + P * q by ring,
    Nat.add_mul_div_left _ _ hP0, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- Words read from the top (`bits_rev_eq` of the module `U_MQ`, placed here again). -/
theorem bits_rev_eq : ∀ (k m : ℕ), 2 ^ k ≤ m → m < 2 ^ (k + 1) →
    (Nat.bits m).reverse = List.ofFn (fun i : Fin (k + 1) => decide (m / 2 ^ (k - i) % 2 = 1)) := by
  intro k
  induction k with
  | zero =>
    intro m h1 h2
    have hm : m = 1 := by simp at h1 h2; omega
    subst hm
    simp [Nat.one_bits]
  | succ k ih =>
    intro m h1 h2
    obtain ⟨m', r, hr, rfl⟩ : ∃ m' r, r < 2 ∧ m = 2 * m' + r :=
      ⟨m / 2, m % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    have hm1 : 2 ^ k ≤ m' := by rw [pow_succ] at h1; omega
    have hm2 : m' < 2 ^ (k + 1) := by rw [pow_succ] at h2; omega
    have hm0 : m' ≠ 0 := by have := Nat.one_le_two_pow (n := k); omega
    have hbits : Nat.bits (2 * m' + r) = decide (r = 1) :: Nat.bits m' := by
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · simpa using Nat.bit0_bits m' hm0
      · simp
    rw [hbits, List.reverse_cons, ih m' hm1 hm2, List.ofFn_succ' (n := k + 1),
      List.concat_eq_append]
    congr 1
    · congr 1
      funext i
      have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
      have e : k + 1 - ((Fin.castSucc i : Fin (k + 2)) : ℕ) = (k - i) + 1 := by
        simp only [Fin.val_castSucc]; omega
      rw [e, pow_succ', ← Nat.div_div_eq_div_mul, show (2 * m' + r) / 2 = m' by omega]
    · simp only [Fin.val_last, Nat.sub_self, pow_zero, Nat.div_one, List.cons.injEq, and_true]
      exact decide_eq_decide.mpr (by omega)

/-- One step: the parity and remainder of $\lfloor 2x/d\rfloor$. -/
theorem step_div_mod (x d : ℕ) (hd : 0 < d) :
    (2 * x) / d % 2 = 2 * (x % d) / d % 2 ∧ (2 * x) % d = 2 * (x % d) % d := by
  have hx : 2 * x = 2 * (x % d) + d * (2 * (x / d)) := by
    have := Nat.div_add_mod x d
    rw [mul_left_comm]
    omega
  refine ⟨?_, ?_⟩
  · rw [hx, Nat.add_mul_div_left _ _ hd]
    omega
  · rw [hx, Nat.add_mul_mod_self_left]

/-! ### Dyadic numbers and $\mathcal N$ -/

theorem dyadic_iff {x : ℚ} : Dyadic x ↔ ∃ k : ℕ, x.den ∣ 2 ^ k := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hk ▸ dvd_rfl⟩
  · rintro ⟨k, hk⟩
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk
    exact ⟨i, hi⟩

/-- If $x = yn/2^j$ and $y$ is dyadic, then so is $x$. -/
theorem dyadic_of_eq {x y : ℚ} {n j : ℕ} (h : x = y * n / 2 ^ j) (hy : Dyadic y) : Dyadic x := by
  obtain ⟨a, ha⟩ := hy
  rw [dyadic_iff]
  refine ⟨a + j, ?_⟩
  have e : x = y * (n : ℚ) * ((2 ^ j : ℕ) : ℚ)⁻¹ := by rw [h]; push_cast; ring
  have h1 : x.den ∣ (y * (n : ℚ)).den * (((2 ^ j : ℕ) : ℚ)⁻¹).den := e ▸ Rat.mul_den_dvd _ _
  have h2 : (y * (n : ℚ)).den ∣ y.den * (n : ℚ).den := Rat.mul_den_dvd _ _
  rw [Rat.den_natCast, mul_one, ha] at h2
  have h2j : (2 ^ j : ℕ) ≠ 0 := by positivity
  rw [Rat.inv_natCast_den] at h1
  simp only [h2j, ↓reduceIte] at h1
  rw [pow_add]
  exact h1.trans (Nat.mul_dvd_mul_right h2 _)

/-- Uniqueness of $\mathcal N$: if $x = y2^L$ and $1 \le y < 2$, then $\mathcal N(x) = y$. -/
theorem nrm_of_eq {x y : ℚ} {L : ℤ} (hx : x = y * 2 ^ L) (h1 : 1 ≤ y) (h2 : y < 2) : Nrm x = y := by
  have hpL : (0 : ℚ) < 2 ^ L := by positivity
  have hx0 : 0 < x := by rw [hx]; positivity
  have hle : L ≤ Int.log 2 x := by
    rw [← Int.zpow_le_iff_le_log (by norm_num) hx0]
    push_cast
    rw [hx]
    nlinarith
  have hlt : Int.log 2 x < L + 1 := by
    rw [← Int.lt_zpow_iff_log_lt (by norm_num) hx0]
    push_cast
    rw [hx, zpow_add_one₀ (by norm_num)]
    nlinarith
  have hL : Int.log 2 x = L := by omega
  unfold Nrm
  rw [hL, hx, mul_div_assoc, div_self (ne_of_gt hpL), mul_one]

theorem nrm_mem {x : ℚ} (hx : 0 < x) : 1 ≤ Nrm x ∧ Nrm x < 2 := by
  have hle := Int.zpow_log_le_self (R := ℚ) (b := 2) (by norm_num) hx
  have hlt := Int.lt_zpow_succ_log_self (R := ℚ) (b := 2) (by norm_num) x
  push_cast at hle hlt
  have hp : (0 : ℚ) < 2 ^ Int.log 2 x := by positivity
  rw [zpow_add_one₀ (by norm_num)] at hlt
  unfold Nrm
  constructor
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

/-- If $x \ge 1$, then $x = \mathcal N(x)2^s$. -/
theorem exists_nrm_mul {x : ℚ} (hx : 1 ≤ x) : ∃ s : ℕ, x = Nrm x * 2 ^ s := by
  have hx0 : (0 : ℚ) < x := by linarith
  have h0 : 0 ≤ Int.log 2 x := by
    rw [← Int.zpow_le_iff_le_log (by norm_num) hx0]
    simpa using hx
  refine ⟨(Int.log 2 x).toNat, ?_⟩
  have e : ((2 : ℚ) ^ (Int.log 2 x).toNat) = (2 : ℚ) ^ Int.log 2 x := by
    rw [← zpow_natCast, Int.toNat_of_nonneg h0]
  unfold Nrm
  rw [e, div_mul_cancel₀ _ (by positivity)]

/-- If $0 < x < 2$, then $\mathcal N(x) = x2^j$. -/
theorem exists_nrm_eq {x : ℚ} (hx : 0 < x) (h2 : x < 2) : ∃ j : ℕ, Nrm x = x * 2 ^ j := by
  have hl : Int.log 2 x < 1 := by
    rw [← Int.lt_zpow_iff_log_lt (by norm_num) hx]
    simpa using h2
  refine ⟨(-Int.log 2 x).toNat, ?_⟩
  have e : (2 : ℚ) ^ Int.log 2 x = ((2 : ℚ) ^ (-Int.log 2 x).toNat)⁻¹ := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
  unfold Nrm
  rw [e, div_inv_eq_mul]

/-- The form of the denominator: if $a$ is coprime to the odd number $D$, the reduced denominator of $a/(2^tD)$ is $2^{t'}D$. -/
theorem den_form : ∀ (t a D : ℕ), D % 2 = 1 → Nat.Coprime a D →
    ∃ t' : ℕ, ((a : ℚ) / ((2 : ℚ) ^ t * D)).den = 2 ^ t' * D := by
  intro t
  induction t with
  | zero =>
    intro a D hD hc
    refine ⟨0, ?_⟩
    have hD0 : (0 : ℤ) < D := by exact_mod_cast (by omega : 0 < D)
    have h := Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (D : ℤ)) hD0 (by simpa using hc)
    have e : ((a : ℤ) : ℚ) / ((D : ℤ) : ℚ) = (a : ℚ) / (D : ℚ) := by push_cast; ring
    rw [e] at h
    simp only [pow_zero, one_mul]
    exact_mod_cast h
  | succ t ih =>
    intro a D hD hc
    rcases Nat.even_or_odd a with ⟨a', ha'⟩ | ha
    · have hc' : Nat.Coprime a' D := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hc
      obtain ⟨t', ht'⟩ := ih a' D hD hc'
      refine ⟨t', ?_⟩
      have e : (a : ℚ) / ((2 : ℚ) ^ (t + 1) * D) = (a' : ℚ) / ((2 : ℚ) ^ t * D) := by
        rw [ha']
        push_cast
        have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
        field_simp
        ring
      rw [e]
      exact ht'
    · refine ⟨t + 1, ?_⟩
      have hc2 : Nat.Coprime a (2 ^ (t + 1) * D) :=
        Nat.Coprime.mul_right
          (Nat.Coprime.pow_right _ (Nat.coprime_comm.mp (Nat.coprime_two_left.mpr ha))) hc
      have hb : (0 : ℤ) < ((2 ^ (t + 1) * D : ℕ) : ℤ) := by
        have : 0 < D := by omega
        positivity
      have h := Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := ((2 ^ (t + 1) * D : ℕ) : ℤ)) hb
        (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hc2)
      have e : ((a : ℤ) : ℚ) / ((((2 ^ (t + 1) * D : ℕ) : ℤ)) : ℚ) =
          (a : ℚ) / ((2 : ℚ) ^ (t + 1) * D) := by push_cast; ring
      rw [e] at h
      exact_mod_cast h

/-! ### Digits read from the top -/

/-- If not dyadic, there are infinitely many digits equal to 1. -/
theorem exists_true_digit {θ : ℚ} (h0 : 0 ≤ θ) (hθ : ¬ Dyadic θ) (K0 : ℕ) :
    ∃ K, K0 ≤ K ∧ mdig θ K = true := by
  by_contra hno0
  have hno : ∀ K, K0 ≤ K → mdig θ K = false := by
    intro K hK
    cases h : mdig θ K
    · rfl
    · exact absurd ⟨K, hK, h⟩ hno0
  set N := θ.num.toNat with hNdef
  set d := θ.den with hddef
  have hd : 0 < d := θ.den_pos
  set r : ℕ → ℕ := fun i => 2 ^ i * N % d with hrdef
  have hdig : ∀ i, mdig θ (i + 1) = decide (2 * r i / d % 2 = 1) := by
    intro i
    rw [mdig_eq h0, floor_pow_mul h0, ← hNdef, ← hddef,
      show 2 ^ (i + 1) * N = 2 * (2 ^ i * N) by ring, (step_div_mod _ _ hd).1]
  have hr : ∀ i, r (i + 1) = 2 * r i % d := by
    intro i
    simp only [hrdef]
    rw [show 2 ^ (i + 1) * N = 2 * (2 ^ i * N) by ring, (step_div_mod _ _ hd).2]
  have hrlt : ∀ i, r i < d := fun i => Nat.mod_lt _ hd
  -- if the digit is 0, the remainder doubles
  have hdbl : ∀ i, K0 ≤ i + 1 → 2 * r i < d := by
    intro i hi
    have h1 := hno (i + 1) hi
    rw [hdig] at h1
    have h2 : ¬ (2 * r i / d % 2 = 1) := of_decide_eq_false h1
    have h3 : 2 * r i / d < 2 := by
      rw [Nat.div_lt_iff_lt_mul hd]
      have := hrlt i
      omega
    have h4 : 2 * r i / d = 0 := by
      generalize 2 * r i / d = x at h2 h3
      omega
    rwa [Nat.div_eq_zero_iff_lt hd] at h4
  have hgrow : ∀ j, r (K0 + j) = 2 ^ j * r K0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show K0 + (j + 1) = (K0 + j) + 1 by omega, hr, Nat.mod_eq_of_lt (hdbl _ (by omega)), ih,
        pow_succ]
      ring
  have hr0 : r K0 = 0 := by
    by_contra hne
    have h1 := hgrow d
    have h2 := hrlt (K0 + d)
    have h3 : 2 ^ d ≤ 2 ^ d * r K0 := Nat.le_mul_of_pos_right _ (by omega)
    have h4 := Nat.lt_two_pow_self (n := d)
    omega
  have hdvd : d ∣ 2 ^ K0 * N := Nat.dvd_of_mod_eq_zero hr0
  have hcop : Nat.Coprime d N := by
    have h := θ.reduced
    have e : θ.num.natAbs = N := by
      have := Rat.num_nonneg.mpr h0
      omega
    rw [e] at h
    exact h.symm
  have h2 : d ∣ 2 ^ K0 := hcop.dvd_of_dvd_mul_right hdvd
  exact hθ (dyadic_iff.mpr ⟨K0, h2⟩)

/-- The word read from the top of $t \in \{\lfloor\varphi2^k\rfloor, \lfloor\varphi2^k\rfloor + 1\}$ equals the digits of
$\varphi$ at positions $i \le k - d_\varphi$. -/
theorem word_agree {φ : ℚ} (h1 : 1 ≤ φ) (h2 : φ < 2) {k t : ℕ}
    (ht : t = ⌊(2 : ℚ) ^ k * φ⌋₊ ∨ t = ⌊(2 : ℚ) ^ k * φ⌋₊ + 1) (hk : φ.den ≤ k) :
    (wordOf true t).length = k + 1 ∧
      ∀ i, i + φ.den ≤ k → (wordOf true t)[i]? = some (mdig φ i) := by
  have h0 : (0 : ℚ) ≤ φ := by linarith
  have hdiv : ∀ j, j ≤ k → φ.den < 2 ^ j → t / 2 ^ j = ⌊(2 : ℚ) ^ (k - j) * φ⌋₊ := by
    intro j hj hdj
    rw [floor_pow_mul h0]
    rcases ht with rfl | rfl
    · rw [floor_pow_mul h0, ← div_pow_sub _ _ (show k - j ≤ k by omega),
        show k - (k - j) = j by omega]
    · rw [floor_pow_mul h0, succ_div_pow _ _ hj φ.den_pos hdj]
  have hdk : φ.den < 2 ^ k := lt_of_le_of_lt hk Nat.lt_two_pow_self
  have htop : t / 2 ^ k = 1 := by
    rw [hdiv k le_rfl hdk, Nat.sub_self, pow_zero, one_mul, Nat.floor_eq_iff h0]
    push_cast
    constructor <;> linarith
  have hlo : 2 ^ k ≤ t := by
    have := Nat.div_mul_le_self t (2 ^ k)
    rw [htop, one_mul] at this
    exact this
  have hhi : t < 2 ^ (k + 1) := by
    have := Nat.lt_div_mul_add (a := t) (show 0 < 2 ^ k by positivity)
    rw [htop, one_mul] at this
    rw [pow_succ]
    omega
  have hw : wordOf true t =
      List.ofFn (fun i : Fin (k + 1) => decide (t / 2 ^ (k - i) % 2 = 1)) :=
    bits_rev_eq k t hlo hhi
  refine ⟨by rw [hw, List.length_ofFn], ?_⟩
  intro i hi
  have hdi : φ.den < 2 ^ (k - i) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hv : decide (t / 2 ^ (k - i) % 2 = 1) = mdig φ i := by
    rw [hdiv (k - i) (by omega) hdi, show k - (k - i) = i by omega, mdig_eq h0]
  rw [hw, List.getElem?_ofFn]
  split_ifs with hik
  · exact congrArg some hv
  · omega

/-! ### Runs -/

variable {Q : Type u} {Γ : Type v}

/-- For a sequence periodic with period `P`, from a constant segment of length `P` on, it is constant forever (placed here again from the module `U_Lam`). -/
lemma const_of_periodic {f : ℕ → Option Γ} {a P : ℕ} (hP : 0 < P)
    (hper : ∀ i, a ≤ i → f (i + P) = f i) {c : ℕ} {γ : Γ} (hc : a ≤ c)
    (hblk : ∀ j, c ≤ j → j < c + P → f j = some γ) : ∀ i, c ≤ i → f i = some γ := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases h : i < c + P
    · exact hblk i hi h
    · have e : i = (i - P) + P := by omega
      rw [e, hper (i - P) (by omega)]
      exact ih (i - P) (by omega) (by omega)

/-- The output of the run at a rational point read from the top is eventually periodic (the version of `eventually_periodic_out` of the module `U_Lam` reading from the top). -/
lemma eventually_periodic_out [Fintype Q] (M : LTrans Q Γ) {θ : ℚ} (h1 : 1 ≤ θ) :
    ∃ a P, 0 < P ∧ ∀ i, a ≤ i → stOut M (mdig θ) (i + P) = stOut M (mdig θ) i := by
  obtain ⟨a, P, hP, hdig⟩ := mdig_eventually_periodic h1
  have hdigm : ∀ t i, a ≤ i → mdig θ (i + t * P) = mdig θ i := by
    intro t
    induction t with
    | zero => intro i _; simp
    | succ t ih =>
      intro i hi
      rw [show i + (t + 1) * P = (i + t * P) + P by ring, hdig _ (by omega), ih i hi]
  obtain ⟨j1, j2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (Fintype.card Q + 1) => stState M (mdig θ) (a + j.val * P)) (by simp)
  obtain ⟨i1, i2, hlt, hst⟩ : ∃ i1 i2 : ℕ, i1 < i2 ∧
      stState M (mdig θ) (a + i1 * P) = stState M (mdig θ) (a + i2 * P) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨j1.val, j2.val, h, heq⟩
    · exact ⟨j2.val, j1.val, h, heq.symm⟩
  have hmul : i1 * P < i2 * P := Nat.mul_lt_mul_of_pos_right hlt hP
  refine ⟨a + i1 * P, i2 * P - i1 * P, by omega, ?_⟩
  have hdigP : ∀ i, a ≤ i → mdig θ (i + (i2 * P - i1 * P)) = mdig θ i := by
    intro i hi
    rw [← Nat.sub_mul]
    exact hdigm _ i hi
  have hstP : ∀ t, stState M (mdig θ) (a + i1 * P + t + (i2 * P - i1 * P)) =
      stState M (mdig θ) (a + i1 * P + t) := by
    intro t
    induction t with
    | zero =>
      rw [show a + i1 * P + 0 + (i2 * P - i1 * P) = a + i2 * P by omega, Nat.add_zero, hst]
    | succ t ih =>
      rw [show a + i1 * P + (t + 1) + (i2 * P - i1 * P) =
        (a + i1 * P + t + (i2 * P - i1 * P)) + 1 by omega,
        show a + i1 * P + (t + 1) = (a + i1 * P + t) + 1 by omega]
      simp only [stState]
      rw [ih, hdigP _ (by omega)]
  intro i hi
  obtain ⟨t, rfl⟩ : ∃ t, i = a + i1 * P + t := ⟨i - (a + i1 * P), by omega⟩
  simp only [stOut]
  rw [hstP t, hdigP _ (by omega)]

/-- If the first `p` letters of the word agree with the stream `s`, the output at positions `i < p` is `stOut M s i`. -/
lemma out_prefix [DecidableEq Γ] (M : LTrans Q Γ) (s : ℕ → Bool) (w : List Bool) (p : ℕ) (hp : p ≤ w.length)
    (hw : ∀ j, j < p → w[j]? = some (s j)) :
    ∀ i, i < p → (M.outFrom M.start w)[i]? = some (stOut M s i) := by
  have htake : w.take p = List.ofFn (fun j : Fin p => s j) := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take, List.getElem?_ofFn]
    by_cases hj : j < p
    · simp [hj, hw j hj]
    · simp [hj]
  intro i hi
  rw [← List.take_append_drop p w, outFrom_append, List.getElem?_append_left, htake]
  · exact outFrom_stream M s p i hi
  · rw [outFrom_length, List.length_take]
    omega

end UMLam

section MUnits
variable {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ]

/-- Module `U_MLam`: step 1 (the shadow of one step) of the argument reading from the top in the written proof. -/
theorem inLamM_back (M : LTrans Q Γ) {X0 : ℕ} (hM : MonLam M true X0) {θ : ℚ}
    (h1 : 1 ≤ θ) (h2 : θ < 2) (hθ : ¬ Dyadic θ) (h3 : InLamM M (Nrm (3 * θ))) : InLamM M θ := by
  refine ⟨h1, h2, hθ, ?_⟩
  by_contra hnot
  have h0 : (0 : ℚ) ≤ θ := by linarith
  obtain ⟨hφ1, hφ2, hφd, e, γ, he⟩ := h3
  set φ := Nrm (3 * θ) with hφdef
  obtain ⟨s, hs⟩ : ∃ s : ℕ, 3 * θ = φ * 2 ^ s := UMLam.exists_nrm_mul (by linarith)
  have h3d : ¬ Dyadic (3 * θ) := by
    intro hd
    refine hφd (UMLam.dyadic_of_eq (n := 1) (j := s) ?_ hd)
    rw [hs]
    push_cast
    field_simp
  -- if θ ∉ Λ^M, segments of the same counted letter are shorter than a + P
  obtain ⟨a, P, hP, hper⟩ := UMLam.eventually_periodic_out M h1
  have hshort : ∀ c L (γ' : Γ), (∀ j, c ≤ j → j < c + L → stOut M (mdig θ) j = some γ') →
      L < a + P := by
    intro c L γ' hblk
    by_contra hL
    apply hnot
    exact ⟨c + a, γ', UMLam.const_of_periodic hP hper (by omega)
      (fun j h1 h2 => hblk j (by omega) (by omega))⟩
  -- a large K with θ_K = 1
  obtain ⟨K, hK0, hKt⟩ := UMLam.exists_true_digit h0 hθ (a + P + φ.den + e + X0 + 2)
  set n := ⌊(2 : ℚ) ^ K * θ⌋₊ with hndef
  have hK1 : 1 ≤ K := by omega
  have hodd : n % 2 = 1 := by
    have h := UMLam.mdig_eq h0 K
    rw [hKt] at h
    exact of_decide_eq_true h.symm
  -- λ(n) < a + P
  have hwn : wordOf true n = List.ofFn (fun i : Fin (K + 1) => mdig θ i) :=
    bits_floor_rev h1 h2 K
  have hlamn : lam M true n < a + P := by
    rcases Nat.lt_or_ge (lam M true n) (a + P) with hlt | hge
    · exact hlt
    exfalso
    rcases (lam_ge_iff (outWord M true n) (a + P)).mp hge with h | ⟨c, γ', hc, hblk⟩
    · omega
    · have hlen : (outWord M true n).length = K + 1 := by
        simp only [outWord]
        rw [outFrom_length, hwn, List.length_ofFn]
      have := hshort c (a + P) γ' (fun j hj1 hj2 => by
        have h3 := hblk j hj1 hj2
        have h4 : (outWord M true n)[j]? = some (stOut M (mdig θ) j) := by
          simp only [outWord]
          rw [hwn]
          exact outFrom_stream M (mdig θ) (K + 1) j (by omega)
        rw [h4] at h3
        simpa using h3)
      omega
  -- T(n) ∈ {⌊φ2^k⌋, ⌊φ2^k⌋ + 1}
  have hT := T_floor_mem hθ h3d hK1 hodd
  set k := K - 1 + s with hkdef
  have hA : 3 * θ * (2 : ℚ) ^ (K - 1) = (2 : ℚ) ^ k * φ := by
    rw [hs, hkdef, pow_add]
    ring
  rw [hA] at hT
  obtain ⟨hlen2, hpos2⟩ := UMLam.word_agree hφ1 hφ2 hT (by omega)
  -- λ(T n) ≥ k + 1 - d_φ - e
  have hlamT : k + 1 - φ.den - e ≤ lam M true (T n) := by
    refine (lam_ge_iff (outWord M true (T n)) (k + 1 - φ.den - e)).mpr (Or.inr ⟨e, γ, ?_, ?_⟩)
    · simp only [outWord]
      rw [outFrom_length, hlen2]
      omega
    · intro i hi1 hi2
      have hout := UMLam.out_prefix M (mdig φ) (wordOf true (T n)) (k + 1 - φ.den)
        (by rw [hlen2]; omega) (fun j hj => hpos2 j (by omega)) i (by omega)
      simp only [outWord]
      rw [hout, he i hi1]
  -- contradicts (MON) with J = 1
  have hX : X0 < n := by
    have hlo : 2 ^ K ≤ n := by
      rw [hndef, Nat.le_floor_iff (by positivity)]
      push_cast
      nlinarith [pow_pos (show (0 : ℚ) < 2 by norm_num) K]
    have := Nat.lt_two_pow_self (n := K)
    omega
  have hmon := hM n 1 hX le_rfl (fun i hi => by
    obtain rfl : i = 0 := by omega
    simpa using hX)
  rw [Function.iterate_one] at hmon
  omega

/-- Module `U_MLam`: step 3 (denominators that are powers of 3) of the argument reading from the top in the written proof. The odd part of the denominator is $3^{\mu'}b_0$, $\mu' \to \infty$. -/
theorem inLamM_chain (M : LTrans Q Γ) {X0 : ℕ} (hM : MonLam M true X0) {θ0 : ℚ}
    (h0 : InLamM M θ0) :
    ∃ b0 c d : ℕ, b0 % 2 = 1 ∧ ¬ 3 ∣ b0 ∧ ∀ μ, d ≤ μ → InLamM M (Nrm (θ0 / 3 ^ μ)) ∧
      ∃ t : ℕ, (Nrm (θ0 / 3 ^ μ)).den = 2 ^ t * (3 ^ (μ + c - d) * b0) := by
  obtain ⟨h01, h02, h0d, h0e⟩ := h0
  have hθ0 : (0 : ℚ) < θ0 := by linarith
  have hpos : ∀ μ : ℕ, (0 : ℚ) < θ0 / 3 ^ μ := fun μ => by positivity
  have hlt2 : ∀ μ : ℕ, θ0 / 3 ^ μ < 2 := by
    intro μ
    have : (1 : ℚ) ≤ 3 ^ μ := one_le_pow₀ (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hmem : ∀ μ : ℕ, 1 ≤ Nrm (θ0 / 3 ^ μ) ∧ Nrm (θ0 / 3 ^ μ) < 2 := fun μ =>
    UMLam.nrm_mem (hpos μ)
  -- not dyadic
  have hnd : ∀ μ : ℕ, ¬ Dyadic (Nrm (θ0 / 3 ^ μ)) := by
    intro μ hd
    obtain ⟨j, hj⟩ := UMLam.exists_nrm_eq (hpos μ) (hlt2 μ)
    refine h0d (UMLam.dyadic_of_eq (n := 3 ^ μ) (j := j) ?_ hd)
    rw [hj]
    push_cast
    field_simp
  -- N(3 θ_{μ+1}) = θ_μ
  have hstep : ∀ μ : ℕ, Nrm (3 * Nrm (θ0 / 3 ^ (μ + 1))) = Nrm (θ0 / 3 ^ μ) := by
    intro μ
    obtain ⟨j, hj⟩ := UMLam.exists_nrm_eq (hpos μ) (hlt2 μ)
    obtain ⟨j', hj'⟩ := UMLam.exists_nrm_eq (hpos (μ + 1)) (hlt2 (μ + 1))
    refine UMLam.nrm_of_eq (L := (j' : ℤ) - j) ?_ (hmem μ).1 (hmem μ).2
    rw [hj, hj', zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, pow_succ]
    field_simp
  -- θ_μ ∈ Λ^M by induction
  have hin : ∀ μ : ℕ, InLamM M (Nrm (θ0 / 3 ^ μ)) := by
    intro μ
    induction μ with
    | zero =>
      have e : Nrm (θ0 / 3 ^ 0) = θ0 := UMLam.nrm_of_eq (L := 0) (by simp) h01 h02
      rw [e]
      exact ⟨h01, h02, h0d, h0e⟩
    | succ μ ih =>
      refine inLamM_back M hM (hmem (μ + 1)).1 (hmem (μ + 1)).2 (hnd (μ + 1)) ?_
      rw [hstep μ]
      exact ih
  -- decomposition of the denominator: θ0 = 3^d a1 / (2^t0 3^c b0)
  have hA0pos : 0 < θ0.num := Rat.num_pos.mpr hθ0
  have ha00 : θ0.num.natAbs ≠ 0 := by omega
  obtain ⟨d, a1, ha1, ha0⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha00 3 (by norm_num)
  obtain ⟨t0, B1, hB1, hB0⟩ := Nat.exists_eq_pow_mul_and_not_dvd θ0.den_nz 2 (by norm_num)
  have hB10 : B1 ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hB0
    exact θ0.den_nz hB0
  obtain ⟨c, b0, hb0, hB1'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hB10 3 (by norm_num)
  have hb0odd : b0 % 2 = 1 := by
    by_contra h
    apply hB1
    rw [hB1']
    exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero (by omega)) _
  have hnum : ((3 ^ d * a1 : ℕ) : ℚ) = (θ0.num : ℚ) := by
    rw [← ha0, Nat.cast_natAbs, abs_of_nonneg hA0pos.le]
  have hden : ((2 ^ t0 * (3 ^ c * b0) : ℕ) : ℚ) = (θ0.den : ℚ) := by
    rw [hB0, hB1']
  have hθ0eq : θ0 = ((3 ^ d * a1 : ℕ) : ℚ) / ((2 ^ t0 * (3 ^ c * b0) : ℕ) : ℚ) := by
    rw [hnum, hden, Rat.num_div_den]
  -- coprimality
  have hA : Nat.Coprime (3 ^ d * a1) (2 ^ t0 * (3 ^ c * b0)) := by
    have h := θ0.reduced
    rw [ha0, hB0, hB1'] at h
    exact h
  have ha1b0 : Nat.Coprime a1 b0 :=
    (hA.coprime_dvd_left (dvd_mul_left a1 _)).coprime_dvd_right
      (Dvd.dvd.mul_left (dvd_mul_left b0 _) _)
  have ha13 : Nat.Coprime a1 3 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr ha1)
  refine ⟨b0, c, d, hb0odd, hb0, fun μ hμ => ⟨hin μ, ?_⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, μ = d + m := ⟨μ - d, by omega⟩
  obtain ⟨j, hj⟩ := UMLam.exists_nrm_eq (hpos (d + m)) (hlt2 (d + m))
  set D := 3 ^ (d + m + c - d) * b0 with hDdef
  have hDodd : D % 2 = 1 := by
    rw [hDdef, Nat.mul_mod, Nat.pow_mod, hb0odd]
    norm_num
  have hcop : Nat.Coprime (a1 * 2 ^ j) D := by
    have h1 : Nat.Coprime a1 D := Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ha13) ha1b0
    have h2 : Nat.Coprime (2 ^ j) D :=
      Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hDodd))
    exact Nat.Coprime.mul_left h1 h2
  obtain ⟨t', ht'⟩ := UMLam.den_form t0 (a1 * 2 ^ j) D hDodd hcop
  refine ⟨t', ?_⟩
  have e : Nrm (θ0 / 3 ^ (d + m)) = ((a1 * 2 ^ j : ℕ) : ℚ) / ((2 : ℚ) ^ t0 * ((D : ℕ) : ℚ)) := by
    rw [hj, hθ0eq, hDdef, show d + m + c - d = m + c by omega]
    push_cast
    field_simp
    ring
  rw [e]
  exact ht'

end MUnits

end Collatz.Buchi.R3.Z01
