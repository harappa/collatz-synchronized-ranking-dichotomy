/-
Implementation of module `U_23C` of the base `TransCh.transCh` and the mirror lemmas (`ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P`).
Written proof: steps 3 and 4 of the proof of Lemma `ChainDio.chain23P`
(the ratio constant $C_\beta$, swapping $(k_1, k_2)$, excluding $d^+ = 0$, $\gamma_u > 0$, replacing by $a3^u$, and `gP_mono`).
Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.ChainDio.U23C`.
-/
import CollatzProof.Buchi.R3.ChainDio.Statements
import CollatzProof.Buchi.R3.ChainDio.U_P23core
import CollatzProof.Buchi.R3.TransCh.U_Tools
import CollatzProof.Buchi.R3.ChainDio.U_DioC

set_option autoImplicit false

namespace Collatz.Buchi.R3.ChainDio

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

namespace U23C

/-! ## Small real-number lemmas -/

/-- The size formula of step 3: $\tfrac{\eta}{2}P \le \lvert\alpha\rvert R \le (\tfrac32 + \tfrac{\lvert\beta\rvert}3)P$
($P = 3^{n_k}$, $Q = 3^{n'_k}$, $R = 2^{m_k}$, $\varepsilon = e_k$). -/
theorem bnd_aux {P Q R α β ε η c x : ℝ} (hη1 : η ≤ 1) (hQ : 0 ≤ Q)
    (h3Q : 3 * Q ≤ P) (hR : 0 ≤ R) (hε : |ε| ≤ c * x) (hc : 0 < c)
    (hηP : η * P ≤ |P - β * Q|) (hP : 2 * c * (x + 1) < η * P)
    (hdef : α * R = P - β * Q - ε) :
    η / 2 * P ≤ |α| * R ∧ |α| * R ≤ (3 / 2 + |β| / 3) * P := by
  have hAR : |α| * R = |P - β * Q - ε| := by rw [← hdef, abs_mul, abs_of_nonneg hR]
  have hεP : |ε| ≤ η / 2 * P := by linarith
  have hPpos : 0 ≤ P := by linarith
  constructor
  · rw [hAR]
    have := abs_sub_abs_le_abs_sub (P - β * Q) ε
    linarith
  · rw [hAR]
    have h1 := abs_sub (P - β * Q) ε
    have h2 : |P - β * Q| ≤ P + |β| * Q := by
      have := abs_sub P (β * Q)
      rwa [abs_mul, abs_of_nonneg hPpos, abs_of_nonneg hQ] at this
    have h3 : |β| * Q ≤ |β| / 3 * P := by
      have := mul_le_mul_of_nonneg_left h3Q (abs_nonneg β)
      linarith
    have h4 : η / 2 * P ≤ 1 / 2 * P := by
      have := mul_le_mul_of_nonneg_right hη1 hPpos
      linarith
    linarith

/-- The ratio bound of step 3: $2^{m_{k'}} \le C_\beta G_0 2^{m_k}$ and $2^{m_k} \le C_\beta G_0 2^{m_{k'}}$
($G_0 = 6(2D)^\Delta$, $P_{k'} = 3^\varsigma P_k$, $1 \le 3^\varsigma \le G_0$). -/
theorem ratio_aux {A η B Cb G0 S Pk Pk' Rk Rk' : ℝ} (hA : 0 < A) (hη : 0 < η) (hB0 : 0 ≤ B)
    (hB : B * (2 / η) ≤ Cb) (hCb : 1 ≤ Cb) (hG0 : 1 ≤ G0) (hS1 : 1 ≤ S) (hSG : S ≤ G0)
    (hPk : 0 ≤ Pk) (hPk' : Pk' = S * Pk) (hRk : 0 ≤ Rk) (hRk' : 0 ≤ Rk')
    (hlk : η / 2 * Pk ≤ A * Rk) (huk : A * Rk ≤ B * Pk) (hlk' : η / 2 * Pk' ≤ A * Rk')
    (huk' : A * Rk' ≤ B * Pk') : Rk' ≤ Cb * G0 * Rk ∧ Rk ≤ Cb * G0 * Rk' := by
  have hPk2 : Pk ≤ 2 / η * (A * Rk) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]; linarith
  have hPk2' : Pk' ≤ 2 / η * (A * Rk') := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]; linarith
  have hARk : 0 ≤ A * Rk := mul_nonneg hA.le hRk
  have hARk' : 0 ≤ A * Rk' := mul_nonneg hA.le hRk'
  constructor
  · have : A * Rk' ≤ A * (Cb * G0 * Rk) := by
      calc A * Rk' ≤ B * Pk' := huk'
        _ = B * S * Pk := by rw [hPk']; ring
        _ ≤ B * G0 * Pk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSG hB0) hPk
        _ ≤ B * G0 * (2 / η * (A * Rk)) :=
            mul_le_mul_of_nonneg_left hPk2 (mul_nonneg hB0 (by linarith))
        _ = (B * (2 / η)) * G0 * (A * Rk) := by ring
        _ ≤ Cb * G0 * (A * Rk) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by linarith)) hARk
        _ = A * (Cb * G0 * Rk) := by ring
    exact le_of_mul_le_mul_left this hA
  · have : A * Rk ≤ A * (Cb * G0 * Rk') := by
      calc A * Rk ≤ B * Pk := huk
        _ ≤ B * Pk' := by
            apply mul_le_mul_of_nonneg_left _ hB0
            rw [hPk']; exact le_mul_of_one_le_left hPk hS1
        _ ≤ B * (2 / η * (A * Rk')) := mul_le_mul_of_nonneg_left hPk2' hB0
        _ = (B * (2 / η)) * (A * Rk') := by ring
        _ ≤ Cb * (A * Rk') := mul_le_mul_of_nonneg_right hB hARk'
        _ ≤ Cb * G0 * (A * Rk') := by
            nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Cb) hARk']
        _ = A * (Cb * G0 * Rk') := by ring
    exact le_of_mul_le_mul_left this hA

/-- If $3^w \le 3d$ and $2^d \le X$ ($d \ge 1$), then $w \le 1 + \log_3\log_2 X$. -/
theorem log_aux (w d : ℕ) (hd : 1 ≤ d) (h3 : 3 ^ w ≤ 3 * d) (X : ℝ) (hX : (2 : ℝ) ^ d ≤ X) :
    (w : ℝ) ≤ 1 + Real.logb 3 (Real.logb 2 X) := by
  have hdX : (d : ℝ) ≤ Real.logb 2 X := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hX
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h3r : (3 : ℝ) ^ w ≤ 3 * Real.logb 2 X := by
    have : ((3 ^ w : ℕ) : ℝ) ≤ ((3 * d : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at this
    linarith
  have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (by positivity) h3r
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at this

/-- $\log_2(6C(2D)^\Delta) = \log_2(6C) + \Delta\log_2(2D)$. -/
theorem logb_X {Cb : ℝ} (hCb : 0 < Cb) (D Δ : ℕ) (hD : 1 ≤ D) :
    Real.logb 2 (6 * Cb * (2 * (D : ℝ)) ^ Δ) =
      Real.logb 2 (6 * Cb) + (Δ : ℝ) * Real.logb 2 (2 * D) := by
  have hD' : (0 : ℝ) < 2 * D := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  rw [Real.logb_mul (by positivity) (pow_pos hD' Δ).ne', Real.logb_pow]

/-! ## The integer core of step 3 (combining `p23_match` and `p23_exact`) -/

/-- Step 3: for the two indices after ordering, $d^+ \ge 1$ and $3^{u_{\min}} \le 3d^+$. -/
theorem core_match {α β : ℤ} (hβ : ¬ (3 : ℤ) ∣ β) {E1 E2 : ℤ} {n1 n1' n2 n2' m1 m2 dd : ℕ}
    (hu1 : n1' < n1) (hu2 : n2' < n2) (hne : n1 ≠ n2)
    (hE1 : E1 = 3 ^ n1 - β * 3 ^ n1' - α * 2 ^ m1) (hE2 : E2 = 3 ^ n2 - β * 3 ^ n2' - α * 2 ^ m2)
    (hm : m2 = m1 + dd) (hbd : |2 ^ dd * E1 - E2| < 3 ^ min n1' n2') :
    1 ≤ dd ∧ 3 ^ min (n1 - n1') (n2 - n2') ≤ 3 * dd := by
  obtain ⟨u1, rfl⟩ : ∃ u1, n1 = n1' + u1 := ⟨n1 - n1', by omega⟩
  obtain ⟨u2, rfl⟩ : ∃ u2, n2 = n2' + u2 := ⟨n2 - n2', by omega⟩
  simp only [Nat.add_sub_cancel_left]
  have hu1' : 1 ≤ u1 := by omega
  have hu2' : 1 ≤ u2 := by omega
  have hN : ∀ u : ℕ, 1 ≤ u → ¬ (3 : ℤ) ∣ 3 ^ u - β := by
    intro u hu h
    apply hβ
    have h3 : (3 : ℤ) ∣ 3 ^ u := dvd_pow_self 3 (by omega)
    have := dvd_sub h3 h
    simpa using this
  have h1 : α * 2 ^ m1 = 3 ^ n1' * (3 ^ u1 - β) - E1 := by rw [hE1, pow_add]; ring
  have h2 : α * 2 ^ (m1 + dd) = 3 ^ n2' * (3 ^ u2 - β) - E2 := by rw [hE2, ← hm, pow_add]; ring
  obtain ⟨-, hn', hN2⟩ := p23_match (hN u1 hu1') (hN u2 hu2') h1 h2 hbd
  have hdd : 1 ≤ dd := by
    by_contra h0
    have h0' : dd = 0 := by omega
    rw [h0', pow_zero, one_mul] at hN2
    have h3 : (3 : ℤ) ^ u2 = 3 ^ u1 := by linarith
    have h3n : (3 : ℕ) ^ u2 = 3 ^ u1 := by exact_mod_cast h3
    have hu : u2 = u1 := Nat.pow_right_injective (by norm_num : 2 ≤ 3) h3n
    apply hne
    omega
  exact ⟨hdd, p23_exact hβ hu1' hu2' hdd hN2⟩

/-- From the match in step 3, $u_{\min} \le 1 + \log_3\log_2 X$ ($X = 6C_\beta(2D)^\Delta$, $2^{d^+} \le X$, $Mx < 3^{n'}$). -/
theorem finish_pair {c : ℝ} {α β : ℤ} (hβ : ¬ (3 : ℤ) ∣ β) {x : ℕ} {X : ℝ} (hX0 : 0 ≤ X)
    {n1 n1' n2 n2' m1 m2 dd : ℕ} (hu1 : n1' < n1) (hu2 : n2' < n2) (hne : n1 ≠ n2)
    (hm : m2 = m1 + dd) (hX2 : (2 : ℝ) ^ dd ≤ X)
    (hw1 : |(3 : ℝ) ^ n1 - β * (3 : ℝ) ^ n1' - α * (2 : ℝ) ^ m1| ≤ c * x)
    (hw2 : |(3 : ℝ) ^ n2 - β * (3 : ℝ) ^ n2' - α * (2 : ℝ) ^ m2| ≤ c * x)
    (hb1 : c * (X + 1) * x < (3 : ℝ) ^ n1') (hb2 : c * (X + 1) * x < (3 : ℝ) ^ n2') :
    ((min (n1 - n1') (n2 - n2') : ℕ) : ℝ) ≤ 1 + Real.logb 3 (Real.logb 2 X) := by
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℤ, E1 = 3 ^ n1 - β * 3 ^ n1' - α * 2 ^ m1 := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2 : ℤ, E2 = 3 ^ n2 - β * 3 ^ n2' - α * 2 ^ m2 := ⟨_, rfl⟩
  have hE1r : |(E1 : ℝ)| ≤ c * x := by rw [hE1]; push_cast; exact hw1
  have hE2r : |(E2 : ℝ)| ≤ c * x := by rw [hE2]; push_cast; exact hw2
  have hbdr : |(2 : ℝ) ^ dd * (E1 : ℝ) - E2| ≤ c * (X + 1) * x := by
    have h1 := abs_sub ((2 : ℝ) ^ dd * E1) (E2 : ℝ)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ dd)] at h1
    have h2 : (2 : ℝ) ^ dd * |(E1 : ℝ)| ≤ X * (c * x) := mul_le_mul hX2 hE1r (abs_nonneg _) hX0
    have h3 : c * (X + 1) * x = X * (c * x) + c * x := by ring
    linarith
  have hbd : |2 ^ dd * E1 - E2| < 3 ^ min n1' n2' := by
    have : |(2 : ℝ) ^ dd * (E1 : ℝ) - E2| < (3 : ℝ) ^ (min n1' n2') := by
      rcases le_total n1' n2' with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    exact_mod_cast this
  obtain ⟨hdd, h3⟩ := core_match hβ hu1 hu2 hne hE1 hE2 hm hbd
  exact log_aux _ dd hdd h3 X hX2

/-! ## Step 3: sizes (per index) and the bound for pairs -/

/-- The size formula for each index ($k \in \mathcal K_C$, from ($**'$)). -/
theorem per_k {c MM : ℝ} {α β : ℤ} (hc : 0 < c) (hβ : ¬ (3 : ℤ) ∣ β) {x N N' Mm : ℕ}
    (hu : N' < N) (hMM : 0 ≤ MM)
    (hw : |(3 : ℝ) ^ N - β * (3 : ℝ) ^ N' - α * (2 : ℝ) ^ Mm| ≤ c * x)
    (hstar : (c + |(β : ℝ)| * MM) * (1 + 2 / etaBeta β) * (x + 1) < (3 : ℝ) ^ N) :
    etaBeta β / 2 * (3 : ℝ) ^ N ≤ |(α : ℝ)| * (2 : ℝ) ^ Mm ∧
      |(α : ℝ)| * (2 : ℝ) ^ Mm ≤ (3 / 2 + |(β : ℝ)| / 3) * (3 : ℝ) ^ N := by
  obtain ⟨hη0, hη1, hηu⟩ := etaBeta_spec β hβ
  obtain ⟨w, rfl⟩ : ∃ w, N = N' + w := ⟨N - N', by omega⟩
  have hw1 : 1 ≤ w := by omega
  have h3w : (0 : ℝ) < (3 : ℝ) ^ w := by positivity
  have h3N' : (0 : ℝ) < (3 : ℝ) ^ N' := by positivity
  have hsplit : (3 : ℝ) ^ (N' + w) = 3 ^ N' * 3 ^ w := pow_add _ _ _
  have hηP : etaBeta β * (3 : ℝ) ^ (N' + w) ≤ |(3 : ℝ) ^ (N' + w) - β * 3 ^ N'| := by
    have h1 := hηu w hw1
    have h2 : 1 - (β : ℝ) / 3 ^ w = ((3 : ℝ) ^ w - β) / 3 ^ w := by field_simp
    rw [h2, abs_div, abs_of_pos h3w, le_div_iff₀ h3w] at h1
    have h3 : (3 : ℝ) ^ (N' + w) - β * 3 ^ N' = 3 ^ N' * (3 ^ w - β) := by rw [hsplit]; ring
    rw [h3, abs_mul, abs_of_pos h3N', hsplit]
    calc etaBeta β * (3 ^ N' * 3 ^ w) = 3 ^ N' * (etaBeta β * 3 ^ w) := by ring
      _ ≤ 3 ^ N' * |(3 : ℝ) ^ w - β| := mul_le_mul_of_nonneg_left h1 h3N'.le
  have hP : 2 * c * (x + 1) < etaBeta β * (3 : ℝ) ^ (N' + w) := by
    have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hb : (0 : ℝ) ≤ |(β : ℝ)| * MM := mul_nonneg (abs_nonneg _) hMM
    have h1 : etaBeta β * ((c + |(β : ℝ)| * MM) * (1 + 2 / etaBeta β) * (x + 1)) =
        (c + |(β : ℝ)| * MM) * (etaBeta β + 2) * (x + 1) := by
      field_simp
    have h2 : 2 * c * (x + 1) ≤ (c + |(β : ℝ)| * MM) * (etaBeta β + 2) * (x + 1) := by
      nlinarith [mul_nonneg (mul_nonneg hc.le hη0.le) (by linarith : (0 : ℝ) ≤ x + 1),
        mul_nonneg (mul_nonneg hb (by linarith : (0 : ℝ) ≤ etaBeta β + 2))
          (by linarith : (0 : ℝ) ≤ x + 1)]
    calc 2 * c * (x + 1) ≤ (c + |(β : ℝ)| * MM) * (etaBeta β + 2) * (x + 1) := h2
      _ = etaBeta β * ((c + |(β : ℝ)| * MM) * (1 + 2 / etaBeta β) * (x + 1)) := h1.symm
      _ < etaBeta β * (3 : ℝ) ^ (N' + w) := mul_lt_mul_of_pos_left hstar hη0
  have h3Q : 3 * (3 : ℝ) ^ N' ≤ (3 : ℝ) ^ (N' + w) := by
    rw [hsplit]
    have : (3 : ℝ) ^ 1 ≤ 3 ^ w := pow_le_pow_right₀ (by norm_num) hw1
    nlinarith
  exact bnd_aux (P := (3 : ℝ) ^ (N' + w)) (Q := (3 : ℝ) ^ N') (R := (2 : ℝ) ^ Mm)
    (ε := (3 : ℝ) ^ (N' + w) - β * (3 : ℝ) ^ N' - α * (2 : ℝ) ^ Mm) hη1 h3N'.le h3Q
    (by positivity) hw hc hηP hP (by ring)

/-- Step 3: for $k < k'$ in $\mathcal K_C$ with $k' - k < \Delta$, $\min(u_k, u_{k'}) \le U''^*_\Delta$. -/
theorem pair_min_le {D a : ℕ} {b c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hb0 : 0 ≤ b)
    (hb : b ≤ (D : ℝ) / 2) (hc : 0 < c) (hα : α ≠ 0) (hβ : ¬ (3 : ℤ) ∣ β) {x t : ℕ}
    {y : ℕ → ℕ} (hch : IsChain D x t y) (n n' m : ℕ → ℕ) {k k' : ℕ} (hk1 : 1 ≤ k)
    (hkk : k < k') (hk't : k' ≤ t) (hΔ : k' - k < Delta t)
    (hw : |(y k : ℝ) - a * (3 : ℝ) ^ n k| ≤ b * (x + 1) ∧
      |(3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k - α * (2 : ℝ) ^ m k| ≤ c * x)
    (hw' : |(y k' : ℝ) - a * (3 : ℝ) ^ n k'| ≤ b * (x + 1) ∧
      |(3 : ℝ) ^ n k' - β * (3 : ℝ) ^ n' k' - α * (2 : ℝ) ^ m k'| ≤ c * x)
    (hu : n' k < n k) (hu' : n' k' < n k')
    (hbig : c * (6 * CBeta β * (2 * (D : ℝ)) ^ Delta t + 1) * x < (3 : ℝ) ^ n' k)
    (hbig' : c * (6 * CBeta β * (2 * (D : ℝ)) ^ Delta t + 1) * x < (3 : ℝ) ^ n' k')
    (hstar : (c + |(β : ℝ)| * (c * (6 * CBeta β * (2 * (D : ℝ)) ^ Delta t + 1))) *
      (1 + 2 / etaBeta β) * (x + 1) < (3 : ℝ) ^ n k)
    (hstar' : (c + |(β : ℝ)| * (c * (6 * CBeta β * (2 * (D : ℝ)) ^ Delta t + 1))) *
      (1 + 2 / etaBeta β) * (x + 1) < (3 : ℝ) ^ n k') :
    ((min (n k - n' k) (n k' - n' k') : ℕ) : ℝ) ≤
      1 + Real.logb 3 (Real.logb 2 (6 * CBeta β) + (Delta t : ℝ) * Real.logb 2 (2 * D)) := by
  obtain ⟨hη0, hη1, -⟩ := etaBeta_spec β hβ
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have h2D : (1 : ℝ) ≤ 2 * D := by linarith
  have hCb : 1 ≤ CBeta β := by
    unfold CBeta
    rw [le_div_iff₀ hη0]
    linarith [abs_nonneg (β : ℝ)]
  have hCbpos : 0 < CBeta β := by linarith
  have hB : (3 / 2 + |(β : ℝ)| / 3) * (2 / etaBeta β) ≤ CBeta β := by
    unfold CBeta
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hη0]
    linarith [abs_nonneg (β : ℝ)]
  have hlog : Real.logb 2 (6 * CBeta β * (2 * (D : ℝ)) ^ Delta t) =
      Real.logb 2 (6 * CBeta β) + (Delta t : ℝ) * Real.logb 2 (2 * D) :=
    logb_X hCbpos D (Delta t) (by omega)
  rw [← hlog]
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 6 * CBeta β * (2 * (D : ℝ)) ^ Delta t := ⟨_, rfl⟩
  rw [← hXdef] at hbig hbig' hstar hstar' ⊢
  have hX0 : 0 ≤ X := by
    rw [hXdef]; exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  have hMM : 0 ≤ c * (X + 1) := mul_nonneg hc.le (by linarith)
  obtain ⟨hl, hu_⟩ := per_k hc hβ hu hMM hw.2 hstar
  obtain ⟨hl', hu'_⟩ := per_k hc hβ hu' hMM hw'.2 hstar'
  obtain ⟨hlt, hgap⟩ := dioP_gap hD ha hb0 hb hch hk1 hkk hk't hw.1 hw'.1
  have hS1 : (1 : ℝ) ≤ 3 ^ (n k' - n k) := one_le_pow₀ (by norm_num)
  have hSG : (3 : ℝ) ^ (n k' - n k) ≤ 6 * (2 * (D : ℝ)) ^ Delta t := by
    refine hgap.trans ?_
    have := pow_le_pow_right₀ h2D (by omega : k' - k ≤ Delta t)
    linarith
  have hG0 : (1 : ℝ) ≤ 6 * (2 * (D : ℝ)) ^ Delta t := by
    have := one_le_pow₀ (n := Delta t) h2D
    linarith
  have hP' : (3 : ℝ) ^ n k' = 3 ^ (n k' - n k) * 3 ^ n k := by
    rw [← pow_add]; congr 1; omega
  have hA : (0 : ℝ) < |(α : ℝ)| := abs_pos.mpr (by exact_mod_cast hα)
  have hB0 : (0 : ℝ) ≤ 3 / 2 + |(β : ℝ)| / 3 := by linarith [abs_nonneg (β : ℝ)]
  obtain ⟨hr1, hr2⟩ := ratio_aux hA hη0 hB0 hB hCb hG0 hS1 hSG (by positivity) hP'
    (by positivity) (by positivity) hl hu_ hl' hu'_
  have hCG : CBeta β * (6 * (2 * (D : ℝ)) ^ Delta t) = X := by rw [hXdef]; ring
  rw [hCG] at hr1 hr2
  have hne : n k ≠ n k' := by omega
  rcases le_total (m k) (m k') with hmm | hmm
  · have hm : m k' = m k + (m k' - m k) := by omega
    have hX2 : (2 : ℝ) ^ (m k' - m k) ≤ X := by
      have h2pos : (0 : ℝ) < 2 ^ m k := by positivity
      have : (2 : ℝ) ^ m k' = 2 ^ (m k' - m k) * 2 ^ m k := by
        rw [← pow_add]; congr 1; omega
      rw [this] at hr1
      exact le_of_mul_le_mul_right hr1 h2pos
    exact finish_pair hβ hX0 hu hu' hne hm hX2 hw.2 hw'.2 hbig hbig'
  · have hm : m k = m k' + (m k - m k') := by omega
    have hX2 : (2 : ℝ) ^ (m k - m k') ≤ X := by
      have h2pos : (0 : ℝ) < 2 ^ m k' := by positivity
      have : (2 : ℝ) ^ m k = 2 ^ (m k - m k') * 2 ^ m k' := by
        rw [← pow_add]; congr 1; omega
      rw [this] at hr2
      exact le_of_mul_le_mul_right hr2 h2pos
    rw [min_comm]
    exact finish_pair hβ hX0 hu' hu hne.symm hm hX2 hw'.2 hw.2 hbig' hbig

/-! ## Step 4: `ChainDio.chainDioInhP` for each value of $u$ -/

/-- Step 4: the indices with $u_k = v$ ($v \ge 1$) number at most $1 + \max(0, g'(t; a3^v, c))$, by Lemma `ChainDio.chainDioInhP` with $a$ replaced by $a3^v$,
$n_k$ by $n'_k$, $\gamma = \alpha/(3^v - \beta)$ and $c' = c$. -/
theorem fiber_bound (hM : MatveevCor23Hyp) {D a : ℕ} {b c : ℝ} {α β : ℤ} (hD : 8 ≤ D)
    (ha : 1 ≤ a) (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2) (hc : 0 < c) (hβ : ¬ (3 : ℤ) ∣ β)
    {x t : ℕ} {y : ℕ → ℕ} (ht : 1 ≤ t) (hch : IsChain D x t y) (F : Finset ℕ)
    (hF : F ⊆ Finset.Icc 1 t) (n n' m : ℕ → ℕ) (v : ℕ) (hv : 1 ≤ v)
    (hw : ∀ k ∈ F, |(y k : ℝ) - a * (3 : ℝ) ^ n k| ≤ b * (x + 1) ∧
      |(3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k - α * (2 : ℝ) ^ m k| ≤ c * x)
    (hnv : ∀ k ∈ F, n k = n' k + v) (hbig : ∀ k ∈ F, c * x < (3 : ℝ) ^ n' k) :
    (F.card : ℝ) ≤ 1 + max 0 (gP D t ((a : ℝ) * (3 : ℝ) ^ v) c) := by
  rcases F.eq_empty_or_nonempty with hFe | ⟨k0, hk0⟩
  · rw [hFe, Finset.card_empty, Nat.cast_zero]
    have := le_max_left 0 (gP D t ((a : ℝ) * (3 : ℝ) ^ v) c)
    linarith
  · have hZi : (3 : ℤ) ^ v - β ≠ 0 := by
      intro h
      apply hβ
      have : β = 3 ^ v := by linarith
      rw [this]; exact dvd_pow_self 3 (by omega)
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (3 : ℝ) ^ v - β := ⟨_, rfl⟩
    have hZ1 : 1 ≤ |Z| := by
      have h1 : (1 : ℤ) ≤ |(3 : ℤ) ^ v - β| := Int.one_le_abs hZi
      have h2 : ((1 : ℤ) : ℝ) ≤ ((|(3 : ℤ) ^ v - β| : ℤ) : ℝ) := by exact_mod_cast h1
      rw [hZ]; push_cast at h2; exact h2
    have hZ0 : Z ≠ 0 := by intro h; rw [h, abs_zero] at hZ1; linarith
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (α : ℝ) / Z := ⟨_, rfl⟩
    have key : ∀ k ∈ F, |(3 : ℝ) ^ n' k - γ * (2 : ℝ) ^ m k| ≤ c * x := by
      intro k hk
      have he := (hw k hk).2
      have hsplit : (3 : ℝ) ^ n k = 3 ^ n' k * 3 ^ v := by rw [hnv k hk, pow_add]
      have h1 : (3 : ℝ) ^ n' k - γ * (2 : ℝ) ^ m k =
          ((3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k - α * (2 : ℝ) ^ m k) / Z := by
        have hαZ : (α : ℝ) / Z * (2 : ℝ) ^ m k * Z = α * (2 : ℝ) ^ m k := by
          field_simp
        rw [hγ, hsplit, eq_div_iff hZ0, sub_mul, hαZ, hZ]
        ring
      rw [h1, abs_div]
      exact (div_le_self (abs_nonneg _) hZ1).trans he
    have hγpos : 0 < γ := by
      have h1 := (abs_le.mp (key k0 hk0)).2
      have h2 := hbig k0 hk0
      have h3 : 0 < γ * (2 : ℝ) ^ m k0 := by linarith
      exact pos_of_mul_pos_left h3 (by positivity)
    have ha' : 1 ≤ a * 3 ^ v := by
      have := Nat.one_le_pow v 3 (by norm_num)
      nlinarith
    have hres := (chainDioInhP hM D (a * 3 ^ v) b γ c hD ha' hb0 hb hγpos hc x t y ht hch F n' m
      hF (fun k hk => ⟨?_, key k hk⟩)).2
    · push_cast at hres
      exact hres
    · have e : ((a * 3 ^ v : ℕ) : ℝ) * (3 : ℝ) ^ n' k = a * (3 : ℝ) ^ n k := by
        rw [hnv k hk, pow_add]; push_cast; ring
      rw [e]
      exact (hw k hk).1

end U23C

/-- Steps 3 and 4: the number of elements of $\mathcal K_C$ of (P23′) ($u_k \ge 1$, $3^{n'_k} > M''_\Delta x$) is at most
$\lceil t/\Delta\rceil + \lfloor U''^*_\Delta\rfloor^+(1 + \max(0, g'(t; a3^{\lfloor U''^*_\Delta\rfloor^+}, c)))$.
`hstar` is ($**'$) of step 0. -/
theorem p23_KC_count (hM : MatveevCor23Hyp) {D a : ℕ} {b c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a)
    (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2) (hc : 0 < c) (hα : α ≠ 0) (hβ : ¬ (3 : ℤ) ∣ β)
    {x t : ℕ} {y : ℕ → ℕ} (ht : 1 ≤ t) (hch : IsChain D x t y) (Kc : Finset ℕ)
    (hK : Kc ⊆ Finset.Icc 1 t) (n n' m : ℕ → ℕ)
    (hwit : ∀ k ∈ Kc, |(y k : ℝ) - a * (3 : ℝ) ^ n k| ≤ b * (x + 1) ∧
      |(3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k - α * (2 : ℝ) ^ m k| ≤ c * x)
    (hu : ∀ k ∈ Kc, n' k < n k)
    (hbig : ∀ k ∈ Kc, c * (6 * CBeta β * (2 * (D : ℝ)) ^ Delta t + 1) * x < (3 : ℝ) ^ n' k)
    (hstar : ∀ k ∈ Kc, (c + |(β : ℝ)| * (c * (6 * CBeta β * (2 * (D : ℝ)) ^ Delta t + 1))) *
      (1 + 2 / etaBeta β) * (x + 1) < (3 : ℝ) ^ n k) :
    (Kc.card : ℝ) ≤ (⌈(t : ℝ) / (Delta t : ℝ)⌉₊ : ℝ) +
      ((⌊1 + Real.logb 3 (Real.logb 2 (6 * CBeta β) + (Delta t : ℝ) * Real.logb 2 (2 * D))⌋).toNat : ℝ) *
        (1 + max 0 (gP D t ((a : ℝ) * (3 : ℝ) ^
          (⌊1 + Real.logb 3 (Real.logb 2 (6 * CBeta β) + (Delta t : ℝ) * Real.logb 2 (2 * D))⌋).toNat) c)) := by
  obtain ⟨hη0, -, -⟩ := etaBeta_spec β hβ
  have hΔ1 : 1 ≤ Delta t := by
    unfold Delta
    exact Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast ht))
  have hCbpos : 0 < CBeta β := by
    unfold CBeta
    exact div_pos (by linarith [abs_nonneg (β : ℝ)]) hη0
  have hX0 : (0 : ℝ) ≤ 6 * CBeta β * (2 * (D : ℝ)) ^ Delta t :=
    mul_nonneg (mul_nonneg (by norm_num) hCbpos.le) (pow_nonneg (by positivity) _)
  obtain ⟨U, hU⟩ : ∃ U : ℝ,
      U = 1 + Real.logb 3 (Real.logb 2 (6 * CBeta β) + (Delta t : ℝ) * Real.logb 2 (2 * D)) :=
    ⟨_, rfl⟩
  rw [← hU]
  obtain ⟨Up, hUp⟩ : ∃ Up : ℕ, Up = (⌊U⌋).toNat := ⟨_, rfl⟩
  rw [← hUp]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Kc) (fun k => Up < n k - n' k)
  -- Step 4, first part: the indices with $u_k > U''^*_\Delta$ are at least $\Delta$ apart.
  have hP : (Kc.filter (fun k => Up < n k - n' k)).card ≤ ⌈(t : ℝ) / (Delta t : ℝ)⌉₊ := by
    apply block_count t (Delta t) hΔ1
    · exact (Finset.filter_subset _ _).trans hK
    · intro k hk k' hk' hkk
      rw [Finset.mem_filter] at hk hk'
      by_contra hlt
      have hlt' : k' - k < Delta t := by omega
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (hK hk.1)).1
      have hk't : k' ≤ t := (Finset.mem_Icc.mp (hK hk'.1)).2
      have hmin := U23C.pair_min_le hD ha hb0 hb hc hα hβ hch n n' m hk1 hkk hk't hlt'
        (hwit k hk.1) (hwit k' hk'.1) (hu k hk.1) (hu k' hk'.1) (hbig k hk.1) (hbig k' hk'.1)
        (hstar k hk.1) (hstar k' hk'.1)
      rw [← hU] at hmin
      have hm1 : Up + 1 ≤ min (n k - n' k) (n k' - n' k') := Nat.succ_le_of_lt (lt_min hk.2 hk'.2)
      have hm2 : (Up : ℝ) + 1 ≤ ((min (n k - n' k) (n k' - n' k') : ℕ) : ℝ) := by
        exact_mod_cast hm1
      have hfl : U < (Up : ℝ) + 1 := by
        have h1 := Int.lt_floor_add_one U
        have h2 : (⌊U⌋ : ℝ) ≤ (Up : ℝ) := by
          rw [hUp]
          have := Int.self_le_toNat ⌊U⌋
          exact_mod_cast this
        linarith
      linarith
  -- Step 4, second part: the rest, by `ChainDio.chainDioInhP` for each value of $u$ ($1 \le u \le \lfloor U''^*_\Delta\rfloor^+$).
  have hQ : ((Kc.filter (fun k => ¬ Up < n k - n' k)).card : ℝ) ≤
      (Up : ℝ) * (1 + max 0 (gP D t ((a : ℝ) * (3 : ℝ) ^ Up) c)) := by
    have hmaps : Set.MapsTo (fun k => n k - n' k)
        ((Kc.filter (fun k => ¬ Up < n k - n' k) : Finset ℕ) : Set ℕ)
        ((Finset.Icc 1 Up : Finset ℕ) : Set ℕ) := by
      intro k hk
      rw [Finset.mem_coe, Finset.mem_filter] at hk
      rw [Finset.mem_coe, Finset.mem_Icc]
      show 1 ≤ n k - n' k ∧ n k - n' k ≤ Up
      have := hu k hk.1
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    calc ∑ v ∈ Finset.Icc 1 Up,
          (({k ∈ Kc.filter (fun k => ¬ Up < n k - n' k) | n k - n' k = v}).card : ℝ)
        ≤ ∑ v ∈ Finset.Icc 1 Up, (1 + max 0 (gP D t ((a : ℝ) * (3 : ℝ) ^ Up) c)) := by
          apply Finset.sum_le_sum
          intro v hv
          have hv1 := Finset.mem_Icc.mp hv
          have hsub : {k ∈ Kc.filter (fun k => ¬ Up < n k - n' k) | n k - n' k = v} ⊆ Kc :=
            (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          have hF := U23C.fiber_bound hM hD ha hb0 hb hc hβ ht hch
            ({k ∈ Kc.filter (fun k => ¬ Up < n k - n' k) | n k - n' k = v}) (hsub.trans hK)
            n n' m v hv1.1 (fun k hk => hwit k (hsub hk))
            (fun k hk => by
              have h1 := (Finset.mem_filter.mp hk).2
              have h2 := hu k (hsub hk)
              omega)
            (fun k hk => by
              have h1 := hbig k (hsub hk)
              have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
              have h2 : c * x ≤ c * (6 * CBeta β * (2 * (D : ℝ)) ^ Delta t + 1) * x := by
                have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤
                  6 * CBeta β * (2 * (D : ℝ)) ^ Delta t + 1) (mul_nonneg hc.le hx)
                linarith
              linarith)
          refine hF.trans ?_
          have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
          have hmono := gP_mono D hD t t ((a : ℝ) * (3 : ℝ) ^ v) ((a : ℝ) * (3 : ℝ) ^ Up) c c le_rfl
            (mul_pos ha0 (by positivity))
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hv1.2) ha0.le) hc le_rfl
          have := max_le_max (le_refl (0 : ℝ)) hmono
          linarith
      _ = (Up : ℝ) * (1 + max 0 (gP D t ((a : ℝ) * (3 : ℝ) ^ Up) c)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          congr 1
  have hcard : (Kc.card : ℝ) = ((Kc.filter (fun k => Up < n k - n' k)).card : ℝ) +
      ((Kc.filter (fun k => ¬ Up < n k - n' k)).card : ℝ) := by
    rw [← hsplit]; push_cast; ring
  have hP' : ((Kc.filter (fun k => Up < n k - n' k)).card : ℝ) ≤
      (⌈(t : ℝ) / (Delta t : ℝ)⌉₊ : ℝ) := by exact_mod_cast hP
  rw [hcard]
  linarith

end Collatz.Buchi.R3.ChainDio
