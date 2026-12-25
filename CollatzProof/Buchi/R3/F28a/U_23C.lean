/-
Implementation of module `U_23C` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: stages 3 and 4 of the proof of lemma `F28a.chain23_stmt` in the written proof
(the size bounds $\tfrac{\eta_\beta}{2}2^{m_k} \le \lvert\alpha\rvert3^{n_k} \le (\tfrac32 + \tfrac{\lvert\beta\rvert}2)2^{m_k}$, the ratio $3^{\pm\varsigma} \le C_\beta2^{\pm d}$,
agreement modulo $2^\lambda$ (`p3o_match` of module `U_OCORE`), excluding $\varsigma = 0$, swapping for $\varsigma < 0$, LTE (`p23o_exact` of module `U_OCORE`),
lemma `F28a.chainDioInh_stmt` for each value of $u$ ($a$ replaced by $a2^u$, $m_k$ by $m'_k$, $\gamma_u = \alpha/(2^u - \beta) > 0$), and `gO_mono_thm`).
This is the adjusted form ($\eta_\beta$ is the infimum `etaBetaO`). The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.F28a.U23C`.
Difference from the written proof: the upper bound in stage 3 is changed from $(2 + \lvert\beta\rvert/2)2^{m_k}$ to $(\tfrac32 + \tfrac{\lvert\beta\rvert}2)2^{m_k}$ (on the stronger side, from $\eta_\beta \le 1$).
$C_\beta = (4 + \lvert\beta\rvert)/\eta_\beta$ suffices in either case.
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.F28a.U_OCORE
import CollatzProof.Buchi.R3.F28a.U_DIO2A
import CollatzProof.Buchi.R3.F28a.U_DIO2B
import CollatzProof.Buchi.R3.TransCh.U_Tools
import CollatzProof.Buchi.R3.TransCh.U_ChainB

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

namespace U23C

/-! ## Small lemmas on reals -/

/-- The size bounds of stage 3: $\tfrac{\eta}{2}P \le \lvert\alpha\rvert R \le (\tfrac32 + \tfrac{\lvert\beta\rvert}2)P$
($P = 2^{m_k}$, $Q = 2^{m'_k}$, $R = 3^{n_k}$, $\varepsilon = e_k$). -/
theorem bnd_aux {P Q R α β ε η c x : ℝ} (hη1 : η ≤ 1) (hQ : 0 ≤ Q)
    (h2Q : 2 * Q ≤ P) (hR : 0 ≤ R) (hε : |ε| ≤ c * x) (hc : 0 < c)
    (hηP : η * P ≤ |P - β * Q|) (hP : 2 * c * (x + 1) < η * P)
    (hdef : α * R = P - β * Q - ε) :
    η / 2 * P ≤ |α| * R ∧ |α| * R ≤ (3 / 2 + |β| / 2) * P := by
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
    have h3 : |β| * Q ≤ |β| / 2 * P := by
      have := mul_le_mul_of_nonneg_left h2Q (abs_nonneg β)
      linarith
    have h4 : η / 2 * P ≤ 1 / 2 * P := by
      have := mul_le_mul_of_nonneg_right hη1 hPpos
      linarith
    linarith

/-- The ratio bound of stage 3: $R_{k'} \le C_\beta G_0R_k$ and $R_k \le C_\beta G_0R_{k'}$
($G_0 = 6(2D)^\Delta$, $P_{k'} = SP_k$, $1 \le S \le G_0$, $S = 2^d$). -/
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

/-- If $2^w \le 4s$ and $3^s \le X$ ($s \ge 1$), then $w \le 2 + \log_2\log_3 X$. -/
theorem log_aux (w s : ℕ) (hs : 1 ≤ s) (h2 : 2 ^ w ≤ 4 * s) (X : ℝ) (hX : (3 : ℝ) ^ s ≤ X) :
    (w : ℝ) ≤ 2 + Real.logb 2 (Real.logb 3 X) := by
  have hsX : (s : ℝ) ≤ Real.logb 3 X := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (by positivity) hX
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h2r : (2 : ℝ) ^ w ≤ 4 * Real.logb 3 X := by
    have : ((2 ^ w : ℕ) : ℝ) ≤ ((4 * s : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this
    linarith
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2r
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (by norm_num) (by linarith), h4] at this

/-- $\log_3(6C(2D)^\Delta) = \log_3(6C) + \Delta\log_3(2D)$. -/
theorem logb_X {Cb : ℝ} (hCb : 0 < Cb) (D Δ : ℕ) (hD : 1 ≤ D) :
    Real.logb 3 (6 * Cb * (2 * (D : ℝ)) ^ Δ) =
      Real.logb 3 (6 * Cb) + (Δ : ℝ) * Real.logb 3 (2 * D) := by
  have hD' : (0 : ℝ) < 2 * D := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  rw [Real.logb_mul (by positivity) (pow_pos hD' Δ).ne', Real.logb_pow]

/-! ## The integer core of stage 3 (combining `p3o_match` and `p23o_exact`) -/

/-- If $\beta$ is odd and $u \ge 1$, then $N = 2^u - \beta$ is odd. -/
theorem odd_two_pow_sub {β : ℤ} (hβ : Odd β) {u : ℕ} (hu : 1 ≤ u) : Odd ((2 : ℤ) ^ u - β) :=
  Even.sub_odd (Int.even_pow.mpr ⟨even_two, by omega⟩) hβ

/-- Stage 3: for two indices (with exponents of 3 related by $n_2 = n_1 + s$), $s \ge 1$ and $2^{u_{\min}} \le 4s$.
$s = 0$ contradicts $m_1 \ne m_2$ (the written proof's "$\varsigma = 0$ is impossible"). -/
theorem core_match {α β : ℤ} (hβ : Odd β) {E1 E2 : ℤ} {m1 m1' m2 m2' n1 n2 s : ℕ}
    (hu1 : m1' < m1) (hu2 : m2' < m2) (hne : m1 ≠ m2)
    (hE1 : E1 = 2 ^ m1 - β * 2 ^ m1' - α * 3 ^ n1) (hE2 : E2 = 2 ^ m2 - β * 2 ^ m2' - α * 3 ^ n2)
    (hn : n2 = n1 + s) (hbd : |3 ^ s * E1 - E2| < 2 ^ min m1' m2') :
    1 ≤ s ∧ 2 ^ min (m1 - m1') (m2 - m2') ≤ 4 * s := by
  obtain ⟨u1, rfl⟩ : ∃ u1, m1 = m1' + u1 := ⟨m1 - m1', by omega⟩
  obtain ⟨u2, rfl⟩ : ∃ u2, m2 = m2' + u2 := ⟨m2 - m2', by omega⟩
  simp only [Nat.add_sub_cancel_left]
  have hu1' : 1 ≤ u1 := by omega
  have hu2' : 1 ≤ u2 := by omega
  have h1 : α * 3 ^ n1 = 2 ^ m1' * (2 ^ u1 - β) + (-E1) := by rw [hE1, pow_add]; ring
  have h2 : α * 3 ^ (n1 + s) = 2 ^ m2' * (2 ^ u2 - β) + (-E2) := by rw [hE2, ← hn, pow_add]; ring
  have hbd' : |3 ^ s * (-E1) - (-E2)| < 2 ^ min m1' m2' := by
    have : (3 : ℤ) ^ s * (-E1) - (-E2) = -(3 ^ s * E1 - E2) := by ring
    rw [this, abs_neg]; exact hbd
  obtain ⟨-, hm', hN2⟩ := p3o_match (odd_two_pow_sub hβ hu1') (odd_two_pow_sub hβ hu2') h1 h2 hbd'
  have hs : 1 ≤ s := by
    by_contra h0
    have h0' : s = 0 := by omega
    rw [h0', pow_zero, one_mul] at hN2
    have h3 : (2 : ℤ) ^ u2 = 2 ^ u1 := by linarith
    have h3n : (2 : ℕ) ^ u2 = 2 ^ u1 := by exact_mod_cast h3
    have hu : u2 = u1 := Nat.pow_right_injective (le_refl 2) h3n
    apply hne
    omega
  exact ⟨hs, p23o_exact hβ hu1' hu2' hs hN2⟩

/-- From the agreement in stage 3, $u_{\min} \le 2 + \log_2\log_3 X$ ($X = 6C_\beta(2D)^\Delta$, $3^s \le X$, $c(X+1)x < 2^{m'}$). -/
theorem finish_pair {c : ℝ} {α β : ℤ} (hβ : Odd β) {x : ℕ} {X : ℝ} (hX0 : 0 ≤ X)
    {m1 m1' m2 m2' n1 n2 s : ℕ} (hu1 : m1' < m1) (hu2 : m2' < m2) (hne : m1 ≠ m2)
    (hn : n2 = n1 + s) (hX3 : (3 : ℝ) ^ s ≤ X)
    (hw1 : |(2 : ℝ) ^ m1 - β * (2 : ℝ) ^ m1' - α * (3 : ℝ) ^ n1| ≤ c * x)
    (hw2 : |(2 : ℝ) ^ m2 - β * (2 : ℝ) ^ m2' - α * (3 : ℝ) ^ n2| ≤ c * x)
    (hb1 : c * (X + 1) * x < (2 : ℝ) ^ m1') (hb2 : c * (X + 1) * x < (2 : ℝ) ^ m2') :
    ((min (m1 - m1') (m2 - m2') : ℕ) : ℝ) ≤ 2 + Real.logb 2 (Real.logb 3 X) := by
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℤ, E1 = 2 ^ m1 - β * 2 ^ m1' - α * 3 ^ n1 := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2 : ℤ, E2 = 2 ^ m2 - β * 2 ^ m2' - α * 3 ^ n2 := ⟨_, rfl⟩
  have hE1r : |(E1 : ℝ)| ≤ c * x := by rw [hE1]; push_cast; exact hw1
  have hE2r : |(E2 : ℝ)| ≤ c * x := by rw [hE2]; push_cast; exact hw2
  have hbdr : |(3 : ℝ) ^ s * (E1 : ℝ) - E2| ≤ c * (X + 1) * x := by
    have h1 := abs_sub ((3 : ℝ) ^ s * E1) (E2 : ℝ)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ s)] at h1
    have h2 : (3 : ℝ) ^ s * |(E1 : ℝ)| ≤ X * (c * x) := mul_le_mul hX3 hE1r (abs_nonneg _) hX0
    have h3 : c * (X + 1) * x = X * (c * x) + c * x := by ring
    linarith
  have hbd : |3 ^ s * E1 - E2| < 2 ^ min m1' m2' := by
    have : |(3 : ℝ) ^ s * (E1 : ℝ) - E2| < (2 : ℝ) ^ (min m1' m2') := by
      rcases le_total m1' m2' with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    exact_mod_cast this
  obtain ⟨hs, h2⟩ := core_match hβ hu1 hu2 hne hE1 hE2 hn hbd
  exact log_aux _ s hs h2 X hX3

/-! ## Sizes in stage 3 (for each index) and the bound for pairs -/

/-- The size bounds for each index ($k \in \mathcal K_C$, from ($**$)). -/
theorem per_k {c MM : ℝ} {α β : ℤ} (hc : 0 < c) (hβ : Odd β) {x N N' Nn : ℕ}
    (hu : N' < N) (hMM : 0 ≤ MM)
    (hw : |(2 : ℝ) ^ N - β * (2 : ℝ) ^ N' - α * (3 : ℝ) ^ Nn| ≤ c * x)
    (hstar : (c + |(β : ℝ)| * MM) * (1 + 2 / etaBetaO β) * (x + 1) < (2 : ℝ) ^ N) :
    etaBetaO β / 2 * (2 : ℝ) ^ N ≤ |(α : ℝ)| * (3 : ℝ) ^ Nn ∧
      |(α : ℝ)| * (3 : ℝ) ^ Nn ≤ (3 / 2 + |(β : ℝ)| / 2) * (2 : ℝ) ^ N := by
  obtain ⟨hη0, hη1, hηu⟩ := etaBetaO_spec β hβ
  obtain ⟨w, rfl⟩ : ∃ w, N = N' + w := ⟨N - N', by omega⟩
  have hw1 : 1 ≤ w := by omega
  have h2w : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have h2N' : (0 : ℝ) < (2 : ℝ) ^ N' := by positivity
  have hsplit : (2 : ℝ) ^ (N' + w) = 2 ^ N' * 2 ^ w := pow_add _ _ _
  have hηP : etaBetaO β * (2 : ℝ) ^ (N' + w) ≤ |(2 : ℝ) ^ (N' + w) - β * 2 ^ N'| := by
    have h1 := hηu w hw1
    have h2 : 1 - (β : ℝ) / 2 ^ w = ((2 : ℝ) ^ w - β) / 2 ^ w := by field_simp
    rw [h2, abs_div, abs_of_pos h2w, le_div_iff₀ h2w] at h1
    have h3 : (2 : ℝ) ^ (N' + w) - β * 2 ^ N' = 2 ^ N' * (2 ^ w - β) := by rw [hsplit]; ring
    rw [h3, abs_mul, abs_of_pos h2N', hsplit]
    calc etaBetaO β * (2 ^ N' * 2 ^ w) = 2 ^ N' * (etaBetaO β * 2 ^ w) := by ring
      _ ≤ 2 ^ N' * |(2 : ℝ) ^ w - β| := mul_le_mul_of_nonneg_left h1 h2N'.le
  have hP : 2 * c * (x + 1) < etaBetaO β * (2 : ℝ) ^ (N' + w) := by
    have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hb : (0 : ℝ) ≤ |(β : ℝ)| * MM := mul_nonneg (abs_nonneg _) hMM
    have h1 : etaBetaO β * ((c + |(β : ℝ)| * MM) * (1 + 2 / etaBetaO β) * (x + 1)) =
        (c + |(β : ℝ)| * MM) * (etaBetaO β + 2) * (x + 1) := by
      field_simp
    have h2 : 2 * c * (x + 1) ≤ (c + |(β : ℝ)| * MM) * (etaBetaO β + 2) * (x + 1) := by
      nlinarith [mul_nonneg (mul_nonneg hc.le hη0.le) (by linarith : (0 : ℝ) ≤ x + 1),
        mul_nonneg (mul_nonneg hb (by linarith : (0 : ℝ) ≤ etaBetaO β + 2))
          (by linarith : (0 : ℝ) ≤ x + 1)]
    calc 2 * c * (x + 1) ≤ (c + |(β : ℝ)| * MM) * (etaBetaO β + 2) * (x + 1) := h2
      _ = etaBetaO β * ((c + |(β : ℝ)| * MM) * (1 + 2 / etaBetaO β) * (x + 1)) := h1.symm
      _ < etaBetaO β * (2 : ℝ) ^ (N' + w) := mul_lt_mul_of_pos_left hstar hη0
  have h2Q : 2 * (2 : ℝ) ^ N' ≤ (2 : ℝ) ^ (N' + w) := by
    rw [hsplit]
    have : (2 : ℝ) ^ 1 ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hw1
    nlinarith
  exact bnd_aux (P := (2 : ℝ) ^ (N' + w)) (Q := (2 : ℝ) ^ N') (R := (3 : ℝ) ^ Nn)
    (ε := (2 : ℝ) ^ (N' + w) - β * (2 : ℝ) ^ N' - α * (3 : ℝ) ^ Nn) hη1 h2N'.le h2Q
    (by positivity) hw hc hηP hP (by ring)

/-- Stage 3: for $k < k'$ in $\mathcal K_C$ with $k' - k < \Delta$, $\min(u_k, u_{k'}) \le U^*_\Delta$. -/
theorem pair_min_le {D a : ℕ} {b c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hb0 : 0 ≤ b)
    (hb : b ≤ (D : ℝ) / 2) (hc : 0 < c) (hα : α ≠ 0) (hβ : Odd β) {x t : ℕ}
    {y : ℕ → ℕ} (hch : IsChain D x t y) (m m' n : ℕ → ℕ) {k k' : ℕ} (hk1 : 1 ≤ k)
    (hkk : k < k') (hk't : k' ≤ t) (hΔ : k' - k < ChainDio.Delta t)
    (hw : |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m k - β * (2 : ℝ) ^ m' k - α * (3 : ℝ) ^ n k| ≤ c * x)
    (hw' : |(y k' : ℝ) - a * (2 : ℝ) ^ m k'| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m k' - β * (2 : ℝ) ^ m' k' - α * (3 : ℝ) ^ n k'| ≤ c * x)
    (hu : m' k < m k) (hu' : m' k' < m k')
    (hbig : c * (6 * CBetaO β * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1) * x < (2 : ℝ) ^ m' k)
    (hbig' : c * (6 * CBetaO β * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1) * x < (2 : ℝ) ^ m' k')
    (hstar : (c + |(β : ℝ)| * (c * (6 * CBetaO β * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1))) *
      (1 + 2 / etaBetaO β) * (x + 1) < (2 : ℝ) ^ m k)
    (hstar' : (c + |(β : ℝ)| * (c * (6 * CBetaO β * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1))) *
      (1 + 2 / etaBetaO β) * (x + 1) < (2 : ℝ) ^ m k') :
    ((min (m k - m' k) (m k' - m' k') : ℕ) : ℝ) ≤
      2 + Real.logb 2 (Real.logb 3 (6 * CBetaO β) +
        (ChainDio.Delta t : ℝ) * Real.logb 3 (2 * D)) := by
  obtain ⟨hη0, hη1, -⟩ := etaBetaO_spec β hβ
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have h2D : (1 : ℝ) ≤ 2 * D := by linarith
  have hCb : 1 ≤ CBetaO β := by
    unfold CBetaO
    rw [le_div_iff₀ hη0]
    linarith [abs_nonneg (β : ℝ)]
  have hCbpos : 0 < CBetaO β := by linarith
  have hB : (3 / 2 + |(β : ℝ)| / 2) * (2 / etaBetaO β) ≤ CBetaO β := by
    unfold CBetaO
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hη0]
    linarith [abs_nonneg (β : ℝ)]
  have hlog : Real.logb 3 (6 * CBetaO β * (2 * (D : ℝ)) ^ ChainDio.Delta t) =
      Real.logb 3 (6 * CBetaO β) + (ChainDio.Delta t : ℝ) * Real.logb 3 (2 * D) :=
    logb_X hCbpos D (ChainDio.Delta t) (by omega)
  rw [← hlog]
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 6 * CBetaO β * (2 * (D : ℝ)) ^ ChainDio.Delta t := ⟨_, rfl⟩
  rw [← hXdef] at hbig hbig' hstar hstar' ⊢
  have hX0 : 0 ≤ X := by
    rw [hXdef]; exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  have hMM : 0 ≤ c * (X + 1) := mul_nonneg hc.le (by linarith)
  obtain ⟨hl, hu_⟩ := per_k hc hβ hu hMM hw.2 hstar
  obtain ⟨hl', hu'_⟩ := per_k hc hβ hu' hMM hw'.2 hstar'
  obtain ⟨hlt, hgap⟩ := dio_gap hD ha hb0 hb hch hk1 hkk hk't hw.1 hw'.1
  have hS1 : (1 : ℝ) ≤ 2 ^ (m k' - m k) := one_le_pow₀ (by norm_num)
  have hSG : (2 : ℝ) ^ (m k' - m k) ≤ 6 * (2 * (D : ℝ)) ^ ChainDio.Delta t := by
    refine hgap.trans ?_
    have := pow_le_pow_right₀ h2D (by omega : k' - k ≤ ChainDio.Delta t)
    linarith
  have hG0 : (1 : ℝ) ≤ 6 * (2 * (D : ℝ)) ^ ChainDio.Delta t := by
    have := one_le_pow₀ (n := ChainDio.Delta t) h2D
    linarith
  have hP' : (2 : ℝ) ^ m k' = 2 ^ (m k' - m k) * 2 ^ m k := by
    rw [← pow_add]; congr 1; omega
  have hA : (0 : ℝ) < |(α : ℝ)| := abs_pos.mpr (by exact_mod_cast hα)
  have hB0 : (0 : ℝ) ≤ 3 / 2 + |(β : ℝ)| / 2 := by linarith [abs_nonneg (β : ℝ)]
  obtain ⟨hr1, hr2⟩ := ratio_aux hA hη0 hB0 hB hCb hG0 hS1 hSG (by positivity) hP'
    (by positivity) (by positivity) hl hu_ hl' hu'_
  have hCG : CBetaO β * (6 * (2 * (D : ℝ)) ^ ChainDio.Delta t) = X := by rw [hXdef]; ring
  rw [hCG] at hr1 hr2
  have hne : m k ≠ m k' := by omega
  rcases le_total (n k) (n k') with hnn | hnn
  · have hn : n k' = n k + (n k' - n k) := by omega
    have hX3 : (3 : ℝ) ^ (n k' - n k) ≤ X := by
      have h3pos : (0 : ℝ) < 3 ^ n k := by positivity
      have : (3 : ℝ) ^ n k' = 3 ^ (n k' - n k) * 3 ^ n k := by
        rw [← pow_add]; congr 1; omega
      rw [this] at hr1
      exact le_of_mul_le_mul_right hr1 h3pos
    exact finish_pair hβ hX0 hu hu' hne hn hX3 hw.2 hw'.2 hbig hbig'
  · have hn : n k = n k' + (n k - n k') := by omega
    have hX3 : (3 : ℝ) ^ (n k - n k') ≤ X := by
      have h3pos : (0 : ℝ) < 3 ^ n k' := by positivity
      have : (3 : ℝ) ^ n k = 3 ^ (n k - n k') * 3 ^ n k' := by
        rw [← pow_add]; congr 1; omega
      rw [this] at hr2
      exact le_of_mul_le_mul_right hr2 h3pos
    rw [min_comm]
    exact finish_pair hβ hX0 hu' hu hne.symm hn hX3 hw'.2 hw.2 hbig' hbig

/-! ## Stage 4: lemma `F28a.chainDioInh_stmt` for each value of $u$ -/

/-- Stage 4: the indices with $u_k = v$ ($v \ge 1$) number at most $1 + \max(0, g(t; a2^v, c))$, by lemma `F28a.chainDioInh_stmt` with $a$ replaced by $a2^v$, $m_k$ by $m'_k$,
$\gamma = \alpha/(2^v - \beta)$ and $c' = c$. -/
theorem fiber_bound (hM : MatveevCor23Hyp) {D a : ℕ} {b c : ℝ} {α β : ℤ} (hD : 8 ≤ D)
    (ha : 1 ≤ a) (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2) (hc : 0 < c) (hβ : Odd β)
    {x t : ℕ} {y : ℕ → ℕ} (ht : 1 ≤ t) (hch : IsChain D x t y) (F : Finset ℕ)
    (hF : F ⊆ Finset.Icc 1 t) (m m' n : ℕ → ℕ) (v : ℕ) (hv : 1 ≤ v)
    (hw : ∀ k ∈ F, |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m k - β * (2 : ℝ) ^ m' k - α * (3 : ℝ) ^ n k| ≤ c * x)
    (hmv : ∀ k ∈ F, m k = m' k + v) (hbig : ∀ k ∈ F, c * x < (2 : ℝ) ^ m' k) :
    (F.card : ℝ) ≤ 1 + max 0 (gO D t ((a : ℝ) * (2 : ℝ) ^ v) c) := by
  rcases F.eq_empty_or_nonempty with hFe | ⟨k0, hk0⟩
  · rw [hFe, Finset.card_empty, Nat.cast_zero]
    have := le_max_left 0 (gO D t ((a : ℝ) * (2 : ℝ) ^ v) c)
    linarith
  · have hZi : (2 : ℤ) ^ v - β ≠ 0 := by
      intro h
      obtain ⟨r, hr⟩ := odd_two_pow_sub hβ hv
      rw [h] at hr
      omega
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (2 : ℝ) ^ v - β := ⟨_, rfl⟩
    have hZ1 : 1 ≤ |Z| := by
      have h1 : (1 : ℤ) ≤ |(2 : ℤ) ^ v - β| := Int.one_le_abs hZi
      have h2 : ((1 : ℤ) : ℝ) ≤ ((|(2 : ℤ) ^ v - β| : ℤ) : ℝ) := by exact_mod_cast h1
      rw [hZ]; push_cast at h2; exact h2
    have hZ0 : Z ≠ 0 := by intro h; rw [h, abs_zero] at hZ1; linarith
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (α : ℝ) / Z := ⟨_, rfl⟩
    have key : ∀ k ∈ F, |(2 : ℝ) ^ m' k - γ * (3 : ℝ) ^ n k| ≤ c * x := by
      intro k hk
      have he := (hw k hk).2
      have hsplit : (2 : ℝ) ^ m k = 2 ^ m' k * 2 ^ v := by rw [hmv k hk, pow_add]
      have h1 : (2 : ℝ) ^ m' k - γ * (3 : ℝ) ^ n k =
          ((2 : ℝ) ^ m k - β * (2 : ℝ) ^ m' k - α * (3 : ℝ) ^ n k) / Z := by
        have hαZ : (α : ℝ) / Z * (3 : ℝ) ^ n k * Z = α * (3 : ℝ) ^ n k := by
          field_simp
        rw [hγ, hsplit, eq_div_iff hZ0, sub_mul, hαZ, hZ]
        ring
      rw [h1, abs_div]
      exact (div_le_self (abs_nonneg _) hZ1).trans he
    have hγpos : 0 < γ := by
      have h1 := (abs_le.mp (key k0 hk0)).2
      have h2 := hbig k0 hk0
      have h3 : 0 < γ * (3 : ℝ) ^ n k0 := by linarith
      exact pos_of_mul_pos_left h3 (by positivity)
    have ha' : 1 ≤ a * 2 ^ v := by
      have := Nat.one_le_pow v 2 (by norm_num)
      nlinarith
    have hres := (chainDioInh_thm hM D (a * 2 ^ v) b γ c hD ha' hb0 hb hγpos hc x t y ht hch F m' n
      hF (fun k hk => ⟨?_, key k hk⟩)).2
    · push_cast at hres
      exact hres
    · have e : ((a * 2 ^ v : ℕ) : ℝ) * (2 : ℝ) ^ m' k = a * (2 : ℝ) ^ m k := by
        rw [hmv k hk, pow_add]; push_cast; ring
      rw [e]
      exact (hw k hk).1

end U23C

/-- Stages 3 and 4: the number of elements of $\mathcal K_C$ ($u_k := m_k - m'_k \ge 1$, $2^{m'_k} > M_\Delta x$) is at most
$\lceil t/\Delta\rceil + \lfloor U^*_\Delta\rfloor^+(1 + \max(0, g(t; a2^{\lfloor U^*_\Delta\rfloor^+}, c)))$. `hstar` is ($**$) of stage 0. -/
theorem p23o_KC_count (hM : MatveevCor23Hyp) {D a : ℕ} {b c : ℝ} {α β : ℤ} (hD : 8 ≤ D) (ha : 1 ≤ a)
    (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2) (hc : 0 < c) (hα : α ≠ 0) (hβ : Odd β)
    {x t : ℕ} {y : ℕ → ℕ} (ht : 1 ≤ t) (hch : IsChain D x t y) (Kc : Finset ℕ)
    (hK : Kc ⊆ Finset.Icc 1 t) (m m' n : ℕ → ℕ)
    (hwit : ∀ k ∈ Kc, |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m k - β * (2 : ℝ) ^ m' k - α * (3 : ℝ) ^ n k| ≤ c * x)
    (hu : ∀ k ∈ Kc, m' k < m k)
    (hbig : ∀ k ∈ Kc, c * (6 * CBetaO β * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1) * x < (2 : ℝ) ^ m' k)
    (hstar : ∀ k ∈ Kc, (c + |(β : ℝ)| * (c * (6 * CBetaO β * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1))) *
      (1 + 2 / etaBetaO β) * (x + 1) < (2 : ℝ) ^ m k) :
    (Kc.card : ℝ) ≤ (⌈(t : ℝ) / (ChainDio.Delta t : ℝ)⌉₊ : ℝ) +
      ((⌊2 + Real.logb 2 (Real.logb 3 (6 * CBetaO β) +
          (ChainDio.Delta t : ℝ) * Real.logb 3 (2 * D))⌋).toNat : ℝ) *
        (1 + max 0 (gO D t ((a : ℝ) * (2 : ℝ) ^
          (⌊2 + Real.logb 2 (Real.logb 3 (6 * CBetaO β) +
            (ChainDio.Delta t : ℝ) * Real.logb 3 (2 * D))⌋).toNat) c)) := by
  have hΔ1 : 1 ≤ ChainDio.Delta t := by
    unfold ChainDio.Delta
    exact Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast ht))
  obtain ⟨U, hU⟩ : ∃ U : ℝ,
      U = 2 + Real.logb 2 (Real.logb 3 (6 * CBetaO β) + (ChainDio.Delta t : ℝ) * Real.logb 3 (2 * D)) :=
    ⟨_, rfl⟩
  rw [← hU]
  obtain ⟨Up, hUp⟩ : ∃ Up : ℕ, Up = (⌊U⌋).toNat := ⟨_, rfl⟩
  rw [← hUp]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Kc) (fun k => Up < m k - m' k)
  -- first part of stage 4: the indices with $u_k > U^*_\Delta$ are at distance at least $\Delta$ apart.
  have hP : (Kc.filter (fun k => Up < m k - m' k)).card ≤ ⌈(t : ℝ) / (ChainDio.Delta t : ℝ)⌉₊ := by
    apply block_count t (ChainDio.Delta t) hΔ1
    · exact (Finset.filter_subset _ _).trans hK
    · intro k hk k' hk' hkk
      rw [Finset.mem_filter] at hk hk'
      by_contra hlt
      have hlt' : k' - k < ChainDio.Delta t := by omega
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (hK hk.1)).1
      have hk't : k' ≤ t := (Finset.mem_Icc.mp (hK hk'.1)).2
      have hmin := U23C.pair_min_le hD ha hb0 hb hc hα hβ hch m m' n hk1 hkk hk't hlt'
        (hwit k hk.1) (hwit k' hk'.1) (hu k hk.1) (hu k' hk'.1) (hbig k hk.1) (hbig k' hk'.1)
        (hstar k hk.1) (hstar k' hk'.1)
      rw [← hU] at hmin
      have hm1 : Up + 1 ≤ min (m k - m' k) (m k' - m' k') := Nat.succ_le_of_lt (lt_min hk.2 hk'.2)
      have hm2 : (Up : ℝ) + 1 ≤ ((min (m k - m' k) (m k' - m' k') : ℕ) : ℝ) := by
        exact_mod_cast hm1
      have hfl : U < (Up : ℝ) + 1 := by
        have h1 := Int.lt_floor_add_one U
        have h2 : (⌊U⌋ : ℝ) ≤ (Up : ℝ) := by
          rw [hUp]
          have := Int.self_le_toNat ⌊U⌋
          exact_mod_cast this
        linarith
      linarith
  -- second part of stage 4: the rest, by lemma `F28a.chainDioInh_stmt` for each value of $u$ ($1 \le u \le \lfloor U^*_\Delta\rfloor^+$).
  have hQ : ((Kc.filter (fun k => ¬ Up < m k - m' k)).card : ℝ) ≤
      (Up : ℝ) * (1 + max 0 (gO D t ((a : ℝ) * (2 : ℝ) ^ Up) c)) := by
    have hmaps : Set.MapsTo (fun k => m k - m' k)
        ((Kc.filter (fun k => ¬ Up < m k - m' k) : Finset ℕ) : Set ℕ)
        ((Finset.Icc 1 Up : Finset ℕ) : Set ℕ) := by
      intro k hk
      rw [Finset.mem_coe, Finset.mem_filter] at hk
      rw [Finset.mem_coe, Finset.mem_Icc]
      show 1 ≤ m k - m' k ∧ m k - m' k ≤ Up
      have := hu k hk.1
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    calc ∑ v ∈ Finset.Icc 1 Up,
          (({k ∈ Kc.filter (fun k => ¬ Up < m k - m' k) | m k - m' k = v}).card : ℝ)
        ≤ ∑ v ∈ Finset.Icc 1 Up, (1 + max 0 (gO D t ((a : ℝ) * (2 : ℝ) ^ Up) c)) := by
          apply Finset.sum_le_sum
          intro v hv
          have hv1 := Finset.mem_Icc.mp hv
          have hsub : {k ∈ Kc.filter (fun k => ¬ Up < m k - m' k) | m k - m' k = v} ⊆ Kc :=
            (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          have hF := U23C.fiber_bound hM hD ha hb0 hb hc hβ ht hch
            ({k ∈ Kc.filter (fun k => ¬ Up < m k - m' k) | m k - m' k = v}) (hsub.trans hK)
            m m' n v hv1.1 (fun k hk => hwit k (hsub hk))
            (fun k hk => by
              have h1 := (Finset.mem_filter.mp hk).2
              have h2 := hu k (hsub hk)
              omega)
            (fun k hk => by
              have h1 := hbig k (hsub hk)
              have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
              have hη0 := (etaBetaO_spec β hβ).1
              have hCb : 0 ≤ CBetaO β := by
                unfold CBetaO
                exact div_nonneg (by linarith [abs_nonneg (β : ℝ)]) hη0.le
              have hX0 : (0 : ℝ) ≤ 6 * CBetaO β * (2 * (D : ℝ)) ^ ChainDio.Delta t :=
                mul_nonneg (mul_nonneg (by norm_num) hCb) (pow_nonneg (by positivity) _)
              have h2 : c * x ≤ c * (6 * CBetaO β * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1) * x := by
                have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤
                  6 * CBetaO β * (2 * (D : ℝ)) ^ ChainDio.Delta t + 1) (mul_nonneg hc.le hx)
                linarith
              linarith)
          refine hF.trans ?_
          have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
          have hmono := gO_mono_thm D hD t t ((a : ℝ) * (2 : ℝ) ^ v) ((a : ℝ) * (2 : ℝ) ^ Up) c c
            le_rfl (mul_pos ha0 (by positivity))
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hv1.2) ha0.le) hc le_rfl
          have := max_le_max (le_refl (0 : ℝ)) hmono
          linarith
      _ = (Up : ℝ) * (1 + max 0 (gO D t ((a : ℝ) * (2 : ℝ) ^ Up) c)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          congr 1
  have hcard : (Kc.card : ℝ) = ((Kc.filter (fun k => Up < m k - m' k)).card : ℝ) +
      ((Kc.filter (fun k => ¬ Up < m k - m' k)).card : ℝ) := by
    rw [← hsplit]; push_cast; ring
  have hP' : ((Kc.filter (fun k => Up < m k - m' k)).card : ℝ) ≤
      (⌈(t : ℝ) / (ChainDio.Delta t : ℝ)⌉₊ : ℝ) := by exact_mod_cast hP
  rw [hcard]
  linarith

end Collatz.Buchi.R3.F28a
