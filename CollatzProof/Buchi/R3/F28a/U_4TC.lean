/-
Implementation of module `U_4TC` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: the classification of shapes and stages 3 and 4 of the proof of lemma `F28a.chain4T_stmt` in the written proof. The auxiliary lemmas are in the namespace
`Collatz.Buchi.R3.F28a.U4TC`.

Notation (for each $k \in \mathcal K_C$, with $n_1 \le n_2 \le n_3$, $n_1 < n_3$): $\ell_k = n_{1,k}$,
$N'_k = 1 + 3^{n_2 - n_1} + 3^{n_3 - n_1}$ (`Np`), the lowest digit $\tau_k$ (2 if $n_1 = n_2$, otherwise 1; `tau`),
the position $A_k$ of the next nonzero digit ($n_3 - n_1$ if $n_1 = n_2$, otherwise $n_2 - n_1$; `AA`),
$e_k = 2^{m_k} - 3^{n_1} - 3^{n_2} - 3^{n_3}$ (`ee`). Then $2^{m_k} = 3^{\ell_k}N'_k + e_k$.
Stage 3: for $k < k'$ in the same window (difference less than $\Delta$), $d := m_{k'} - m_k \ge 2$ (from $y_{k'} \ge D(y_k + 1)$ and `dio_scale`);
`p23_match` ($\alpha = 1$, $e_1 := -e_k$) gives $N'_{k'} = 2^dN'_k$, and `p4_exact` gives $3^{\min(A_k, A_{k'})} < 2^{d+1} \le 12(2D)^\Delta$.
Stage 4: the indices with $3^{A_k} \ge 12(2D)^\Delta$ are at distance at least $\Delta$ apart, so `block_count` gives at most $\lceil t/\Delta\rceil$ of them.
For the rest, for each value $A_k \in [1, \lfloor A^\sharp_\Delta\rfloor]$, the shapes $2 + 3^A$ and $1 + 2\cdot3^A$ use `F28a.chainDioInh_stmt` ($\gamma$ is that value,
$L = \ell$, $c' = c$), and the shape $1 + 3^A + 3^{A+B}$ uses `F28a.chain3T_stmt` ($\alpha = 1 + 3^A$, $\beta = 1$, $n = \ell$, $n' = n_3$).
Differences from the written proof: "split into intervals of length $\Delta$, at most one in each" in stage 4 is replaced by `block_count` (the number of indices at mutual distance at least $\Delta$)
(the same bound). "$A_k \ge A^\sharp_\Delta$" is written as "$3^{A_k} \ge 12(2D)^\Delta$" (equivalent).
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.F28a.U_DIO2A
import CollatzProof.Buchi.R3.F28a.U_DIO2B
import CollatzProof.Buchi.R3.F28a.U_3T
import CollatzProof.Buchi.R3.ChainDio.U_P23core
import CollatzProof.Buchi.R3.TransCh.U_Tools
import CollatzProof.Buchi.R3.TransCh.U_ChainB

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a.U4TC

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh
open Collatz.Buchi.R3.F28a

/-- $N' = 1 + 3^{n_2 - n_1} + 3^{n_3 - n_1}$ ($N = 3^{n_1}N'$). -/
def Np (n1 n2 n3 : ℕ) : ℤ := 1 + 3 ^ (n2 - n1) + 3 ^ (n3 - n1)

/-- The lowest ternary digit $\tau$ of $N'$. -/
def tau (n1 n2 : ℕ) : ℤ := if n1 = n2 then 2 else 1

/-- The position $A$ of the next nonzero digit of $N'$. -/
def AA (n1 n2 n3 : ℕ) : ℕ := if n1 = n2 then n3 - n1 else n2 - n1

/-- $e = 2^m - 3^{n_1} - 3^{n_2} - 3^{n_3}$. -/
def ee (m n1 n2 n3 : ℕ) : ℤ := 2 ^ m - 3 ^ n1 - 3 ^ n2 - 3 ^ n3

theorem shape_eq {n1 n2 n3 : ℕ} (h12 : n1 ≤ n2) (h23 : n2 ≤ n3) :
    (3 : ℤ) ^ n1 + 3 ^ n2 + 3 ^ n3 = 3 ^ n1 * Np n1 n2 n3 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h12
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h23
  simp only [Np, Nat.add_sub_cancel_left, show n1 + p + q - n1 = p + q by omega]
  ring

/-- Arithmetic of the classification of shapes: $3 \nmid N'$, $\tau \in \{1, 2\}$, $A \ge 1$, $N' \equiv \tau \pmod{3^A}$. -/
theorem shape_facts {n1 n2 n3 : ℕ} (h12 : n1 ≤ n2) (h23 : n2 ≤ n3) (h13 : n1 < n3) :
    ¬ (3 : ℤ) ∣ Np n1 n2 n3 ∧ (tau n1 n2 = 1 ∨ tau n1 n2 = 2) ∧ 1 ≤ AA n1 n2 n3 ∧
      Np n1 n2 n3 ≡ tau n1 n2 [ZMOD 3 ^ AA n1 n2 n3] := by
  by_cases h : n1 = n2
  · subst h
    obtain ⟨A, rfl⟩ : ∃ A, n3 = n1 + (A + 1) := ⟨n3 - n1 - 1, by omega⟩
    simp only [Np, tau, AA, ↓reduceIte, Nat.sub_self, pow_zero, Nat.add_sub_cancel_left]
    refine ⟨?_, Or.inr (by norm_num), by omega, ?_⟩
    · rw [pow_succ]
      generalize (3 : ℤ) ^ A = Q
      omega
    · apply Int.ModEq.symm
      apply (Int.modEq_iff_dvd).mpr
      exact ⟨1, by ring⟩
  · have hlt : n1 < n2 := lt_of_le_of_ne h12 h
    obtain ⟨A, rfl⟩ : ∃ A, n2 = n1 + (A + 1) := ⟨n2 - n1 - 1, by omega⟩
    obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le h23
    simp only [Np, tau, AA, h, ↓reduceIte, Nat.add_sub_cancel_left,
      show n1 + (A + 1) + B - n1 = A + 1 + B by omega]
    refine ⟨?_, Or.inl (by norm_num), by omega, ?_⟩
    · have e : (1 : ℤ) + 3 ^ (A + 1) + 3 ^ (A + 1 + B) = 1 + 3 * (3 ^ A + 3 ^ A * 3 ^ B) := by ring
      rw [e]
      generalize (3 : ℤ) ^ A + 3 ^ A * 3 ^ B = Q
      omega
    · apply Int.ModEq.symm
      apply (Int.modEq_iff_dvd).mpr
      exact ⟨1 + 3 ^ B, by ring⟩

/-- The three shapes. -/
theorem shape_cases {n1 n2 n3 : ℕ} (h12 : n1 ≤ n2) (h23 : n2 ≤ n3) (h13 : n1 < n3) :
    Np n1 n2 n3 = 2 + 3 ^ AA n1 n2 n3 ∨ Np n1 n2 n3 = 1 + 2 * 3 ^ AA n1 n2 n3 ∨
      ∃ B : ℕ, 1 ≤ B ∧ Np n1 n2 n3 = 1 + 3 ^ AA n1 n2 n3 + 3 ^ (AA n1 n2 n3 + B) := by
  by_cases h : n1 = n2
  · subst h
    left
    simp only [Np, AA, ↓reduceIte, Nat.sub_self, pow_zero]
    ring
  · have hlt : n1 < n2 := lt_of_le_of_ne h12 h
    obtain ⟨A, rfl⟩ : ∃ A, n2 = n1 + A := ⟨n2 - n1, by omega⟩
    obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le h23
    simp only [Np, AA, h, ↓reduceIte, Nat.add_sub_cancel_left,
      show n1 + A + B - n1 = A + B by omega]
    rcases Nat.eq_zero_or_pos B with hB | hB
    · subst hB
      right; left
      simp only [Nat.add_zero]
      ring
    · right; right
      exact ⟨B, hB, rfl⟩

/-- The real identity for shape 1 ($n_1 = n_2$): $3^{n_1} + 3^{n_2} + 3^{n_3} = (2 + 3^A)3^{n_1}$. -/
theorem sum_eq_case1 {n1 n2 n3 : ℕ} (h : n1 = n2) (h23 : n2 ≤ n3) :
    (3 : ℝ) ^ n1 + (3 : ℝ) ^ n2 + (3 : ℝ) ^ n3 = (2 + (3 : ℝ) ^ AA n1 n2 n3) * (3 : ℝ) ^ n1 := by
  subst h
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h23
  simp only [AA, ↓reduceIte, Nat.add_sub_cancel_left]
  ring

/-- Shape 2 ($n_1 < n_2 = n_3$): $3^{n_1} + 3^{n_2} + 3^{n_3} = (1 + 2\cdot3^A)3^{n_1}$. -/
theorem sum_eq_case2 {n1 n2 n3 : ℕ} (h : n1 ≠ n2) (h12 : n1 ≤ n2) (h23 : n2 = n3) :
    (3 : ℝ) ^ n1 + (3 : ℝ) ^ n2 + (3 : ℝ) ^ n3 = (1 + 2 * (3 : ℝ) ^ AA n1 n2 n3) * (3 : ℝ) ^ n1 := by
  subst h23
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h12
  simp only [AA, h, ↓reduceIte, Nat.add_sub_cancel_left]
  ring

/-- Shape 3 ($n_1 < n_2$): $3^{n_1} + 3^{n_2} + 3^{n_3} = (1 + 3^A)3^{n_1} + 3^{n_3}$. -/
theorem sum_eq_case3 {n1 n2 n3 : ℕ} (h : n1 ≠ n2) (h12 : n1 ≤ n2) :
    (3 : ℝ) ^ n1 + (3 : ℝ) ^ n2 + (3 : ℝ) ^ n3 = (1 + (3 : ℝ) ^ AA n1 n2 n3) * (3 : ℝ) ^ n1 +
      (3 : ℝ) ^ n3 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h12
  simp only [AA, h, ↓reduceIte, Nat.add_sub_cancel_left]
  ring

/-- If $3^n \le X$, then $n \le \log_3X$. -/
theorem natCast_le_logb_of_three_pow_le {n : ℕ} {X : ℝ} (h : (3 : ℝ) ^ n ≤ X) :
    (n : ℝ) ≤ Real.logb 3 X := by
  have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (by positivity) h
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this

end Collatz.Buchi.R3.F28a.U4TC

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

/-- The classification of shapes: if $n_1 \le n_2 \le n_3$ and $n_1 < n_3$, then $N = 3^{n_1}N'$, $3 \nmid N'$, the lowest digit is $\tau \in \{1, 2\}$,
the position of the next nonzero digit is $A \ge 1$ with $N' \equiv \tau \pmod{3^A}$, and $N'$ has one of the three shapes. -/
theorem p4_shape (n1 n2 n3 : ℕ) (h12 : n1 ≤ n2) (h23 : n2 ≤ n3) (h13 : n1 < n3) :
    ∃ (N' τ : ℤ) (A : ℕ), (3 : ℤ) ^ n1 + 3 ^ n2 + 3 ^ n3 = 3 ^ n1 * N' ∧ ¬ (3 : ℤ) ∣ N' ∧
      (τ = 1 ∨ τ = 2) ∧ 1 ≤ A ∧ N' ≡ τ [ZMOD 3 ^ A] ∧
      (N' = 2 + 3 ^ A ∨ N' = 1 + 2 * 3 ^ A ∨ ∃ B : ℕ, 1 ≤ B ∧ N' = 1 + 3 ^ A + 3 ^ (A + B)) := by
  obtain ⟨h1, h2, h3, h4⟩ := U4TC.shape_facts h12 h23 h13
  exact ⟨U4TC.Np n1 n2 n3, U4TC.tau n1 n2, U4TC.AA n1 n2 n3, U4TC.shape_eq h12 h23, h1, h2, h3, h4,
    U4TC.shape_cases h12 h23 h13⟩

/-- The end of stage 3 of the proof of `F28a.chain4T_stmt`: if $N'_{k'} = 2^dN'_k$ and $d \ge 2$, then $3^{\min(A, A')} < 2^{d+1}$. -/
theorem p4_exact {τ τ' N N' : ℤ} {A A' d : ℕ} (hτ : τ = 1 ∨ τ = 2) (hτ' : τ' = 1 ∨ τ' = 2)
    (hN : N ≡ τ [ZMOD 3 ^ A]) (hN' : N' ≡ τ' [ZMOD 3 ^ A']) (hd : 2 ≤ d) (heq : N' = 2 ^ d * N) :
    (3 : ℤ) ^ min A A' < 2 ^ (d + 1) := by
  have h1 : N ≡ τ [ZMOD 3 ^ min A A'] := Int.ModEq.of_dvd (pow_dvd_pow 3 (min_le_left A A')) hN
  have h2 : N' ≡ τ' [ZMOD 3 ^ min A A'] := Int.ModEq.of_dvd (pow_dvd_pow 3 (min_le_right A A')) hN'
  rw [heq] at h2
  have h3 : 2 ^ d * τ ≡ τ' [ZMOD 3 ^ min A A'] := (h1.mul_left (2 ^ d)).symm.trans h2
  have h4 : (3 : ℤ) ^ min A A' ∣ 2 ^ d * τ - τ' := Int.ModEq.dvd h3.symm
  have hP : (4 : ℤ) ≤ 2 ^ d := by
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hpos : 0 < 2 ^ d * τ - τ' := by
    rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl <;> linarith
  have hle := Int.le_of_dvd hpos h4
  have hlt : 2 ^ d * τ - τ' < 2 ^ (d + 1) := by
    rw [pow_succ]
    rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl <;> linarith
  linarith

end Collatz.Buchi.R3.F28a

namespace Collatz.Buchi.R3.F28a.U4TC

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh
open Collatz.Buchi.R3.F28a

/-- Stage 3 (two indices in the same window): $3^{\min(A_k, A_{k'})} < 12(2D)^\Delta$. -/
theorem step3 {D a : ℕ} {b c : ℝ} (hD : 8 ≤ D) (ha : 1 ≤ a)
    (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2) (hc : 0 < c)
    {x t : ℕ} {y : ℕ → ℕ} (hch : IsChain D x t y) (m n1 n2 n3 : ℕ → ℕ)
    {k k' : ℕ} (hk1 : 1 ≤ k) (hkk : k < k') (hk't : k' ≤ t) (hgap : k' - k < Delta4 t)
    (hw1 : n1 k ≤ n2 k ∧ n2 k ≤ n3 k ∧ |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m k - (3 : ℝ) ^ n1 k - (3 : ℝ) ^ n2 k - (3 : ℝ) ^ n3 k| ≤ c * x)
    (hw2 : n1 k' ≤ n2 k' ∧ n2 k' ≤ n3 k' ∧ |(y k' : ℝ) - a * (2 : ℝ) ^ m k'| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m k' - (3 : ℝ) ^ n1 k' - (3 : ℝ) ^ n2 k' - (3 : ℝ) ^ n3 k'| ≤ c * x)
    (hne1 : n1 k < n3 k) (hne2 : n1 k' < n3 k')
    (hbig1 : c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1) * x < (3 : ℝ) ^ n1 k)
    (hbig2 : c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1) * x < (3 : ℝ) ^ n1 k') :
    (3 : ℝ) ^ min (AA (n1 k) (n2 k) (n3 k)) (AA (n1 k') (n2 k') (n3 k')) <
      12 * (2 * (D : ℝ)) ^ Delta4 t := by
  obtain ⟨h12, h23, hy1, he1⟩ := hw1
  obtain ⟨h12', h23', hy2, he2⟩ := hw2
  have hD8 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨hmlt, h2pow⟩ := dio_gap hD ha hb0 hb hch hk1 hkk hk't hy1 hy2
  set d := m k' - m k with hddef
  have hmk' : m k' = m k + d := by omega
  -- $d \ge 2$: $a2^{m_{k'}} \ge y_{k'}/2 \ge D(y_k + 1)/2 > 4y_k \ge (8/3)a2^{m_k}$.
  have hFD1 : FD D (y k) x := isChain_FD hch k hk1 (by omega)
  have hFD2 : FD D (y k') x := isChain_FD hch k' (by omega) hk't
  obtain ⟨-, hs1'⟩ := dio_scale hb0 hb hFD1 hy1
  obtain ⟨hs2, -⟩ := dio_scale hb0 hb hFD2 hy2
  have hlow := ChainDio.UDioA.isChain_lower_diff hch hkk hk't
  have hDk : D ≤ D ^ (k' - k) := Nat.le_self_pow (by omega) D
  have hlowR : (D : ℝ) * ((y k : ℝ) + 1) ≤ (y k' : ℝ) := by
    have : D * (y k + 1) ≤ y k' := (Nat.mul_le_mul_right _ hDk).trans hlow
    exact_mod_cast this
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hyk0 : (0 : ℝ) ≤ (y k : ℝ) := Nat.cast_nonneg _
  have h8 : 8 * ((y k : ℝ) + 1) ≤ (D : ℝ) * ((y k : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hD8 (by linarith)
  have hkey : (2 : ℝ) * (a * (2 : ℝ) ^ m k) < a * (2 : ℝ) ^ m k' := by linarith
  have hkey2 : (2 : ℝ) ^ (m k + 1) < (2 : ℝ) ^ m k' := by
    rw [pow_succ]
    by_contra hcon
    have hcon' := not_lt.mp hcon
    have := mul_le_mul_of_nonneg_left hcon' ha0.le
    linarith
  have hd2 : 2 ≤ d := by
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hkey2
    omega
  -- $2^d \le 6(2D)^\Delta$.
  have h2D : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have h2Δ : (2 : ℝ) ^ d ≤ 6 * (2 * (D : ℝ)) ^ Delta4 t :=
    h2pow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2D (by omega)) (by norm_num))
  -- comparing the errors: $\lvert 2^de_k - e_{k'}\rvert \le (2^d + 1)cx \le Mx < 3^{\min(\ell_k, \ell_{k'})}$.
  have hE1 : |((ee (m k) (n1 k) (n2 k) (n3 k) : ℤ) : ℝ)| ≤ c * x := by
    simp only [ee]; push_cast; exact he1
  have hE2 : |((ee (m k') (n1 k') (n2 k') (n3 k') : ℤ) : ℝ)| ≤ c * x := by
    simp only [ee]; push_cast; exact he2
  have h2d0 : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
  have hR0 : |(2 : ℝ) ^ d * (ee (m k) (n1 k) (n2 k) (n3 k) : ℝ) -
      (ee (m k') (n1 k') (n2 k') (n3 k') : ℝ)| ≤ c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1) * x := by
    calc |(2 : ℝ) ^ d * (ee (m k) (n1 k) (n2 k) (n3 k) : ℝ) - (ee (m k') (n1 k') (n2 k') (n3 k') : ℝ)|
        ≤ |(2 : ℝ) ^ d * (ee (m k) (n1 k) (n2 k) (n3 k) : ℝ)| +
            |(ee (m k') (n1 k') (n2 k') (n3 k') : ℝ)| := abs_sub _ _
      _ = (2 : ℝ) ^ d * |(ee (m k) (n1 k) (n2 k) (n3 k) : ℝ)| +
            |(ee (m k') (n1 k') (n2 k') (n3 k') : ℝ)| := by
          rw [abs_mul, abs_of_nonneg h2d0]
      _ ≤ (2 : ℝ) ^ d * (c * x) + c * x := by gcongr
      _ ≤ (6 * (2 * (D : ℝ)) ^ Delta4 t) * (c * x) + c * x := by
          have hcx : (0 : ℝ) ≤ c * x := by positivity
          gcongr
      _ = c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1) * x := by ring
  have hR : |(2 : ℝ) ^ d * (ee (m k) (n1 k) (n2 k) (n3 k) : ℝ) -
      (ee (m k') (n1 k') (n2 k') (n3 k') : ℝ)| < (3 : ℝ) ^ min (n1 k) (n1 k') := by
    rcases le_total (n1 k) (n1 k') with h | h
    · rw [min_eq_left h]; exact hR0.trans_lt hbig1
    · rw [min_eq_right h]; exact hR0.trans_lt hbig2
  have hZ0 : |(2 : ℤ) ^ d * ee (m k) (n1 k) (n2 k) (n3 k) - ee (m k') (n1 k') (n2 k') (n3 k')| <
      3 ^ min (n1 k) (n1 k') := by
    exact_mod_cast hR
  have hZ : |(2 : ℤ) ^ d * -ee (m k) (n1 k) (n2 k) (n3 k) - -ee (m k') (n1 k') (n2 k') (n3 k')| <
      3 ^ min (n1 k) (n1 k') := by
    rw [show (2 : ℤ) ^ d * -ee (m k) (n1 k) (n2 k) (n3 k) - -ee (m k') (n1 k') (n2 k') (n3 k') =
      -((2 : ℤ) ^ d * ee (m k) (n1 k) (n2 k) (n3 k) - ee (m k') (n1 k') (n2 k') (n3 k')) by ring,
      abs_neg]
    exact hZ0
  -- exact agreement: `p23_match` ($\alpha = 1$, $e_1 := -e_k$).
  have hdec1 : (1 : ℤ) * 2 ^ m k = 3 ^ n1 k * Np (n1 k) (n2 k) (n3 k) -
      -ee (m k) (n1 k) (n2 k) (n3 k) := by
    have := shape_eq h12 h23
    simp only [ee]
    linarith
  have hdec2 : (1 : ℤ) * 2 ^ (m k + d) = 3 ^ n1 k' * Np (n1 k') (n2 k') (n3 k') -
      -ee (m k') (n1 k') (n2 k') (n3 k') := by
    have := shape_eq h12' h23'
    rw [← hmk']
    simp only [ee]
    linarith
  obtain ⟨hF1, -, -, hF4⟩ := shape_facts h12 h23 hne1
  obtain ⟨hF1', -, -, hF4'⟩ := shape_facts h12' h23' hne2
  obtain ⟨-, -, hNN⟩ := ChainDio.p23_match hF1 hF1' hdec1 hdec2 hZ
  obtain ⟨-, hτ, -, -⟩ := shape_facts h12 h23 hne1
  obtain ⟨-, hτ', -, -⟩ := shape_facts h12' h23' hne2
  have hex := p4_exact hτ hτ' hF4 hF4' hd2 hNN
  have hexR : (3 : ℝ) ^ min (AA (n1 k) (n2 k) (n3 k)) (AA (n1 k') (n2 k') (n3 k')) <
      (2 : ℝ) ^ (d + 1) := by exact_mod_cast hex
  rw [pow_succ] at hexR
  linarith

end Collatz.Buchi.R3.F28a.U4TC

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

/-- Stages 3 and 4: the number of elements of $\mathcal K_C$ ($n_{1,k} < n_{3,k}$, $3^{n_{1,k}} > M_\Delta x$) is at most
$\lceil t/\Delta\rceil + \sum_{A=1}^{\lfloor A^\sharp_\Delta\rfloor}(2(1 + \max(0, g(t; a, c))) + \varphi_3(t; a, b, c, 1 + 3^A, 1))$. -/
theorem p4_KC_count (hM : MatveevCor23Hyp) {D a : ℕ} {b c : ℝ} (hD : 8 ≤ D) (ha : 1 ≤ a)
    (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2) (hc : 0 < c)
    {x t : ℕ} {y : ℕ → ℕ} (ht : 1 ≤ t) (hch : IsChain D x t y) (Kc : Finset ℕ)
    (hK : Kc ⊆ Finset.Icc 1 t) (m n1 n2 n3 : ℕ → ℕ)
    (hwit : ∀ k ∈ Kc, n1 k ≤ n2 k ∧ n2 k ≤ n3 k ∧ |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m k - (3 : ℝ) ^ n1 k - (3 : ℝ) ^ n2 k - (3 : ℝ) ^ n3 k| ≤ c * x)
    (hne : ∀ k ∈ Kc, n1 k < n3 k)
    (hbig : ∀ k ∈ Kc, c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1) * x < (3 : ℝ) ^ n1 k) :
    (Kc.card : ℝ) ≤ (⌈(t : ℝ) / (Delta4 t : ℝ)⌉₊ : ℝ) +
      ∑ A ∈ Finset.Icc 1 ⌊Real.logb 3 (12 * (2 * (D : ℝ)) ^ Delta4 t)⌋₊,
        (2 * (1 + max 0 (gO D t a c)) + phi3o D a c (1 + 3 ^ A) 1 t) := by
  classical
  have hΔ1 : 1 ≤ Delta4 t := by
    unfold Delta4
    have h0 : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr (by exact_mod_cast ht)
    exact Nat.ceil_pos.mpr (Real.sqrt_pos.mpr h0)
  -- stage 4: the indices with $3^{A_k} \ge 12(2D)^\Delta$, and the rest.
  set P := Kc.filter (fun k => 12 * (2 * (D : ℝ)) ^ Delta4 t ≤ (3 : ℝ) ^ U4TC.AA (n1 k) (n2 k) (n3 k))
    with hPdef
  set Q := Kc.filter
    (fun k => ¬ 12 * (2 * (D : ℝ)) ^ Delta4 t ≤ (3 : ℝ) ^ U4TC.AA (n1 k) (n2 k) (n3 k)) with hQdef
  have hsplit : P.card + Q.card = Kc.card := Finset.card_filter_add_card_filter_not _
  have hPK : P ⊆ Kc := Finset.filter_subset _ _
  have hQK : Q ⊆ Kc := Finset.filter_subset _ _
  have hPcard : P.card ≤ ⌈(t : ℝ) / (Delta4 t : ℝ)⌉₊ := by
    refine block_count t (Delta4 t) hΔ1 P (hPK.trans hK) ?_
    intro k hk k' hk' hkk
    by_contra hlt
    have hlt' : k' - k < Delta4 t := not_le.mp hlt
    have hkK := hPK hk
    have hk'K := hPK hk'
    have hk1 := (Finset.mem_Icc.mp (hK hkK)).1
    have hk't := (Finset.mem_Icc.mp (hK hk'K)).2
    have h3 := U4TC.step3 hD ha hb0 hb hc hch m n1 n2 n3 hk1 hkk hk't hlt' (hwit k hkK)
      (hwit k' hk'K) (hne k hkK) (hne k' hk'K) (hbig k hkK) (hbig k' hk'K)
    have hgk := (Finset.mem_filter.mp hk).2
    have hgk' := (Finset.mem_filter.mp hk').2
    rcases le_total (U4TC.AA (n1 k) (n2 k) (n3 k)) (U4TC.AA (n1 k') (n2 k') (n3 k')) with h | h
    · rw [min_eq_left h] at h3; linarith
    · rw [min_eq_right h] at h3; linarith
  -- the rest: for each value of $A_k$.
  set F := ⌊Real.logb 3 (12 * (2 * (D : ℝ)) ^ Delta4 t)⌋₊ with hFdef
  set QB : ℕ → Finset ℕ := fun B => Q.filter (fun k => U4TC.AA (n1 k) (n2 k) (n3 k) = B) with hQBdef
  have hQcov : Q ⊆ (Finset.Icc 1 F).biUnion QB := by
    intro k hkQ
    rw [Finset.mem_biUnion]
    refine ⟨U4TC.AA (n1 k) (n2 k) (n3 k), ?_, Finset.mem_filter.mpr ⟨hkQ, rfl⟩⟩
    have hkK := hQK hkQ
    have hlt := not_le.mp (Finset.mem_filter.mp hkQ).2
    obtain ⟨h12, h23, -, -⟩ := hwit k hkK
    obtain ⟨-, -, hA1, -⟩ := U4TC.shape_facts h12 h23 (hne k hkK)
    rw [Finset.mem_Icc]
    exact ⟨hA1, Nat.le_floor (U4TC.natCast_le_logb_of_three_pow_le hlt.le)⟩
  have hQcard : Q.card ≤ ∑ B ∈ Finset.Icc 1 F, (QB B).card :=
    (Finset.card_le_card hQcov).trans Finset.card_biUnion_le
  -- the three shapes for each $A$.
  have hfib : ∀ B ∈ Finset.Icc 1 F,
      ((QB B).card : ℝ) ≤ 2 * (1 + max 0 (gO D t a c)) + phi3o D a c (1 + 3 ^ B) 1 t := by
    intro B hB
    have hB1 : 1 ≤ B := (Finset.mem_Icc.mp hB).1
    set Q1 := (QB B).filter (fun k => n1 k = n2 k) with hQ1def
    set Q2 := (QB B).filter (fun k => n1 k ≠ n2 k ∧ n2 k = n3 k) with hQ2def
    set Q3 := (QB B).filter (fun k => n1 k ≠ n2 k ∧ n2 k ≠ n3 k) with hQ3def
    have hQBK : QB B ⊆ Kc := (Finset.filter_subset _ _).trans hQK
    have hcov : QB B ⊆ Q1 ∪ Q2 ∪ Q3 := by
      intro k hk
      simp only [hQ1def, hQ2def, hQ3def, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : n1 k = n2 k
      · exact Or.inl (Or.inl ⟨hk, h1⟩)
      · by_cases h2 : n2 k = n3 k
        · exact Or.inl (Or.inr ⟨hk, h1, h2⟩)
        · exact Or.inr ⟨hk, h1, h2⟩
    have hc3 : (QB B).card ≤ Q1.card + Q2.card + Q3.card :=
      (Finset.card_le_card hcov).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hmem : ∀ {S : Finset ℕ}, S ⊆ QB B → ∀ k ∈ S, k ∈ Kc ∧ U4TC.AA (n1 k) (n2 k) (n3 k) = B :=
      fun {S} hS k hk => ⟨hQBK (hS hk), (Finset.mem_filter.mp (hS hk)).2⟩
    have hQ1s : Q1 ⊆ QB B := Finset.filter_subset _ _
    have hQ2s : Q2 ⊆ QB B := Finset.filter_subset _ _
    have hQ3s : Q3 ⊆ QB B := Finset.filter_subset _ _
    -- shape $2 + 3^A$: `F28a.chainDioInh_stmt` ($\gamma = 2 + 3^B$).
    have h1c : (Q1.card : ℝ) ≤ 1 + max 0 (gO D t a c) := by
      have hw : ∀ k ∈ Q1, |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
          |(2 : ℝ) ^ m k - (2 + (3 : ℝ) ^ B) * (3 : ℝ) ^ n1 k| ≤ c * x := by
        intro k hk
        obtain ⟨hkK, hkB⟩ := hmem hQ1s k hk
        have hk12 : n1 k = n2 k := (Finset.mem_filter.mp hk).2
        obtain ⟨-, h23, hy, he⟩ := hwit k hkK
        refine ⟨hy, ?_⟩
        have e := U4TC.sum_eq_case1 hk12 h23
        rw [hkB] at e
        have e2 : (2 : ℝ) ^ m k - (2 + (3 : ℝ) ^ B) * (3 : ℝ) ^ n1 k =
            (2 : ℝ) ^ m k - (3 : ℝ) ^ n1 k - (3 : ℝ) ^ n2 k - (3 : ℝ) ^ n3 k := by linarith
        rw [e2]; exact he
      exact (chainDioInh_thm hM D a b (2 + (3 : ℝ) ^ B) c hD ha hb0 hb (by positivity) hc x t y ht
        hch Q1 m n1 ((hQ1s.trans hQBK).trans hK) hw).2
    -- shape $1 + 2\cdot3^A$: `F28a.chainDioInh_stmt` ($\gamma = 1 + 2\cdot3^B$).
    have h2c : (Q2.card : ℝ) ≤ 1 + max 0 (gO D t a c) := by
      have hw : ∀ k ∈ Q2, |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
          |(2 : ℝ) ^ m k - (1 + 2 * (3 : ℝ) ^ B) * (3 : ℝ) ^ n1 k| ≤ c * x := by
        intro k hk
        obtain ⟨hkK, hkB⟩ := hmem hQ2s k hk
        obtain ⟨hk12, hk23⟩ := (Finset.mem_filter.mp hk).2
        obtain ⟨h12, -, hy, he⟩ := hwit k hkK
        refine ⟨hy, ?_⟩
        have e := U4TC.sum_eq_case2 hk12 h12 hk23
        rw [hkB] at e
        have e2 : (2 : ℝ) ^ m k - (1 + 2 * (3 : ℝ) ^ B) * (3 : ℝ) ^ n1 k =
            (2 : ℝ) ^ m k - (3 : ℝ) ^ n1 k - (3 : ℝ) ^ n2 k - (3 : ℝ) ^ n3 k := by linarith
        rw [e2]; exact he
      exact (chainDioInh_thm hM D a b (1 + 2 * (3 : ℝ) ^ B) c hD ha hb0 hb (by positivity) hc x t y
        ht hch Q2 m n1 ((hQ2s.trans hQBK).trans hK) hw).2
    -- shape $1 + 3^A + 3^{A+B'}$: `F28a.chain3T_stmt` ($\alpha = 1 + 3^B$, $\beta = 1$).
    have h3c : (Q3.card : ℝ) ≤ phi3o D a c (1 + 3 ^ B) 1 t := by
      let H3' : ℕ → ℕ → Prop := fun yy xx => ∃ mm nn nn' : ℕ,
        |(yy : ℝ) - a * (2 : ℝ) ^ mm| ≤ b * (xx + 1) ∧
          |(2 : ℝ) ^ mm - (((1 + 3 ^ B : ℤ)) : ℝ) * (3 : ℝ) ^ nn - ((1 : ℤ) : ℝ) * (3 : ℝ) ^ nn'| ≤
            c * xx
      have hP3 : CondP3 D a b c (1 + 3 ^ B) 1 H3' := fun yy xx h _ => h
      have hα : ¬ (3 : ℤ) ∣ 1 + 3 ^ B := by
        obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
        rw [pow_succ]
        generalize (3 : ℤ) ^ B' = R
        omega
      have hβ : ¬ (3 : ℤ) ∣ 1 := by norm_num
      have hsp := chain3T_thm hM D a b c (1 + 3 ^ B) 1 hD ha hb0 hb hc hα hβ H3' hP3
      refine hsp.2.2 x t y ht hch Q3 ((hQ3s.trans hQBK).trans hK) ?_
      intro k hk
      obtain ⟨hkK, hkB⟩ := hmem hQ3s k hk
      obtain ⟨hk12, -⟩ := (Finset.mem_filter.mp hk).2
      obtain ⟨h12, -, hy, he⟩ := hwit k hkK
      refine ⟨m k, n1 k, n3 k, hy, ?_⟩
      have e := U4TC.sum_eq_case3 (n3 := n3 k) hk12 h12
      rw [hkB] at e
      have e2 : (2 : ℝ) ^ m k - (((1 + 3 ^ B : ℤ)) : ℝ) * (3 : ℝ) ^ n1 k - ((1 : ℤ) : ℝ) * (3 : ℝ) ^ n3 k =
          (2 : ℝ) ^ m k - (3 : ℝ) ^ n1 k - (3 : ℝ) ^ n2 k - (3 : ℝ) ^ n3 k := by
        push_cast
        linarith
      rw [e2]; exact he
    have hc3R : ((QB B).card : ℝ) ≤ (Q1.card : ℝ) + Q2.card + Q3.card := by exact_mod_cast hc3
    linarith
  have hPR : (P.card : ℝ) ≤ (⌈(t : ℝ) / (Delta4 t : ℝ)⌉₊ : ℝ) := by exact_mod_cast hPcard
  have hQR : (Q.card : ℝ) ≤ ∑ B ∈ Finset.Icc 1 F, ((QB B).card : ℝ) := by exact_mod_cast hQcard
  have hQR2 : ∑ B ∈ Finset.Icc 1 F, ((QB B).card : ℝ) ≤
      ∑ B ∈ Finset.Icc 1 F, (2 * (1 + max 0 (gO D t a c)) + phi3o D a c (1 + 3 ^ B) 1 t) :=
    Finset.sum_le_sum hfib
  rw [← hsplit, Nat.cast_add]
  linarith

end Collatz.Buchi.R3.F28a
