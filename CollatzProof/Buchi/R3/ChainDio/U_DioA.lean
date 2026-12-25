/-
Implementation of module `U_DioA` of the base `TransCh.transCh` and the mirror lemmas (`ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P`).
Written proof: (i) and (iii) of the proof of Lemma `ChainDio.chainDioInhP`.
(i) is $b(x+1) \le (D/2)(x+1) \le y_k/2$. (iii) uses the two ratios of (i), the chain lower bound $D^{k'-k}(y_k+1) \le y_{k'}$ (shifting
the chain to start at $k$, `isChain_lower`) and the upper bound `isChain_upper`, over the reals. $3^{n'-n} \le 3y_{k'}/y_k \le 6(2D)^{k'-k}$
($y_k \ge 1$); $n < n'$ holds since $n' \le n$ would give $y_{k'} \le 3y_k < 8(y_k+1) \le D(y_k+1) \le y_{k'}$, a contradiction.
-/
import CollatzProof.Buchi.R3.ChainDio.Statements
import CollatzProof.Buchi.R3.TransCh.U_ChainA

set_option autoImplicit false

namespace Collatz.Buchi.R3.ChainDio

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

namespace UDioA

/-- A chain shifted to start at index `k` is again a chain (of length `t - k`). -/
theorem isChain_shift {D x t : ℕ} {y : ℕ → ℕ} (hc : IsChain D x t y) (k : ℕ) :
    IsChain D (y k) (t - k) (fun i => y (k + i)) := by
  refine ⟨by simp, fun i hi => ?_⟩
  have h := hc.2 (k + i) (by omega)
  simpa [Nat.add_assoc] using h

/-- The difference form of the chain lower bound: for $k \le k' \le t$, $D^{k'-k}(y_k+1) \le y_{k'}$. -/
theorem isChain_lower_diff {D x t : ℕ} {y : ℕ → ℕ} (hc : IsChain D x t y) {k k' : ℕ}
    (hkk : k < k') (hk' : k' ≤ t) : D ^ (k' - k) * (y k + 1) ≤ y k' := by
  have h := isChain_lower (isChain_shift hc k) (k' - k) (by omega) (by omega)
  have e : k + (k' - k) = k' := by omega
  simpa [e] using h

end UDioA

open UDioA

/-- Part (i) of the proof of Lemma `ChainDio.chainDioInhP`. -/
theorem dioP_scale {D a : ℕ} {b : ℝ} {x yk n : ℕ} (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2)
    (hy : D * (x + 1) ≤ yk) (h : |(yk : ℝ) - a * (3 : ℝ) ^ n| ≤ b * (x + 1)) :
    (yk : ℝ) / 2 ≤ a * (3 : ℝ) ^ n ∧ (a : ℝ) * (3 : ℝ) ^ n ≤ 3 * yk / 2 := by
  -- `hb0` is not needed ($b \le D/2$ and $x + 1 \ge 0$ suffice). To keep the hypothesis name in the signature, the next line only refers to it
  have _hb0' := hb0
  have hyR : (D : ℝ) * ((x : ℝ) + 1) ≤ (yk : ℝ) := by exact_mod_cast hy
  have hx1 : (0 : ℝ) ≤ (x : ℝ) + 1 := by positivity
  have hbx : b * ((x : ℝ) + 1) ≤ (yk : ℝ) / 2 := by
    have := mul_le_mul_of_nonneg_right hb hx1
    linarith
  have h' := abs_le.mp h
  constructor
  · linarith [h'.2]
  · linarith [h'.1]

/-- Part (iii) of the proof of Lemma `ChainDio.chainDioInhP`. -/
theorem dioP_gap {D a : ℕ} {b : ℝ} {x t : ℕ} {y : ℕ → ℕ} (hD : 8 ≤ D) (ha : 1 ≤ a) (hb0 : 0 ≤ b)
    (hb : b ≤ (D : ℝ) / 2) (hc : IsChain D x t y) {k k' : ℕ} (hk : 1 ≤ k) (hkk : k < k')
    (hk' : k' ≤ t) {n n' : ℕ} (h1 : |(y k : ℝ) - a * (3 : ℝ) ^ n| ≤ b * (x + 1))
    (h2 : |(y k' : ℝ) - a * (3 : ℝ) ^ n'| ≤ b * (x + 1)) :
    n < n' ∧ (3 : ℝ) ^ (n' - n) ≤ 6 * (2 * (D : ℝ)) ^ (k' - k) := by
  have hD1 : 1 ≤ D := by omega
  -- (i) at the two indices
  have hFk : D * (x + 1) ≤ y k := isChain_FD hc k hk (by omega)
  have hFk' : D * (x + 1) ≤ y k' := isChain_FD hc k' (by omega) hk'
  obtain ⟨s1, s2⟩ := dioP_scale hb0 hb hFk h1
  obtain ⟨s1', s2'⟩ := dioP_scale hb0 hb hFk' h2
  -- The chain lower and upper bounds
  have hlow : D ^ (k' - k) * (y k + 1) ≤ y k' := isChain_lower_diff hc hkk hk'
  have hDle : D ≤ D ^ (k' - k) := Nat.le_self_pow (by omega) D
  have hlow' : D * (y k + 1) ≤ y k' :=
    le_trans (Nat.mul_le_mul_right _ hDle) hlow
  have hup : y k' + 1 ≤ (2 * D) ^ (k' - k) * (y k + 1) := isChain_upper hD1 hc k k' hkk.le hk'
  have hyk1 : 1 ≤ y k := by
    have : D * (x + 1) ≥ 8 := by nlinarith
    omega
  have hlowR : (8 : ℝ) * ((y k : ℝ) + 1) ≤ (y k' : ℝ) := by
    have : 8 * (y k + 1) ≤ y k' := le_trans (Nat.mul_le_mul_right _ hD) hlow'
    exact_mod_cast this
  have hupR : (y k' : ℝ) + 1 ≤ (2 * (D : ℝ)) ^ (k' - k) * ((y k : ℝ) + 1) := by
    exact_mod_cast hup
  have hyk1R : (1 : ℝ) ≤ (y k : ℝ) := by exact_mod_cast hyk1
  have haR : (0 : ℝ) ≤ (a : ℝ) := by positivity
  -- n < n'
  have hnn : n < n' := by
    by_contra hcon
    have hle : n' ≤ n := by omega
    have hp : (3 : ℝ) ^ n' ≤ (3 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hle
    have : (a : ℝ) * (3 : ℝ) ^ n' ≤ (a : ℝ) * (3 : ℝ) ^ n := mul_le_mul_of_nonneg_left hp haR
    linarith
  refine ⟨hnn, ?_⟩
  -- 3^(n'-n) * (a 3^n) = a 3^n'
  have hsplit : (3 : ℝ) ^ (n' - n) * ((a : ℝ) * (3 : ℝ) ^ n) = (a : ℝ) * (3 : ℝ) ^ n' := by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hnn.le]
  have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ (n' - n) := by positivity
  have hP : (0 : ℝ) ≤ (2 * (D : ℝ)) ^ (k' - k) := by positivity
  -- 3^(n'-n) * y_k ≤ 3 y_{k'}
  have hA : (3 : ℝ) ^ (n' - n) * ((y k : ℝ) / 2) ≤ 3 * (y k' : ℝ) / 2 := by
    have := mul_le_mul_of_nonneg_left s1 h3pos
    rw [hsplit] at this
    linarith
  -- 3 y_{k'} < 3 (y_{k'} + 1) ≤ 3 (2D)^m (y_k + 1) ≤ 6 (2D)^m y_k
  have hB : (3 : ℝ) ^ (n' - n) * (y k : ℝ) ≤ (6 * (2 * (D : ℝ)) ^ (k' - k)) * (y k : ℝ) := by
    have hm : (2 * (D : ℝ)) ^ (k' - k) * ((y k : ℝ) + 1) ≤
        (2 * (D : ℝ)) ^ (k' - k) * (2 * (y k : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hP
    nlinarith
  exact le_of_mul_le_mul_right hB (by linarith)

end Collatz.Buchi.R3.ChainDio
