/-
Implementation module `U_WAIT` (corollary `F3.q1wait` and its restatement; the arithmetic parts `wait_of_band` and `log_of_wait` are also used for `F8a.topband`).

-/
import CollatzProof.Buchi.R3.F3.U_BAND

set_option autoImplicit false

namespace Collatz.Buchi.R3.F3

open Collatz.Buchi Collatz.Buchi.R3.F22a

universe u

/-- **The general form of the arithmetic of the corollary**: if $M \ge 4$ and the band theorem holds with the constant $M^r$, then the conclusion of the
corollary holds for $n \ge \max(4M, 2\ell_k(B))$. Put $K := n - r_n - M^{r_n} + 1$ (the proof of the corollary in the written proof). -/
theorem wait_of_band {k : ℕ} {R : ℕ → ℕ → Prop} {B M : ℕ} (hM : 4 ≤ M)
    (hband : ∀ r K, 1 ≤ r → ell k B + 1 ≤ K → ∃ x, BandFail k R B K r (M ^ r) x) :
    ∀ n, max (4 * M) (2 * ell k B) ≤ n → WaitConc k R B M n := by
  intro n hn
  have hn1 : 4 * M ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 * ell k B ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hspec, hmax⟩ := rW_spec (M := M) (n := n) (by omega) (by omega)
  have hr1 : 1 ≤ rW M n := hmax 1 (by simpa using hn1)
  have hrM : rW M n < M ^ rW M n := Nat.lt_pow_self (by omega)
  obtain ⟨x, hf, hb⟩ := hband (rW M n) (n - rW M n - M ^ rW M n + 1) hr1 (by omega)
  have h0 := hb 0 (Nat.zero_le _)
  simp only [Function.iterate_zero, id] at h0
  exact ⟨x, by omega, by omega, by omega, hf⟩

/-- **The general form of the analysis of the restatement**: if $M \ge 4$ and $c < 1/\log M$, then the conclusion of the corollary gives the form
"$r \ge c\log n$ steps". By maximality of $r = r_n$, $n < 4M^{r+1}$, hence $r\log M > \log n - \log 4 - \log M$. If $n$ satisfies
$\log n \ge (\log 4 + \log M)/(1 - c\log M)$, then $c\log n \le r$. -/
theorem log_of_wait {k : ℕ} {R : ℕ → ℕ → Prop} {B M : ℕ} (hM : 4 ≤ M)
    (hw : ∀ n, max (4 * M) (2 * ell k B) ≤ n → WaitConc k R B M n) (c : ℝ) (hc : c < 1 / Real.log M) :
    ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∃ x r : ℕ, ell k x ≤ n ∧ n < 2 * ell k x ∧
      c * Real.log n ≤ r ∧ Fails R B x r := by
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hlam : 0 < Real.log M := Real.log_pos hM1
  have h1c : 0 < 1 - c * Real.log M := by
    have := (lt_div_iff₀ hlam).mp hc
    linarith
  set A0 : ℝ := (Real.log 4 + Real.log M) / (1 - c * Real.log M) with hA0
  refine ⟨max (max (4 * M) (2 * ell k B)) ⌈Real.exp A0⌉₊, fun n hn => ?_⟩
  have hnw : max (4 * M) (2 * ell k B) ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := by
    have := le_trans (le_max_left _ _) hnw
    omega
  obtain ⟨x, -, hl2, hl3, hf⟩ := hw n hnw
  refine ⟨x, rW M n, hl2, hl3, ?_, hf⟩
  -- $n < 4M^{r+1}$
  obtain ⟨-, hmax⟩ := rW_spec (M := M) (n := n) (by omega) hn4
  have hlt : n < 4 * M ^ (rW M n + 1) := by
    by_contra hc'
    push Not at hc'
    have := hmax _ hc'
    omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hltR : (n : ℝ) < 4 * (M : ℝ) ^ (rW M n + 1) := by exact_mod_cast hlt
  have hlog : Real.log n < Real.log 4 + (rW M n + 1 : ℕ) * Real.log M := by
    have h4 : (0 : ℝ) < 4 * (M : ℝ) ^ (rW M n + 1) := by positivity
    have := Real.log_lt_log hnpos hltR
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    exact this
  -- $\log n \ge A_0$
  have hexp : Real.exp A0 ≤ n := by
    have := le_trans (le_max_right _ _) hn
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  have hA : A0 ≤ Real.log n := by
    rw [← Real.log_exp A0]
    exact Real.log_le_log (Real.exp_pos _) hexp
  have hA' : Real.log 4 + Real.log M ≤ (1 - c * Real.log M) * Real.log n := by
    rw [hA0, div_le_iff₀ h1c] at hA
    linarith
  push_cast at hlog
  -- $c\log n \cdot \log M \le r \log M$
  have key : c * Real.log n * Real.log M ≤ (rW M n : ℝ) * Real.log M := by nlinarith
  exact le_of_mul_le_mul_right key hlam

theorem card_pos_of_dfa {α σ : Type*} [Fintype σ] (A : DFA α σ) : 1 ≤ Fintype.card σ :=
  Fintype.card_pos_iff.mpr ⟨A.start⟩

/-- **Corollary `F3.q1wait`**. -/
theorem q1wait : q1wait_stmt.{u} := by
  intro σ _ k hk R A hA ht hw B n hn
  have hN := card_pos_of_dfa A
  exact wait_of_band (by omega) (fun r K hr hK => q1band hk hA ht hw B r K hr hK) n
    (by rw [show 4 * (4 * Fintype.card σ) = 16 * Fintype.card σ by ring]; exact hn)

theorem q1wait0 : q1wait0_stmt.{u} := q1wait0_of_q1wait q1wait

theorem q1waitRec : q1waitRec_stmt.{u} := q1waitRec_of_q1wait0 q1wait0

/-- **Restatement of corollary `F3.q1wait`**. -/
theorem q1waitLog : q1waitLog_stmt.{u} := by
  intro σ _ k hk R A hA ht hw c hc B
  have hN := card_pos_of_dfa A
  refine log_of_wait (M := 4 * Fintype.card σ) (by omega) (fun n hn => ?_) c (by exact_mod_cast hc)
  exact wait_of_band (by omega) (fun r K hr hK => q1band hk hA ht hw B r K hr hK) n hn

end Collatz.Buchi.R3.F3
