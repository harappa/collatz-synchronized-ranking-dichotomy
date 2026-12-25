import CollatzProof.Buchi.R3.Paper2

/-!
# `J9`, item 2: for base $k = 2$ of `H5.opt*` (b), the upper bound with coefficient 5 for every $n$

The form of `H5.optB_stmt` for $k = 2$ is $F_<(n) \le 5((2/2)^n + 1)\binom n{k_n} = 10\binom n{k_n}$ ($n \ge 200$).
The factor 2 in the coefficient 10 comes from `count_resid` (the number of elements of one residue class modulo $2^n$ in $[k^{n-1}, k^n)$ is $\le (k/2)^n + 1$).
In base 2 the interval $[2^{n-1}, 2^n)$ has length $2^{n-1} < 2^n$, so each residue class has at most one element and the `+1` is not needed.
The estimate `tail_le` of the binomial tail does not use $n \ge 200$ in its proof (it goes through for $n \ge 1$).

* `opt2_five`: for every $B$ and every $n$, $F^{(2)}_<(n) \le 5\binom n{k_n}$.
* `opt2_nine_half`: for every $B$ and $n$, $2F^{(2)}_<(n) \le 9\binom n{k_n}$ (the form keeping the constant of the same proof).

The lemmas fixing the coefficient: (i) a failure point has at least $k_n - 1$ odd steps (`failLt_sig`; from $T^n z \ge z$, $2^n \le 3^{S+1}$); (ii)
the bijection between parity words and residues modulo $2^n$ (`resid_weight_card`), and at most one element per residue class in base 2;
(iii) the tail $\sum_{j \ge k_n - 1}\binom nj \le \binom n{k_n - 1} + \tfrac52\binom n{k_n}$ (ratio $\binom n{j+1}/\binom nj \le 3/5$,
`ratio`, from $3^5 < 2^8$) and $\binom n{k_n-1} \le 2\binom n{k_n}$ (from $3(k_n - 1) < 2n$). Together $9/2$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.J9

open Collatz.Buchi Collatz.Buchi.R3.H5 Collatz.Buchi.R3.H5.U6

/-- The tail estimate (the same proof as `H5.tail_le`, with the hypothesis `1 ≤ n` and the conclusion in the form with constant `9/2`). -/
lemma tail_nine_half (n : ℕ) (hn1 : 1 ≤ n) :
    2 * ∑ j ∈ Finset.Icc (kn n - 1) n, n.choose j ≤ 9 * n.choose (kn n) := by
  have hkn := kn_pos hn1
  have hup := kn_upper hn1
  set kk := kn n with hkk
  have hkn_le : kk ≤ n := by omega
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have hd : n + 1 - (kk - 1) = (n + 1 - kk) + 1 := by omega
  rw [hd, Finset.sum_range_succ']
  have e : ∑ i ∈ Finset.range (n + 1 - kk), n.choose (kk - 1 + (i + 1)) =
      ∑ i ∈ Finset.range (n + 1 - kk), n.choose (kk + i) := by
    apply Finset.sum_congr rfl; intro i _; congr 1; omega
  rw [e]
  have hg := geom hn1 (n + 1 - kk) kk le_rfl
  have hprev : n.choose (kk - 1) ≤ 2 * n.choose kk := by
    have e2 := Nat.choose_succ_right_eq n (kk - 1)
    rw [Nat.sub_add_cancel hkn] at e2
    have hpos : 0 < n - (kk - 1) := by omega
    have : n.choose (kk - 1) * (n - (kk - 1)) ≤ 2 * n.choose kk * (n - (kk - 1)) := by
      rw [← e2]
      calc n.choose kk * kk ≤ n.choose kk * (2 * (n - (kk - 1))) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * n.choose kk * (n - (kk - 1)) := by ring
    exact Nat.le_of_mul_le_mul_right this hpos
  simp only [add_zero]
  omega

/-- The intermediate inequality for base 2 ($n \ge 2$): at most one element per residue class. -/
lemma fail2_inter (B n : ℕ) (hn : 2 ≤ n) :
    FCount 2 B (· < ·) n ≤ ∑ j ∈ Finset.Icc (kn n - 1) n, n.choose j := by
  rw [FCount_eq_card]
  calc _ ≤ ((Finset.range (2 ^ n)).filter (fun r => kn n - 1 ≤ sig n r)).card := by
        apply Finset.card_le_card
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_Ico] at hz
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨hz.1.2, ?_⟩
        have := failLt_sig (k := 2) le_rfl hn hz.2
        omega
    _ ≤ _ := resid_weight_card n _

/-- The case $n \le 1$ (the interval is empty or `{1}`). -/
lemma fail2_small (B n : ℕ) (hn : n ≤ 1) : FCount 2 B (· < ·) n ≤ 1 := by
  rw [FCount_eq_card]
  calc _ ≤ (Finset.Ico (2 ^ (n - 1)) (2 ^ n)).card := by
        apply Finset.card_le_card; intro z hz; simp only [Finset.mem_filter] at hz; exact hz.1
    _ ≤ 1 := by
      interval_cases n <;> simp

lemma choose_kn_pos (n : ℕ) : 1 ≤ n.choose (kn n) := Nat.choose_pos (kn_le n)

/-- **Coefficient 9/2 in base 2**: for every $B$ and $n$, $2F^{(2)}_<(n) \le 9\binom n{k_n}$. -/
theorem opt2_nine_half : ∀ B n : ℕ, 2 * FCount 2 B (· < ·) n ≤ 9 * n.choose (kn n) := by
  intro B n
  rcases Nat.lt_or_ge n 2 with h | h
  · have := fail2_small B n (by omega)
    have := choose_kn_pos n
    omega
  · have h1 := fail2_inter B n h
    have h2 := tail_nine_half n (by omega)
    omega

/-- **Coefficient 5 in base 2** (the form claimed in the prior work): for every $B$ and $n$, $F^{(2)}_<(n) \le 5\binom n{k_n}$. -/
theorem opt2_five : ∀ B n : ℕ, FCount 2 B (· < ·) n ≤ 5 * n.choose (kn n) := by
  intro B n
  have := opt2_nine_half B n
  omega

/-- Comparison: the $k = 2$ form of `H5.optB` (coefficient 10, $n \ge 200$) follows from `opt2_five`. -/
example : ∀ B n : ℕ, 200 ≤ n → FCount 2 B (· < ·) n ≤ 5 * ((2 / 2) ^ n + 1) * n.choose (kn n) := by
  intro B n _
  have := opt2_five B n
  simp only [Nat.div_self (show 0 < 2 by norm_num), one_pow]
  omega

end Collatz.Buchi.R3.J9

#print axioms Collatz.Buchi.R3.J9.opt2_five
#print axioms Collatz.Buchi.R3.J9.opt2_nine_half
