/-
Implementation of module `U_Exc` of the base theorem `TransCh.transCh`.
Upstream it imports the modules `U_ChainA` and `U_ChainB`.
Written proof: the "case split on $k_1$" in the proof of theorem `TransCh.transCh`, and
the case where the chain stops midway.
Upstream lemmas used: `chain_exists_or_stop`, `isChain_le_len`, `isChain_upper` (ChainA), `isChain_orbit` (ChainB).
Differences from the written proof: the written proof bounds the points during waiting by $D(2D)^k(x+1) \le E(2D)^{B+1}(x+1)$ with $E := \max(1, E_1, \dots)$;
here $E = 0$ is also allowed, so the points during waiting are bounded by the hypothesis `hC2` ($(2D)^{B+1} \le C$). The written proof's $k_1$ (the least index) is
not used; the cases are split by an arbitrary index $k$ given by `hlen` (before $k$ is waiting, from $k$ on is the orbit of a good point).
-/
import CollatzProof.Buchi.R3.TransCh.Statements
import CollatzProof.Buchi.R3.TransCh.U_ChainA
import CollatzProof.Buchi.R3.TransCh.U_ChainB

set_option autoImplicit false

namespace Collatz.Buchi.R3.TransCh.UExc

open Collatz.Buchi

/-- If $J(0) = 0$, every $i < J(k)$ lies in an interval $[J(m), J(m+1))$ for some $m < k$ (monotonicity is not needed). -/
theorem exists_seg (J : ℕ → ℕ) (hJ0 : J 0 = 0) :
    ∀ k i, i < J k → ∃ m, m < k ∧ J m ≤ i ∧ i < J (m + 1) := by
  intro k
  induction k with
  | zero => intro i hi; rw [hJ0] at hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    by_cases hk : i < J k
    · obtain ⟨m, hm, h1, h2⟩ := ih i hk
      exact ⟨m, by omega, h1, h2⟩
    · exact ⟨k, by omega, by omega, hi⟩

/-- The size of chain points: $y_m + 1 \le (2D)^m(x+1)$ (`isChain_upper` with $k = 0$). -/
theorem chain_pt_le {D x t : ℕ} {y : ℕ → ℕ} (hD : 1 ≤ D) (hy : IsChain D x t y) {m : ℕ}
    (hm : m ≤ t) : y m + 1 ≤ (2 * D) ^ m * (x + 1) := by
  have h := isChain_upper hD hy 0 m (Nat.zero_le _) hm
  rw [hy.1, Nat.sub_zero] at h
  exact h

/-- Points during waiting: $D(y_m + 1) \le (2D)^{m+1}(x+1)$. -/
theorem wait_le {D x t : ℕ} {y : ℕ → ℕ} (hD : 1 ≤ D) (hy : IsChain D x t y) {m : ℕ}
    (hm : m ≤ t) : D * (y m + 1) ≤ (2 * D) ^ (m + 1) * (x + 1) := by
  have hup := chain_pt_le hD hy hm
  calc D * (y m + 1) ≤ D * ((2 * D) ^ m * (x + 1)) := Nat.mul_le_mul_left _ hup
    _ ≤ (2 * D) * ((2 * D) ^ m * (x + 1)) := Nat.mul_le_mul_right _ (by omega)
    _ = (2 * D) ^ (m + 1) * (x + 1) := by ring

/-- If $m \le B + 1$, then $(2D)^m(x+1) \le C(x+1)$ (hypothesis $(2D)^{B+1} \le C$). -/
theorem pow_le_C {D x B C m : ℕ} (hD : 1 ≤ D) (hC2 : (2 * D) ^ (B + 1) ≤ C) (hm : m ≤ B + 1) :
    (2 * D) ^ m * (x + 1) ≤ C * (x + 1) :=
  Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega) hm).trans hC2)

/-- For a chain of length $t \le B+1$, the points before reaching $y_t$ (times $i < J_t$) are at most $C(x+1)$. -/
theorem before_le {D x B C t : ℕ} {y : ℕ → ℕ} (hD : 1 ≤ D) (hC2 : (2 * D) ^ (B + 1) ≤ C)
    (ht : t ≤ B + 1) (hy : IsChain D x t y) (J : ℕ → ℕ) (hJ0 : J 0 = 0)
    (hJw : ∀ k, k < t → ∀ i, J k ≤ i → i < J (k + 1) → T^[i] x < D * (y k + 1)) :
    ∀ i, i < J t → T^[i] x ≤ C * (x + 1) := by
  intro i hi
  obtain ⟨m, hm, h1, h2⟩ := exists_seg J hJ0 t i hi
  have hw := hJw m hm i h1 h2
  have h3 := wait_le hD hy (le_of_lt hm)
  have h4 := pow_le_C (x := x) hD hC2 (show m + 1 ≤ B + 1 by omega)
  omega

/-- The points at times $i \ge J_k$ are points of the orbit of $y_k$. -/
theorem iter_split {x i j : ℕ} (h : j ≤ i) : T^[i] x = T^[i - j] (T^[j] x) := by
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]

end Collatz.Buchi.R3.TransCh.UExc

namespace Collatz.Buchi.R3.TransCh

open Collatz.Buchi

/-- The estimate for one $x$ in the proof of theorem `TransCh.transCh` of the paper (`Gd` abstracts "lies in a good relation").
`hGd`: a chain point with index $1 \le k \le B+1$ satisfying `Gd` has orbit bounded by $E(y_k+1)+K$.
`hlen`: if the chain is defined up to $B+1$ points, one of them satisfies `Gd`. -/
theorem exc_of_chain {D : ℕ} (hD : 1 ≤ D) (x B E K C : ℕ)
    (hC : E * (2 * D) ^ (B + 1) + K ≤ C) (hC2 : (2 * D) ^ (B + 1) ≤ C) (Gd : ℕ → Prop)
    (hGd : ∀ (k : ℕ) (y : ℕ → ℕ), 1 ≤ k → k ≤ B + 1 → IsChain D x k y → Gd (y k) →
      ∀ n, T^[n] (y k) ≤ E * (y k + 1) + K)
    (hlen : ∀ y : ℕ → ℕ, IsChain D x (B + 1) y → ∃ k, 1 ≤ k ∧ k ≤ B + 1 ∧ Gd (y k)) :
    Y2U.Exc C x := by
  intro i
  rcases chain_exists_or_stop D x (B + 1) with ⟨y, hy⟩ | ⟨L, hL, y, hy, hstop⟩
  · -- The chain is defined up to $B+1$ points: before the good point $y_k$ is waiting, after it is the orbit of the good point
    obtain ⟨k, hk1, hk2, hGk⟩ := hlen y hy
    have hyk := isChain_le_len hy hk2
    obtain ⟨J, hJ0, -, hJy, hJw⟩ := isChain_orbit hD hyk
    by_cases hi : i < J k
    · exact UExc.before_le hD hC2 hk2 hyk J hJ0 hJw i hi
    · have heq : T^[i] x = T^[i - J k] (y k) := by
        rw [hJy k le_rfl]; exact UExc.iter_split (by omega)
      have hb := hGd k y hk1 hk2 hyk hGk (i - J k)
      have hup := UExc.chain_pt_le hD hyk (le_refl k)
      have h1 : E * (y k + 1) ≤ E * (2 * D) ^ (B + 1) * (x + 1) := by
        calc E * (y k + 1) ≤ E * ((2 * D) ^ k * (x + 1)) := Nat.mul_le_mul_left _ hup
          _ ≤ E * ((2 * D) ^ (B + 1) * (x + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk2))
          _ = E * (2 * D) ^ (B + 1) * (x + 1) := by ring
      have h2 : K ≤ K * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : (E * (2 * D) ^ (B + 1) + K) * (x + 1) ≤ C * (x + 1) := Nat.mul_le_mul_right _ hC
      have h4 : (E * (2 * D) ^ (B + 1) + K) * (x + 1) =
          E * (2 * D) ^ (B + 1) * (x + 1) + K * (x + 1) := by ring
      rw [heq]
      omega
  · -- The chain stops at $L < B+1$ points: before $y_L$ is waiting, after it is the orbit of $y_L$, below $D(y_L+1)$
    obtain ⟨J, hJ0, -, hJy, hJw⟩ := isChain_orbit hD hy
    by_cases hi : i < J L
    · exact UExc.before_le hD hC2 (by omega) hy J hJ0 hJw i hi
    · have heq : T^[i] x = T^[i - J L] (y L) := by
        rw [hJy L le_rfl]; exact UExc.iter_split (by omega)
      have hs := hstop (i - J L)
      have h3 := UExc.wait_le hD hy (le_refl L)
      have h4 := UExc.pow_le_C (x := x) hD hC2 (show L + 1 ≤ B + 1 by omega)
      rw [heq]
      omega

end Collatz.Buchi.R3.TransCh
