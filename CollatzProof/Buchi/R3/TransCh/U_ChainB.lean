/-
Implementation of module `U_ChainB` of the base theorem `TransCh.transCh`.
Written proof: the times $J_k$ ($J_0 = 0$, $J_{k+1} = J_k + j_0(y_k)$) and
Lemma CH. The only hypotheses are transitivity and descent at every step ($T(n) \prec n$ for $n > 2$); well-foundedness is not used. $D \ge 3$.
Proof of the chain lemma: $y_k = T^{J_k}(x)$, $J_k \ge k \ge 1$. If an intermediate point $T^i(x)$ ($i < J_k$) were at most 2, then, since $\{0, 1, 2\}$ is
closed under $T$ ($T(0) = 0$, $T(1) = 2$, $T(2) = 1$), $y_k \le 2$, contradicting $y_k \ge D^k(x+1) \ge 3$. Hence
all intermediate points are greater than 2, and $y_k \prec x$ by `AutoWF.rel_iter_chain` (transitivity and descent at every step).
It imports the upstream module `U_ChainA`.
-/
import CollatzProof.Buchi.R3.TransCh.Statements
import CollatzProof.Buchi.R3.TransCh.U_ChainA

set_option autoImplicit false

namespace Collatz.Buchi.R3.TransCh

open Collatz.Buchi

namespace UChainB

/-- $\{0, 1, 2\}$ is closed under $T$. -/
theorem T_le_two {z : ℕ} (hz : z ≤ 2) : T z ≤ 2 := by
  interval_cases z <;> decide

/-- $\{0, 1, 2\}$ is closed under iterates of $T$. -/
theorem T_iter_le_two (s : ℕ) : ∀ z, z ≤ 2 → T^[s] z ≤ 2 := by
  induction s with
  | zero => intro z hz; simpa using hz
  | succ s ih =>
    intro z hz
    rw [Function.iterate_succ_apply]
    exact ih (T z) (T_le_two hz)

end UChainB

open UChainB

theorem isChain_orbit {D x t : ℕ} {y : ℕ → ℕ} (hD : 1 ≤ D) (h : IsChain D x t y) :
    ∃ J : ℕ → ℕ, J 0 = 0 ∧ (∀ k, k < t → J k < J (k + 1)) ∧ (∀ k, k ≤ t → y k = T^[J k] x) ∧
      ∀ k, k < t → ∀ i, J k ≤ i → i < J (k + 1) → T^[i] x < D * (y k + 1) := by
  -- The number of steps $j_0(y_k)$ for each $k < t$ (`firstLong_pos`). For $k \ge t$ fill with 0.
  have hj : ∀ k, ∃ j, k < t →
      (1 ≤ j ∧ y (k + 1) = T^[j] (y k) ∧ ∀ i, i < j → T^[i] (y k) < D * (y k + 1)) := by
    intro k
    by_cases hk : k < t
    · obtain ⟨j, h1, h2, h3⟩ := firstLong_pos hD (h.2 k hk)
      exact ⟨j, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun hk' => absurd hk' hk⟩
  choose j hjs using hj
  -- $J_k := \sum_{m < k} j_m$
  let J : ℕ → ℕ := fun k => ∑ m ∈ Finset.range k, j m
  have hJ0 : J 0 = 0 := by simp [J]
  have hJs : ∀ k, J (k + 1) = J k + j k := fun k => Finset.sum_range_succ _ _
  have hyJ : ∀ k, k ≤ t → y k = T^[J k] x := by
    intro k
    induction k with
    | zero => intro _; rw [hJ0, h.1]; rfl
    | succ k ih =>
      intro hk
      rw [hJs, (hjs k (by omega)).2.1, ih (by omega), Nat.add_comm (J k) (j k),
        Function.iterate_add_apply]
  refine ⟨J, hJ0, fun k hk => ?_, hyJ, fun k hk i hi1 hi2 => ?_⟩
  · rw [hJs]
    have := (hjs k hk).1
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi1
    rw [hJs] at hi2
    rw [Nat.add_comm (J k) d, Function.iterate_add_apply, ← hyJ k (by omega)]
    exact (hjs k hk).2.2 d (by omega)

/-- The chain lemma of the written proof: all points of the chain lie in $\downarrow x$ (only transitivity and descent at every step; well-foundedness is not used). -/
theorem isChain_rel {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z)
    (hdesc : ∀ n, 2 < n → R (T n) n) {D x t : ℕ} {y : ℕ → ℕ} (hD : 3 ≤ D) (h : IsChain D x t y) :
    ∀ k, 1 ≤ k → k ≤ t → R (y k) x := by
  intro k hk1 hkt
  obtain ⟨J, hJ0, hJmono, hyJ, -⟩ := isChain_orbit (by omega) h
  -- $J_m \ge m$ ($m \le t$)
  have hJge : ∀ m, m ≤ t → m ≤ J m := by
    intro m
    induction m with
    | zero => intro _; omega
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hJmono m (by omega)
      omega
  have hJk : 1 ≤ J k := le_trans hk1 (hJge k hkt)
  -- $y_k \ge D^k(x+1) \ge D \ge 3$
  have hyk : 3 ≤ y k := by
    have h1 := isChain_lower h k hk1 hkt
    have h2 : D ≤ D ^ k := Nat.le_self_pow (by omega) D
    have h3 : D ^ k ≤ D ^ k * (x + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos x)
    omega
  -- All intermediate points are greater than 2
  have hgt : ∀ i, i < J k → 2 < T^[i] x := by
    intro i hi
    by_contra hle
    have hle' : T^[i] x ≤ 2 := by omega
    have h1 := T_iter_le_two (J k - i) (T^[i] x) hle'
    rw [← Function.iterate_add_apply, show J k - i + i = J k by omega, ← hyJ k hkt] at h1
    omega
  rw [hyJ k hkt]
  exact AutoWF.rel_iter_chain htrans hdesc x (J k) hgt (J k) hJk le_rfl

end Collatz.Buchi.R3.TransCh
