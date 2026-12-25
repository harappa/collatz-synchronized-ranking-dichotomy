/-
The module `U_ORB` of `R3/Z50` (part of the proof of `Z50.claimA_stmt` and `Z50.claimB_stmt`).
It builds on the modules imported below.
-/
import CollatzProof.Buchi.R3.Z50.Statements
import CollatzProof.Buchi.R3.Z50.Defs
import CollatzProof.Buchi.TopShort
import CollatzProof.Buchi.AutoWFWindow
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z50

open Collatz.Buchi
open Filter Topology

/-- If the tuples of counts are $\kappa q + O(1)$, their normalizations converge to $\mathrm{normalize}(q)$ ($\sum q > 0$). -/
theorem tendsto_nrm {ι : Type} [Fintype ι] (q : ι → ℝ) (hq : 0 < ∑ u, q u) (c : ℕ → ι → ℝ) (K : ℝ)
    (hc : ∀ᶠ κ in atTop, ∀ u, |c κ u - (κ : ℝ) * q u| ≤ K) :
    Tendsto (fun κ => nrm (c κ)) atTop (𝓝 (nrm q)) := by
  set d : ℕ → ι → ℝ := fun κ u => c κ u / (κ : ℝ) with hd
  have hdq : Tendsto d atTop (𝓝 q) := by
    rw [tendsto_pi_nhds]
    intro u
    have hK : Tendsto (fun κ : ℕ => K / (κ : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hK
    filter_upwards [hc, eventually_gt_atTop 0] with κ hκ hκ0
    have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ0
    rw [Real.norm_eq_abs, hd]
    simp only
    rw [show c κ u / (κ : ℝ) - q u = (c κ u - κ * q u) / κ by field_simp, abs_div, abs_of_pos hκ']
    exact div_le_div_of_nonneg_right (hκ u) hκ'.le
  have hsum : Tendsto (fun κ => ∑ v, d κ v) atTop (𝓝 (∑ v, q v)) :=
    tendsto_finsetSum _ fun v _ => (continuous_apply v).continuousAt.tendsto.comp hdq
  have hlim : Tendsto (fun κ => nrm (d κ)) atTop (𝓝 (nrm q)) := by
    rw [tendsto_pi_nhds]
    intro u
    exact ((continuous_apply u).continuousAt.tendsto.comp hdq).div hsum hq.ne'
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with κ hκ0
  have hκ' : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ0.ne'
  funext u
  simp only [nrm, hd]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hκ']

/-- Limits and continuity: if sequences approaching $p$, $q$ from inside $S$ satisfy $\Psi(Q_\kappa) < \Psi(P_\kappa)$ eventually, then $\Psi(q) \le \Psi(p)$.
$p, q \in S$ is not needed (`ContinuousWithinAt` looks only at the approach from inside $S$). -/
theorem le_of_tendsto_lt {E : Type} [TopologicalSpace E] (Ψ : E → ℝ) (S : Set E) (p q : E)
    (hp : ContinuousWithinAt Ψ S p) (hq : ContinuousWithinAt Ψ S q) (P Q : ℕ → E)
    (hP : Tendsto P atTop (𝓝 p)) (hQ : Tendsto Q atTop (𝓝 q))
    (hPS : ∀ᶠ κ in atTop, P κ ∈ S) (hQS : ∀ᶠ κ in atTop, Q κ ∈ S)
    (hlt : ∀ᶠ κ in atTop, Ψ (Q κ) < Ψ (P κ)) : Ψ q ≤ Ψ p := by
  have hP' : Tendsto P atTop (𝓝[S] p) := tendsto_nhdsWithin_iff.2 ⟨hP, hPS⟩
  have hQ' : Tendsto Q atTop (𝓝[S] q) := tendsto_nhdsWithin_iff.2 ⟨hQ, hQS⟩
  have h1 : Tendsto (fun κ => Ψ (P κ)) atTop (𝓝 (Ψ p)) := hp.tendsto.comp hP'
  have h2 : Tendsto (fun κ => Ψ (Q κ)) atTop (𝓝 (Ψ q)) := hq.tendsto.comp hQ'
  exact le_of_tendsto_of_tendsto h2 h1 (hlt.mono fun _ h => h.le)

/-- **The chain of waits**: if `T^[0] z, …, T^[J] z` are all above `N0` and $J \ge r$, then
there is a time $\tau \ge 1$ in $(J - r, J]$ with $V(T^\tau z) < V(z)$. From the existing `AutoWFWindowAux.chainW`
(`R y x := V y < V x`, `B := N0`). -/
theorem chain_hit (V : ℕ → ℝ) (r N0 : ℕ) (hr : 1 ≤ r)
    (hdesc : ∀ n, N0 < n → ∃ s, 1 ≤ s ∧ s ≤ r ∧ V (T^[s] n) < V n) (z J : ℕ) (hJ : r ≤ J)
    (hpts : ∀ m, m ≤ J → N0 < T^[m] z) :
    ∃ τ, 1 ≤ τ ∧ τ ≤ J ∧ J < τ + r ∧ V (T^[τ] z) < V z := by
  obtain ⟨s, hsJ, hJs, hg⟩ := Collatz.Buchi.AutoWFWindowAux.chainW (R := fun y x => V y < V x) (B := N0)
    (fun _ _ _ h1 h2 => lt_trans h1 h2) hr
    (fun x hx => hdesc x (by simpa using hx 0 (Nat.zero_le _))) z J hpts
  have hs : 1 ≤ s := by omega
  rcases hg with h0 | hR
  · omega
  · exact ⟨s, hs, hsJ, hJs, hR⟩

/-- $T^j(2^C m) = 2^{C-j} m$ ($j \le C$; from `TopShort.T_iter_two_pow_mul`). -/
theorem T_iter_two_pow_mul_le (C j m : ℕ) (hj : j ≤ C) : T^[j] (2 ^ C * m) = 2 ^ (C - j) * m := by
  have h : 2 ^ C * m = 2 ^ j * (2 ^ (C - j) * m) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
  rw [h, TopShort.T_iter_two_pow_mul]

/-- $3n + 1 = 2^{2t+1}(3\cdot 2^c - 1)$ ($n = \mathrm{bin}^{-1}(1^{c+1}(01)^t)$). -/
theorem three_altN_add_one (c t : ℕ) : 3 * altN (c + 1) t + 1 = 2 ^ (2 * t + 1) * (3 * 2 ^ c - 1) := by
  induction t with
  | zero =>
    simp only [altN, pow_succ]
    have : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega
  | succ t ih =>
    simp only [altN]
    have h1 : 3 * (4 * altN (c + 1) t + 1) + 1 = 4 * (3 * altN (c + 1) t + 1) := by ring
    rw [h1, ih, show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, pow_add]
    ring

/-- The halving steps after one odd step ($1 \le m \le 2t + 1$). -/
theorem T_iter_altN_up (c t m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ 2 * t + 1) :
    T^[m] (altN (c + 1) t) = 2 ^ (2 * t + 1 - m) * (3 * 2 ^ c - 1) := by
  have hodd : altN (c + 1) t % 2 = 1 := by
    cases t with
    | zero =>
      simp only [altN, pow_succ]
      have : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      omega
    | succ t => simp only [altN]; omega
  have hT : T (altN (c + 1) t) = 2 ^ (2 * t) * (3 * 2 ^ c - 1) := by
    unfold T
    rw [if_neg (by omega), three_altN_add_one, pow_succ, mul_comm (2 ^ (2 * t)) 2, mul_assoc,
      Nat.mul_div_cancel_left _ (by norm_num)]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Function.iterate_succ_apply, hT, T_iter_two_pow_mul_le _ _ _ (by omega)]
  congr 2
  omega

/-- $T^{2t+\iota}(n) = 3^\iota 2^{c+1-\iota} - 1$ ($1 \le \iota \le c + 1$). -/
theorem T_iter_altN_tail (c t ι : ℕ) (hι1 : 1 ≤ ι) (hι : ι ≤ c + 1) :
    T^[2 * t + ι] (altN (c + 1) t) = 3 ^ ι * 2 ^ (c + 1 - ι) - 1 := by
  obtain ⟨ι', rfl⟩ : ∃ ι', ι = ι' + 1 := ⟨ι - 1, by omega⟩
  rw [show 2 * t + (ι' + 1) = ι' + (2 * t + 1) by ring, Function.iterate_add_apply,
    T_iter_altN_up c t (2 * t + 1) (by omega) le_rfl, Nat.sub_self, pow_zero, one_mul,
    mul_comm 3 (2 ^ c), AutoWF.T_iter_mersenne_mul c 3 (by norm_num) ι' (by omega),
    show c + 1 - (ι' + 1) = c - ι' by omega, pow_succ]
  congr 1
  ring

/-- The points of the chain are at least $2^{c+1} - 1$. -/
theorem T_iter_altN_lb (c t m : ℕ) (hm : m ≤ 2 * t + c + 1) : 2 ^ (c + 1) - 1 ≤ T^[m] (altN (c + 1) t) := by
  have hge : ∀ B, 2 ^ (c + 1) - 1 ≤ altN (c + 1) B := by
    intro B
    induction B with
    | zero => simp [altN]
    | succ B ih => simp only [altN]; omega
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simpa using hge t
  · by_cases hm2 : m ≤ 2 * t
    · rw [T_iter_altN_up c t m hpos (by omega)]
      have h1 : 1 ≤ 2 ^ (2 * t + 1 - m) := Nat.one_le_two_pow
      have h2 : 3 * 2 ^ c - 1 ≤ 2 ^ (2 * t + 1 - m) * (3 * 2 ^ c - 1) := Nat.le_mul_of_pos_left _ h1
      rw [pow_succ]
      omega
    · obtain ⟨ι, rfl⟩ : ∃ ι, m = 2 * t + ι := ⟨m - 2 * t, by omega⟩
      rw [T_iter_altN_tail c t ι (by omega) (by omega)]
      have h1 : 2 ^ ι ≤ 3 ^ ι := Nat.pow_le_pow_left (by norm_num) _
      have h2 : 2 ^ (c + 1) = 2 ^ ι * 2 ^ (c + 1 - ι) := by
        rw [← pow_add]; congr 1; omega
      have h3 : 2 ^ ι * 2 ^ (c + 1 - ι) ≤ 3 ^ ι * 2 ^ (c + 1 - ι) := Nat.mul_le_mul_right _ h1
      omega

/-- $2^{A - 1} \le \mathrm{altN}(A, B)$. -/
theorem two_pow_le_altN (A B : ℕ) (hA : 1 ≤ A) : 2 ^ (A - 1) ≤ altN A B := by
  induction B with
  | zero =>
    simp only [altN]
    obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
    rw [pow_succ, Nat.add_sub_cancel]
    have : 1 ≤ 2 ^ A' := Nat.one_le_two_pow
    omega
  | succ B ih => simp only [altN]; omega

/-- $T^s(2^a - 1)$ is odd ($s < a$). -/
theorem odd_T_iter_mersenne (a s : ℕ) (hs : s < a) : T^[s] (2 ^ a - 1) % 2 = 1 := by
  rw [T_iter_mersenne a s hs.le]
  obtain ⟨k, hk⟩ : ∃ k, a - s = k + 1 := ⟨a - s - 1, by omega⟩
  rw [hk, pow_succ]
  have h1 : 3 ^ s * (2 ^ k * 2) = 2 * (3 ^ s * 2 ^ k) := by ring
  have h2 : 1 ≤ 3 ^ s * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [h1]
  omega

/-- The form passed to `wd_shift_ones`, `cnt_tail_ones`. -/
theorem T_iter_mersenne' (a s : ℕ) (hs : s ≤ a) :
    T^[s] (2 ^ a - 1) = (3 ^ s - 1) * 2 ^ (a - s) + (2 ^ (a - s) - 1) := by
  rw [T_iter_mersenne a s hs]
  have hA : 1 ≤ 3 ^ s := Nat.one_le_pow _ _ (by norm_num)
  have hP : 1 ≤ 2 ^ (a - s) := Nat.one_le_two_pow
  generalize 3 ^ s = A at hA ⊢
  generalize 2 ^ (a - s) = P at hP ⊢
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hA
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hP
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  ring_nf
  omega

end Collatz.Buchi.R3.Z50
