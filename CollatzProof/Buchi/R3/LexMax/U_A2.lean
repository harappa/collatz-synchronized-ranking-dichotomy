/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_A2`.
`U_A2` imports the upstream modules `U_A1c`, `U_B1b`, `U_B2` and `U_B3`.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UA2`.

Written proof: the three steps of `LexMax.aff_lb2` (periodicity of the set of failures, the climb, Haar invariance).
* `aff_fail_periodic`: on each class $u$ modulo $2^{m+1}$, $T(n)$ is a linear function of $n$ ($n/2$ or $(3n+1)/2$), and $n \bmod 2^m$ and $T(n) \bmod 2^m$ are
  determined by $u$. The sign of $\Phi(n) - \Phi(T(n)) = An + C$ is eventually constant ($C$ if $A = 0$; $\tau$ if also $C = 0$). $\alpha > 0$ is not used.
* `aff_climb`: if there is no failure in $J$ steps, then $\Phi(T^Jx) \le \Phi(x)$. From $2^JT^Jx \ge 3^ax$ (`UA2.iter_lower`) and
  $\alpha_{c_0} \le \alpha_{c_J}e^B < \alpha_{c_J}3^a2^{-J}$ gives $\kappa x \le 2^J(\beta_{c_0} - \beta_{c_J})$, impossible for $\kappa > 0$ and large $x$.
* `aff_lb2_pos`: `EPrec_congr_pos` gives `EPrec R = EPrec (AffRel …)`, and $B = \log(N+2)$ comes from `aff_lb1_pos`. With $K = J + m + 1$,
  $\#\{\xi < 2^K \mid S_J(\xi) > B\} = 2^{m+1}\sum_a[\,\cdot\,]\binom Ja$ (`UA2.card_res_pred`, $i = 0$ of `UA2.fiber_count`); from
  the covering $\{S_J > B\} \subseteq \bigcup_{i<J}\{T^i\xi \bmod 2^{m+1} \in \mathcal F\}$ (`UA2.cover`) and each term being $\lvert\mathcal F\rvert2^J$
  (`card_T_iter_fiber`), $\Pr(S_J > B)/J \le \lvert\mathcal F\rvert/2^{m+1}$ (`UA2.tail_le`); the density is `hasDens_periodic`.
-/
import CollatzProof.Buchi.R3.LexMax.U_A1c
import CollatzProof.Buchi.R3.LexMax.U_B1b
import CollatzProof.Buchi.R3.LexMax.U_B2
import CollatzProof.Buchi.R3.LexMax.U_B3

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax.UA2

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## 1. Parts for periodicity -/

/-- The sign of a linear function is eventually constant. -/
theorem lin_eventually (a b : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (0 < a → 0 < a * n + b) ∧ (a < 0 → a * n + b < 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|b| / |a|)
  refine ⟨N, fun n hn => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_pos ha, div_lt_iff₀ ha] at hN
    have h1 : (N : ℝ) * a ≤ a * n := by nlinarith
    have h2 := neg_abs_le b
    linarith
  · have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < -a := by linarith
    rw [abs_of_neg ha, div_lt_iff₀ hpos] at hN
    have h1 : (N : ℝ) * -a ≤ -a * n := by nlinarith
    have h2 := le_abs_self b
    linarith

/-- On a class modulo $2^{m+1}$, $T$ is linear ($n/2$ or $(3n+1)/2$). -/
theorem T_affine_class (m u : ℕ) : ∃ p q : ℝ, ∀ n, n % 2 ^ (m + 1) = u →
    ((Collatz.Buchi.T n : ℕ) : ℝ) = p * n + q := by
  have hdvd : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (by omega)
  by_cases h : u % 2 = 0
  · refine ⟨1 / 2, 0, fun n hn => ?_⟩
    have hpar : n % 2 = 0 := by rw [← Nat.mod_mod_of_dvd n hdvd, hn, h]
    have h2 : 2 * Collatz.Buchi.T n = n := by
      unfold Collatz.Buchi.T
      split_ifs
      omega
    have h2' : (2 : ℝ) * (Collatz.Buchi.T n : ℝ) = n := by exact_mod_cast h2
    linarith
  · refine ⟨3 / 2, 1 / 2, fun n hn => ?_⟩
    have hpar : n % 2 = 1 := by
      have := Nat.mod_mod_of_dvd n hdvd
      rw [hn] at this
      omega
    have h2 : 2 * Collatz.Buchi.T n = 3 * n + 1 := by
      unfold Collatz.Buchi.T
      split_ifs <;> omega
    have h2' : (2 : ℝ) * (Collatz.Buchi.T n : ℝ) = 3 * n + 1 := by exact_mod_cast h2
    linarith

/-- Case analysis on signs ($A$, $C$, and $P$ for ties). -/
theorem sign_logic (A C x : ℝ) (P : Prop) (hpos : 0 < A → 0 < A * x + C)
    (hneg : A < 0 → A * x + C < 0) :
    (¬ (0 < A * x + C ∨ (A * x + C = 0 ∧ P))) ↔
      (A < 0 ∨ (A = 0 ∧ (C < 0 ∨ (C = 0 ∧ ¬ P)))) := by
  rcases lt_trichotomy A 0 with hA | hA | hA
  · have h1 := hneg hA
    constructor
    · intro _
      exact Or.inl hA
    · rintro _ (h | ⟨h, _⟩) <;> linarith
  · rw [hA, zero_mul, zero_add]
    rcases lt_trichotomy C 0 with hC | hC | hC
    · constructor
      · intro _
        exact Or.inr ⟨rfl, Or.inl hC⟩
      · rintro _ (h | ⟨h, _⟩) <;> linarith
    · rw [hC]
      constructor
      · intro h
        exact Or.inr ⟨rfl, Or.inr ⟨rfl, fun hP => h (Or.inr ⟨rfl, hP⟩)⟩⟩
      · rintro (h | ⟨_, h | ⟨_, hP⟩⟩) h'
        · exact lt_irrefl _ h
        · exact lt_irrefl _ h
        · rcases h' with h' | ⟨_, h'⟩
          · exact lt_irrefl _ h'
          · exact hP h'
    · constructor
      · intro h
        exact absurd (Or.inl hC) h
      · rintro (h | ⟨_, h | ⟨h, _⟩⟩)
        · exact absurd h (lt_irrefl _)
        · linarith
        · linarith
  · have h1 := hpos hA
    constructor
    · intro h
      exact absurd (Or.inl h1) h
    · rintro (h | ⟨h, _⟩) <;> linarith

/-- The eventual outcome per class: for large $n$ in the class $u$ modulo $2^{m+1}$, whether $n$ fails is determined by $u$ alone. -/
theorem class_eventually (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ) (u : ℕ) :
    ∃ (b : Prop) (N : ℕ), ∀ n, N ≤ n → n % 2 ^ (m + 1) = u →
      (n ∈ EPrec (AffRel m α β τ) ↔ b) := by
  obtain ⟨p, q, hpq⟩ := T_affine_class m u
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = α (u % 2 ^ m) - α (Collatz.Buchi.T u % 2 ^ m) * p := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = β (u % 2 ^ m) - α (Collatz.Buchi.T u % 2 ^ m) * q - β (Collatz.Buchi.T u % 2 ^ m) :=
    ⟨_, rfl⟩
  obtain ⟨N0, hN0⟩ := lin_eventually A C
  refine ⟨A < 0 ∨ (A = 0 ∧ (C < 0 ∨
      (C = 0 ∧ ¬ τ (Collatz.Buchi.T u % 2 ^ m) < τ (u % 2 ^ m)))), max N0 3, fun n hn hu => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hmod1 : n % 2 ^ m = u % 2 ^ m := by
    rw [← hu, Nat.mod_mod_of_dvd n (pow_dvd_pow 2 (Nat.le_succ m))]
  have hmod2 : Collatz.Buchi.T n % 2 ^ m = Collatz.Buchi.T u % 2 ^ m := by
    have := T_iter_mod 1 m n
    simp only [Function.iterate_one] at this
    rw [this, hu]
  have hTn := hpq n hu
  have hrel : AffRel m α β τ (Collatz.Buchi.T n) n ↔
      (0 < A * n + C ∨ (A * n + C = 0 ∧ τ (Collatz.Buchi.T u % 2 ^ m) < τ (u % 2 ^ m))) := by
    unfold AffRel
    rw [hmod1, hmod2, hTn]
    have e : α (u % 2 ^ m) * n + β (u % 2 ^ m) -
        (α (Collatz.Buchi.T u % 2 ^ m) * (p * n + q) + β (Collatz.Buchi.T u % 2 ^ m)) = A * n + C := by
      rw [hA, hC]
      ring
    constructor
    · rintro (h | ⟨h, ht⟩)
      · left
        linarith
      · right
        exact ⟨by linarith, ht⟩
    · rintro (h | ⟨h, ht⟩)
      · left
        linarith
      · right
        exact ⟨by linarith, ht⟩
  have hE : n ∈ EPrec (AffRel m α β τ) ↔ ¬ AffRel m α β τ (Collatz.Buchi.T n) n := by
    simp only [EPrec, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [hE, hrel]
  exact sign_logic _ _ _ _ (hN0 n hn0).1 (hN0 n hn0).2

/-! ## 2. Parts for the climb -/

/-- A lower bound for one step, $3^{[x\ \text{odd}]}x \le 2T(x)$. -/
theorem T_two_mul_ge (x : ℕ) : 3 ^ (x % 2) * x ≤ 2 * Collatz.Buchi.T x := by
  unfold Collatz.Buchi.T
  split_ifs with h
  · rw [h, pow_zero, one_mul]
    omega
  · have h1 : x % 2 = 1 := by omega
    rw [h1, pow_one]
    omega

/-- $3^{a_j(x)}x \le 2^jT^j(x)$. -/
theorem iter_lower (x j : ℕ) : 3 ^ oddCnt x j * x ≤ 2 ^ j * Collatz.Buchi.T^[j] x := by
  induction j generalizing x with
  | zero => simp [oddCnt]
  | succ j ih =>
    rw [← oddCnt_T, Function.iterate_succ_apply, pow_add, pow_succ]
    have h1 := ih (Collatz.Buchi.T x)
    have h2 := T_two_mul_ge x
    calc 3 ^ oddCnt (Collatz.Buchi.T x) j * 3 ^ (x % 2) * x
        = 3 ^ oddCnt (Collatz.Buchi.T x) j * (3 ^ (x % 2) * x) := by ring
      _ ≤ 3 ^ oddCnt (Collatz.Buchi.T x) j * (2 * Collatz.Buchi.T x) := Nat.mul_le_mul_left _ h2
      _ = 2 * (3 ^ oddCnt (Collatz.Buchi.T x) j * Collatz.Buchi.T x) := by ring
      _ ≤ 2 * (2 ^ j * Collatz.Buchi.T^[j] (Collatz.Buchi.T x)) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ j * 2 * Collatz.Buchi.T^[j] (Collatz.Buchi.T x) := by ring

/-- The linear potential $\Phi(y) = \alpha_{y \bmod 2^m}y + \beta_{y \bmod 2^m}$. -/
noncomputable def Phi (m : ℕ) (α β : ℕ → ℝ) (y : ℕ) : ℝ := α (y % 2 ^ m) * y + β (y % 2 ^ m)

theorem Phi_le_of_rel (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ) (y x : ℕ) (h : AffRel m α β τ y x) :
    Phi m α β y ≤ Phi m α β x := by
  unfold AffRel at h
  unfold Phi
  rcases h with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

/-- With no failure in $J$ steps, $\Phi(T^Jx) \le \Phi(x)$ (transitivity is not used). -/
theorem Phi_iter_le (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ) (x J : ℕ)
    (h : ∀ i, i < J → AffRel m α β τ (Collatz.Buchi.T (Collatz.Buchi.T^[i] x)) (Collatz.Buchi.T^[i] x)) :
    Phi m α β (Collatz.Buchi.T^[J] x) ≤ Phi m α β x := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := Phi_le_of_rel m α β τ _ _ (h J (by omega))
    rw [Function.iterate_succ_apply']
    linarith

/-- $x = \xi + 2^{J+m+1}t$ is congruent to $\xi$ modulo $2^L$ for $L \le J + m + 1$. -/
theorem mod_shift (ξ J m t L : ℕ) (hL : L ≤ J + m + 1) :
    (ξ + 2 ^ (J + m + 1) * t) % 2 ^ L = ξ % 2 ^ L := by
  obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 hL
  rw [hc, mul_assoc, Nat.add_mul_mod_self_left]

end Collatz.Buchi.R3.LexMax.UA2

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

theorem aff_fail_periodic (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ) (hα : AffPos m α) :
    ∃ F : Finset ℕ, (∀ u ∈ F, u < 2 ^ (m + 1)) ∧
      (symmDiff (EPrec (AffRel m α β τ)) {x | x % 2 ^ (m + 1) ∈ F}).Finite := by
  classical
  have _ := hα
  choose b N hbN using UA2.class_eventually m α β τ
  refine ⟨(Finset.range (2 ^ (m + 1))).filter (fun u => b u), ?_, ?_⟩
  · intro u hu
    exact Finset.mem_range.1 (Finset.mem_filter.1 hu).1
  · apply (Set.finite_Iio ((Finset.range (2 ^ (m + 1))).sup N)).subset
    intro n hn
    rw [Set.mem_Iio]
    by_contra hlt
    push Not at hlt
    have hu : n % 2 ^ (m + 1) < 2 ^ (m + 1) := Nat.mod_lt _ (by positivity)
    have hle : N (n % 2 ^ (m + 1)) ≤ n :=
      le_trans (Finset.le_sup (f := N) (Finset.mem_range.2 hu)) hlt
    have key := hbN (n % 2 ^ (m + 1)) n hle rfl
    rw [Set.mem_symmDiff] at hn
    simp only [Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_range] at hn
    tauto

theorem aff_climb (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ) (hα : AffPos m α) (B : ℝ)
    (hB : ∀ r s, r < 2 ^ m → s < 2 ^ m → Real.log (α s) - Real.log (α r) ≤ B) (J ξ : ℕ)
    (hS : (2 : ℝ) ^ J * Real.exp B < (3 : ℝ) ^ oddCnt ξ J) :
    ∃ X0 : ℕ, ∀ t, X0 ≤ t → ∃ i, i < J ∧
      Collatz.Buchi.T^[i] (ξ + 2 ^ (J + m + 1) * t) ∈ EPrec (AffRel m α β τ) := by
  have hc0lt : ξ % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
  have hcJlt : Collatz.Buchi.T^[J] (ξ % 2 ^ (m + J)) % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
  have hα0 := hα _ hc0lt
  have hαJ := hα _ hcJlt
  -- $\alpha_{c_0} \le \alpha_{c_J}e^B$
  have hratio : α (ξ % 2 ^ m) ≤ α (Collatz.Buchi.T^[J] (ξ % 2 ^ (m + J)) % 2 ^ m) * Real.exp B := by
    have h0 := hB _ _ hcJlt hc0lt
    have h1 : Real.log (α (ξ % 2 ^ m)) ≤
        Real.log (α (Collatz.Buchi.T^[J] (ξ % 2 ^ (m + J)) % 2 ^ m)) + B := by linarith
    calc α (ξ % 2 ^ m) = Real.exp (Real.log (α (ξ % 2 ^ m))) := (Real.exp_log hα0).symm
      _ ≤ Real.exp (Real.log (α (Collatz.Buchi.T^[J] (ξ % 2 ^ (m + J)) % 2 ^ m)) + B) :=
          Real.exp_le_exp.2 h1
      _ = α (Collatz.Buchi.T^[J] (ξ % 2 ^ (m + J)) % 2 ^ m) * Real.exp B := by
          rw [Real.exp_add, Real.exp_log hαJ]
  -- $\kappa = \alpha_{c_J}3^a - \alpha_{c_0}2^J > 0$
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = α (Collatz.Buchi.T^[J] (ξ % 2 ^ (m + J)) % 2 ^ m) *
      (3 : ℝ) ^ oddCnt ξ J - α (ξ % 2 ^ m) * (2 : ℝ) ^ J := ⟨_, rfl⟩
  have h2J : (0 : ℝ) < 2 ^ J := by positivity
  have hκpos : 0 < κ := by
    have e1 : α (ξ % 2 ^ m) * 2 ^ J ≤
        α (Collatz.Buchi.T^[J] (ξ % 2 ^ (m + J)) % 2 ^ m) * Real.exp B * 2 ^ J :=
      mul_le_mul_of_nonneg_right hratio h2J.le
    have e2 : α (Collatz.Buchi.T^[J] (ξ % 2 ^ (m + J)) % 2 ^ m) * (2 ^ J * Real.exp B) <
        α (Collatz.Buchi.T^[J] (ξ % 2 ^ (m + J)) % 2 ^ m) * 3 ^ oddCnt ξ J :=
      mul_lt_mul_of_pos_left hS hαJ
    rw [hκ]
    nlinarith
  obtain ⟨X1, hX1⟩ := exists_nat_gt
    ((2 : ℝ) ^ J * (β (ξ % 2 ^ m) - β (Collatz.Buchi.T^[J] (ξ % 2 ^ (m + J)) % 2 ^ m)) / κ)
  refine ⟨X1 + 1 + 3 * 2 ^ J, fun t ht => ?_⟩
  by_contra hne
  push Not at hne
  have hxt : t ≤ ξ + 2 ^ (J + m + 1) * t := by
    have : 1 ≤ 2 ^ (J + m + 1) := Nat.one_le_two_pow
    nlinarith
  have hxc0 : (ξ + 2 ^ (J + m + 1) * t) % 2 ^ m = ξ % 2 ^ m := UA2.mod_shift ξ J m t m (by omega)
  have hxcJ : Collatz.Buchi.T^[J] (ξ + 2 ^ (J + m + 1) * t) % 2 ^ m =
      Collatz.Buchi.T^[J] (ξ % 2 ^ (m + J)) % 2 ^ m := by
    rw [T_iter_mod J m, UA2.mod_shift ξ J m t (m + J) (by omega)]
  have hodd : oddCnt (ξ + 2 ^ (J + m + 1) * t) J = oddCnt ξ J := by
    rw [oddCnt_mod _ J J le_rfl, UA2.mod_shift ξ J m t J (by omega), ← oddCnt_mod ξ J J le_rfl]
  -- The intermediate values are at least 3
  have hbig : ∀ i, i ≤ J → 3 ≤ Collatz.Buchi.T^[i] (ξ + 2 ^ (J + m + 1) * t) := by
    intro i hi
    have h1 := UA2.iter_lower (ξ + 2 ^ (J + m + 1) * t) i
    have h2 : 1 ≤ 3 ^ oddCnt (ξ + 2 ^ (J + m + 1) * t) i := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 3 * 2 ^ J ≤ ξ + 2 ^ (J + m + 1) * t := by omega
    have h4 : 2 ^ i ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hi
    by_contra hlt
    push Not at hlt
    have h5 : 2 ^ i * Collatz.Buchi.T^[i] (ξ + 2 ^ (J + m + 1) * t) < 2 ^ i * 3 :=
      Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    nlinarith
  have hstep : ∀ i, i < J → AffRel m α β τ
      (Collatz.Buchi.T (Collatz.Buchi.T^[i] (ξ + 2 ^ (J + m + 1) * t)))
      (Collatz.Buchi.T^[i] (ξ + 2 ^ (J + m + 1) * t)) := by
    intro i hi
    have h1 := hne i hi
    simp only [EPrec, Set.mem_setOf_eq, not_and, not_not] at h1
    exact h1 (by have := hbig i hi.le; omega)
  have hPhi := UA2.Phi_iter_le m α β τ _ J hstep
  unfold UA2.Phi at hPhi
  rw [hxc0, hxcJ] at hPhi
  have hlow : (3 : ℝ) ^ oddCnt ξ J * ((ξ + 2 ^ (J + m + 1) * t : ℕ) : ℝ) ≤
      2 ^ J * ((Collatz.Buchi.T^[J] (ξ + 2 ^ (J + m + 1) * t) : ℕ) : ℝ) := by
    have := UA2.iter_lower (ξ + 2 ^ (J + m + 1) * t) J
    rw [hodd] at this
    exact_mod_cast this
  have hxX : (X1 : ℝ) < ((ξ + 2 ^ (J + m + 1) * t : ℕ) : ℝ) := by
    have : X1 < ξ + 2 ^ (J + m + 1) * t := by omega
    exact_mod_cast this
  rw [div_lt_iff₀ hκpos] at hX1
  have e1 := mul_le_mul_of_nonneg_left hlow hαJ.le
  have e2 := mul_le_mul_of_nonneg_left hPhi h2J.le
  have e3 := mul_lt_mul_of_pos_left hxX hκpos
  rw [hκ] at e3 hX1
  nlinarith

end Collatz.Buchi.R3.LexMax

namespace Collatz.Buchi.R3.LexMax.UA2

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## 3. Covering and counting (Haar invariance) -/

/-- Covering: if $2^Je^B < 3^{a_J(\xi)}$, then $T^i\xi \bmod 2^{m+1} \in \mathcal F$ for some $i < J$
(taking $\xi + 2^{J+m+1}t$ with large $t$ instead). -/
theorem cover (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ) (hα : AffPos m α) (B : ℝ)
    (hB : ∀ r s, r < 2 ^ m → s < 2 ^ m → Real.log (α s) - Real.log (α r) ≤ B)
    (F : Finset ℕ)
    (hF : (symmDiff (EPrec (AffRel m α β τ)) {x | x % 2 ^ (m + 1) ∈ F}).Finite)
    (J ξ : ℕ) (hS : (2 : ℝ) ^ J * Real.exp B < (3 : ℝ) ^ oddCnt ξ J) :
    ∃ i, i < J ∧ Collatz.Buchi.T^[i] ξ % 2 ^ (m + 1) ∈ F := by
  obtain ⟨X0, hX0⟩ := aff_climb m α β τ hα B hB J ξ hS
  obtain ⟨Bd, hBd⟩ := hF.bddAbove
  obtain ⟨i, hi, hiE⟩ := hX0 (X0 + 2 ^ J * (Bd + 1)) (by omega)
  refine ⟨i, hi, ?_⟩
  have hxt : X0 + 2 ^ J * (Bd + 1) ≤ ξ + 2 ^ (J + m + 1) * (X0 + 2 ^ J * (Bd + 1)) := by
    have := Nat.le_mul_of_pos_left (X0 + 2 ^ J * (Bd + 1)) (Nat.two_pow_pos (J + m + 1))
    omega
  have hbig : Bd < Collatz.Buchi.T^[i] (ξ + 2 ^ (J + m + 1) * (X0 + 2 ^ J * (Bd + 1))) := by
    have h1 := iter_lower (ξ + 2 ^ (J + m + 1) * (X0 + 2 ^ J * (Bd + 1))) i
    have h2 : 1 ≤ 3 ^ oddCnt (ξ + 2 ^ (J + m + 1) * (X0 + 2 ^ J * (Bd + 1))) i :=
      Nat.one_le_pow _ _ (by norm_num)
    have h4 : 2 ^ i ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hi.le
    by_contra hle
    push Not at hle
    have h5 : 2 ^ i * Collatz.Buchi.T^[i] (ξ + 2 ^ (J + m + 1) * (X0 + 2 ^ J * (Bd + 1))) ≤
        2 ^ J * Bd := Nat.mul_le_mul h4 hle
    have h6 := Nat.le_mul_of_pos_left (ξ + 2 ^ (J + m + 1) * (X0 + 2 ^ J * (Bd + 1)))
      (Nat.pos_of_ne_zero (by positivity) :
        0 < 3 ^ oddCnt (ξ + 2 ^ (J + m + 1) * (X0 + 2 ^ J * (Bd + 1))) i)
    have h7 : 2 ^ J * (Bd + 1) = 2 ^ J * Bd + 2 ^ J := by ring
    have h8 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    omega
  have hnot : Collatz.Buchi.T^[i] (ξ + 2 ^ (J + m + 1) * (X0 + 2 ^ J * (Bd + 1))) ∉
      symmDiff (EPrec (AffRel m α β τ)) {x | x % 2 ^ (m + 1) ∈ F} := by
    intro h
    have := hBd h
    omega
  rw [Set.mem_symmDiff] at hnot
  have hmem : Collatz.Buchi.T^[i] (ξ + 2 ^ (J + m + 1) * (X0 + 2 ^ J * (Bd + 1))) % 2 ^ (m + 1) ∈ F := by
    by_contra hc
    exact hnot (Or.inl ⟨hiE, hc⟩)
  rw [T_iter_mod i (m + 1), mod_shift ξ J m _ (m + 1 + i) (by omega), ← T_iter_mod i (m + 1)] at hmem
  exact hmem

/-- Counting fibres: if `i + L ≤ K`, the number of `ξ < 2^K` with `T^i ξ mod 2^L` satisfying `P` is `#{v < 2^L | P v} · 2^(K-L)`. -/
theorem fiber_count (K L i : ℕ) (h : i + L ≤ K) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (2 ^ K)).filter (fun ξ => P (Collatz.Buchi.T^[i] ξ % 2 ^ L))).card =
      ((Finset.range (2 ^ L)).filter P).card * 2 ^ (K - L) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ξ => Collatz.Buchi.T^[i] ξ % 2 ^ L)
    (t := (Finset.range (2 ^ L)).filter P)]
  · rw [Finset.sum_congr rfl (g := fun _ => 2 ^ (K - L)), Finset.sum_const, smul_eq_mul]
    intro v hv
    rw [Finset.mem_filter, Finset.mem_range] at hv
    rw [Finset.filter_filter, ← card_T_iter_fiber K L i v h hv.1]
    congr 1
    apply Finset.filter_congr
    intro ξ _
    constructor
    · exact fun h' => h'.2
    · intro h'
      refine ⟨?_, h'⟩
      rw [h']
      exact hv.2
  · intro ξ hξ
    rw [Finset.mem_coe, Finset.mem_filter] at hξ
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ (by positivity), hξ.2⟩

theorem pre1_full {n : ℕ} (w : Fin n → Bool) :
    pre1 w n = (Finset.univ.filter (fun j : Fin n => w j = true)).card := by
  unfold pre1
  congr 1
  apply Finset.filter_congr
  intro j _
  simp [j.isLt]

/-- The words of length `n` with exactly `a` ones number $\binom na$. -/
theorem card_pre1_eq (n a : ℕ) :
    (Finset.univ.filter (fun w : Fin n → Bool => pre1 w n = a)).card = n.choose a := by
  have h : (Finset.univ.filter (fun w : Fin n → Bool => pre1 w n = a)).card =
      (Finset.powersetCard a (Finset.univ : Finset (Fin n))).card := by
    apply Finset.card_nbij' (fun w => Finset.univ.filter (fun j => w j = true))
      (fun s j => decide (j ∈ s))
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_filter] at hw
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [← pre1_full]; exact hw.2⟩
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
      rw [Finset.mem_coe, Finset.mem_filter, pre1_full]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hs.2]
      congr 1
      ext j
      simp
    · intro w _
      funext j
      simp
    · intro s _
      ext j
      simp
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Counting on words: the number of words whose number of 1s satisfies `C`. -/
theorem card_words_pred (n : ℕ) (C : ℕ → Prop) [DecidablePred C] :
    (Finset.univ.filter (fun w : Fin n → Bool => C (pre1 w n))).card =
      ∑ a ∈ Finset.range (n + 1), if C a then n.choose a else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w => pre1 w n) (t := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.filter_filter]
    split_ifs with hC
    · rw [← card_pre1_eq n a]
      congr 1
      apply Finset.filter_congr
      intro w _
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by rw [h]; exact hC, h⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ h
      exact hC (h.2 ▸ h.1)
  · intro w _
    rw [Finset.mem_coe, Finset.mem_range]
    show pre1 w n < n + 1
    rw [pre1_full]
    have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j => w j = true)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega

/-- Counting on residues: the number of $r < 2^n$ with $a_n(r)$ satisfying `C` (the Terras bijection `card_res_word`). -/
theorem card_res_pred (n : ℕ) (C : ℕ → Prop) [DecidablePred C] :
    ((Finset.range (2 ^ n)).filter (fun r => C (oddCnt r n))).card =
      ∑ a ∈ Finset.range (n + 1), if C a then n.choose a else 0 := by
  rw [← card_words_pred n C, ← card_res_word n (fun w => C (pre1 w n))]
  congr 1
  apply Finset.filter_congr
  intro r _
  rw [pre1_parW r n n le_rfl]

/-- The estimate by Haar invariance, $\Pr(S_J > B)/J \le \lvert\mathcal F\rvert/2^{m+1}$. -/
theorem tail_le (m J : ℕ) (hJ : 1 ≤ J) (B : ℝ) (F : Finset ℕ) (hF : ∀ u ∈ F, u < 2 ^ (m + 1))
    (hcov : ∀ ξ, (2 : ℝ) ^ J * Real.exp B < (3 : ℝ) ^ oddCnt ξ J →
      ∃ i, i < J ∧ Collatz.Buchi.T^[i] ξ % 2 ^ (m + 1) ∈ F) :
    tailPr J B / (J : ℝ) ≤ (F.card : ℝ) / (2 : ℝ) ^ (m + 1) := by
  classical
  have hG : ((Finset.range (2 ^ (J + m + 1))).filter
      (fun ξ => (2 : ℝ) ^ J * Real.exp B < (3 : ℝ) ^ oddCnt ξ J)).card =
      (∑ a ∈ Finset.range (J + 1),
        if (2 : ℝ) ^ J * Real.exp B < (3 : ℝ) ^ a then J.choose a else 0) * 2 ^ (m + 1) := by
    have h1 := fiber_count (J + m + 1) J 0 (by omega)
      (fun v => (2 : ℝ) ^ J * Real.exp B < (3 : ℝ) ^ oddCnt v J)
    have h2 : J + m + 1 - J = m + 1 := by omega
    rw [h2, card_res_pred J (fun a => (2 : ℝ) ^ J * Real.exp B < (3 : ℝ) ^ a)] at h1
    rw [← h1]
    congr 1
    apply Finset.filter_congr
    intro ξ _
    rw [Function.iterate_zero, id, ← oddCnt_mod ξ J J le_rfl]
  have hU : ((Finset.range (2 ^ (J + m + 1))).filter
      (fun ξ => (2 : ℝ) ^ J * Real.exp B < (3 : ℝ) ^ oddCnt ξ J)).card ≤ J * (F.card * 2 ^ J) := by
    calc _ ≤ ((Finset.range J).biUnion (fun i => (Finset.range (2 ^ (J + m + 1))).filter
              (fun ξ => Collatz.Buchi.T^[i] ξ % 2 ^ (m + 1) ∈ F))).card := by
          apply Finset.card_le_card
          intro ξ hξ
          rw [Finset.mem_filter] at hξ
          obtain ⟨i, hi, hiF⟩ := hcov ξ hξ.2
          rw [Finset.mem_biUnion]
          exact ⟨i, Finset.mem_range.2 hi, Finset.mem_filter.2 ⟨hξ.1, hiF⟩⟩
      _ ≤ ∑ i ∈ Finset.range J, ((Finset.range (2 ^ (J + m + 1))).filter
              (fun ξ => Collatz.Buchi.T^[i] ξ % 2 ^ (m + 1) ∈ F)).card := Finset.card_biUnion_le
      _ = ∑ _i ∈ Finset.range J, F.card * 2 ^ J := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          rw [fiber_count (J + m + 1) (m + 1) i (by omega) (fun v => v ∈ F)]
          have h3 : J + m + 1 - (m + 1) = J := by omega
          rw [h3]
          congr 2
          ext v
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h => h.2, fun h => ⟨hF v h, h⟩⟩
      _ = J * (F.card * 2 ^ J) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hG] at hU
  have hreal : ((∑ a ∈ Finset.range (J + 1),
      if (2 : ℝ) ^ J * Real.exp B < (3 : ℝ) ^ a then J.choose a else 0 : ℕ) : ℝ) * 2 ^ (m + 1) ≤
      (J : ℝ) * (F.card * 2 ^ J) := by exact_mod_cast hU
  have htail : tailPr J B = ((∑ a ∈ Finset.range (J + 1),
      if (2 : ℝ) ^ J * Real.exp B < (3 : ℝ) ^ a then J.choose a else 0 : ℕ) : ℝ) / 2 ^ J := by
    unfold tailPr
    congr 1
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp_all
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [htail, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end Collatz.Buchi.R3.LexMax.UA2

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

theorem aff_lb2_pos : aff_lb2_pos_stmt.{0} := by
  intro m α β τ hα σ _ M R hM hR J hJ
  rw [EPrec_congr_pos R (AffRel m α β τ) hR]
  have hB : ∀ r s, r < 2 ^ m → s < 2 ^ m →
      Real.log (α s) - Real.log (α r) ≤ Real.log ((Fintype.card σ : ℝ) + 2) :=
    fun r s hr hs => (aff_lb1_pos m α β τ hα M R hM hR r s hr hs).2
  obtain ⟨F, hFlt, hFfin⟩ := aff_fail_periodic m α β τ hα
  have hD := (hasDens_periodic (2 ^ (m + 1)) Nat.one_le_two_pow F hFlt _ hFfin).1
  refine LDGeR_mono _ _ _ ?_ hD
  have h := UA2.tail_le m J hJ _ F hFlt
    (fun ξ hS => UA2.cover m α β τ hα _ hB F hFfin J ξ hS)
  push_cast
  exact h

theorem aff_lb2 : aff_lb2_stmt.{0} := aff_lb2_of_pos aff_lb2_pos

end Collatz.Buchi.R3.LexMax
