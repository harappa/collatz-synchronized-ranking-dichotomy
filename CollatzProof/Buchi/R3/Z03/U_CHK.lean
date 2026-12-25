/-
Implementation of module `U_CHK` of `R3/Z03`.
Source: the remark in the written proof, and checks of the hypotheses (that they are not vacuous and not false).
The lemmas on the family come from module `U_FAM`, and `sigmaPerm_symm` from module `U_AUT`.
-/
import CollatzProof.Buchi.R3.Z03.Defs
import CollatzProof.Buchi.R3.Z03.U_FAM
import CollatzProof.Buchi.R3.Z03.U_AUT

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z03

open Collatz.Buchi

namespace UCHK

/-- `primeCount` is at most `k`. -/
theorem primeCount_le {k : ℕ} (a b : Fin k → ℕ) (n : ℕ) : primeCount a b n ≤ k := by
  unfold primeCount
  calc (Finset.univ.filter (fun i : Fin k => (a i * n + b i).Prime)).card
      ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := by simp

/-- `2 * ((i + 1) * n)` is not prime for `n ≥ 2`. -/
theorem not_prime_even_mul (i n : ℕ) (hn : 2 ≤ n) : ¬ (2 * ((i + 1) * n)).Prime := by
  intro hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h1⟩ | ⟨_, h2⟩
  · have : n = 1 := Nat.eq_one_of_mul_eq_one_left h1
    omega
  · omega

/-- For the test family (`a_i = 2(i+1)`, `b_i = 0`), the number of prime values is 0 for `n ≥ 2`. -/
theorem primeCount_even_zero (k n : ℕ) (hn : 2 ≤ n) :
    primeCount (fun i : Fin k => 2 * ((i : ℕ) + 1)) (fun _ => 0) n = 0 := by
  unfold primeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have h := not_prime_even_mul (i : ℕ) n hn
  rwa [add_zero, mul_assoc]

/-- Prepend one element to a sequence. -/
def cons (c : ℕ) (y : ℕ → ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => y j

/-- From `TransGen R a b`, a descending sequence (`R (y (i+1)) (y i)`) with `y 0 = b` and `y r = a`. -/
theorem chain_of_transGen (R : ℕ → ℕ → Prop) {a b : ℕ} (h : Relation.TransGen R a b) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ y : ℕ → ℕ, y 0 = b ∧ y r = a ∧ ∀ i, i < r → R (y (i + 1)) (y i) := by
  induction h with
  | @single b' hab =>
    refine ⟨1, le_rfl, cons b' (fun _ => a), rfl, rfl, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst this
    exact hab
  | @tail b' c _ hbc ih =>
    obtain ⟨r, hr, y, hy0, hyr, hy⟩ := ih
    refine ⟨r + 1, by omega, cons c y, rfl, hyr, ?_⟩
    intro i hi
    cases i with
    | zero => simpa [cons, hy0] using hbc
    | succ j => exact hy j (by omega)

/-- `TransGen` between the start of a descending sequence and each of its points. -/
theorem transGen_of_chain (R : ℕ → ℕ → Prop) (y : ℕ → ℕ) (r : ℕ)
    (hy : ∀ i, i < r → R (y (i + 1)) (y i)) :
    ∀ i, 1 ≤ i → i ≤ r → Relation.TransGen R (y i) (y 0) := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      exact Relation.TransGen.single (hy 0 (by omega))
    · exact Relation.TransGen.head (hy j (by omega)) (ih hpos (by omega))

/-- `T n ≠ n` (`n > 0`). -/
theorem T_ne_self (n : ℕ) (hn : 0 < n) : T n ≠ n := by
  unfold T
  split_ifs <;> omega

end UCHK

open UCHK

/-! ## Checks (not vacuous, not false, the remark) -/

/-- The `∀ L` of the hypothesis is not vacuous (there is a family for every `k`), so the form used in the written proof forces `m ≤ k`. -/
theorem fixedTwo_forces_k (m k : ℕ)
    (h : ∀ a b : Fin k → ℕ, (∀ i, 1 ≤ a i) → (∀ i, 1 ≤ b i) →
      Function.Injective (fun i => (a i, b i)) → Admissible a b →
        ∀ B : ℕ, ∃ n : ℕ, B < n ∧ m ≤ primeCount a b n) : m ≤ k := by
  obtain ⟨n, _, hn⟩ := h (famA k) (famB k) (famA_pos k) (famB_pos k) (fam_injective k)
    (fam_admissible k) 0
  exact hn.trans (primeCount_le _ _ n)

/-- Dropping the admissibility condition gives a false statement (`a_i = 2(i+1)`, `b_i = 0`, `m = 1`: the count is at most 1, while the lower bound `x/(log x)^k → ∞`). -/
theorem not_noAdm : ¬ MaynardThm34NoAdm := by
  intro hN
  obtain ⟨C₀, hC⟩ := hN (1 / 10) (by norm_num)
  obtain ⟨k, _, hk⟩ := hC 1 le_rfl
  obtain ⟨x₀, c, hc, hx⟩ := hk (2 * k + 1) 1 (by positivity) one_pos
  set x : ℝ := max x₀ (max 3 (Real.exp 1)) + 1 with hxdef
  have hx3 : (3 : ℝ) < x := by
    have := le_max_right x₀ (max 3 (Real.exp 1))
    have := le_max_left 3 (Real.exp 1)
    linarith
  have hxe : Real.exp 1 ≤ x := by
    have := le_max_right x₀ (max 3 (Real.exp 1))
    have := le_max_right 3 (Real.exp 1)
    linarith
  have hx0 : x₀ < x := by
    have := le_max_left x₀ (max 3 (Real.exp 1))
    linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hrpow : x ^ ((7 : ℝ) / 12 + 1 / 10) ≤ x := by
    calc x ^ ((7 : ℝ) / 12 + 1 / 10) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hbound := hx x x hx0 hrpow le_rfl (fun i : Fin k => 2 * ((i : ℕ) + 1)) (fun _ => 0)
    (by
      intro i
      refine ⟨by omega, ?_⟩
      have hL : (1 : ℝ) ≤ Real.log x ^ (1 / (1 / 10 : ℝ)) :=
        Real.one_le_rpow hlog1 (by norm_num)
      have hi : ((i : ℕ) : ℝ) + 1 ≤ k := by
        have : (i : ℕ) + 1 ≤ k := i.2
        exact_mod_cast this
      push_cast
      nlinarith)
    (by
      intro i
      push_cast
      linarith)
    (by
      intro i j hij
      simp only [Prod.mk.injEq] at hij
      apply Fin.ext
      omega)
  have hzero : clusterCount 1 (fun i : Fin k => 2 * ((i : ℕ) + 1)) (fun _ => 0) x x = 0 := by
    unfold clusterCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn2 : 2 ≤ n := by
      have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      have h2 : ((⌈x⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn.1
      have h3 : (2 : ℝ) ≤ n := by linarith
      exact_mod_cast h3
    rw [primeCount_even_zero k n hn2]
    omega
  rw [hzero] at hbound
  have hlogpos : 0 < Real.log x ^ k := pow_pos (by linarith) k
  have : 0 < c * x / Real.log x ^ k := div_pos (mul_pos hc (by linarith)) hlogpos
  push_cast at hbound
  linarith

theorem z03note : z03note_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro π _ x y
    constructor
    · intro hne heq
      apply hne
      have := congrArg (sigmaPerm π.symm) heq
      rwa [sigmaPerm_symm, sigmaPerm_symm] at this
    · intro hne heq
      exact hne (heq ▸ rfl)
  · refine ⟨0, FirstOrder.Language.Formula.not ((FirstOrder.Language.Term.var (Sum.inl 0)).equal
      (FirstOrder.Language.Term.var (Sum.inl 1))), Fin.elim0, ?_⟩
    intro x y
    simp [FirstOrder.Language.Formula.realize_not, FirstOrder.Language.Formula.realize_equal]
  · intro x hx
    exact hx rfl
  · intro n hn
    exact T_ne_self n (by omega)
  · intro h
    have := h 2 (by norm_num) (fun i => if i = 1 then 2 else 1) (by
      intro i hi
      interval_cases i <;> simp)
    exact this (by simp)

/-- Equivalence of "no finite cycles" in the sequence form of the written proof and the `TransGen` form. -/
theorem noFiniteCycle_iff (R : ℕ → ℕ → Prop) :
    NoFiniteCycle R ↔ ∀ x, ¬ Relation.TransGen R x x := by
  constructor
  · intro hN x hT
    obtain ⟨r, hr, y, hy0, hyr, hy⟩ := chain_of_transGen R hT
    exact hN r hr y hy (hyr.trans hy0.symm)
  · intro h r hr y hy heq
    have hT := transGen_of_chain R y r hy r hr le_rfl
    rw [heq] at hT
    exact h _ hT

end Collatz.Buchi.R3.Z03
