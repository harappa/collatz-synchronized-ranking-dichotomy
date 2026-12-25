/-
Implementation of the module `U_MQ` (no markers of unproved parts).
Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.Z01.UMQ`.

Route: write $\theta \ge 0$ as $N/d$ ($N$ the reduced numerator, $d$ the denominator), and treat $\lfloor 2^i\theta\rfloor = \lfloor 2^iN/d\rfloor$ by
natural-number division.
* `bits_floor_rev`: if $2^k \le m < 2^{k+1}$, the letter at position $i$ of the word read from the top is the parity of $\lfloor m/2^{k-i}\rfloor$
  (`bits_rev_eq`, induction on $k$). If $m = \lfloor 2^K\theta\rfloor$, then $\lfloor m/2^{K-i}\rfloor = \lfloor 2^i\theta\rfloor$.
* `T_floor_mem`: the arithmetic of step 1 of the argument reading from the top in the written proof. From $n \le 2^K\theta < n+1$ and $2T(n) = 3n+1$,
  $A = 3\theta2^{K-1} \in [T(n) - 1/2, T(n) + 1)$. (The conclusion in this type does not use that $\theta$ and $3\theta$ are not dyadic:
  if $A \ge T(n)$ then $\lfloor A\rfloor = T(n)$, and if $A < T(n)$ then $\lfloor A\rfloor = T(n) - 1$.)
* `mdig_eventually_periodic`: the remainders $r_i = 2^iN \bmod d$ advance by $r \mapsto 2r \bmod d$, and the digit at position $i+1$ is determined by $r_i$.
  By pigeonhole, the sequence $r$ is eventually periodic.
-/
import CollatzProof.Buchi.R3.Z01.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UMQ

/-- Natural-number division and floors. -/
theorem floor_natdiv (x d : ℕ) (hd : 0 < d) : ⌊(x : ℚ) / d⌋₊ = x / d := by
  rw [Nat.floor_eq_iff (by positivity)]
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  constructor
  · rw [le_div_iff₀ hdq]
    exact_mod_cast Nat.div_mul_le_self x d
  · rw [div_lt_iff₀ hdq]
    have h1 := Nat.lt_div_mul_add (a := x) hd
    have h2 : ((x : ℕ) : ℚ) < ((x / d * d + d : ℕ) : ℚ) := by exact_mod_cast h1
    push_cast at h2
    linarith

/-- $\theta \ge 0$ with a natural-number numerator and denominator. -/
theorem eq_num_div {θ : ℚ} (h0 : 0 ≤ θ) : θ = (θ.num.toNat : ℚ) / θ.den := by
  have h : (θ.num.toNat : ℤ) = θ.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr h0)
  have h' : (θ.num.toNat : ℚ) = (θ.num : ℚ) := by exact_mod_cast h
  rw [h', Rat.num_div_den]

/-- $\lfloor 2^i\theta\rfloor = \lfloor 2^iN/d\rfloor$. -/
theorem floor_pow_mul {θ : ℚ} (h0 : 0 ≤ θ) (i : ℕ) :
    ⌊(2 : ℚ) ^ i * θ⌋₊ = 2 ^ i * θ.num.toNat / θ.den := by
  have e : (2 : ℚ) ^ i * θ = ((2 ^ i * θ.num.toNat : ℕ) : ℚ) / (θ.den : ℕ) := by
    conv_lhs => rw [eq_num_div h0]
    push_cast
    ring
  rw [e, floor_natdiv _ _ θ.den_pos]

/-- `mdig` via natural-number floors. -/
theorem mdig_eq {θ : ℚ} (h0 : 0 ≤ θ) (i : ℕ) :
    mdig θ i = decide (⌊(2 : ℚ) ^ i * θ⌋₊ % 2 = 1) := by
  unfold mdig
  rw [← Int.natCast_floor_eq_floor (by positivity)]
  have h : ∀ n : ℕ, ((n : ℤ) % 2 ≠ 0) ↔ (n % 2 = 1) := by intro n; omega
  exact decide_eq_decide.mpr (h _)

/-- Words read from the top: if $2^k \le m < 2^{k+1}$, the letter at position $i$ is the parity of $\lfloor m/2^{k-i}\rfloor$. -/
theorem bits_rev_eq : ∀ (k m : ℕ), 2 ^ k ≤ m → m < 2 ^ (k + 1) →
    (Nat.bits m).reverse = List.ofFn (fun i : Fin (k + 1) => decide (m / 2 ^ (k - i) % 2 = 1)) := by
  intro k
  induction k with
  | zero =>
    intro m h1 h2
    have hm : m = 1 := by simp at h1 h2; omega
    subst hm
    simp [Nat.one_bits]
  | succ k ih =>
    intro m h1 h2
    obtain ⟨m', r, hr, rfl⟩ : ∃ m' r, r < 2 ∧ m = 2 * m' + r :=
      ⟨m / 2, m % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    have hm1 : 2 ^ k ≤ m' := by rw [pow_succ] at h1; omega
    have hm2 : m' < 2 ^ (k + 1) := by rw [pow_succ] at h2; omega
    have hm0 : m' ≠ 0 := by have := Nat.one_le_two_pow (n := k); omega
    have hbits : Nat.bits (2 * m' + r) = decide (r = 1) :: Nat.bits m' := by
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · simpa using Nat.bit0_bits m' hm0
      · simp
    rw [hbits, List.reverse_cons, ih m' hm1 hm2, List.ofFn_succ' (n := k + 1),
      List.concat_eq_append]
    congr 1
    · congr 1
      funext i
      have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
      have e : k + 1 - ((Fin.castSucc i : Fin (k + 2)) : ℕ) = (k - i) + 1 := by
        simp only [Fin.val_castSucc]; omega
      rw [e, pow_succ', ← Nat.div_div_eq_div_mul, show (2 * m' + r) / 2 = m' by omega]
    · simp only [Fin.val_last, Nat.sub_self, pow_zero, Nat.div_one, List.cons.injEq, and_true]
      exact decide_eq_decide.mpr (by omega)

/-- Dividing $\lfloor 2^Kx/d\rfloor$ by $2^{K-j}$ gives $\lfloor 2^jx/d\rfloor$. -/
theorem div_pow_sub (x d : ℕ) {j K : ℕ} (hj : j ≤ K) : 2 ^ K * x / d / 2 ^ (K - j) = 2 ^ j * x / d := by
  obtain ⟨m, rfl⟩ : ∃ m, K = j + m := ⟨K - j, by omega⟩
  rw [show j + m - j = m by omega, Nat.div_div_eq_div_mul, pow_add,
    show 2 ^ j * 2 ^ m * x = 2 ^ j * x * 2 ^ m by ring,
    Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ m)]

/-- One step: the parity and remainder of $\lfloor 2^{i+1}N/d\rfloor$. -/
theorem step_div_mod (x d : ℕ) (hd : 0 < d) :
    (2 * x) / d % 2 = 2 * (x % d) / d % 2 ∧ (2 * x) % d = 2 * (x % d) % d := by
  have hx : 2 * x = 2 * (x % d) + d * (2 * (x / d)) := by
    have := Nat.div_add_mod x d
    rw [mul_left_comm]
    omega
  refine ⟨?_, ?_⟩
  · rw [hx, Nat.add_mul_div_left _ _ hd]
    omega
  · rw [hx, Nat.add_mul_mod_self_left]

end UMQ

section MUnits
variable {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ]

/-- Module `U_MQ`: the word of $n = \lfloor\theta 2^K\rfloor$ is the first $K+1$ letters of the word of $\theta$. -/
theorem bits_floor_rev {θ : ℚ} (h1 : 1 ≤ θ) (h2 : θ < 2) (K : ℕ) :
    (Nat.bits ⌊(2 : ℚ) ^ K * θ⌋₊).reverse = List.ofFn (fun i : Fin (K + 1) => mdig θ i) := by
  have h0 : (0 : ℚ) ≤ θ := by linarith
  have hp : (0 : ℚ) < 2 ^ K := by positivity
  have hlo : 2 ^ K ≤ ⌊(2 : ℚ) ^ K * θ⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    push_cast
    nlinarith
  have hhi : ⌊(2 : ℚ) ^ K * θ⌋₊ < 2 ^ (K + 1) := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    rw [pow_succ]
    nlinarith
  rw [UMQ.bits_rev_eq K _ hlo hhi]
  congr 1
  funext i
  have hi : (i : ℕ) ≤ K := Nat.lt_succ_iff.mp i.isLt
  rw [UMQ.mdig_eq h0, UMQ.floor_pow_mul h0, UMQ.floor_pow_mul h0, UMQ.div_pow_sub _ _ hi]

set_option linter.unusedVariables false in
/-- Module `U_MQ`: the arithmetic of step 1. If neither $\theta$ nor $3\theta$ is dyadic and $n = \lfloor\theta2^K\rfloor$ is odd, then
$T(n) \in \{\lfloor A\rfloor, \lfloor A\rfloor + 1\}$, $A = 3\theta2^{K-1}$. -/
theorem T_floor_mem {θ : ℚ} (hθ : ¬ Dyadic θ) (h3 : ¬ Dyadic (3 * θ)) {K : ℕ} (hK : 1 ≤ K)
    (hodd : ⌊(2 : ℚ) ^ K * θ⌋₊ % 2 = 1) :
    T ⌊(2 : ℚ) ^ K * θ⌋₊ = ⌊3 * θ * (2 : ℚ) ^ (K - 1)⌋₊ ∨
      T ⌊(2 : ℚ) ^ K * θ⌋₊ = ⌊3 * θ * (2 : ℚ) ^ (K - 1)⌋₊ + 1 := by
  set n := ⌊(2 : ℚ) ^ K * θ⌋₊ with hndef
  have hp : (0 : ℚ) < 2 ^ K := by positivity
  have h0 : 0 ≤ θ := by
    by_contra hneg
    have : n = 0 := Nat.floor_of_nonpos (by nlinarith)
    omega
  have hn1 : (n : ℚ) ≤ 2 ^ K * θ := Nat.floor_le (by positivity)
  have hn2 : 2 ^ K * θ < n + 1 := Nat.lt_floor_add_one _
  have hTn : T n = (3 * n + 1) / 2 := by
    unfold T
    split_ifs with h
    · omega
    · rfl
  have hT2 : 2 * T n = 3 * n + 1 := by omega
  have hT2q : 2 * (T n : ℚ) = 3 * n + 1 := by exact_mod_cast hT2
  have hT1 : 1 ≤ T n := by omega
  set A := 3 * θ * (2 : ℚ) ^ (K - 1) with hAdef
  have hA2 : 2 * A = 3 * (2 ^ K * θ) := by
    rw [hAdef]
    have : (2 : ℚ) ^ K = 2 * 2 ^ (K - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hK]
    rw [this]
    ring
  have hA0 : 0 ≤ A := by positivity
  by_cases hc : (T n : ℚ) ≤ A
  · left
    symm
    rw [Nat.floor_eq_iff hA0]
    exact ⟨hc, by linarith⟩
  · right
    have hfl : ⌊A⌋₊ = T n - 1 := by
      rw [Nat.floor_eq_iff hA0]
      have hc' : ((T n - 1 : ℕ) : ℚ) = (T n : ℚ) - 1 := by
        rw [Nat.cast_sub hT1]
        simp
      rw [hc']
      constructor <;> linarith
    omega

/-- Module `U_MQ`: the expansion read from the top is also eventually periodic. -/
theorem mdig_eventually_periodic {θ : ℚ} (h1 : 1 ≤ θ) :
    ∃ a P, 0 < P ∧ ∀ i, a ≤ i → mdig θ (i + P) = mdig θ i := by
  have h0 : (0 : ℚ) ≤ θ := by linarith
  set N := θ.num.toNat with hNdef
  set d := θ.den with hddef
  have hd : 0 < d := θ.den_pos
  set r : ℕ → ℕ := fun i => 2 ^ i * N % d with hrdef
  -- the digit at position i + 1 is determined by the remainder r i
  have hdig : ∀ i, mdig θ (i + 1) = decide (2 * r i / d % 2 = 1) := by
    intro i
    rw [UMQ.mdig_eq h0, UMQ.floor_pow_mul h0, ← hNdef, ← hddef,
      show 2 ^ (i + 1) * N = 2 * (2 ^ i * N) by ring, (UMQ.step_div_mod _ _ hd).1]
  have hr : ∀ i, r (i + 1) = 2 * r i % d := by
    intro i
    simp only [hrdef]
    rw [show 2 ^ (i + 1) * N = 2 * (2 ^ i * N) by ring, (UMQ.step_div_mod _ _ hd).2]
  -- pigeonhole
  obtain ⟨j1, j2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (d + 1) => (⟨r j, Nat.mod_lt _ hd⟩ : Fin d)) (by simp)
  obtain ⟨i1, i2, hlt, hst⟩ : ∃ i1 i2 : ℕ, i1 < i2 ∧ r i1 = r i2 := by
    have heq' : r j1 = r j2 := by simpa using congrArg Fin.val heq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨j1.val, j2.val, h, heq'⟩
    · exact ⟨j2.val, j1.val, h, heq'.symm⟩
  have hper : ∀ t, r (i1 + t + (i2 - i1)) = r (i1 + t) := by
    intro t
    induction t with
    | zero => rw [show i1 + 0 + (i2 - i1) = i2 by omega, Nat.add_zero, hst]
    | succ t ih =>
      rw [show i1 + (t + 1) + (i2 - i1) = (i1 + t + (i2 - i1)) + 1 by omega,
        show i1 + (t + 1) = (i1 + t) + 1 by omega, hr, hr, ih]
  refine ⟨i1 + 1, i2 - i1, by omega, ?_⟩
  intro i hi
  obtain ⟨t, rfl⟩ : ∃ t, i = i1 + t + 1 := ⟨i - i1 - 1, by omega⟩
  rw [show i1 + t + 1 + (i2 - i1) = (i1 + t + (i2 - i1)) + 1 by omega, hdig, hdig, hper]

end MUnits

end Collatz.Buchi.R3.Z01
