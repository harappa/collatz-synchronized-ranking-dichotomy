/-
Implementation of the module `U_Q2` (no provisional proofs (markers of gaps in the proofs)).
Binary expansions of rationals with odd denominator ($\mathbb Q_{(2)}$) (the congruence used in the first lemma of the written proof, and the lemmas on pumping, on $g$, and the first half of the lemma on windows).

Tools (auxiliary lemmas in the namespace `…Z01.UQ2`):
* Representations: `OddDen q` is equivalent to "$q = a/b$ for some integer $a$ and odd $b$" (`oddDen_of_eq`, `exists_of_oddDen`).
  Even for a non-reduced representation $q = a/b$ ($b$ odd), the parity of the reduced numerator is the parity of $a$ (`num_emod_two_of_eq`).
  Hence `OddDen` is closed under sums, differences, products and integers.
* Digits: `dig z (i+1) = dig (sig z) i` (by definition), $z = \mathrm{par}(z) + 2\sigma(z)$,
  `trunc z (K+1) = d_0 + 2 · trunc (σ z) K`, and the decomposition $z = \mathrm{trunc}(z,K) + 2^K\sigma^K(z)$ (`decomp`, for every rational).
* Congruence (`trunc_T`): if $c = 2^k v$ with $v \in \mathbb Z_{(2)}$ ($c \in \mathbb Z$), then $2^k \mid c$ (`dvd_of_eq_two_pow_mul`).
* Periodicity (`sig_eventually_periodic`): $\sigma^p(z) = N_p/b$ ($b$ = the reduced denominator), $\lvert N_p\rvert \le \lvert a\rvert + b$ is preserved,
  so it cycles through finitely many values (pigeonhole, `Finite.exists_ne_map_eq_of_infinite`).
* Pumping (`exists_pump`): the value $X + 2^{\lvert x\rvert}\rho$, $\rho = Y/(1 - 2^{\lvert y\rvert})$, $\rho = Y + 2^{\lvert y\rvert}\rho$.
* The lemma on $g$ (`gQ_iter_den`): $g^\mu(z)\cdot 3^\mu b = 2^\mu(a+b) - 3^\mu b$, and the numerator is coprime to $3^\mu b$.
-/
import CollatzProof.Buchi.R3.Z01.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UQ2

/-! ### Representations and parities -/

theorem num_mul_eq {q : ℚ} {a b : ℤ} (hb : b ≠ 0) (h : q = a / b) : q.num * b = a * q.den := by
  have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [Rat.num_div_den]; exact h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [div_eq_div_iff hd hb'] at hq
  exact_mod_cast hq

theorem isCoprime_num_den (q : ℚ) : IsCoprime q.num (q.den : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  simpa [Int.gcd] using q.reduced

theorem oddDen_of_eq {q : ℚ} {a b : ℤ} (hb : b % 2 = 1) (h : q = a / b) : OddDen q := by
  have hb0 : b ≠ 0 := by omega
  have e := num_mul_eq hb0 h
  have hdvd : (q.den : ℤ) ∣ q.num * b := ⟨a, by rw [e]; ring⟩
  have hdb : (q.den : ℤ) ∣ b := (isCoprime_num_den q).symm.dvd_of_dvd_mul_left hdvd
  obtain ⟨c, hc⟩ := hdb
  have hodd : Odd b := Int.odd_iff.mpr hb
  rw [hc] at hodd
  have h1 : Odd (q.den : ℤ) := Int.Odd.of_mul_left hodd
  have h2 : Odd q.den := by exact_mod_cast h1
  exact Nat.odd_iff.mp h2

theorem num_emod_two_of_eq {q : ℚ} {a b : ℤ} (hb : b % 2 = 1) (h : q = a / b) :
    q.num % 2 = a % 2 := by
  have hb0 : b ≠ 0 := by omega
  have e := num_mul_eq hb0 h
  have hq : OddDen q := oddDen_of_eq hb h
  have hd : (q.den : ℤ) % 2 = 1 := by unfold OddDen at hq; omega
  have e1 : (q.num * b) % 2 = q.num % 2 := by
    rw [Int.mul_emod, hb, mul_one, Int.emod_emod]
  have e2 : (a * (q.den : ℤ)) % 2 = a % 2 := by
    rw [Int.mul_emod, hd, mul_one, Int.emod_emod]
  rw [← e1, e, e2]

theorem exists_of_oddDen {q : ℚ} (hq : OddDen q) : ∃ a b : ℤ, b % 2 = 1 ∧ q = a / b := by
  refine ⟨q.num, q.den, by unfold OddDen at hq; omega, ?_⟩
  rw [Int.cast_natCast, Rat.num_div_den]

/-! ### Closure properties of `OddDen` -/

theorem oddDen_intCast (n : ℤ) : OddDen (n : ℚ) :=
  oddDen_of_eq (a := n) (b := 1) (by norm_num) (by simp)

theorem oddDen_natCast (n : ℕ) : OddDen (n : ℚ) := by
  have := oddDen_intCast (n : ℤ)
  simpa using this

theorem oddDen_add {v w : ℚ} (hv : OddDen v) (hw : OddDen w) : OddDen (v + w) := by
  obtain ⟨a, b, hb, rfl⟩ := exists_of_oddDen hv
  obtain ⟨c, d, hd, rfl⟩ := exists_of_oddDen hw
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  refine oddDen_of_eq (a := a * d + c * b) (b := b * d) ?_ ?_
  · rw [Int.mul_emod, hb, hd]; norm_num
  · push_cast; field_simp

theorem oddDen_mul {v w : ℚ} (hv : OddDen v) (hw : OddDen w) : OddDen (v * w) := by
  obtain ⟨a, b, hb, rfl⟩ := exists_of_oddDen hv
  obtain ⟨c, d, hd, rfl⟩ := exists_of_oddDen hw
  refine oddDen_of_eq (a := a * c) (b := b * d) ?_ ?_
  · rw [Int.mul_emod, hb, hd]; norm_num
  · push_cast; rw [div_mul_div_comm]

theorem oddDen_neg {v : ℚ} (hv : OddDen v) : OddDen (-v) := by
  have := oddDen_mul (oddDen_intCast (-1)) hv
  simpa using this

theorem oddDen_sub {v w : ℚ} (hv : OddDen v) (hw : OddDen w) : OddDen (v - w) := by
  rw [sub_eq_add_neg]; exact oddDen_add hv (oddDen_neg hw)

/-- Parity: if $z = c + 2v$ ($v \in \mathbb Z_{(2)}$, $c \in \mathbb Z$), the parity of the reduced numerator is the parity of $c$. -/
theorem num_emod_two_add_two_mul {z v : ℚ} {c : ℤ} (hv : OddDen v) (h : z = c + 2 * v) :
    z.num % 2 = c % 2 := by
  obtain ⟨a, b, hb, rfl⟩ := exists_of_oddDen hv
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have h' : z = ((c * b + 2 * a : ℤ) : ℚ) / (b : ℚ) := by
    rw [h, eq_div_iff hb0]; push_cast; field_simp
  rw [num_emod_two_of_eq hb h', Int.add_mul_emod_self_left, Int.mul_emod, hb, mul_one, Int.emod_emod]

/-- If $c = 2^k v$ with $v \in \mathbb Z_{(2)}$, then $2^k \mid c$. -/
theorem dvd_of_eq_two_pow_mul {c : ℤ} {v : ℚ} {k : ℕ} (hv : OddDen v) (h : (c : ℚ) = 2 ^ k * v) :
    (2 : ℤ) ^ k ∣ c := by
  obtain ⟨a, b, hb, rfl⟩ := exists_of_oddDen hv
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  rw [← mul_div_assoc, eq_div_iff hb0] at h
  have h' : c * b = 2 ^ k * a := by exact_mod_cast h
  have hcop : IsCoprime ((2 : ℤ) ^ k) b := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd Int.prime_two.irreducible]
    omega
  exact hcop.dvd_of_dvd_mul_right ⟨a, h'⟩

/-! ### Basics of digits -/

theorem dig_succ (z : ℚ) (i : ℕ) : dig z (i + 1) = dig (sig z) i := rfl

theorem par_eq (z : ℚ) : par z = if dig z 0 then 1 else 0 := by
  unfold par dig
  by_cases h : z.num % 2 = 0 <;> simp [h]

theorem z_eq (z : ℚ) : z = par z + 2 * sig z := by
  unfold sig; ring

theorem trunc_zero (z : ℚ) : trunc z 0 = 0 := by simp [trunc]

theorem trunc_succ' (z : ℚ) (K : ℕ) :
    trunc z (K + 1) = (if dig z 0 then 1 else 0) + 2 * trunc (sig z) K := by
  unfold trunc
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have h : ∀ i ∈ Finset.range K, (if dig z (i + 1) then 2 ^ (i + 1) else 0) =
      2 * (if dig (sig z) i then 2 ^ i else 0) := by
    intro i _
    rw [dig_succ]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h, pow_zero, add_comm]

theorem digWord_succ (z : ℚ) (K : ℕ) : digWord z (K + 1) = dig z 0 :: digWord (sig z) K := by
  unfold digWord
  rw [List.ofFn_succ]
  rfl

theorem decomp (z : ℚ) (K : ℕ) : z = (trunc z K : ℚ) + 2 ^ K * sig^[K] z := by
  induction K generalizing z with
  | zero => simp [trunc_zero]
  | succ K ih =>
    have h1 := z_eq z
    have h2 := ih (sig z)
    have h3 := par_eq z
    rw [trunc_succ', Function.iterate_succ_apply]
    push_cast
    linear_combination h1 + 2 * h2 + h3

theorem oddDen_sig_iter : ∀ (K : ℕ) {z : ℚ}, OddDen z → OddDen (sig^[K] z)
  | 0, _, hz => hz
  | K + 1, z, hz => by
    rw [Function.iterate_succ_apply]
    apply oddDen_sig_iter K
    obtain ⟨a, b, hb, rfl⟩ := exists_of_oddDen hz
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    have hp := num_emod_two_of_eq hb (rfl : (a : ℚ) / b = a / b)
    unfold sig par
    rw [hp]
    split_ifs with h
    · refine oddDen_of_eq (a := a / 2) hb ?_
      have : (a : ℚ) = 2 * ((a / 2 : ℤ) : ℚ) := by exact_mod_cast (show a = 2 * (a / 2) by omega)
      rw [this]; ring
    · refine oddDen_of_eq (a := (a - b) / 2) hb ?_
      have e : (a : ℚ) - b = 2 * (((a - b) / 2 : ℤ) : ℚ) := by
        exact_mod_cast (show a - b = 2 * ((a - b) / 2) by omega)
      have e2 : (a : ℚ) / b * b = a := div_mul_cancel₀ _ hb0
      rw [eq_div_iff hb0]
      linear_combination (1 / 2 : ℚ) * e2 + (1 / 2 : ℚ) * e

/-- Appending one digit: if $v \in \mathbb Z_{(2)}$, digit 0 of $c + 2v$ is $c$, and $\sigma(c + 2v) = v$. -/
theorem digit_step {v : ℚ} (hv : OddDen v) (c : Bool) :
    dig ((c.toNat : ℚ) + 2 * v) 0 = c ∧ sig ((c.toNat : ℚ) + 2 * v) = v := by
  have hp : ((c.toNat : ℚ) + 2 * v).num % 2 = (c.toNat : ℤ) % 2 :=
    num_emod_two_add_two_mul (c := (c.toNat : ℤ)) hv (by push_cast; ring)
  cases c
  · simp only [Bool.toNat_false, Nat.cast_zero, Int.zero_emod] at hp ⊢
    refine ⟨?_, ?_⟩
    · unfold dig
      rw [Function.iterate_zero_apply, hp]
      decide
    · unfold sig par
      rw [ite_eq_left hp]; ring
  · simp only [Bool.toNat_true, Nat.cast_one] at hp ⊢
    have hp' : ((1 : ℚ) + 2 * v).num % 2 = 1 := by rw [hp]; rfl
    refine ⟨by simp [dig, hp'], ?_⟩
    unfold sig par
    rw [ite_eq_right (by rw [hp']; norm_num)]; ring

/-- The value of a word (from the bottom). -/
def bval : List Bool → ℕ
  | [] => 0
  | b :: w => b.toNat + 2 * bval w

/-- A prefix word `w` and an element `r` of $\mathbb Z_{(2)}$: the expansion of $\mathrm{bval}(w) + 2^{\lvert w\rvert} r$ is `w` followed by the expansion of `r`. -/
theorem dig_prefix : ∀ (w : List Bool) {r : ℚ}, OddDen r →
    OddDen ((bval w : ℚ) + 2 ^ w.length * r) ∧
    (∀ i (h : i < w.length), dig ((bval w : ℚ) + 2 ^ w.length * r) i = w[i]) ∧
    (∀ i, dig ((bval w : ℚ) + 2 ^ w.length * r) (w.length + i) = dig r i)
  | [], r, hr => by
    have e : ((bval [] : ℕ) : ℚ) + 2 ^ ([] : List Bool).length * r = r := by simp [bval]
    rw [e]
    exact ⟨hr, fun i h => absurd h (Nat.not_lt_zero _), fun i => by simp⟩
  | b :: w, r, hr => by
    obtain ⟨h0, h1, h2⟩ := dig_prefix w hr
    have heq : ((bval (b :: w) : ℕ) : ℚ) + 2 ^ (b :: w).length * r =
        (b.toNat : ℚ) + 2 * ((bval w : ℚ) + 2 ^ w.length * r) := by
      simp only [bval, List.length_cons]; push_cast; ring
    rw [heq]
    obtain ⟨hd0, hs⟩ := digit_step h0 b
    refine ⟨oddDen_add (oddDen_natCast _) (oddDen_mul (oddDen_natCast 2) h0), ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simpa using hd0
      | succ i =>
        rw [dig_succ, hs]
        simpa using h1 i (by simp at hi; omega)
    · intro i
      rw [List.length_cons, show w.length + 1 + i = (w.length + i) + 1 by omega, dig_succ, hs]
      exact h2 i

end UQ2

/-! ## Module `U_Q2`: binary expansions of rationals with odd denominator -/

section Q2

theorem oddDen_TQ {z : ℚ} (hz : OddDen z) : OddDen (TQ z) := by
  obtain ⟨a, b, hb, rfl⟩ := UQ2.exists_of_oddDen hz
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hp := UQ2.num_emod_two_of_eq hb (rfl : (a : ℚ) / b = a / b)
  unfold TQ
  rw [hp]
  split_ifs with h
  · refine UQ2.oddDen_of_eq (a := a / 2) hb ?_
    have : (a : ℚ) = 2 * ((a / 2 : ℤ) : ℚ) := by exact_mod_cast (show a = 2 * (a / 2) by omega)
    rw [this]; ring
  · refine UQ2.oddDen_of_eq (a := (3 * a + b) / 2) hb ?_
    have e : 3 * (a : ℚ) + b = 2 * (((3 * a + b) / 2 : ℤ) : ℚ) := by
      exact_mod_cast (show 3 * a + b = 2 * ((3 * a + b) / 2) by omega)
    have e2 : (a : ℚ) / b * b = a := div_mul_cancel₀ _ hb0
    rw [eq_div_iff hb0]
    linear_combination (3 / 2 : ℚ) * e2 + (1 / 2 : ℚ) * e

theorem oddDen_sig {z : ℚ} (hz : OddDen z) : OddDen (sig z) :=
  UQ2.oddDen_sig_iter 1 hz

theorem oddDen_two_mul {z : ℚ} (hz : OddDen z) : OddDen (2 * z) :=
  UQ2.oddDen_mul (UQ2.oddDen_natCast 2) hz

theorem oddDen_gQ {z : ℚ} (hz : OddDen z) : OddDen (gQ z) := by
  obtain ⟨a, b, hb, rfl⟩ := UQ2.exists_of_oddDen hz
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  refine UQ2.oddDen_of_eq (a := 2 * a - b) (b := 3 * b) ?_ ?_
  · omega
  · unfold gQ; push_cast; field_simp

theorem TQ_two_mul {z : ℚ} (hz : OddDen z) : TQ (2 * z) = z := by
  obtain ⟨a, b, hb, rfl⟩ := UQ2.exists_of_oddDen hz
  have hp : (2 * ((a : ℚ) / b)).num % 2 = (2 * a) % 2 :=
    UQ2.num_emod_two_of_eq hb (by push_cast; ring)
  unfold TQ
  rw [ite_eq_left (by rw [hp]; omega)]
  ring

theorem TQ_gQ {z : ℚ} (hz : OddDen z) : TQ (gQ z) = z := by
  obtain ⟨a, b, hb, rfl⟩ := UQ2.exists_of_oddDen hz
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hp : (gQ ((a : ℚ) / b)).num % 2 = (2 * a - b) % 2 :=
    UQ2.num_emod_two_of_eq (b := 3 * b) (by omega) (by unfold gQ; push_cast; field_simp)
  unfold TQ
  rw [ite_eq_right (by rw [hp]; omega)]
  unfold gQ
  ring

theorem trunc_lt (z : ℚ) (K : ℕ) : trunc z K < 2 ^ K := by
  induction K generalizing z with
  | zero => simp [UQ2.trunc_zero]
  | succ K ih =>
    rw [UQ2.trunc_succ', pow_succ]
    have := ih (sig z)
    split_ifs <;> omega

/-- The congruence used in the first lemma of the written proof: if $n \equiv \rho \pmod{2^K}$, then $T(n) \equiv T(\rho) \pmod{2^{K-1}}$. -/
theorem trunc_T {z : ℚ} (hz : OddDen z) {K n : ℕ} (hK : 1 ≤ K) (hn : n % 2 ^ K = trunc z K) :
    T n % 2 ^ (K - 1) = trunc (TQ z) (K - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hnq : (n : ℚ) = trunc z (k + 1) + 2 ^ (k + 1) * ((n / 2 ^ (k + 1) : ℕ) : ℚ) := by
    have := Nat.mod_add_div n (2 ^ (k + 1))
    rw [hn] at this
    exact_mod_cast this.symm
  have hdec := UQ2.decomp z (k + 1)
  obtain ⟨u, hu, hzu⟩ : ∃ u, OddDen u ∧ z = n + 2 ^ (k + 1) * u :=
    ⟨sig^[k + 1] z - ((n / 2 ^ (k + 1) : ℕ) : ℚ),
      UQ2.oddDen_sub (UQ2.oddDen_sig_iter _ hz) (UQ2.oddDen_natCast _),
      by linear_combination hdec - hnq⟩
  have hu2 : OddDen (2 ^ k * u) := by
    have := UQ2.oddDen_mul (UQ2.oddDen_natCast (2 ^ k)) hu
    simpa using this
  have hpar : z.num % 2 = (n : ℤ) % 2 :=
    UQ2.num_emod_two_add_two_mul (c := (n : ℤ)) hu2 (by rw [hzu]; push_cast; ring)
  obtain ⟨u', hu', hTz⟩ : ∃ u', OddDen u' ∧ TQ z = (T n : ℚ) + 2 ^ k * u' := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hT : 2 * T n = n := by unfold T; rw [ite_eq_left h0]; omega
      have hT' : (2 : ℚ) * (T n : ℚ) = n := by exact_mod_cast hT
      refine ⟨u, hu, ?_⟩
      unfold TQ
      rw [ite_eq_left (by omega)]
      linear_combination (1 / 2 : ℚ) * hzu - (1 / 2 : ℚ) * hT'
    · have hT : 2 * T n = 3 * n + 1 := by unfold T; rw [ite_eq_right (by omega)]; omega
      have hT' : (2 : ℚ) * (T n : ℚ) = 3 * n + 1 := by exact_mod_cast hT
      refine ⟨3 * u, UQ2.oddDen_mul (UQ2.oddDen_natCast 3) hu, ?_⟩
      unfold TQ
      rw [ite_eq_right (by omega)]
      linear_combination (3 / 2 : ℚ) * hzu - (1 / 2 : ℚ) * hT'
  have hdec2 := UQ2.decomp (TQ z) k
  have hw' := UQ2.oddDen_sig_iter k (oddDen_TQ hz)
  have hdiv : (2 : ℤ) ^ k ∣ (T n : ℤ) - (trunc (TQ z) k : ℤ) :=
    UQ2.dvd_of_eq_two_pow_mul (v := sig^[k] (TQ z) - u') (UQ2.oddDen_sub hw' hu')
      (by push_cast; linear_combination hdec2 - hTz)
  have hmod : trunc (TQ z) k ≡ T n [MOD 2 ^ k] := by
    rw [Nat.modEq_iff_dvd]; push_cast; exact hdiv
  rw [← hmod, Nat.mod_eq_of_lt (trunc_lt _ _)]

/-- The word of the point $n_K$ of the first lemma of the written proof. -/
theorem bits_trunc_add (z : ℚ) (K : ℕ) : Nat.bits (trunc z K + 2 ^ K) = digWord z K ++ [true] := by
  induction K generalizing z with
  | zero => simp [UQ2.trunc_zero, digWord]
  | succ K ih =>
    rw [UQ2.trunc_succ', UQ2.digWord_succ, List.cons_append, ← ih (sig z)]
    have hpos : trunc (sig z) K + 2 ^ K ≠ 0 := by positivity
    cases h : dig z 0
    · rw [show (if false = true then 1 else 0) + 2 * trunc (sig z) K + 2 ^ (K + 1) =
          2 * (trunc (sig z) K + 2 ^ K) by simp; ring]
      exact Nat.bit0_bits _ hpos
    · rw [show (if true = true then 1 else 0) + 2 * trunc (sig z) K + 2 ^ (K + 1) =
          2 * (trunc (sig z) K + 2 ^ K) + 1 by simp; ring]
      exact Nat.bit1_bits _

/-- The beginning of the word of a number whose lower `K` digits agree with `z`. -/
theorem bits_take_of_mod (z : ℚ) {K n : ℕ} (hK : 2 ^ K ≤ n) (hn : n % 2 ^ K = trunc z K) :
    (Nat.bits n).take K = digWord z K := by
  induction K generalizing z n with
  | zero => simp [digWord]
  | succ K ih =>
    obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 2 ∧ n = 2 * m + r :=
      ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    have hdiv : (2 * m + r) / 2 = m := by omega
    have hmod2 : (2 * m + r) % 2 = r := by omega
    have hmod : (2 * m + r) % 2 ^ (K + 1) = r + 2 * (m % 2 ^ K) := by
      rw [pow_succ', Nat.mod_mul, hmod2, hdiv]
    rw [hmod, UQ2.trunc_succ'] at hn
    have hm : 2 ^ K ≤ m := by rw [pow_succ] at hK; omega
    have hm0 : m ≠ 0 := by have := Nat.one_le_two_pow (n := K); omega
    rw [UQ2.digWord_succ]
    cases h : dig z 0
    · rw [h, ite_eq_right (by simp)] at hn
      have hr0 : r = 0 := by omega
      have h1 : m % 2 ^ K = trunc (sig z) K := by omega
      subst hr0
      rw [← ih (sig z) hm h1, add_zero, Nat.bit0_bits m hm0]; rfl
    · rw [h, ite_eq_left rfl] at hn
      have hr1 : r = 1 := by omega
      have h1 : m % 2 ^ K = trunc (sig z) K := by omega
      subst hr1
      rw [← ih (sig z) hm h1, Nat.bit1_bits m]; rfl

/-- The expansion is eventually periodic (the orbit of $\sigma$ is). -/
theorem sig_eventually_periodic {z : ℚ} (hz : OddDen z) :
    ∃ a P, 0 < P ∧ sig^[a + P] z = sig^[a] z := by
  set b : ℤ := (z.den : ℤ) with hbdef
  have hb : b % 2 = 1 := by unfold OddDen at hz; omega
  have hbpos : 0 < b := by have := z.den_pos; omega
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hbpos.ne'
  set M : ℤ := |z.num| + b with hM
  have hn1 : z.num ≤ |z.num| := le_abs_self _
  have hn2 : -|z.num| ≤ z.num := neg_abs_le _
  have key : ∀ p, ∃ N : ℤ, -M ≤ N ∧ N ≤ M ∧ sig^[p] z = N / b := by
    intro p
    induction p with
    | zero =>
      refine ⟨z.num, by omega, by omega, ?_⟩
      rw [Function.iterate_zero_apply, hbdef, Int.cast_natCast, Rat.num_div_den]
    | succ p ih =>
      obtain ⟨N, h1, h2, hN⟩ := ih
      rw [Function.iterate_succ_apply', hN]
      have hp := UQ2.num_emod_two_of_eq hb (rfl : (N : ℚ) / b = N / b)
      unfold sig par
      rw [hp]
      split_ifs with hN2
      · refine ⟨N / 2, by omega, by omega, ?_⟩
        have : (N : ℚ) = 2 * ((N / 2 : ℤ) : ℚ) := by exact_mod_cast (show N = 2 * (N / 2) by omega)
        rw [this]; ring
      · refine ⟨(N - b) / 2, by omega, by omega, ?_⟩
        have e : (N : ℚ) - b = 2 * (((N - b) / 2 : ℤ) : ℚ) := by
          exact_mod_cast (show N - b = 2 * ((N - b) / 2) by omega)
        have e2 : (N : ℚ) / b * b = N := div_mul_cancel₀ _ hb0
        rw [eq_div_iff hb0]
        linear_combination (1 / 2 : ℚ) * e2 + (1 / 2 : ℚ) * e
  set S : Finset ℚ := (Finset.Icc (-M) M).image (fun N : ℤ => (N : ℚ) / b) with hS
  have hmem : ∀ p, sig^[p] z ∈ S := by
    intro p
    obtain ⟨N, h1, h2, hN⟩ := key p
    exact Finset.mem_image.mpr ⟨N, Finset.mem_Icc.mpr ⟨h1, h2⟩, hN.symm⟩
  obtain ⟨x, y, hxy, hf⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun p : ℕ => (⟨sig^[p] z, hmem p⟩ : S))
  have hf' : sig^[x] z = sig^[y] z := congrArg Subtype.val hf
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y - x, by omega, by rw [Nat.add_sub_cancel' h.le]; exact hf'.symm⟩
  · exact ⟨y, x - y, by omega, by rw [Nat.add_sub_cancel' h.le]; exact hf'⟩

/-- The pumping lemma of the written proof: the value of $x y^\infty$. -/
theorem exists_pump (x y : List Bool) (hy : y ≠ []) :
    ∃ z, OddDen z ∧ ∀ i, dig z i = pumpS x y i := by
  have hL : 1 ≤ y.length := List.length_pos_iff.mpr hy
  have hden : ((1 : ℤ) - 2 ^ y.length) % 2 = 1 := by
    have : (2 : ℤ) ^ y.length = 2 * 2 ^ (y.length - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have hden0 : ((((1 : ℤ) - 2 ^ y.length : ℤ)) : ℚ) ≠ 0 := by
    exact_mod_cast (show (1 : ℤ) - 2 ^ y.length ≠ 0 by omega)
  set ρ : ℚ := (((UQ2.bval y : ℕ) : ℤ) : ℚ) / ((((1 : ℤ) - 2 ^ y.length : ℤ)) : ℚ) with hρdef
  have hρ : OddDen ρ := UQ2.oddDen_of_eq hden rfl
  have hfix : ((UQ2.bval y : ℕ) : ℚ) + 2 ^ y.length * ρ = ρ := by
    have h : ρ * ((((1 : ℤ) - 2 ^ y.length : ℤ)) : ℚ) = (((UQ2.bval y : ℕ) : ℤ) : ℚ) :=
      div_mul_cancel₀ _ hden0
    push_cast at h
    linear_combination -h
  obtain ⟨-, hpre1, hpre2⟩ := UQ2.dig_prefix y hρ
  rw [hfix] at hpre1 hpre2
  have hper : ∀ i, dig ρ i = y.getD (i % y.length) false := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases hi : i < y.length
      · rw [Nat.mod_eq_of_lt hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some]
        exact hpre1 i hi
      · obtain ⟨j, rfl⟩ : ∃ j, i = y.length + j := ⟨i - y.length, by omega⟩
        rw [hpre2 j, ih j (by omega), Nat.add_mod_left]
  obtain ⟨hz, hx1, hx2⟩ := UQ2.dig_prefix x hρ
  refine ⟨_, hz, fun i => ?_⟩
  unfold pumpS
  split_ifs with hi
  · exact hx1 i hi
  · obtain ⟨j, rfl⟩ : ∃ j, i = x.length + j := ⟨i - x.length, by omega⟩
    rw [hx2 j, hper j, Nat.add_sub_cancel_left]

/-- The formula and the reduced denominator in the lemma on $g$ of the written proof: if $3 \nmid a_1 + b$, the reduced denominator of $g^\mu(x_1)$ is exactly $3^\mu b$. -/
theorem gQ_iter_den {x1 : ℚ} (hx : OddDen x1) (h3 : ¬ (3 : ℤ) ∣ x1.num + x1.den) (μ : ℕ) :
    (gQ^[μ] x1).den = 3 ^ μ * x1.den := by
  set a : ℤ := x1.num with ha
  set b : ℤ := (x1.den : ℤ) with hbdef
  have hb : b % 2 = 1 := by unfold OddDen at hx; omega
  have hbpos : 0 < b := by have := x1.den_pos; omega
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hbpos.ne'
  have hxb : x1 * b = a := by
    rw [hbdef, ha, Int.cast_natCast]; exact Rat.mul_den_eq_num x1
  -- the formula: $g^\mu(x_1)\cdot 3^\mu b = 2^\mu(a+b) - 3^\mu b$
  have hform : ∀ μ : ℕ, gQ^[μ] x1 * (3 ^ μ * b) = 2 ^ μ * (a + b) - 3 ^ μ * b := by
    intro μ
    induction μ with
    | zero => simp only [Function.iterate_zero_apply, pow_zero, one_mul]; rw [hxb]; ring
    | succ μ ih =>
      rw [Function.iterate_succ_apply',
        show gQ (gQ^[μ] x1) = (2 * gQ^[μ] x1 - 1) / 3 from rfl, pow_succ, pow_succ]
      linear_combination 2 * ih
  set N : ℤ := 2 ^ μ * (a + b) - 3 ^ μ * b with hN
  set D : ℤ := 3 ^ μ * b with hD
  have hDpos : 0 < D := by positivity
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hG : gQ^[μ] x1 = (N : ℚ) / D := by
    rw [eq_div_iff hD0, hN, hD]; push_cast; exact hform μ
  -- coprimality
  have hab : IsCoprime a b := UQ2.isCoprime_num_den x1
  have h2b : IsCoprime ((2 : ℤ) ^ μ) b := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd Int.prime_two.irreducible]
    omega
  have hNb : IsCoprime N b := by
    have h1 : IsCoprime (2 ^ μ * a) b := IsCoprime.mul_left h2b hab
    have e : N = 2 ^ μ * a + b * (2 ^ μ - 3 ^ μ) := by rw [hN]; ring
    rw [e]
    exact h1.add_mul_left_left _
  have hN3 : IsCoprime N ((3 : ℤ) ^ μ) := by
    rcases Nat.eq_zero_or_pos μ with h0 | hpos
    · rw [h0, pow_zero]; exact isCoprime_one_right
    · apply IsCoprime.pow_right
      apply IsCoprime.symm
      rw [Irreducible.coprime_iff_not_dvd Int.prime_three.irreducible]
      intro hdvd
      have h33 : (3 : ℤ) ∣ 3 ^ μ * b := Dvd.dvd.mul_right (dvd_pow_self 3 hpos.ne') b
      have h2 : (3 : ℤ) ∣ 2 ^ μ * (a + b) := by
        have : 2 ^ μ * (a + b) = N + 3 ^ μ * b := by rw [hN]; ring
        rw [this]; exact dvd_add hdvd h33
      rcases Int.prime_three.dvd_or_dvd h2 with h | h
      · have := Int.prime_three.dvd_of_dvd_pow h
        omega
      · exact h3 h
  have hND : IsCoprime N D := by rw [hD]; exact IsCoprime.mul_right hN3 hNb
  have hcop : Nat.Coprime N.natAbs D.natAbs := by
    have := Int.isCoprime_iff_gcd_eq_one.mp hND
    simpa [Int.gcd] using this
  have hden := Rat.den_div_eq_of_coprime hDpos hcop
  rw [← hG, hD, hbdef] at hden
  exact_mod_cast hden

theorem den_two_mul {x0 : ℚ} (hx : OddDen x0) : (2 * x0).den = x0.den := by
  have hbpos : (0 : ℤ) < (x0.den : ℤ) := by have := x0.den_pos; omega
  have e : 2 * x0 = ((2 * x0.num : ℤ) : ℚ) / ((x0.den : ℤ) : ℚ) := by
    push_cast; rw [mul_div_assoc, Rat.num_div_den]
  have hcop : Nat.Coprime (2 * x0.num).natAbs (x0.den : ℤ).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    refine Nat.Coprime.mul_left ?_ x0.reduced
    change Nat.Coprime 2 x0.den
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    unfold OddDen at hx; omega
  have := Rat.den_div_eq_of_coprime hbpos hcop
  rw [← e] at this
  exact_mod_cast this

/-- The choice of $x_1$ in the lemma on $g$ of the written proof. -/
theorem choose_x1 {x0 : ℚ} (hx : OddDen x0) :
    (¬ (3 : ℤ) ∣ x0.num + x0.den) ∨ ¬ (3 : ℤ) ∣ (2 * x0).num + (2 * x0).den := by
  have hbpos : (0 : ℤ) < (x0.den : ℤ) := by have := x0.den_pos; omega
  have e : 2 * x0 = ((2 * x0.num : ℤ) : ℚ) / ((x0.den : ℤ) : ℚ) := by
    push_cast; rw [mul_div_assoc, Rat.num_div_den]
  have hcop : Nat.Coprime (2 * x0.num).natAbs (x0.den : ℤ).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    refine Nat.Coprime.mul_left ?_ x0.reduced
    change Nat.Coprime 2 x0.den
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    unfold OddDen at hx; omega
  have hnum : (2 * x0).num = 2 * x0.num := by rw [e]; exact Rat.num_div_eq_of_coprime hbpos hcop
  have hden : (2 * x0).den = x0.den := den_two_mul hx
  rw [hnum, hden]
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.mp hc
  rw [not_not] at h1 h2
  have ha : (3 : ℤ) ∣ x0.num := by omega
  have hb : (3 : ℤ) ∣ (x0.den : ℤ) := by omega
  have hg := Int.dvd_gcd ha hb
  have hg1 : Int.gcd x0.num (x0.den : ℤ) = 1 := by simpa [Int.gcd] using x0.reduced
  rw [hg1] at hg
  norm_num at hg

end Q2

end Collatz.Buchi.R3.Z01
