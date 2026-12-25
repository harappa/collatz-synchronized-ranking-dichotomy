/-
Implementation of module `U_GOOD` of `R3/F28a` (additive cells over `TransCh.transCh`).


Source: in the written proof, `F28a.gAut_stmt`, `F28a.gPow_stmt`, and 2-adic richness
(the Terras bijection, `F28a.rich_stmt`, and the start of the auxiliary part).

Outline:
* `gAut_thm`: to `Y2U.goodAut` (any base; for bases that are not powers of 2 the hypotheses are contradictory), pass $K_M$ via
  `AutoWF2e.orbit_bdd_upto` (boundedness of the orbits of $z \le k^N(k^{N+1}+1)$) and the length difference via `Y2U.len_add_of_far`
  ($n := N$, $y \ge D(x+1)$).
* `gPow_thm`: $T^i(a2^m) = a2^{m-i}$ ($i \le m$), and the boundedness of the orbit of $a$, `AutoWF2e.orbit_bdd`.
* `rich_lift`: induction on $j$. If step $j$ is even, replace $r$ by $r + 2^j$ (`Drift2.shadow` with $D = 1$:
  $3^{q}$ (odd) is added to the numerator at step $j$, and the parities of the first $j$ steps do not change, by `Drift2.q_agree`).
* `rich_thm`: take $j$ with $(3/2)^j > 2C3^c$ and $j \ge c + 1$, using the Bernoulli-type bound $2^n(n+2) \le 2\cdot3^n$;
  the class $r$ by `rich_lift`, $z$ by richness, $q(z, j) = q(r, j) \ge j - c \ge 1$ by `q_congr_mod`, hence $z \ge 1$
  (`Drift2.q_zero_left`); `three_pow_q_le` and $\mathrm{Exc}_C(z)$ give $3^{j-c} \le 2C2^j$, a contradiction.
* `classDense_infinite`: the elements in the class $r' := (r_1 \bmod 2^c) + 2^cN$ modulo $2^{c+N}$ ($0 \le r' < 2^{c+N}$, $r' \ge N$)
  are at least $r'$.
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.Y2U.U_GAut
import CollatzProof.Buchi.AutoWF2e

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

namespace UGOOD

/-- The Bernoulli-type inequality $2^n(n + 2) \le 2\cdot3^n$ ($(3/2)^n \ge 1 + n/2$). -/
lemma two_pow_mul_le (n : ℕ) : 2 ^ n * (n + 2) ≤ 2 * 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h23 : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by norm_num) n
    rw [pow_succ, pow_succ]
    nlinarith

/-- For any $K$ and $c$ there is $j \ge c + 1$ with $2^jK < 3^j$. -/
lemma exists_three_pow_gt (K c : ℕ) : ∃ j, c + 1 ≤ j ∧ 2 ^ j * K < 3 ^ j := by
  refine ⟨2 * K + c + 1, by omega, ?_⟩
  set j := 2 * K + c + 1
  have h1 := two_pow_mul_le j
  have h2 : 0 < 2 ^ j := Nat.two_pow_pos j
  have h3 : 2 ^ j * (2 * K) < 2 ^ j * (j + 2) := Nat.mul_lt_mul_of_pos_left (by omega) h2
  nlinarith

/-- Natural-number remainders and integer congruence: `z % 2^j = z' % 2^j` and `(z : ℤ) ≡ z' [ZMOD 2^j]`. -/
lemma natMod_of_intModEq (j z z' : ℕ) (h : (z : ℤ) ≡ z' [ZMOD 2 ^ j]) : z % 2 ^ j = z' % 2 ^ j := by
  unfold Int.ModEq at h
  exact_mod_cast h

end UGOOD

/-- Lemma `F28a.gAut_stmt`. From `Y2U.goodAut` (any base; the length difference for $D \ge k^{N+2}$ via `Y2U.len_add_of_far`) and
`AutoWF2e.orbit_bdd_upto` (boundedness of the orbits of short numbers). -/
theorem gAut_thm : gAut_stmt.{v} := by
  intro R hB τ hτ k hk RA N hN hsub D hD
  obtain ⟨htrans, hwf, hdesc⟩ := hB
  obtain ⟨KM, hKM⟩ := AutoWF2e.orbit_bdd_upto hwf hdesc
    (k ^ Fintype.card τ * (k ^ (Fintype.card τ + 1) + 1))
  refine ⟨KM, ?_⟩
  intro C x hx y hy n
  obtain ⟨hRA, hFD⟩ := hy
  exact Y2U.goodAut hk N htrans hdesc KM hKM C x
    (fun z hz => hsub z x ((hN z x).mp hz)) hx y ((hN y x).mpr hRA)
    (Y2U.len_add_of_far hk (Fintype.card τ) D x y hD hFD) n

/-- An orbit with only even steps: $T^i(a2^m) = a2^{m-i}$ ($i \le m$). -/
theorem iterate_T_mul_two_pow (a m : ℕ) : ∀ i, i ≤ m → T^[i] (a * 2 ^ m) = a * 2 ^ (m - i) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h : m - i = (m - (i + 1)) + 1 := by omega
    rw [h, pow_succ]
    unfold T
    have h2 : a * (2 ^ (m - (i + 1)) * 2) % 2 = 0 := by
      rw [← mul_assoc]; exact Nat.mul_mod_left _ _
    rw [ite_eq_left h2, ← mul_assoc, Nat.mul_div_cancel _ (by norm_num)]

/-- Lemma `F28a.gPow_stmt`. $K_a := \max_n T^n(a)$ (`AutoWF2e.orbit_bdd`). -/
theorem gPow_thm : gPow_stmt := by
  intro R hwf hdesc a _
  obtain ⟨B, hB⟩ := AutoWF2e.orbit_bdd hwf hdesc a
  refine ⟨B, ?_⟩
  intro C x _ y hy n
  obtain ⟨m, rfl⟩ := hy
  rcases le_or_gt n m with hnm | hnm
  · rw [iterate_T_mul_two_pow a m n hnm]
    have : a * 2 ^ (m - n) ≤ a * 2 ^ m :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  · have h1 : n = (n - m) + m := by omega
    rw [h1, Function.iterate_add_apply, iterate_T_mul_two_pow a m m le_rfl, Nat.sub_self, pow_zero,
      mul_one]
    have := hB (n - m)
    omega

/-- One side of the Terras bijection (the existence side of "by the bijection … there is exactly one class $r$" in the paper's proof of `F28a.rich_stmt`):
if $c \le j$, there is $r$ agreeing with $r_0$ modulo $2^c$ whose first $j$ steps contain at least $j - c$ odd steps. -/
theorem rich_lift (c r0 j : ℕ) (hcj : c ≤ j) :
    ∃ r : ℕ, r % 2 ^ c = r0 % 2 ^ c ∧ j - c ≤ Drift2.q (r : ℤ) 1 j := by
  induction j, hcj using Nat.le_induction with
  | base => exact ⟨r0, rfl, by omega⟩
  | succ j hcj ih =>
    obtain ⟨r, hr, hq⟩ := ih
    by_cases ho : Drift2.odd (r : ℤ) 1 j
    · refine ⟨r, hr, ?_⟩
      have : Drift2.q (r : ℤ) 1 (j + 1) = Drift2.q (r : ℤ) 1 j + 1 := by
        simp only [Drift2.q, ite_eq_left ho]
      omega
    · refine ⟨r + 2 ^ j, ?_, ?_⟩
      · obtain ⟨d, hd⟩ : 2 ^ c ∣ 2 ^ j := Nat.pow_dvd_pow 2 hcj
        rw [hd, Nat.add_mul_mod_self_left]
        exact hr
      · have hcast : ((r + 2 ^ j : ℕ) : ℤ) = (r : ℤ) + 2 ^ j * 1 := by push_cast; ring
        have hqa : Drift2.q ((r : ℤ) + 2 ^ j * 1) 1 j = Drift2.q (r : ℤ) 1 j :=
          Drift2.q_agree 1 (by norm_num) (r : ℤ) 1 j j le_rfl
        have hsh := Drift2.shadow 1 (by norm_num) j (r : ℤ) 1
        have hodd' : Drift2.odd ((r : ℤ) + 2 ^ j * 1) 1 j := by
          unfold Drift2.odd at ho ⊢
          rw [hsh]
          have h3 : (3 : ℤ) ^ Drift2.q (r : ℤ) 1 j % 2 = 1 :=
            Int.odd_iff.mp (Odd.pow (Int.odd_iff.mpr (by norm_num)))
          omega
        rw [hcast]
        have : Drift2.q ((r : ℤ) + 2 ^ j * 1) 1 (j + 1) =
            Drift2.q ((r : ℤ) + 2 ^ j * 1) 1 j + 1 := by
          simp only [Drift2.q, ite_eq_left hodd']
        omega

/-- The number of odd steps among the first $j$ steps is determined by the class modulo $2^j$ (`Drift2.q_agree`). -/
theorem q_congr_mod (j z z' : ℕ) (h : z % 2 ^ j = z' % 2 ^ j) :
    Drift2.q (z : ℤ) 1 j = Drift2.q (z' : ℤ) 1 j := by
  have key : ∀ y : ℕ, Drift2.q (y : ℤ) 1 j = Drift2.q ((y % 2 ^ j : ℕ) : ℤ) 1 j := by
    intro y
    have hy : (y : ℤ) = ((y % 2 ^ j : ℕ) : ℤ) + 2 ^ j * ((y / 2 ^ j : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mod_add_div y (2 ^ j)).symm
    rw [hy]
    exact Drift2.q_agree 1 (by norm_num) _ _ j j le_rfl
  rw [key z, key z', h]

/-- The lower-bound side of part (a) of the identity lemma of the accompanying paper: $3^{q}z \le 2^jT^j(z)$ (`Drift2.identity`, $S \ge 0$). -/
theorem three_pow_q_le (j z : ℕ) : 3 ^ Drift2.q (z : ℤ) 1 j * z ≤ 2 ^ j * T^[j] z := by
  have h := Drift2.identity (z : ℤ) 1 (by norm_num) j
  rw [Drift2.num_nat] at h
  have hS : (0 : ℤ) ≤ 1 * (Drift2.S (z : ℤ) 1 j : ℤ) := by positivity
  have : ((3 ^ Drift2.q (z : ℤ) 1 j * z : ℕ) : ℤ) ≤ ((2 ^ j * T^[j] z : ℕ) : ℤ) := by
    push_cast
    rw [h]
    linarith
  exact_mod_cast this

/-- Lemma `F28a.rich_stmt`. -/
theorem rich_thm : rich_stmt := by
  intro R C x Z hZ hrich hexc
  obtain ⟨c, r0, hr⟩ := hrich
  obtain ⟨j, hcj, hj⟩ := UGOOD.exists_three_pow_gt (2 * C * 3 ^ c) c
  have hP : (0 : ℤ) < 2 ^ c := by positivity
  have hr0nn : (0 : ℤ) ≤ r0 % 2 ^ c := Int.emod_nonneg _ (ne_of_gt hP)
  obtain ⟨r, hrc, hrq⟩ := rich_lift c (r0 % 2 ^ c).toNat j (by omega)
  have hrmod : (r : ℤ) ≡ r0 [ZMOD 2 ^ c] := by
    unfold Int.ModEq
    have h1 : ((r % 2 ^ c : ℕ) : ℤ) = (((r0 % 2 ^ c).toNat % 2 ^ c : ℕ) : ℤ) := by rw [hrc]
    push_cast at h1
    rw [h1, Int.toNat_of_nonneg hr0nn, Int.emod_emod]
  obtain ⟨z, hzZ, hzr⟩ := hr j (by omega) r hrmod
  have hzr' : z % 2 ^ j = r % 2 ^ j := UGOOD.natMod_of_intModEq j z r hzr
  have hqz : j - c ≤ Drift2.q (z : ℤ) 1 j := by rw [q_congr_mod j z r hzr']; exact hrq
  have hz1 : 1 ≤ z := by
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · exfalso
      subst h0
      have := Drift2.q_zero_left 1 j
      simp only [Nat.cast_zero] at hqz
      omega
    · exact h0
  have hle := three_pow_q_le j z
  have hexcz : T^[j] z ≤ C * (z + 1) := hexc z (hZ z hzZ) j
  have hq3 : 3 ^ (j - c) ≤ 3 ^ Drift2.q (z : ℤ) 1 j := Nat.pow_le_pow_right (by norm_num) hqz
  -- $3^{j-c}z \le 3^qz \le 2^jT^j(z) \le 2^jC(z+1) \le 2^j \cdot 2Cz$
  have h1 : 3 ^ (j - c) * z ≤ 2 ^ j * (2 * C) * z := by
    calc 3 ^ (j - c) * z ≤ 3 ^ Drift2.q (z : ℤ) 1 j * z := Nat.mul_le_mul_right _ hq3
      _ ≤ 2 ^ j * T^[j] z := hle
      _ ≤ 2 ^ j * (C * (z + 1)) := Nat.mul_le_mul_left _ hexcz
      _ ≤ 2 ^ j * (2 * C) * z := by
        have : C * (z + 1) ≤ 2 * C * z := by nlinarith
        calc 2 ^ j * (C * (z + 1)) ≤ 2 ^ j * (2 * C * z) := Nat.mul_le_mul_left _ this
          _ = 2 ^ j * (2 * C) * z := by ring
  have h2 : 3 ^ (j - c) ≤ 2 ^ j * (2 * C) := Nat.le_of_mul_le_mul_right h1 (by omega)
  have h3 : 3 ^ j ≤ 2 ^ j * (2 * C * 3 ^ c) := by
    have e : 3 ^ j = 3 ^ (j - c) * 3 ^ c := by rw [← pow_add]; congr 1; omega
    rw [e]
    calc 3 ^ (j - c) * 3 ^ c ≤ 2 ^ j * (2 * C) * 3 ^ c := Nat.mul_le_mul_right _ h2
      _ = 2 ^ j * (2 * C * 3 ^ c) := by ring
  omega

/-- A set dense in a class is infinite (the start of the auxiliary part of the proof of `F28a.rich_stmt`). -/
theorem classDense_infinite {M : ℕ → Prop} (hM : ClassDense2 M) : ∀ N : ℕ, ∃ n, M n ∧ N ≤ n := by
  intro N
  obtain ⟨c, r1, hc⟩ := hM
  have hP : (0 : ℤ) < 2 ^ c := by positivity
  have hr1 : (0 : ℤ) ≤ r1 % 2 ^ c := Int.emod_nonneg _ (ne_of_gt hP)
  have hr2 : r1 % 2 ^ c < 2 ^ c := Int.emod_lt_of_pos _ hP
  have hmod : r1 % 2 ^ c + 2 ^ c * (N : ℤ) ≡ r1 [ZMOD 2 ^ c] := by
    unfold Int.ModEq
    rw [Int.add_mul_emod_self_left, Int.emod_emod]
  obtain ⟨n, hn, hnr⟩ := hc (c + N) (by omega) _ hmod
  refine ⟨n, hn, ?_⟩
  have hNlt : (N : ℤ) + 1 ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N))
  have h1c : (1 : ℤ) ≤ 2 ^ c := by exact_mod_cast Nat.one_le_two_pow
  have hNnn : (0 : ℤ) ≤ N := by positivity
  have hlt : r1 % 2 ^ c + 2 ^ c * (N : ℤ) < 2 ^ (c + N) := by
    rw [pow_add]
    nlinarith
  have hnn : (0 : ℤ) ≤ r1 % 2 ^ c + 2 ^ c * (N : ℤ) := by positivity
  have hn1 : (n : ℤ) % 2 ^ (c + N) = r1 % 2 ^ c + 2 ^ c * (N : ℤ) := by
    unfold Int.ModEq at hnr
    rw [hnr, Int.emod_eq_of_lt hnn hlt]
  have hn2 : ((n % 2 ^ (c + N) : ℕ) : ℤ) = (n : ℤ) % 2 ^ (c + N) := by push_cast; rfl
  have hn3 : n % 2 ^ (c + N) ≤ n := Nat.mod_le _ _
  have hn4 : ((n % 2 ^ (c + N) : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn3
  have hNle : (N : ℤ) ≤ 2 ^ c * (N : ℤ) := by nlinarith
  have : (N : ℤ) ≤ (n : ℤ) := by linarith
  exact_mod_cast this

end Collatz.Buchi.R3.F28a
