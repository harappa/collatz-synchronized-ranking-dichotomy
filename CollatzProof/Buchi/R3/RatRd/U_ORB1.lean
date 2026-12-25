/-
# The module `U_ORB1` of the theorem on rational readers

The proofs of the orbit reduction and of the family certificates.

-/
import CollatzProof.Buchi.R3.RatRd.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.RatRd

open Collatz.Buchi (T)

universe u v

-- ===== `U_ORB1` =====


namespace UORB1

/-- One step of `parC`. -/
def Fn (s : ℕ × ℕ) (c : Bool) : ℕ × ℕ := (if c then 3 * s.1 else s.1 + 2 ^ s.2, s.2 + 1)

theorem parC_eq (v : List Bool) : parC v = (v.foldl Fn (0, 0)).1 := rfl

theorem foldl_gen (v : List Bool) : ∀ C L : ℕ,
    v.foldl Fn (C, L) = (3 ^ v.count true * C + 2 ^ L * parC v, L + v.length) := by
  induction v with
  | nil => intro C L; simp [parC_eq]
  | cons c v ih =>
    intro C L
    have hp : parC (c :: v) = 3 ^ v.count true * (if c then 0 else 1) + 2 * parC v := by
      rw [parC_eq, List.foldl_cons]
      have h0 : Fn (0, 0) c = (if c then 0 else 1, 1) := by cases c <;> rfl
      rw [h0, ih]
      simp
    have h1 : Fn (C, L) c = (if c then 3 * C else C + 2 ^ L, L + 1) := rfl
    rw [List.foldl_cons, h1, ih, hp]
    cases c
    · simp only [Bool.false_eq_true, ite_false, List.count_cons, List.length_cons, Prod.mk.injEq]
      constructor
      · simp; ring
      · omega
    · simp only [ite_true, List.count_cons, List.length_cons, Prod.mk.injEq]
      constructor
      · simp [pow_succ]; ring
      · omega

end UORB1

theorem parC_cons (c : Bool) (v : List Bool) :
    parC (c :: v) = 2 * parC v + (if c then 0 else 3 ^ v.count true) := by
  rw [UORB1.parC_eq, List.foldl_cons]
  have h0 : UORB1.Fn (0, 0) c = (if c then 0 else 1, 1) := by cases c <;> rfl
  rw [h0, UORB1.foldl_gen]
  cases c <;> simp <;> ring

namespace UORB1

open Collatz.Buchi (T)

/-- One step: when the parity agrees with `c`. -/
theorem step_eq (x : ℕ) (c : Bool) (hc : x % 2 = 1 ↔ c = true) :
    (3 : ℤ) ^ (if c then 1 else 0) * ((x : ℤ) + 1) + (if c then 0 else 1) = 2 * ((T x : ℤ) + 1) := by
  unfold T
  cases c
  · have hx : x % 2 = 0 := by simp at hc; omega
    simp only [hx, ite_true, Bool.false_eq_true, ite_false, pow_zero, one_mul]
    have : x = 2 * (x / 2) := by omega
    push_cast [Nat.cast_div_le]
    omega
  · have hx : x % 2 = 1 := by simpa using hc
    have hx' : ¬ x % 2 = 0 := by omega
    simp only [hx', ite_false, ite_true, pow_one, add_zero]
    have : (3 * x + 1) % 2 = 0 := by omega
    have h2 : ((3 * x + 1) / 2 : ℕ) * 2 = 3 * x + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero this)
    have : (((3 * x + 1) / 2 : ℕ) : ℤ) * 2 = 3 * (x : ℤ) + 1 := by exact_mod_cast h2
    linarith

/-- One step: when the parity does not agree with `c`, the left-hand side is odd. -/
theorem step_odd (x : ℕ) (c : Bool) (hc : ¬ (x % 2 = 1 ↔ c = true)) :
    ((3 : ℤ) ^ (if c then 1 else 0) * ((x : ℤ) + 1) + (if c then 0 else 1)) % 2 = 1 := by
  cases c
  · have hx : x % 2 = 1 := by simp at hc; omega
    simp only [Bool.false_eq_true, ite_false, pow_zero, one_mul]
    omega
  · have hx : x % 2 = 0 := by simp at hc; omega
    simp only [ite_true, pow_one, add_zero]
    omega

theorem T_pos {x : ℕ} (hx : 0 < x) : 0 < T x := by
  unfold T; split_ifs <;> omega

theorem parWord_cons (x : ℕ) (c : Bool) (v : List Bool) :
    ParWord x (c :: v) ↔ ((x % 2 = 1 ↔ c = true) ∧ ParWord (T x) v) := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun L hL => ?_⟩
    have := h (L + 1) (by simp; omega)
    rw [Function.iterate_succ_apply] at this
    exact this
  · rintro ⟨h0, h⟩ L hL
    rcases L with _ | L
    · exact h0
    · have := h L (by simp at hL; omega)
      rw [Function.iterate_succ_apply]
      exact this

theorem reduction_aux : ∀ (v : List Bool) (x : ℕ) (y : ℤ), 1 ≤ v.length → 0 < x →
    ((ParWord x v ∧ ((T^[v.length] x : ℕ) : ℤ) = y) ↔
      (3 : ℤ) ^ v.count true * ((x : ℤ) + 1) + (parC v : ℤ) = 2 ^ v.length * (y + 1)) := by
  intro v
  induction v with
  | nil => intro x y h; simp at h
  | cons c v ih =>
    intro x y _ hx
    have hsplit : (3 : ℤ) ^ (c :: v).count true * ((x : ℤ) + 1) + (parC (c :: v) : ℤ) =
        3 ^ v.count true * ((3 : ℤ) ^ (if c then 1 else 0) * ((x : ℤ) + 1) + (if c then 0 else 1)) +
          2 * (parC v : ℤ) := by
      rw [parC_cons, List.count_cons]
      cases c <;> simp <;> ring
    rw [hsplit, parWord_cons, List.length_cons, Function.iterate_succ_apply, pow_succ]
    by_cases hc : (x % 2 = 1 ↔ c = true)
    · rw [step_eq x c hc]
      rcases Nat.eq_zero_or_pos v.length with hv | hv
      · have hv' : v = [] := List.eq_nil_of_length_eq_zero hv
        subst hv'
        simp only [List.count_nil, pow_zero, one_mul, List.length_nil, Function.iterate_zero, id,
          parC_eq, List.foldl_nil, Nat.cast_zero, add_zero]
        constructor
        · rintro ⟨_, hy⟩; rw [← hy]; ring
        · intro h
          refine ⟨⟨hc, fun L hL => absurd hL (by simp)⟩, ?_⟩
          linarith
      · have := ih (T x) y hv (T_pos hx)
        constructor
        · rintro ⟨⟨_, hp⟩, hy⟩
          have := this.mp ⟨hp, hy⟩
          linarith
        · intro h
          have h' : (3 : ℤ) ^ v.count true * ((T x : ℤ) + 1) + (parC v : ℤ) = 2 ^ v.length * (y + 1) := by
            linarith
          obtain ⟨hp, hy⟩ := this.mpr h'
          exact ⟨⟨hc, hp⟩, hy⟩
    · constructor
      · rintro ⟨⟨h0, _⟩, _⟩; exact absurd h0 hc
      · intro h
        exfalso
        have ho := step_odd x c hc
        have hodd3 : ((3 : ℤ) ^ v.count true) % 2 = 1 := by
          exact Int.odd_iff.mp (Odd.pow ⟨1, by norm_num⟩)
        have : ((3 : ℤ) ^ v.count true * ((3 : ℤ) ^ (if c then 1 else 0) * ((x : ℤ) + 1) +
            (if c then 0 else 1)) + 2 * (parC v : ℤ)) % 2 = 1 := by
          rw [Int.add_mul_emod_self_left, Int.mul_emod, hodd3, ho]; rfl
        rw [h] at this
        have : ((2 : ℤ) ^ v.length * 2 * (y + 1)) % 2 = 0 := by
          rw [mul_comm ((2 : ℤ) ^ v.length) 2, mul_assoc]; exact Int.mul_emod_right _ _
        omega

end UORB1

theorem reduction_holds : reduction_stmt := UORB1.reduction_aux

theorem reductionDelta_holds : reductionDelta_stmt := by
  intro v x b δ w hv hx _
  have h := reduction_holds v x ((x + δ * b ^ w : ℕ) : ℤ) hv hx
  have hcast : ((T^[v.length] x : ℕ) : ℤ) = ((x + δ * b ^ w : ℕ) : ℤ) ↔ T^[v.length] x = x + δ * b ^ w :=
    Nat.cast_inj
  rw [hcast] at h
  rw [h]
  unfold famK
  push_cast
  constructor <;> intro h' <;> linarith

-- ===== Cert =====


theorem powModF_eq (fuel a n m : ℕ) (h : n < 2 ^ fuel) : powModF fuel a n m = a ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst this; simp [powModF]
  | succ fuel ih =>
    by_cases hn : n = 0
    · subst hn; simp [powModF]
    · have hlt : n / 2 < 2 ^ fuel := by
        rw [pow_succ] at h; omega
      have ih' := ih (n / 2) hlt
      have hsplit : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      simp only [powModF, hn, ite_false, ih']
      split_ifs with hpar
      · conv_rhs => rw [hsplit, hpar, add_zero, pow_mul]
        rw [← Nat.mul_mod, ← pow_two, ← pow_mul, mul_comm (n / 2) 2, pow_mul]
      · have h1 : n % 2 = 1 := by omega
        conv_rhs => rw [hsplit, h1, pow_add, pow_one, pow_mul]
        have e : (a ^ 2) ^ (n / 2) = a ^ (n / 2) * a ^ (n / 2) := by
          rw [← pow_mul, mul_comm 2, pow_mul, sq]
        rw [e, ← Nat.mul_mod]
        exact ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).mul_right _

/-- Reducing the residue of an integer power to `powModF` on natural numbers. -/
theorem UCERT.int_pow_emod (b M K : ℕ) (fuel : ℕ) (h : M < 2 ^ fuel) :
    ((b : ℤ) ^ M) % (K : ℤ) = ((powModF fuel b M K : ℕ) : ℤ) := by
  rw [powModF_eq fuel b M K h]
  push_cast
  rfl

theorem UCERT.F4 : FamCert 3 1 4 8 vF4 39051710781796416522 2814852185205530711610 := by
  have hK : famK vF4 = ((239262435742470110486851 : ℕ) : ℤ) := by decide +kernel
  have hC : (parC vF4 : ℤ) = ((1616056060252567144166514 : ℕ) : ℤ) := by decide +kernel
  have hlen : vF4.length = 65 := by decide +kernel
  have hδ : deltaE 3 1 8 = 3280 := by decide +kernel
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · rw [hK]; decide +kernel
  · rw [hK, hC, hlen, hδ, Int.dvd_iff_emod_eq_zero]
    rw [Int.sub_emod, Int.mul_emod, UCERT.int_pow_emod 3 39051710781796416522 _ 80 (by norm_num)]
    decide +kernel
  · rw [hK, Int.ModEq, UCERT.int_pow_emod 3 2814852185205530711610 _ 80 (by norm_num)]
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem UCERT.F3a : FamCert 3 1 3 4 vF3a 372687 372690 := by
  have hK : famK vF3a = ((42522433 : ℕ) : ℤ) := by decide +kernel
  have hC : (parC vF3a : ℤ) = ((63772920 : ℕ) : ℤ) := by decide +kernel
  have hlen : vF3a.length = 19 := by decide +kernel
  have hδ : deltaE 3 1 4 = 40 := by decide +kernel
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · rw [hK]; decide +kernel
  · rw [hK, hC, hlen, hδ, Int.dvd_iff_emod_eq_zero]
    rw [Int.sub_emod, Int.mul_emod, UCERT.int_pow_emod 3 372687 _ 80 (by norm_num)]
    decide +kernel
  · rw [hK, Int.ModEq, UCERT.int_pow_emod 3 372690 _ 80 (by norm_num)]
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem UCERT.F3b : FamCert 3 2 3 4 vF3b 372686 372690 := by
  have hK : famK vF3b = ((42522433 : ℕ) : ℤ) := by decide +kernel
  have hC : (parC vF3b : ℤ) = ((42515280 : ℕ) : ℤ) := by decide +kernel
  have hlen : vF3b.length = 19 := by decide +kernel
  have hδ : deltaE 3 2 4 = 80 := by decide +kernel
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · rw [hK]; decide +kernel
  · rw [hK, hC, hlen, hδ, Int.dvd_iff_emod_eq_zero]
    rw [Int.sub_emod, Int.mul_emod, UCERT.int_pow_emod 3 372686 _ 80 (by norm_num)]
    decide +kernel
  · rw [hK, Int.ModEq, UCERT.int_pow_emod 3 372690 _ 80 (by norm_num)]
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem UCERT.F5 : FamCert 3 1 5 4 vF5 159802804242097314258514 620811730690514722953165 := by
  have hK : famK vF5 = ((1550700085968247544845235747 : ℕ) : ℤ) := by decide +kernel
  have hC : (parC vF5 : ℤ) = ((11207428435293320320150178160 : ℕ) : ℤ) := by decide +kernel
  have hlen : vF5.length = 84 := by decide +kernel
  have hδ : deltaE 3 1 4 = 40 := by decide +kernel
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · rw [hK]; decide +kernel
  · rw [hK, hC, hlen, hδ, Int.dvd_iff_emod_eq_zero]
    rw [Int.sub_emod, Int.mul_emod, UCERT.int_pow_emod 3 159802804242097314258514 _ 80 (by norm_num)]
    decide +kernel
  · rw [hK, Int.ModEq, UCERT.int_pow_emod 3 620811730690514722953165 _ 80 (by norm_num)]
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem UCERT.F6 : FamCert 6 1 2 1 vF6 75 75 := by
  have hK : famK vF6 = ((601 : ℕ) : ℤ) := by decide +kernel
  have hC : (parC vF6 : ℤ) = ((729 : ℕ) : ℤ) := by decide +kernel
  have hlen : vF6.length = 7 := by decide +kernel
  have hδ : deltaE 6 1 1 = 1 := by decide +kernel
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · rw [hK]; decide +kernel
  · rw [hK, hC, hlen, hδ, Int.dvd_iff_emod_eq_zero]
    rw [Int.sub_emod, Int.mul_emod, UCERT.int_pow_emod 6 75 _ 80 (by norm_num)]
    decide +kernel
  · rw [hK, Int.ModEq, UCERT.int_pow_emod 6 75 _ 80 (by norm_num)]
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem UCERT.famCerts : famCerts_stmt := ⟨UCERT.F3a, UCERT.F3b, UCERT.F4, UCERT.F5, UCERT.F6⟩

/-- **The lemma on family certificates** (`famCerts_stmt`). -/
theorem famCerts_holds : famCerts_stmt := UCERT.famCerts

end Collatz.Buchi.R3.RatRd
