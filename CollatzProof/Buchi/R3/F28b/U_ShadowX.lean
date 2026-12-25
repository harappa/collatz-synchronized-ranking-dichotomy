/-
The method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`): implementation of the module `U_ShadowX`.
Written proof: the proof (a)(b)(c) of lemma `F28b.shadowX`.

Route: (a) (the shadow formula) and (b) ($T^i(v) < 2\cdot3^{Q(i)}2^{J-i}$) are shown by induction on $i$, directly on `T`
(using only the linear identities $T(2A + y) = A + T(y)$ ($y$ even) and $3A + T(y)$ ($y$ odd)).
(c) (Terras existence) is by induction on $J$: $v$ and $v + 2^J$ have the same parities before time $J$, and at time $J$
their difference is $3^{Q(J)}$ (odd) by (a), so the parities are opposite.
The lemmas of the existing `AutoWF2e.lean` (`Drift2`) were not used (the import line is kept).
-/
import CollatzProof.Buchi.R3.F28b.Statements
import CollatzProof.Buchi.AutoWF2e

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

open Collatz.Buchi

universe u v

theorem Qw_zero (P : ℕ → Bool) : Qw P 0 = 0 := by
  simp [Qw]

theorem Qw_succ (P : ℕ → Bool) (i : ℕ) : Qw P (i + 1) = Qw P i + (if P i then 1 else 0) := by
  unfold Qw
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases hP : P i = true
  · have hn : i ∉ (Finset.range i).filter (fun j => P j = true) := by
      simp
    rw [ite_eq_left hP, Finset.card_insert_of_notMem hn, ite_eq_left hP]
  · rw [ite_eq_right hP, ite_eq_right hP, Nat.add_zero]

namespace UShadowX

/-- $T(2A + y)$ is a linear expression determined by the parity of $y$ alone. -/
lemma T_two_mul_add (A y : ℕ) :
    T (2 * A + y) = (if y % 2 = 0 then A else 3 * A) + T y := by
  unfold T
  by_cases hy : y % 2 = 0
  · have h1 : (2 * A + y) % 2 = 0 := by omega
    rw [ite_eq_left h1, ite_eq_left hy, ite_eq_left hy]
    omega
  · have h1 : ¬ (2 * A + y) % 2 = 0 := by omega
    rw [ite_eq_right h1, ite_eq_right hy, ite_eq_right hy]
    omega

/-- The value of one step of $T$ under a parity hypothesis. -/
lemma T_of_par (y : ℕ) (b : Bool) (hy : y % 2 = (if b then 1 else 0)) :
    (b = true → 2 * T y = 3 * y + 1) ∧ (b = false → 2 * T y = y) := by
  unfold T
  cases b with
  | true =>
    simp only [ite_true] at hy
    refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
    rw [ite_eq_right (by omega)]
    omega
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hy
    refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
    rw [ite_eq_left hy]
    omega

/-- Part (a) of the proof: the shadow formula. Uses only the parity hypotheses (before time $J$). -/
lemma shadow_eq (J : ℕ) (P : ℕ → Bool) (v : ℕ)
    (hv : ∀ i, i < J → T^[i] v % 2 = (if P i then 1 else 0)) (h : ℕ) :
    ∀ i, i ≤ J → T^[i] (v + 2 ^ J * h) = 3 ^ Qw P i * 2 ^ (J - i) * h + T^[i] v := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id_eq, Qw_zero, pow_zero, one_mul, Nat.sub_zero]
    ring
  | succ i ih =>
    intro hi
    have hiJ : i < J := by omega
    have ih' := ih (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih', Qw_succ]
    have hJ : J - i = (J - (i + 1)) + 1 := by omega
    set A := 3 ^ Qw P i * 2 ^ (J - (i + 1)) * h with hA
    have h2 : 3 ^ Qw P i * 2 ^ (J - i) * h = 2 * A := by
      rw [hA, hJ, pow_succ]; ring
    rw [h2, T_two_mul_add]
    have hpar := hv i hiJ
    by_cases hP : P i = true
    · have hy : ¬ T^[i] v % 2 = 0 := by rw [hpar, ite_eq_left hP]; omega
      rw [ite_eq_right hy, ite_eq_left hP, hA, pow_succ]
      ring
    · have hy : T^[i] v % 2 = 0 := by rw [hpar, ite_eq_right hP]
      rw [ite_eq_left hy, ite_eq_right hP, Nat.add_zero, hA]

/-- Part (b) of the proof: $T^i(v) < 2\cdot3^{Q(i)}2^{J-i}$ ($v < 2^J$, $i \le J$). -/
lemma shadow_lt (J : ℕ) (P : ℕ → Bool) (v : ℕ) (hvJ : v < 2 ^ J)
    (hv : ∀ i, i < J → T^[i] v % 2 = (if P i then 1 else 0)) :
    ∀ i, i ≤ J → T^[i] v < 2 * 3 ^ Qw P i * 2 ^ (J - i) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id_eq, Qw_zero, pow_zero, mul_one, Nat.sub_zero]
    omega
  | succ i ih =>
    intro hi
    have hiJ : i < J := by omega
    have ih' := ih (by omega)
    rw [Function.iterate_succ_apply', Qw_succ]
    have hJ : J - i = (J - (i + 1)) + 1 := by omega
    set M := 3 ^ Qw P i * 2 ^ (J - (i + 1)) with hM
    have h4 : 2 * 3 ^ Qw P i * 2 ^ (J - i) = 4 * M := by
      rw [hM, hJ, pow_succ]; ring
    rw [h4] at ih'
    set y := T^[i] v with hy
    have hpar := hv i hiJ
    rw [← hy] at hpar
    have hT := T_of_par y (P i) hpar
    by_cases hP : P i = true
    · have h6 : 2 * 3 ^ (Qw P i + 1) * 2 ^ (J - (i + 1)) = 6 * M := by
        rw [hM, pow_succ]; ring
      rw [ite_eq_left hP, h6]
      have := hT.1 hP
      omega
    · have hPf : P i = false := by simpa using hP
      have h2' : 2 * 3 ^ (Qw P i + 0) * 2 ^ (J - (i + 1)) = 2 * M := by
        rw [hM, Nat.add_zero]; ring
      rw [ite_eq_right hP, h2']
      have := hT.2 hPf
      omega

/-- Part (c) of the proof: Terras existence (induction on $J$). -/
lemma terras_exists (P : ℕ → Bool) :
    ∀ J : ℕ, ∃ v, v < 2 ^ J ∧ ∀ i, i < J → T^[i] v % 2 = (if P i then 1 else 0) := by
  intro J
  induction J with
  | zero => exact ⟨0, by simp, fun i hi => absurd hi (by omega)⟩
  | succ J ih =>
    obtain ⟨v, hvJ, hv⟩ := ih
    -- $v + 2^J$ has the same parities as $v$ before time $J$
    have hsame : ∀ i, i < J → T^[i] (v + 2 ^ J * 1) % 2 = T^[i] v % 2 := by
      intro i hi
      rw [shadow_eq J P v hv 1 i (by omega)]
      have hJ : J - i = (J - i - 1) + 1 := by omega
      rw [hJ, pow_succ]
      have : 3 ^ Qw P i * (2 ^ (J - i - 1) * 2) * 1 = 2 * (3 ^ Qw P i * 2 ^ (J - i - 1)) := by
        ring
      rw [this]
      omega
    -- At time $J$ the difference is $3^{Q(J)}$ (odd)
    have hflip : T^[J] (v + 2 ^ J * 1) % 2 ≠ T^[J] v % 2 := by
      rw [shadow_eq J P v hv 1 J le_rfl, Nat.sub_self, pow_zero, mul_one, mul_one]
      have hodd : 3 ^ Qw P J % 2 = 1 := by
        rw [Nat.pow_mod]; norm_num
      omega
    have h2 : 2 ^ (J + 1) = 2 * 2 ^ J := by rw [pow_succ]; ring
    by_cases hc : T^[J] v % 2 = (if P J then 1 else 0)
    · refine ⟨v, by omega, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
      · exact hv i hi'
      · rw [hi']; exact hc
    · refine ⟨v + 2 ^ J * 1, by omega, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
      · rw [hsame i hi']; exact hv i hi'
      · rw [hi']
        have h01 : T^[J] v % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have h01' : T^[J] (v + 2 ^ J * 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        by_cases hP : P J = true
        · rw [ite_eq_left hP] at hc ⊢; omega
        · rw [ite_eq_right hP] at hc ⊢; omega

end UShadowX

/-- **Lemma `F28b.shadowX`**. The lemmas of `Drift2` (in the existing `AutoWF2e.lean`) could be used, but
the implementation is a direct induction on `T` (`UShadowX.shadow_eq`, `UShadowX.shadow_lt`, `UShadowX.terras_exists`). -/
theorem shadowX : shadowX_stmt := by
  intro J P
  refine ⟨UShadowX.terras_exists P J, ?_⟩
  intro v hvJ hv h i hi
  exact ⟨UShadowX.shadow_eq J P v hv h i hi, UShadowX.shadow_lt J P v hvJ hv i hi⟩

end Collatz.Buchi.R3.F28b
