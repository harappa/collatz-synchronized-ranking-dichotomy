import CollatzProof.Buchi.R3.H2.Defs
import CollatzProof.Buchi.R3.H2.U_A1
import CollatzProof.Buchi.R3.H2.U_A2

/-!
# Implementation of module `U_B`: Proposition `prop:sharp-f` and the running text

Upstream are `U_A1` and `U_A2`. Internal lemmas are in `Collatz.Buchi.R3.H2.UB`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H2

open Collatz.Buchi Collatz.SyncDicho Collatz.Buchi.R3.F34

universe u

namespace UB

/-- $\nu_2(3k) = \nu_2(k)$. -/
lemma v2_three_mul (k : ℕ) : padicValNat 2 (3 * k) = padicValNat 2 k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [padicValNat.mul (by norm_num) (by omega),
      padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide), zero_add]

/-- $t(3m+2) = t(m)$. -/
lemma tOne_three_mul_add_two (m : ℕ) : tOne (3 * m + 2) = tOne m := by
  unfold tOne
  rw [show 3 * m + 2 + 1 = 3 * (m + 1) by ring, v2_three_mul]

/-- $\tau$ of a number $\equiv 1 \bmod 4$ is 1. -/
lemma tau_four_mul_add_one (m : ℕ) : tau (4 * m + 1) = 1 := by
  rw [tau_odd _ (by omega), show 4 * m + 1 = 2 * (2 * m) + 1 by ring, tOne_two_mul_add_one,
    tOne_two_mul]

/-- Induction step: on the orbit of `2^a - 1`, `F` agrees with `T`. -/
lemma iter_agree (F : ℕ → ℕ) (hF : ∀ n, n % 4 = 3 → F n = T n) (a : ℕ) :
    ∀ j, j ≤ a - 1 → F^[j] (2 ^ a - 1) = T^[j] (2 ^ a - 1) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    apply hF
    rw [T_iter_mersenne a j (by omega)]
    have h4 : 2 ^ (a - j) = 4 * 2 ^ (a - j - 2) := by
      obtain ⟨d, hd⟩ : ∃ d, a - j - 2 = d := ⟨_, rfl⟩
      rw [hd, show a - j = d + 2 by omega, pow_add]; ring
    rw [h4]
    have hpos : 1 ≤ 3 ^ j * 2 ^ (a - j - 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : 3 ^ j * (4 * 2 ^ (a - j - 2)) = 4 * (3 ^ j * 2 ^ (a - j - 2)) := by ring
    rw [this]
    omega

end UB

open UB

/-- The orbit of $2^a-1$ under a map that agrees with $T$ on $3 \bmod 4$ (shared by (v) of `prop:sharp-f`, (v) of `prop:sharp-g`, and the remark [rankings]). -/
theorem mersenne_of_agree (F : ℕ → ℕ) (hF : ∀ n, n % 4 = 3 → F n = T n) :
    (∀ a : ℕ, 2 ≤ a → ∀ j : ℕ, j ≤ a - 1 → F^[j] (2 ^ a - 1) = 3 ^ j * 2 ^ (a - j) - 1) ∧
      ¬ ∃ C : ℕ, ∀ n j : ℕ, F^[j] n ≤ C * (n + 1) := by
  have h1 : ∀ a : ℕ, 2 ≤ a → ∀ j : ℕ, j ≤ a - 1 → F^[j] (2 ^ a - 1) = 3 ^ j * 2 ^ (a - j) - 1 := by
    intro a _ j hj
    rw [iter_agree F hF a j hj, T_iter_mersenne a j (by omega)]
  refine ⟨h1, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨a', ha', hbig⟩ := exists_three_pow_gt C
  have hv := h1 (a' + 1) (by omega) a' (by omega)
  have hb := hC (2 ^ (a' + 1) - 1) a'
  rw [hv, show a' + 1 - a' = 1 by omega, pow_one] at hb
  have hp : 1 ≤ 2 ^ (a' + 1) := Nat.one_le_two_pow
  rw [Nat.sub_add_cancel hp, pow_succ] at hb
  have e : C * (2 ^ a' * 2) = 2 * (C * 2 ^ a') := by ring
  rw [e] at hb
  omega

/-- Automaticity in (i) of Proposition `prop:sharp-f`: `precF = (1 ≤ y ∧ 1 ≤ x ∧ τ< ) ∨ ((1 ≤ y ∧ 1 ≤ x ∧ τ=) ∧ <)`. -/
theorem prop71aAuto : prop71aAuto_stmt := by
  have hlt : l4_Rec 2 (fun y x => y < x) := ⟨_, inferInstance, ltDFA, lt_relRecognized le_rfl⟩
  refine l4_rec_congr (fun y x => ?_) (l4_rec_or rec_tau_lt (l4_rec_and rec_tau_eq hlt))
  unfold precF
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨⟨h1, h2, h3⟩, h4⟩)
    · exact ⟨h1, h2, Or.inl h3⟩
    · exact ⟨h1, h2, Or.inr ⟨h3, h4⟩⟩
  · rintro ⟨h1, h2, h3 | ⟨h3, h4⟩⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨⟨h1, h2, h3⟩, h4⟩

theorem prop71aTrans : prop71aTrans_stmt := by
  intro x y z hxy hyz
  unfold precF at *
  omega

theorem prop71aWF : prop71aWF_stmt := by
  have hw : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) (fun n : ℕ => (tau n, n))) :=
    InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  refine Subrelation.wf (fun {y x} h => ?_) hw
  show Prod.Lex (· < ·) (· < ·) (tau y, y) (tau x, x)
  rw [Prod.lex_def]
  rcases h with ⟨-, -, h | h⟩
  · exact Or.inl h
  · exact Or.inr h

theorem prop71b : prop71b_stmt := by
  intro n hn
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · -- Even
    have hf : fMap (2 * m) = m := by unfold fMap; rw [if_pos (by omega)]; omega
    rw [hf]
    refine ⟨by omega, by omega, Or.inl ?_⟩
    rw [tau_two_mul m (by omega)]
    omega
  · rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · -- n ≡ 1 (mod 4), n = 4 m' + 1
      obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
      have htn : tau (2 * (2 * m') + 1) = 1 := by
        rw [show 2 * (2 * m') + 1 = 4 * m' + 1 by ring]; exact tau_four_mul_add_one m'
      rcases Nat.mod_two_eq_zero_or_one m' with hm' | hm'
      · -- n ≡ 1 (mod 8): f(n) = (n+1)/2 = 2 m' + 1 = 4 (m'/2) + 1
        have hf : fMap (2 * (2 * m') + 1) = 2 * m' + 1 := by
          unfold fMap
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          omega
        rw [hf]
        have htf : tau (2 * m' + 1) = 1 := by
          rw [show 2 * m' + 1 = 4 * (m' / 2) + 1 by omega]; exact tau_four_mul_add_one _
        refine ⟨by omega, by omega, Or.inr ⟨by rw [htf, htn], by omega⟩⟩
      · -- n ≡ 5 (mod 8): f(n) = (n-3)/2 = 2 m' - 1 = 4 ((m'-1)/2) + 1
        have hf : fMap (2 * (2 * m') + 1) = 2 * m' - 1 := by
          unfold fMap
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          omega
        rw [hf]
        have htf : tau (2 * m' - 1) = 1 := by
          rw [show 2 * m' - 1 = 4 * ((m' - 1) / 2) + 1 by omega]; exact tau_four_mul_add_one _
        refine ⟨by omega, by omega, Or.inr ⟨by rw [htf, htn], by omega⟩⟩
    · -- n ≡ 3 (mod 4), n = 4 m' + 3
      obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' + 1 := ⟨m / 2, by omega⟩
      have hf : fMap (2 * (2 * m' + 1) + 1) = 2 * (3 * m' + 2) + 1 := by
        unfold fMap
        rw [if_neg (by omega), if_pos (by omega)]
        omega
      rw [hf]
      refine ⟨by omega, by omega, Or.inl ?_⟩
      rw [tau_odd _ (by omega), tau_odd _ (by omega), tOne_two_mul_add_one,
        tOne_two_mul_add_one, tOne_two_mul_add_one, tOne_three_mul_add_two]
      omega

theorem prop71c : prop71c_stmt :=
  mersenne_of_agree fMap (fun n hn => by unfold fMap T; rw [if_neg (by omega), if_pos hn,
    if_neg (by omega)])

theorem prop71 : prop71_stmt :=
  ⟨prop71aAuto, prop71aTrans, prop71aWF, prop71b, prop71c⟩

theorem text71 : text71_stmt := by
  have t5 : tau 5 = 1 := tau_four_mul_add_one 1
  have t8 : tau 8 = 4 := by
    rw [show 8 = 2 * 4 by rfl, tau_two_mul 4 (by norm_num), show 4 = 2 * 2 by rfl,
      tau_two_mul 2 (by norm_num), show 2 = 2 * 1 by rfl, tau_two_mul 1 (by norm_num),
      tau_odd 1 (by norm_num)]
    unfold tOne
    rw [show 1 + 1 = 2 ^ 1 by rfl, padicValNat.prime_pow]
  have T5 : T 5 = 8 := by decide
  have v11 : V2 (11 + V2 11) = 4 := by
    have h1 : V2 11 = 1 := by
      unfold V2; rw [padicValNat.eq_zero_of_not_dvd (by decide), pow_zero]
    rw [h1]
    unfold V2
    rw [show 11 + 1 = 2 ^ 2 * 3 by rfl, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide)]
    rfl
  refine ⟨by decide, T5, t5, t8, ?_, v11, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · rw [T5]
    unfold precF
    rw [t5, t8]
    omega
  · intro n
    induction n using prop71aWF.induction with
    | _ n ih =>
      intro hn
      by_cases h2 : n ≤ 2
      · exact ⟨0, h2⟩
      · have hd := prop71b n (by omega)
        obtain ⟨j, hj⟩ := ih (fMap n) hd hd.1
        exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

end Collatz.Buchi.R3.H2
