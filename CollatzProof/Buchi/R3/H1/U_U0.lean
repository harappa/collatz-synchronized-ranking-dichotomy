import CollatzProof.Buchi.R3.H1.Defs

/-!
# `R3/H1`, module `U_U0`

Basic lemmas (in the notation of the written proof).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU0

/-- A number dividing a power of the prime $p$ is $p^{v_p(d)}$. -/
lemma eq_pow_padicValNat_of_dvd {p K d : ℕ} (hp : p.Prime) (h : d ∣ p ^ K) :
    d = p ^ padicValNat p d ∧ padicValNat p d ≤ K := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).1 h
  rw [padicValNat.prime_pow]
  exact ⟨rfl, hk⟩

/-- A positive natural number is $p^{v_p(A)}A'$ with $p \nmid A'$. -/
lemma eq_pow_mul_coprime {p A : ℕ} (hp : p.Prime) (hA : 1 ≤ A) :
    ∃ A' : ℕ, 1 ≤ A' ∧ ¬ p ∣ A' ∧ A = p ^ padicValNat p A * A' := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, n', hn', he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := A) (by omega) p hp.one_lt.ne'
  have hn0 : n' ≠ 0 := by
    rintro rfl
    simp at he
    omega
  have hv : padicValNat p A = e := by
    rw [he, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hn0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hn', add_zero]
  refine ⟨n', Nat.one_le_iff_ne_zero.mpr hn0, hn', ?_⟩
  rw [hv]; exact he

/-- The form of each branch: $A_s/d_s = p^{\iota(s)}A'$. -/
lemma slope_eq {p K : ℕ} (G : PMap p K) (s : Fin (p ^ K)) :
    ∃ A' : ℕ, 1 ≤ A' ∧ ¬ p ∣ A' ∧ G.slope s = (p : ℚ) ^ (G.iota s) * A' := by
  obtain ⟨A', hA'1, hA'p, hA⟩ := UU0.eq_pow_mul_coprime G.prime (G.G1 s).1
  have hd := (UU0.eq_pow_padicValNat_of_dvd G.prime (G.F2 s).2).1
  refine ⟨A', hA'1, hA'p, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast G.prime.ne_zero
  unfold PMap.slope PMap.iota
  rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
  conv_lhs => rw [hA, hd]
  push_cast
  field_simp

end UU0

namespace PMap

variable {p K : ℕ} (G : PMap p K)

/-- The one-step formula: $d\,g(x) = Ax + b$, $g(x) \ge 1$. -/
lemma step_spec (x : ℕ) (hx : 1 ≤ x) :
    ((G.br (G.cls x)).d : ℤ) * (G.step x : ℤ) = ((G.br (G.cls x)).A : ℤ) * x + (G.br (G.cls x)).b ∧
      1 ≤ G.step x := by
  set β := G.br (G.cls x) with hβ
  obtain ⟨hd1, hdM⟩ := G.F2 (G.cls x)
  have hF3 := G.F3 (G.cls x)
  have hF4 := G.F4 (G.cls x) x hx rfl
  rw [← hβ] at hd1 hdM hF3 hF4
  have hdvd : (β.d : ℤ) ∣ (β.A : ℤ) * x + β.b := by
    have hx' : (x : ℤ) = ((x % p ^ K : ℕ) : ℤ) + ((p ^ K : ℕ) : ℤ) * ((x / p ^ K : ℕ) : ℤ) := by
      have := Nat.mod_add_div x (p ^ K)
      exact_mod_cast this.symm
    have e : (β.A : ℤ) * x + β.b =
        ((β.A : ℤ) * (((G.cls x : Fin (p ^ K)) : ℕ) : ℤ) + β.b) +
          ((p ^ K : ℕ) : ℤ) * ((β.A : ℤ) * ((x / p ^ K : ℕ) : ℤ)) := by
      rw [hx']; simp only [cls, clsJ]; ring
    rw [e]
    exact dvd_add hF3 (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hdM) _)
  obtain ⟨e, he⟩ := hdvd
  have hd0 : (β.d : ℤ) ≠ 0 := by exact_mod_cast (show β.d ≠ 0 by omega)
  have hstep : G.step x = e.toNat := by
    simp only [step, ← hβ, brApp, he, Int.mul_ediv_cancel_left _ hd0]
  have he1 : 1 ≤ e := by
    rw [he] at hF4
    have : (β.d : ℤ) * 1 ≤ (β.d : ℤ) * e := by simpa using hF4
    exact le_of_mul_le_mul_left this (by exact_mod_cast (show 0 < β.d by omega))
  have hcast : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg (by omega)
  refine ⟨?_, ?_⟩
  · rw [hstep, hcast, he]
  · rw [hstep]; omega

lemma iterate_pos (u i : ℕ) (hu : 1 ≤ u) : 1 ≤ G.step^[i] u := by
  induction i with
  | zero => simpa using hu
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (G.step_spec _ ih).2

lemma lev_zero (u : ℕ) : G.lev u 0 = 0 := by simp [lev]

lemma lev_one (u : ℕ) : G.lev u 1 = G.iota (G.cls u) := by simp [lev]

lemma lev_add (u a b : ℕ) : G.lev u (a + b) = G.lev u a + G.lev (G.step^[a] u) b := by
  unfold lev
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Function.iterate_add_apply, Nat.add_comm x a]

lemma lam_zero (u : ℕ) : G.lam u 0 = 1 := by simp [lam]

lemma lam_add (u a b : ℕ) : G.lam u (a + b) = G.lam u a * G.lam (G.step^[a] u) b := by
  unfold lam
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Function.iterate_add_apply, Nat.add_comm x a]

lemma iota_ge (s : Fin (p ^ K)) : -(K : ℤ) ≤ G.iota s := by
  have h := (UU0.eq_pow_padicValNat_of_dvd G.prime (G.F2 s).2).2
  unfold iota
  have : (0 : ℤ) ≤ (padicValNat p (G.br s).A : ℤ) := by positivity
  have h' : (padicValNat p (G.br s).d : ℤ) ≤ K := by exact_mod_cast h
  linarith

/-- $\lambda_i = p^{\iota_i}\prod A'$ (the $A'$ are coprime to $p$). -/
lemma lam_eq (u i : ℕ) : ∃ A' : ℕ, 1 ≤ A' ∧ ¬ p ∣ A' ∧ G.lam u i = (p : ℚ) ^ (G.lev u i) * A' := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast G.prime.ne_zero
  induction i with
  | zero => exact ⟨1, le_rfl, G.prime.not_dvd_one, by simp [lam, lev]⟩
  | succ i ih =>
    obtain ⟨B, hB1, hBp, hB⟩ := ih
    obtain ⟨A', hA'1, hA'p, hA⟩ := UU0.slope_eq G (G.cls (G.step^[i] u))
    refine ⟨B * A', Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_, ?_⟩
    · intro h
      rcases (Nat.Prime.dvd_mul G.prime).1 h with h | h
      · exact hBp h
      · exact hA'p h
    · have hl : G.lam u (i + 1) = G.lam u i * G.slope (G.cls (G.step^[i] u)) := by
        simp [lam, Finset.prod_range_succ]
      have hv : G.lev u (i + 1) = G.lev u i + G.iota (G.cls (G.step^[i] u)) := by
        simp [lev, Finset.sum_range_succ]
      rw [hl, hv, hB, hA, zpow_add₀ hp0]
      push_cast
      ring

lemma one_le_lam (u i : ℕ) (h : 0 ≤ G.lev u i) : 1 ≤ G.lam u i := by
  obtain ⟨A', hA'1, -, hA⟩ := G.lam_eq u i
  rw [hA]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
  rw [hn, zpow_natCast]
  have h1 : (1 : ℚ) ≤ (p : ℚ) ^ n := one_le_pow₀ (by exact_mod_cast G.prime.one_lt.le)
  have h2 : (1 : ℚ) ≤ (A' : ℚ) := by exact_mod_cast hA'1
  nlinarith

lemma lam_pos (u i : ℕ) : 0 < G.lam u i := by
  obtain ⟨A', hA'1, -, hA⟩ := G.lam_eq u i
  rw [hA]
  have hp : (0 : ℚ) < p := by exact_mod_cast G.prime.pos
  have h2 : (0 : ℚ) < (A' : ℚ) := by exact_mod_cast hA'1
  exact mul_pos (zpow_pos hp _) h2

lemma rep_pos (c : Fin (p ^ K)) : 1 ≤ G.rep c := by
  unfold rep
  split_ifs with h
  · exact G.pK_pos
  · exact Nat.pos_of_ne_zero h

lemma cls_rep (c : Fin (p ^ K)) : G.cls (G.rep c) = c := by
  apply Fin.ext
  show G.rep c % p ^ K = c
  unfold rep
  split_ifs with h
  · rw [Nat.mod_self, h]
  · exact Nat.mod_eq_of_lt c.2

end PMap

end Collatz.Buchi.R3.H1
