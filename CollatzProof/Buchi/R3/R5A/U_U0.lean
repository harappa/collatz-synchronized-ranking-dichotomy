/-
Module `U_U0` of R5A.
Basic lemmas (notation of the written proof, and "the slope is $p^{\iota_\sigma}\prod A'/\prod d'$").
-/
import CollatzProof.Buchi.R3.R5A.Statements
import CollatzProof.Buchi.R3.F7.Main

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU0

/-- If $n \ne 0$, then $p^{v_p(n)}\cdot(n/p^{v_p(n)}) = n$. -/
lemma pow_mul_div {p n : ℕ} : p ^ padicValNat p n * (n / p ^ padicValNat p n) = n :=
  Nat.mul_div_cancel' pow_padicValNat_dvd

/-- If $n \ne 0$, then $n/p^{v_p(n)}$ is coprime to $p$. -/
lemma coprime_div {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    Nat.Coprime p (n / p ^ padicValNat p n) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  rintro ⟨c, hc⟩
  apply pow_succ_padicValNat_not_dvd (p := p) hn
  refine ⟨c, ?_⟩
  calc n = p ^ padicValNat p n * (n / p ^ padicValNat p n) := pow_mul_div.symm
    _ = p ^ (padicValNat p n + 1) * c := by rw [hc, pow_succ]; ring

/-- If $n \ge 1$, then $n/p^{v_p(n)} \ge 1$. -/
lemma div_pow_pos {p n : ℕ} (hn : 1 ≤ n) : 1 ≤ n / p ^ padicValNat p n := by
  have h := pow_mul_div (p := p) (n := n)
  rcases Nat.eq_zero_or_pos (n / p ^ padicValNat p n) with h0 | h0
  · rw [h0, mul_zero] at h; omega
  · exact h0

/-- The type originally given to `M_pos` (`∀ {p K M' : ℕ}, 0 < p ^ K * M'`) is false. -/
lemma M_pos_template_false : ¬ (∀ {p K M' : ℕ}, 0 < p ^ K * M') :=
  fun h => absurd (h (p := 0) (K := 1) (M' := 0)) (by decide)

/-- Proof of the corrected type: given a `P2Map`, $0 < p^KM'$. -/
lemma M_pos_of {p K M' : ℕ} (G : P2Map p K M') : 0 < p ^ K * M' :=
  Nat.mul_pos (pow_pos G.prime.pos K) (by have := G.two_le_M'; omega)

end UU0

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ## `U_U0` Basics -/

/-- $A'_s = A_s/p^{e_s}$. -/
noncomputable def Ap (s : Fin (p ^ K * M')) : ℕ := (G.br s).A / p ^ padicValNat p (G.br s).A

/-- $\prod_{m<l}A'_{u_m}$. -/
noncomputable def apProd (u l : ℕ) : ℕ := ∏ m ∈ Finset.range l, G.Ap (G.cls (G.step^[m] u))

/- Without `include G in`, this type would not contain `G` and would become `∀ {p K M' : ℕ}, 0 < p ^ K * M'`, which is false
(the left-hand side is 0 for $p = 0, K = 1$ or for $M' = 0$; the counterexample is `UU0.M_pos_template_false`).
With `include G in` in front, the type is `∀ {p K M'} (G : P2Map p K M'), 0 < p ^ K * M'`, proved by `UU0.M_pos_of`.
The other lemmas of `U_U0` and `U_U1` do not use this lemma. -/
include G in
lemma M_pos : 0 < p ^ K * M' := UU0.M_pos_of G

lemma step_spec (x : ℕ) (hx : 1 ≤ x) :
    ((G.br (G.cls x)).d : ℤ) * (G.step x : ℤ) = ((G.br (G.cls x)).A : ℤ) * (x : ℤ) + (G.br (G.cls x)).b ∧
      1 ≤ G.step x := by
  set β := G.br (G.cls x) with hβ
  obtain ⟨hd1, hdM⟩ := G.F2 (G.cls x)
  have hF3 := G.F3 (G.cls x)
  have hF4 := G.F4 (G.cls x) x hx rfl
  rw [← hβ] at hd1 hdM hF3 hF4
  have hdvd : (β.d : ℤ) ∣ (β.A : ℤ) * (x : ℤ) + β.b := by
    have hx' : (x : ℤ) = ((x % (p ^ K * M') : ℕ) : ℤ) +
        ((p ^ K * M' : ℕ) : ℤ) * ((x / (p ^ K * M') : ℕ) : ℤ) := by
      have := Nat.mod_add_div x (p ^ K * M')
      exact_mod_cast this.symm
    have e : (β.A : ℤ) * (x : ℤ) + β.b =
        ((β.A : ℤ) * (((G.cls x : Fin (p ^ K * M')) : ℕ) : ℤ) + β.b) +
          ((p ^ K * M' : ℕ) : ℤ) * ((β.A : ℤ) * ((x / (p ^ K * M') : ℕ) : ℤ)) := by
      rw [hx']; simp only [cls]; ring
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

lemma iterate_pos (x : ℕ) (hx : 1 ≤ x) (i : ℕ) : 1 ≤ G.step^[i] x := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (G.step_spec _ ih).2

lemma lev_add (u i j : ℕ) : G.lev u (i + j) = G.lev u i + G.lev (G.step^[i] u) j := by
  unfold lev
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Function.iterate_add_apply, Nat.add_comm x i]

lemma lam_add (u i j : ℕ) : G.lam u (i + j) = G.lam u i * G.lam (G.step^[i] u) j := by
  unfold lam
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Function.iterate_add_apply, Nat.add_comm x i]

lemma lam_pos (u i : ℕ) : 0 < G.lam u i := by
  unfold lam
  refine Finset.prod_pos fun l _ => ?_
  unfold slope
  have hA := (G.G1 (G.cls (G.step^[l] u))).1
  have hd := (G.F2 (G.cls (G.step^[l] u))).1
  have hA' : (0 : ℚ) < ((G.br (G.cls (G.step^[l] u))).A : ℚ) := by exact_mod_cast hA
  have hd' : (0 : ℚ) < ((G.br (G.cls (G.step^[l] u))).d : ℚ) := by exact_mod_cast hd
  exact div_pos hA' hd'

lemma iota_ge (s : Fin (p ^ K * M')) : -(K : ℤ) ≤ G.iota s := by
  have hdvd : p ^ padicValNat p (G.br s).d ∣ p ^ K * M' :=
    dvd_trans pow_padicValNat_dvd (G.F2 s).2
  have hcop : Nat.Coprime (p ^ padicValNat p (G.br s).d) M' := Nat.Coprime.pow_left _ G.copM'
  have h1 : p ^ padicValNat p (G.br s).d ∣ p ^ K := hcop.dvd_of_dvd_mul_right hdvd
  have h2 : padicValNat p (G.br s).d ≤ K := (Nat.pow_dvd_pow_iff_le_right G.prime.one_lt).1 h1
  unfold iota
  have : (0 : ℤ) ≤ (padicValNat p (G.br s).A : ℤ) := by positivity
  have h' : (padicValNat p (G.br s).d : ℤ) ≤ K := by exact_mod_cast h2
  linarith

/-- Decomposition of the slope: $\lambda_i = p^{\iota_i}\prod A'/\prod d'$. -/
lemma lam_decomp (u i : ℕ) :
    G.lam u i = (p : ℚ) ^ (G.lev u i) * (G.apProd u i : ℚ) / (G.dqProd u i : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast G.prime.ne_zero
  induction i with
  | zero => simp [lam, lev, apProd, dqProd]
  | succ i ih =>
    set s := G.cls (G.step^[i] u) with hs
    have hl : G.lam u (i + 1) = G.lam u i * G.slope s := by
      simp [lam, Finset.prod_range_succ, hs]
    have hv : G.lev u (i + 1) = G.lev u i + G.iota s := by
      simp [lev, Finset.sum_range_succ, hs]
    have ha : G.apProd u (i + 1) = G.apProd u i * G.Ap s := by
      simp [apProd, Finset.prod_range_succ, hs]
    have hq : G.dqProd u (i + 1) = G.dqProd u i * G.dq s := by
      simp [dqProd, Finset.prod_range_succ, hs]
    have hA : ((G.br s).A : ℚ) = (p : ℚ) ^ padicValNat p (G.br s).A * (G.Ap s : ℚ) := by
      have := UU0.pow_mul_div (p := p) (n := (G.br s).A)
      unfold Ap
      exact_mod_cast this.symm
    have hD : ((G.br s).d : ℚ) = (p : ℚ) ^ padicValNat p (G.br s).d * (G.dq s : ℚ) := by
      have := UU0.pow_mul_div (p := p) (n := (G.br s).d)
      unfold dq
      exact_mod_cast this.symm
    have hdq : (G.dq s : ℚ) ≠ 0 := by
      have := UU0.div_pow_pos (p := p) (G.F2 s).1
      unfold dq
      exact_mod_cast (show (G.br s).d / p ^ padicValNat p (G.br s).d ≠ 0 by omega)
    have hdqP : (G.dqProd u i : ℚ) ≠ 0 := by
      unfold dqProd
      push_cast
      refine Finset.prod_ne_zero_iff.mpr fun m _ => ?_
      have := UU0.div_pow_pos (p := p) (G.F2 (G.cls (G.step^[m] u))).1
      unfold dq
      exact_mod_cast (show (G.br (G.cls (G.step^[m] u))).d /
        p ^ padicValNat p (G.br (G.cls (G.step^[m] u))).d ≠ 0 by omega)
    rw [hl, ih, hv, ha, hq, zpow_add₀ hp0]
    unfold slope iota
    rw [hA, hD, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
    push_cast
    have hpv : (p : ℚ) ^ padicValNat p (G.br s).d ≠ 0 := pow_ne_zero _ hp0
    field_simp

lemma dq_dvd (s : Fin (p ^ K * M')) : G.dq s ∣ M' := by
  have hd0 : (G.br s).d ≠ 0 := by have := (G.F2 s).1; omega
  have hcop : Nat.Coprime (G.dq s) (p ^ K) :=
    Nat.Coprime.pow_right _ (UU0.coprime_div G.prime hd0).symm
  have hdvd : G.dq s ∣ p ^ K * M' := by
    refine dvd_trans ?_ (G.F2 s).2
    unfold dq
    exact Nat.div_dvd_of_dvd pow_padicValNat_dvd
  exact hcop.dvd_of_dvd_mul_left hdvd

lemma coprime_ap (s : Fin (p ^ K * M')) : Nat.Coprime (G.Ap s) (p * M') := by
  have hA0 : (G.br s).A ≠ 0 := by have := (G.G1 s).1; omega
  have h1 : Nat.Coprime (G.Ap s) p := (UU0.coprime_div G.prime hA0).symm
  have h2 : Nat.Coprime (G.Ap s) M' := by
    refine Nat.Coprime.coprime_dvd_left ?_ (G.P2 s)
    unfold Ap
    exact Nat.div_dvd_of_dvd pow_padicValNat_dvd
  exact Nat.Coprime.mul_right h1 h2

lemma coprime_apProd_dqProd (u i : ℕ) :
    Nat.Coprime (G.apProd u i) (p * G.dqProd u i) := by
  unfold apProd dqProd
  refine Nat.Coprime.prod_left fun m _ => ?_
  have hc := G.coprime_ap (G.cls (G.step^[m] u))
  refine Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right (dvd_mul_right p M') hc) ?_
  refine Nat.Coprime.prod_right fun l _ => ?_
  exact Nat.Coprime.coprime_dvd_right (dvd_trans (G.dq_dvd _) (dvd_mul_left M' p)) hc

end P2Map

end Collatz.Buchi.R3.R5A
