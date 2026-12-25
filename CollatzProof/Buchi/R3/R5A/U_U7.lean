/-
Module `U_U7` of R5A.
The truncated return map $R_{\le S_0}$ (`r5B_3_stmt`).
Construction: for the positive representative $u_0 = c + M_R$ of the class $c$ modulo $M_R = p^KM'^{S_0}$, if $\sigma(u_0) \le S_0$ the branch is
$(A_R, b_R, d_R) = (\prod_{m<\sigma}A'_{u_m},\ d_RR(u_0) - A_Ru_0,\ p^{-\iota_\sigma}\prod_{m<\sigma}d'_{u_m})$; otherwise `none`.
That $\sigma$ and the difference formula are constant on the class follows from Lemma 1′ ($N_p = 0$, $Q = M'^{S_0}$, $i = \sigma$) and `sig_spec` (the auxiliary `UU7.ret_congr`).
Difference from the written proof: the written proof states the reduced form $A_R = \prod A'$, $d_R = p^{-\iota_\sigma}\prod d'$ as a single map. Here
`truncRet_slope` and `truncRet_unique` are shown from `IsTruncRet` alone, independently of this construction (for every return map, the slope is $\lambda_\sigma$).
Upstream lemmas: `U_U0` `step_spec`, `iterate_pos`, `lev_add`, `iota_ge`, `lam_decomp`, `dq_dvd`, `coprime_ap`,
`U_U1` `lemma1p`, `retLe_congr`. Uses SD's `FMap.step_spec` and `noNeutral_of_two_le_d`.
-/
import CollatzProof.Buchi.R3.R5A.Statements
import CollatzProof.Buchi.R3.F7.Main
import CollatzProof.Buchi.R3.R5A.U_U0
import CollatzProof.Buchi.R3.R5A.U_U1
import CollatzProof.Buchi.R3.R5A.U_U2
import CollatzProof.Buchi.R3.R5A.U_U3
import CollatzProof.Buchi.R3.R5A.U_U4
import CollatzProof.Buchi.R3.R5A.U_U5
import CollatzProof.Buchi.R3.R5A.U_U6

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ## `U_U7` The truncated return map -/

lemma sig_spec (u S : ℕ) (h : G.RetLe u S) :
    1 ≤ G.sig u ∧ G.sig u ≤ S ∧ G.lev u (G.sig u) < 0 ∧ ∀ l, 1 ≤ l → l < G.sig u → 0 ≤ G.lev u l := by
  obtain ⟨s, hs1, hsS, hs⟩ := h
  have hex : G.HasRet u := ⟨s, hs1, hs⟩
  have e : G.sig u = Nat.find hex := by
    unfold sig
    rw [dite_eq_left hex]
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]; exact h1
  · rw [e]; exact le_trans (Nat.find_min' hex ⟨hs1, hs⟩) hsS
  · rw [e]; exact h2
  · intro l hl1 hl
    rw [e] at hl
    by_contra hneg
    exact Nat.find_min hex hl ⟨hl1, not_le.mp hneg⟩

end P2Map

namespace UU7

variable {p K M' : ℕ} (G : P2Map p K M')

/-- If $n \ge 1$, then $n/p^{v_p(n)} \ge 1$. -/
lemma one_le_div_pow {n : ℕ} (hn : 1 ≤ n) : 1 ≤ n / p ^ padicValNat p n := by
  have h : p ^ padicValNat p n * (n / p ^ padicValNat p n) = n :=
    Nat.mul_div_cancel' pow_padicValNat_dvd
  rcases Nat.eq_zero_or_pos (n / p ^ padicValNat p n) with h0 | h0
  · rw [h0, mul_zero] at h; omega
  · exact h0

/-- $d'_s \ge 1$. -/
lemma dq_pos (s : Fin (p ^ K * M')) : 1 ≤ G.dq s := one_le_div_pow (G.F2 s).1

/-- $A'_s \ge 1$. -/
lemma Ap_pos (s : Fin (p ^ K * M')) : 1 ≤ G.Ap s := one_le_div_pow (G.G1 s).1

/-- $D'_l \ge 1$. -/
lemma dqProd_pos (u l : ℕ) : 1 ≤ G.dqProd u l := by
  unfold P2Map.dqProd
  exact Finset.one_le_prod (fun m _ => dq_pos G _)

/-- $\prod_{m<l}A'_{u_m} \ge 1$. -/
lemma apProd_pos (u l : ℕ) : 1 ≤ G.apProd u l := by
  unfold P2Map.apProd
  exact Finset.one_le_prod (fun m _ => Ap_pos G _)

/-- $D'_l \mid M'^l$. -/
lemma dqProd_dvd (u l : ℕ) : G.dqProd u l ∣ M' ^ l := by
  unfold P2Map.dqProd
  have h := Finset.prod_dvd_prod_of_dvd (s := Finset.range l)
    (fun m => G.dq (G.cls (G.step^[m] u))) (fun _ => M') (fun m _ => G.dq_dvd _)
  simpa [Finset.prod_const, Finset.card_range] using h

/-- $\prod_{m<l}A'_{u_m}$ is coprime to $pM'$. -/
lemma apProd_coprime (u l : ℕ) : Nat.Coprime (G.apProd u l) (p * M') := by
  unfold P2Map.apProd
  exact Nat.Coprime.prod_left fun m _ => G.coprime_ap _

/-- If the sequences of classes agree below $i$, the levels agree. -/
lemma lev_eq_of_cls (u u' i : ℕ) (h : ∀ l < i, G.cls (G.step^[l] u') = G.cls (G.step^[l] u)) :
    G.lev u' i = G.lev u i := by
  unfold P2Map.lev
  exact Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_range.1 hl)]

include G in
/-- The modulus of the return is at least 2. -/
lemma MR_two_le (S0 : ℕ) : 2 ≤ p ^ K * M' ^ S0 := by
  have hp := G.prime.two_le
  have hK := G.one_le_K
  have h1 : p ≤ p ^ K := Nat.le_self_pow (by omega) p
  have h2 : 1 ≤ M' ^ S0 := Nat.one_le_pow _ _ (by have := G.two_le_M'; omega)
  calc 2 ≤ p ^ K := le_trans hp h1
    _ = p ^ K * 1 := (mul_one _).symm
    _ ≤ p ^ K * M' ^ S0 := Nat.mul_le_mul_left _ h2

/-- At points with $\sigma(u) < \infty$, $-K \le \iota_\sigma(u) < 0$. -/
lemma lev_sig_bounds (u S : ℕ) (h : G.RetLe u S) :
    -(K : ℤ) ≤ G.lev u (G.sig u) ∧ G.lev u (G.sig u) < 0 := by
  obtain ⟨h1, -, h3, h4⟩ := G.sig_spec u S h
  refine ⟨?_, h3⟩
  obtain ⟨t, ht⟩ : ∃ t, G.sig u = t + 1 := ⟨G.sig u - 1, by omega⟩
  have hadd := G.lev_add u t 1
  have h0 : 0 ≤ G.lev u t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp [P2Map.lev]
    · exact h4 t h (by omega)
  have h1' : G.lev (G.step^[t] u) 1 = G.iota (G.cls (G.step^[t] u)) := by simp [P2Map.lev]
  have hi := G.iota_ge (G.cls (G.step^[t] u))
  rw [ht, hadd, h1']
  linarith

/-- The exponent $-\iota_\sigma(u)$ of the power of $p$ in the return branch. -/
noncomputable def nR (u : ℕ) : ℕ := (-(G.lev u (G.sig u))).toNat

/-- The denominator of the return branch $d_R = p^{-\iota_\sigma}\prod_{m<\sigma}d'_{u_m}$. -/
noncomputable def dR (u : ℕ) : ℕ := p ^ nR G u * G.dqProd u (G.sig u)

/-- The multiplier of the return branch $A_R = \prod_{m<\sigma}A'_{u_m}$. -/
noncomputable def AR (u : ℕ) : ℕ := G.apProd u (G.sig u)

/-- The intercept of the return branch $b_R = d_RR(u) - A_Ru$. -/
noncomputable def bR (u : ℕ) : ℤ := (dR G u : ℤ) * (G.retMap u : ℤ) - (AR G u : ℤ) * (u : ℤ)

/-- The return branch $(A_R, b_R, d_R)$. -/
noncomputable def brR (u : ℕ) : Branch := ⟨AR G u, bR G u, dR G u⟩

lemma nR_bounds (u S : ℕ) (h : G.RetLe u S) :
    1 ≤ nR G u ∧ nR G u ≤ K ∧ ((nR G u : ℕ) : ℤ) = -G.lev u (G.sig u) := by
  obtain ⟨hK, hneg⟩ := lev_sig_bounds G u S h
  have hn : ((nR G u : ℕ) : ℤ) = -G.lev u (G.sig u) := Int.toNat_of_nonneg (by omega)
  refine ⟨?_, ?_, hn⟩ <;> omega

lemma dR_pos (u : ℕ) : 1 ≤ dR G u := by
  unfold dR
  have h1 : 1 ≤ p ^ nR G u := Nat.one_le_pow _ _ G.prime.pos
  have h2 := dqProd_pos G u (G.sig u)
  nlinarith

lemma p_le_dR (u S : ℕ) (h : G.RetLe u S) : p ≤ dR G u := by
  obtain ⟨hn1, -, -⟩ := nR_bounds G u S h
  unfold dR
  have h1 : p ≤ p ^ nR G u := Nat.le_self_pow (by omega) p
  have h2 := dqProd_pos G u (G.sig u)
  calc p ≤ p ^ nR G u := h1
    _ = p ^ nR G u * 1 := (mul_one _).symm
    _ ≤ p ^ nR G u * G.dqProd u (G.sig u) := Nat.mul_le_mul_left _ h2

lemma dR_dvd (u S0 : ℕ) (h : G.RetLe u S0) : dR G u ∣ p ^ K * M' ^ S0 := by
  obtain ⟨-, hnK, -⟩ := nR_bounds G u S0 h
  obtain ⟨-, hS, -, -⟩ := G.sig_spec u S0 h
  unfold dR
  exact mul_dvd_mul (pow_dvd_pow p hnK) (dvd_trans (dqProd_dvd G u (G.sig u)) (pow_dvd_pow M' hS))

lemma AR_coprime (u S0 : ℕ) : Nat.Coprime (AR G u) (p ^ K * M' ^ S0) := by
  have h := apProd_coprime G u (G.sig u)
  have hp : Nat.Coprime (AR G u) p := Nat.Coprime.coprime_dvd_right (dvd_mul_right p M') h
  have hm : Nat.Coprime (AR G u) M' := Nat.Coprime.coprime_dvd_right (dvd_mul_left M' p) h
  exact Nat.Coprime.mul_right (Nat.Coprime.pow_right K hp) (Nat.Coprime.pow_right S0 hm)

/-- Slope: $\lambda_\sigma(u) = A_R/d_R$. -/
lemma lam_sig_eq (u S : ℕ) (h : G.RetLe u S) :
    G.lam u (G.sig u) = (AR G u : ℚ) / (dR G u : ℚ) := by
  obtain ⟨-, -, hn⟩ := nR_bounds G u S h
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast G.prime.ne_zero
  rw [G.lam_decomp u (G.sig u)]
  have hz : (p : ℚ) ^ (G.lev u (G.sig u)) = ((p : ℚ) ^ (nR G u))⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg, hn, neg_neg]
  have hq : (G.dqProd u (G.sig u) : ℚ) ≠ 0 := by
    have := dqProd_pos G u (G.sig u)
    exact_mod_cast (show G.dqProd u (G.sig u) ≠ 0 by omega)
  have hpn : (p : ℚ) ^ (nR G u) ≠ 0 := pow_ne_zero _ hp0
  unfold AR dR
  rw [hz]
  push_cast
  field_simp

/-- A return point $u$ ($\sigma(u) \le S_0$) and a positive point $x$ congruent to it modulo $p^KM'^{S_0}$: $\sigma(x) = \sigma(u)$, and
$R(u) - R(x) = \lambda_\sigma(u)(u - x)$. -/
lemma ret_congr (S0 u x : ℕ) (hu : 1 ≤ u) (hx : 1 ≤ x) (hc : Nat.ModEq (p ^ K * M' ^ S0) u x)
    (hr : G.RetLe u S0) :
    G.sig x = G.sig u ∧
      ((G.retMap u : ℕ) : ℚ) - ((G.retMap x : ℕ) : ℚ) = G.lam u (G.sig u) * ((u : ℚ) - (x : ℚ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := G.sig_spec u S0 hr
  have hQ : ∀ l < G.sig u, M' * G.dqProd u l ∣ M' ^ S0 := fun l hl => by
    have : M' * G.dqProd u l ∣ M' ^ (l + 1) := by
      rw [pow_succ']
      exact mul_dvd_mul_left M' (dqProd_dvd G u l)
    exact dvd_trans this (pow_dvd_pow M' (by omega))
  have hN : ∀ l < G.sig u, -((0 : ℕ) : ℤ) ≤ G.lev u l := fun l hl => by
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · subst h0; simp [P2Map.lev]
    · simpa using h4 l h0 hl
  have hc' : Nat.ModEq (p ^ (K + 0) * M' ^ S0) u x := by simpa using hc
  obtain ⟨hcl, hdf⟩ := G.lemma1p 0 (M' ^ S0) (G.sig u) u x hu hx hQ hN hc'
  have hlev : ∀ l ≤ G.sig u, G.lev x l = G.lev u l := fun l hl =>
    lev_eq_of_cls G u x l (fun m hm => hcl m (by omega))
  have hrx : G.RetLe x (G.sig u) := ⟨G.sig u, h1, le_rfl, by rw [hlev _ le_rfl]; exact h3⟩
  obtain ⟨a1, a2, a3, -⟩ := G.sig_spec x (G.sig u) hrx
  have hsig : G.sig x = G.sig u := by
    rcases lt_or_eq_of_le a2 with hlt | heq
    · exfalso
      have := h4 (G.sig x) a1 hlt
      rw [hlev _ a2] at a3
      linarith
    · exact heq
  refine ⟨hsig, ?_⟩
  unfold P2Map.retMap
  rw [hsig]
  exact hdf (G.sig u) le_rfl

/-- The linear formula of the return branch: at positive points $x$ of the class, $d_RR(x) = A_Rx + b_R$. -/
lemma brR_spec (S0 u x : ℕ) (hu : 1 ≤ u) (hx : 1 ≤ x) (hc : Nat.ModEq (p ^ K * M' ^ S0) u x)
    (hr : G.RetLe u S0) :
    ((dR G u : ℕ) : ℤ) * ((G.retMap x : ℕ) : ℤ) = ((AR G u : ℕ) : ℤ) * (x : ℤ) + bR G u := by
  obtain ⟨-, hdf⟩ := ret_congr G S0 u x hu hx hc hr
  rw [lam_sig_eq G u S0 hr] at hdf
  have hd : (dR G u : ℚ) ≠ 0 := by
    have := dR_pos G u
    exact_mod_cast (show dR G u ≠ 0 by omega)
  have e : ((dR G u : ℕ) : ℚ) * (((G.retMap u : ℕ) : ℚ) - ((G.retMap x : ℕ) : ℚ)) =
      ((AR G u : ℕ) : ℚ) * ((u : ℚ) - (x : ℚ)) := by
    rw [hdf]; field_simp
  have hq : ((dR G u : ℕ) : ℚ) * ((G.retMap x : ℕ) : ℚ) =
      ((AR G u : ℕ) : ℚ) * (x : ℚ) +
        (((dR G u : ℕ) : ℚ) * ((G.retMap u : ℕ) : ℚ) - ((AR G u : ℕ) : ℚ) * (u : ℚ)) := by
    linear_combination (-1 : ℚ) * e
  unfold bR
  exact_mod_cast hq

/-- The positive representative $c + M_R$ of the class $c \bmod M_R$. -/
def rep (S0 : ℕ) (c : Fin (p ^ K * M' ^ S0)) : ℕ := (c : ℕ) + p ^ K * M' ^ S0

lemma rep_mod (S0 : ℕ) (c : Fin (p ^ K * M' ^ S0)) : rep S0 c % (p ^ K * M' ^ S0) = c := by
  unfold rep
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt c.2]

include G in
lemma rep_pos (S0 : ℕ) (c : Fin (p ^ K * M' ^ S0)) : 1 ≤ rep S0 c := by
  have := MR_two_le G S0
  unfold rep
  omega

lemma rep_modEq (S0 : ℕ) (c : Fin (p ^ K * M' ^ S0)) (x : ℕ) (hx : x % (p ^ K * M' ^ S0) = c) :
    Nat.ModEq (p ^ K * M' ^ S0) (rep S0 c) x := by
  unfold Nat.ModEq
  rw [rep_mod, hx]

open Classical in
/-- The table of branches of the return map. -/
noncomputable def brMap (S0 : ℕ) (c : Fin (p ^ K * M' ^ S0)) : Option Branch :=
  if G.RetLe (rep S0 c) S0 then some (brR G (rep S0 c)) else none

lemma brMap_some {S0 : ℕ} {c : Fin (p ^ K * M' ^ S0)} {β : Branch} (h : brMap G S0 c = some β) :
    G.RetLe (rep S0 c) S0 ∧ β = brR G (rep S0 c) := by
  unfold brMap at h
  by_cases hr : G.RetLe (rep S0 c) S0
  · rw [ite_eq_left hr] at h
    exact ⟨hr, (Option.some.inj h).symm⟩
  · rw [ite_eq_right hr] at h
    cases h

/-- The return map $R_{\le S_0}$ (`FMap (p ^ K * M' ^ S0)`). -/
noncomputable def gRmap (S0 : ℕ) : FMap (p ^ K * M' ^ S0) where
  br := brMap G S0
  two_le := MR_two_le G S0
  F1 := fun s β h => by
    obtain ⟨-, rfl⟩ := brMap_some G h
    exact ⟨apProd_pos G _ _, AR_coprime G _ S0⟩
  F2 := fun s β h => by
    obtain ⟨hr, rfl⟩ := brMap_some G h
    exact ⟨dR_pos G _, dR_dvd G _ S0 hr⟩
  F3 := fun s β h => by
    obtain ⟨hr, rfl⟩ := brMap_some G h
    show ((dR G (rep S0 s) : ℕ) : ℤ) ∣ ((AR G (rep S0 s) : ℕ) : ℤ) * ((s : ℕ) : ℤ) + bR G (rep S0 s)
    have hdM : ((dR G (rep S0 s) : ℕ) : ℤ) ∣ ((p ^ K * M' ^ S0 : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dR_dvd G _ S0 hr)
    have e : ((AR G (rep S0 s) : ℕ) : ℤ) * ((s : ℕ) : ℤ) + bR G (rep S0 s) =
        ((dR G (rep S0 s) : ℕ) : ℤ) * ((G.retMap (rep S0 s) : ℕ) : ℤ) -
          ((AR G (rep S0 s) : ℕ) : ℤ) * ((p ^ K * M' ^ S0 : ℕ) : ℤ) := by
      unfold bR rep
      push_cast
      ring
    rw [e]
    exact dvd_sub (dvd_mul_right _ _) (Dvd.dvd.mul_left hdM _)
  F4 := fun s β h x hx hxs => by
    obtain ⟨hr, rfl⟩ := brMap_some G h
    show ((dR G (rep S0 s) : ℕ) : ℤ) ≤ ((AR G (rep S0 s) : ℕ) : ℤ) * (x : ℤ) + bR G (rep S0 s)
    rw [← brR_spec G S0 (rep S0 s) x (rep_pos G S0 s) hx (rep_modEq S0 s x hxs) hr]
    have h1 : (1 : ℤ) ≤ ((G.retMap x : ℕ) : ℤ) := by
      have := G.iterate_pos x hx (G.sig x)
      unfold P2Map.retMap
      exact_mod_cast this
    have h2 : (0 : ℤ) ≤ ((dR G (rep S0 s) : ℕ) : ℤ) := by positivity
    nlinarith

lemma gRmap_isTruncRet (S0 : ℕ) : G.IsTruncRet S0 (gRmap G S0) := by
  intro u hu
  set c := (gRmap G S0).cls u with hc
  have hcu : Nat.ModEq (p ^ K * M' ^ S0) (rep S0 c) u := rep_modEq S0 c u rfl
  have hiff : G.RetLe (rep S0 c) S0 ↔ G.RetLe u S0 :=
    G.retLe_congr S0 _ u (rep_pos G S0 c) hu hcu
  refine ⟨?_, ?_⟩
  · show (brMap G S0 c).isSome ↔ _
    unfold brMap
    by_cases hr : G.RetLe (rep S0 c) S0
    · rw [ite_eq_left hr]
      simp [hiff.mp hr]
    · rw [ite_eq_right hr]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun h => hr (hiff.mpr h)
  · intro hru
    have hr : G.RetLe (rep S0 c) S0 := hiff.mpr hru
    have hbr : (gRmap G S0).br ((gRmap G S0).cls u) = some (brR G (rep S0 c)) := by
      show brMap G S0 c = _
      unfold brMap
      rw [ite_eq_left hr]
    have hs := ((gRmap G S0).step_spec u hu hbr).1
    have he := brR_spec G S0 (rep S0 c) u (rep_pos G S0 c) hu hcu hr
    have hd : (0 : ℤ) < ((dR G (rep S0 c) : ℕ) : ℤ) := by
      have := dR_pos G (rep S0 c)
      exact_mod_cast (show 0 < dR G (rep S0 c) by omega)
    have h1 : ((dR G (rep S0 c) : ℕ) : ℤ) * (((gRmap G S0).step u : ℕ) : ℤ) =
        ((dR G (rep S0 c) : ℕ) : ℤ) * ((G.retMap u : ℕ) : ℤ) := by
      rw [he]
      exact hs
    have h2 : (((gRmap G S0).step u : ℕ) : ℤ) = ((G.retMap u : ℕ) : ℤ) :=
      mul_left_cancel₀ hd.ne' h1
    exact_mod_cast h2

/-- Equality of branches. -/
lemma branch_ext {β₁ β₂ : Branch} (hA : β₁.A = β₂.A) (hb : β₁.b = β₂.b) (hd : β₁.d = β₂.d) :
    β₁ = β₂ := by
  cases β₁
  cases β₂
  simp only [Branch.mk.injEq]
  exact ⟨hA, hb, hd⟩

/-- The coefficients of a branch of an `FMap` are coprime. -/
lemma coprime_Ad {M : ℕ} (g : FMap M) {s : Fin M} {β : Branch} (h : g.br s = some β) :
    Nat.Coprime β.A β.d :=
  Nat.Coprime.coprime_dvd_right (g.F2 s β h).2 (g.F1 s β h).2

/-- Two branches that take the same values at two points $x_0$ and $x_0 + m$ ($m > 0$) are equal. -/
lemma branch_eq_of_two {β₁ β₂ : Branch} (hc1 : Nat.Coprime β₁.A β₁.d) (hc2 : Nat.Coprime β₂.A β₂.d)
    (hd2 : 1 ≤ β₂.d) (x0 m : ℤ) (y0 y1 : ℤ) (hm : 0 < m)
    (e10 : (β₁.d : ℤ) * y0 = β₁.A * x0 + β₁.b) (e11 : (β₁.d : ℤ) * y1 = β₁.A * (x0 + m) + β₁.b)
    (e20 : (β₂.d : ℤ) * y0 = β₂.A * x0 + β₂.b) (e21 : (β₂.d : ℤ) * y1 = β₂.A * (x0 + m) + β₂.b) :
    β₁ = β₂ := by
  have f1 : (β₁.d : ℤ) * (y1 - y0) = β₁.A * m := by linear_combination e11 - e10
  have f2 : (β₂.d : ℤ) * (y1 - y0) = β₂.A * m := by linear_combination e21 - e20
  have f3 : ((β₁.d * β₂.A : ℕ) : ℤ) * m = ((β₂.d * β₁.A : ℕ) : ℤ) * m := by
    push_cast
    linear_combination (β₂.d : ℤ) * f1 - (β₁.d : ℤ) * f2
  have f4 : β₁.d * β₂.A = β₂.d * β₁.A := by
    have := mul_right_cancel₀ hm.ne' f3
    exact_mod_cast this
  have g1 : β₁.d ∣ β₂.d := by
    have : β₁.d ∣ β₂.d * β₁.A := ⟨β₂.A, f4.symm⟩
    exact Nat.Coprime.dvd_of_dvd_mul_right hc1.symm this
  have g2 : β₂.d ∣ β₁.d := by
    have : β₂.d ∣ β₁.d * β₂.A := ⟨β₁.A, f4⟩
    exact Nat.Coprime.dvd_of_dvd_mul_right hc2.symm this
  have hd : β₁.d = β₂.d := Nat.dvd_antisymm g1 g2
  have hA : β₁.A = β₂.A := by
    rw [hd] at f4
    exact (Nat.eq_of_mul_eq_mul_left (by omega) f4).symm
  have hb : β₁.b = β₂.b := by
    have hAz : (β₁.A : ℤ) = β₂.A := by exact_mod_cast hA
    have hdz : (β₁.d : ℤ) = β₂.d := by exact_mod_cast hd
    linear_combination e20 - e10 + y0 * hdz - x0 * hAz
  exact branch_ext hA hb hd

end UU7

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

lemma truncRet_exists (S0 : ℕ) (hS0 : 1 ≤ S0) :
    ∃ gR : FMap (p ^ K * M' ^ S0), G.IsTruncRet S0 gR ∧ (∀ c β, gR.br c = some β → p ≤ β.d) :=
  ⟨UU7.gRmap G S0, UU7.gRmap_isTruncRet G S0, fun c β h => by
    obtain ⟨hr, rfl⟩ := UU7.brMap_some G h
    exact UU7.p_le_dR G _ S0 hr⟩

lemma truncRet_unique (S0 : ℕ) (g₁ g₂ : FMap (p ^ K * M' ^ S0)) (h₁ : G.IsTruncRet S0 g₁)
    (h₂ : G.IsTruncRet S0 g₂) : g₁.br = g₂.br := by
  funext c
  have hMR : 2 ≤ p ^ K * M' ^ S0 := g₁.two_le
  set x0 := UU7.rep S0 c with hx0d
  have hx0 : 1 ≤ x0 := UU7.rep_pos G S0 c
  have hx1 : 1 ≤ x0 + p ^ K * M' ^ S0 := by omega
  have hm0 : x0 % (p ^ K * M' ^ S0) = c := UU7.rep_mod S0 c
  have hm1 : (x0 + p ^ K * M' ^ S0) % (p ^ K * M' ^ S0) = c := by rw [Nat.add_mod_right, hm0]
  have hc10 : g₁.cls x0 = c := Fin.ext hm0
  have hc11 : g₁.cls (x0 + p ^ K * M' ^ S0) = c := Fin.ext hm1
  have hc20 : g₂.cls x0 = c := Fin.ext hm0
  have hc21 : g₂.cls (x0 + p ^ K * M' ^ S0) = c := Fin.ext hm1
  have hmod : Nat.ModEq (p ^ K * M' ^ S0) x0 (x0 + p ^ K * M' ^ S0) := by
    unfold Nat.ModEq; rw [hm0, hm1]
  obtain ⟨i1, s1⟩ := h₁ x0 hx0
  obtain ⟨i2, s2⟩ := h₂ x0 hx0
  rw [hc10] at i1
  rw [hc20] at i2
  by_cases hr : G.RetLe x0 S0
  · obtain ⟨β₁, hβ₁⟩ := Option.isSome_iff_exists.mp (i1.mpr hr)
    obtain ⟨β₂, hβ₂⟩ := Option.isSome_iff_exists.mp (i2.mpr hr)
    rw [hβ₁, hβ₂]
    congr 1
    have hr' : G.RetLe (x0 + p ^ K * M' ^ S0) S0 := (G.retLe_congr S0 _ _ hx0 hx1 hmod).mp hr
    have e10 := (g₁.step_spec x0 hx0 (by rw [hc10]; exact hβ₁)).1
    have e11 := (g₁.step_spec _ hx1 (by rw [hc11]; exact hβ₁)).1
    have e20 := (g₂.step_spec x0 hx0 (by rw [hc20]; exact hβ₂)).1
    have e21 := (g₂.step_spec _ hx1 (by rw [hc21]; exact hβ₂)).1
    rw [s1 hr] at e10
    rw [(h₁ _ hx1).2 hr'] at e11
    rw [s2 hr] at e20
    rw [(h₂ _ hx1).2 hr'] at e21
    push_cast at e11 e21
    exact UU7.branch_eq_of_two (UU7.coprime_Ad g₁ hβ₁) (UU7.coprime_Ad g₂ hβ₂)
      (g₂.F2 c β₂ hβ₂).1 (x0 : ℤ) ((p ^ K * M' ^ S0 : ℕ) : ℤ) _ _ (by exact_mod_cast (show 0 < p ^ K * M' ^ S0 by omega))
      e10 (by push_cast; exact e11) e20 (by push_cast; exact e21)
  · have n1 : g₁.br c = none := Option.not_isSome_iff_eq_none.mp (fun h => hr (i1.mp h))
    have n2 : g₂.br c = none := Option.not_isSome_iff_eq_none.mp (fun h => hr (i2.mp h))
    rw [n1, n2]

/-- The slope of a branch of the return map is $\lambda_\sigma$. -/
lemma truncRet_slope (S0 : ℕ) (gR : FMap (p ^ K * M' ^ S0)) (h : G.IsTruncRet S0 gR) (u : ℕ) (hu : 1 ≤ u)
    (hr : G.RetLe u S0) (β : Branch) (hβ : gR.br (gR.cls u) = some β) :
    (β.A : ℚ) / (β.d : ℚ) = G.lam u (G.sig u) := by
  have hMR : 2 ≤ p ^ K * M' ^ S0 := gR.two_le
  obtain ⟨x, hxd⟩ : ∃ x, x = u + p ^ K * M' ^ S0 := ⟨_, rfl⟩
  have hx : 1 ≤ x := by omega
  have hcx : gR.cls x = gR.cls u := Fin.ext (by simp [FMap.cls, hxd, Nat.add_mod_right])
  have hmod : Nat.ModEq (p ^ K * M' ^ S0) u x := by
    unfold Nat.ModEq; rw [hxd, Nat.add_mod_right]
  have hrx : G.RetLe x S0 := (G.retLe_congr S0 u x hu hx hmod).mp hr
  have e0 := (gR.step_spec u hu hβ).1
  have e1 := (gR.step_spec x hx (by rw [hcx]; exact hβ)).1
  rw [(h u hu).2 hr] at e0
  rw [(h x hx).2 hrx] at e1
  obtain ⟨-, hdf⟩ := UU7.ret_congr G S0 u x hu hx hmod hr
  have hd : (0 : ℚ) < (β.d : ℚ) := by exact_mod_cast (gR.F2 _ _ hβ).1
  have hmq : (0 : ℚ) < ((p ^ K * M' ^ S0 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < p ^ K * M' ^ S0 by omega)
  have q0 : (β.d : ℚ) * ((G.retMap u : ℕ) : ℚ) = (β.A : ℚ) * (u : ℚ) + (β.b : ℚ) := by exact_mod_cast e0
  have q1 : (β.d : ℚ) * ((G.retMap x : ℕ) : ℚ) = (β.A : ℚ) * (x : ℚ) + (β.b : ℚ) := by exact_mod_cast e1
  have hxq : (x : ℚ) = (u : ℚ) + ((p ^ K * M' ^ S0 : ℕ) : ℚ) := by rw [hxd]; push_cast; ring
  rw [hxq] at q1 hdf
  rw [div_eq_iff hd.ne']
  have key : (β.A : ℚ) * ((p ^ K * M' ^ S0 : ℕ) : ℚ) =
      G.lam u (G.sig u) * (β.d : ℚ) * ((p ^ K * M' ^ S0 : ℕ) : ℚ) := by
    linear_combination (-1 : ℚ) * q1 + q0 - (β.d : ℚ) * hdf
  exact mul_right_cancel₀ hmq.ne' key

lemma truncRet_noNeutral (S0 : ℕ) (gR : FMap (p ^ K * M' ^ S0)) (h : G.IsTruncRet S0 gR)
    (hd : ∀ c β, gR.br c = some β → p ≤ β.d) : gR.NoNeutral :=
  gR.noNeutral_of_two_le_d (fun c β hc => le_trans G.prime.two_le (hd c β hc))

end P2Map

end Collatz.Buchi.R3.R5A
