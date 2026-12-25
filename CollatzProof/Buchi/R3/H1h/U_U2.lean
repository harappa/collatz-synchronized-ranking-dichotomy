/-
Module `U_U2` of H1h (the main theorem with halting classes).
Lemma 2 (return map, with halting classes) and uniqueness.

Outline of the proof:
* H1's `UU3.retA`, `retE`, `retB`, `retBr` (no global hypothesis) are applied to the identity completion `G.full`. H1's `UU3.ret_diff`,
  `ret_eq`, `retF` take the global hypothesis `hall : AllSigmaFin`, so per-class versions that hold at points of classes with `RetCls` were rebuilt
  (Lemma 1 with $N = 0$, $s = \sigma$; the properties of $\sigma$ are `sig_retAt` and `lev_sig_bounds` of `U_U0`).
* `retFH`: the branch `UU3.retBr G.full c` on classes with `RetCls`, halt elsewhere. Finiteness of $\rho$ is not used.
* Uniqueness: the placement of the active classes is determined by the first conjunct of `IsReturnMap`, and the branches of the active classes are determined by the one-step
  formulas at the two points $u^*$, $u^* + p^K$ and reducedness (H1's `UU3.reduced_eq`) (the shape of the proof of H1's `return_unique`).
Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.H1h.UU2`.
-/
import CollatzProof.Buchi.R3.H1h.Defs
import CollatzProof.Buchi.R3.H1h.U_U0
import CollatzProof.Buchi.R3.H1h.U_U1

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1h

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7 Collatz.Buchi.R3.H1

namespace UU2

variable {p K : ℕ} (G : PMapH p K)

/-- Casting the exponent $e = -\iota_{\sigma(c)}(c)$ back to an integer (for a class with `RetCls`). -/
lemma retE_cast (c : Fin (p ^ K)) (h : G.RetCls c) :
    ((UU3.retE G.full c : ℕ) : ℤ) = -(G.full.lev (G.full.rep c) (G.full.sig c)) := by
  have := (G.lev_sig_bounds c h).1
  unfold UU3.retE
  omega

lemma one_le_retE (c : Fin (p ^ K)) (h : G.RetCls c) : 1 ≤ UU3.retE G.full c := by
  have h1 := retE_cast G c h
  have h2 := (G.lev_sig_bounds c h).1
  omega

lemma retE_le (c : Fin (p ^ K)) (h : G.RetCls c) : UU3.retE G.full c ≤ K := by
  have h1 := retE_cast G c h
  have h2 := (G.lev_sig_bounds c h).2
  omega

/-- The product of slopes in lowest terms $A'/p^e$ (for a class with `RetCls`). -/
lemma lam_eq_div (c : Fin (p ^ K)) (h : G.RetCls c) :
    G.full.lam (G.full.rep c) (G.full.sig c) = (UU3.retA G.full c : ℚ) / ((p ^ UU3.retE G.full c : ℕ) : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast G.prime.ne_zero
  rw [(UU3.retA_spec G.full c).2.2]
  have hl : G.full.lev (G.full.rep c) (G.full.sig c) = -((UU3.retE G.full c : ℕ) : ℤ) := by
    rw [retE_cast G c h]; ring
  rw [hl, zpow_neg, zpow_natCast]
  push_cast
  field_simp

/-- Difference of return values of points of the same class (at points of a class with `RetCls`): $R(x) - R(u^*) = \lambda_\sigma(u^*)(x - u^*)$. -/
lemma ret_diff (x : ℕ) (hx : 1 ≤ x) (h : G.RetCls (G.full.cls x)) :
    ((G.full.retMap x : ℕ) : ℚ) - ((G.full.retMap (G.full.rep (G.full.cls x)) : ℕ) : ℚ) =
      G.full.lam (G.full.rep (G.full.cls x)) (G.full.sig (G.full.cls x)) *
        ((G.full.rep (G.full.cls x) : ℚ) - (x : ℚ)) * (-1) := by
  set c := G.full.cls x with hc
  have hcr : G.full.cls (G.full.rep c) = c := G.full.cls_rep c
  have hmod : G.full.rep c % p ^ (K + 0) = x % p ^ (K + 0) := by
    have := congrArg Fin.val (hcr.trans hc)
    simpa [PMap.cls, PMap.clsJ] using this
  obtain ⟨⟨-, hact, -⟩, hmin⟩ := G.sig_retAt c h
  have hlev : ∀ l < G.full.sig c, -((0 : ℕ) : ℤ) ≤ G.full.lev (G.full.rep c) l := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp [G.full.lev_zero]
    · simpa using hmin l hl0 hl
  obtain ⟨-, -, h2, -⟩ :=
    PMapH.lemma1 p K G 0 (G.full.sig c) (G.full.rep c) x (G.full.rep_pos c) hx hmod hact hlev
  have := h2 (G.full.sig c) le_rfl
  unfold PMap.retMap
  rw [hcr]
  linear_combination -this

/-- Formula for the branch of the return map (at positive points $x$ of a class with `RetCls`): $p^eR(x) = A'x + b$. -/
lemma ret_eq (x : ℕ) (hx : 1 ≤ x) (h : G.RetCls (G.full.cls x)) :
    ((p ^ UU3.retE G.full (G.full.cls x) : ℕ) : ℤ) * (G.full.retMap x : ℤ) =
      (UU3.retA G.full (G.full.cls x) : ℤ) * (x : ℤ) + UU3.retB G.full (G.full.cls x) := by
  have hd := ret_diff G x hx h
  rw [lam_eq_div G _ h] at hd
  have hD : ((p ^ UU3.retE G.full (G.full.cls x) : ℕ) : ℚ) ≠ 0 := by
    have : p ^ UU3.retE G.full (G.full.cls x) ≠ 0 := pow_ne_zero _ G.prime.ne_zero
    exact_mod_cast this
  have hq : ((p ^ UU3.retE G.full (G.full.cls x) : ℕ) : ℚ) * (G.full.retMap x : ℚ) =
      (UU3.retA G.full (G.full.cls x) : ℚ) * (x : ℚ) +
        (((p ^ UU3.retE G.full (G.full.cls x) : ℕ) : ℚ) * (G.full.retMap (G.full.rep (G.full.cls x)) : ℚ) -
          (UU3.retA G.full (G.full.cls x) : ℚ) * (G.full.rep (G.full.cls x) : ℚ)) := by
    field_simp at hd
    linear_combination hd
  unfold UU3.retB
  exact_mod_cast hq

/-- The branches of two maps agree (from the two conjuncts of `IsReturnMap`; finiteness of $\rho$ is not assumed). -/
lemma br_eq (g₁ g₂ : FMap (p ^ K)) (h₁ : G.IsReturnMap g₁) (h₂ : G.IsReturnMap g₂) : g₁.br = g₂.br := by
  funext c
  by_cases hc : G.RetCls c
  · obtain ⟨β₁, hβ₁⟩ := Option.isSome_iff_exists.mp ((h₁.1 c).2 hc)
    obtain ⟨β₂, hβ₂⟩ := Option.isSome_iff_exists.mp ((h₂.1 c).2 hc)
    rw [hβ₁, hβ₂]
    have hpK := G.full.pK_pos
    -- compare the two formulas at the two points $x_0 = u^*$, $x_1 = u^* + p^K$
    have key : ∀ x, 1 ≤ x → x % p ^ K = c →
        (β₂.d : ℤ) * ((β₁.A : ℤ) * x + β₁.b) = (β₁.d : ℤ) * ((β₂.A : ℤ) * x + β₂.b) := by
      intro x hx hxc
      have hxc' : G.full.cls x = c := Fin.ext hxc
      have hR : G.RetCls (G.full.cls x) := by rw [hxc']; exact hc
      have e1 := UU3.fstep_eq g₁ c β₁ hβ₁ x hx hxc
      have e2 := UU3.fstep_eq g₂ c β₂ hβ₂ x hx hxc
      rw [h₁.2 x hx hR] at e1
      rw [h₂.2 x hx hR] at e2
      rw [← e1, ← e2]; ring
    have hx0 : G.full.rep c % p ^ K = c := congrArg Fin.val (G.full.cls_rep c)
    have hx1 : (G.full.rep c + p ^ K) % p ^ K = c := by rw [Nat.add_mod_right]; exact hx0
    have k0 := key (G.full.rep c) (G.full.rep_pos c) hx0
    have k1 := key (G.full.rep c + p ^ K) (by have := G.full.rep_pos c; omega) hx1
    push_cast at k1
    have hpK' : ((p ^ K : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpK.ne'
    have hAd : (β₁.A : ℤ) * β₂.d = (β₂.A : ℤ) * β₁.d := by
      have : ((p : ℤ) ^ K) * ((β₁.A : ℤ) * β₂.d - (β₂.A : ℤ) * β₁.d) = 0 := by
        linear_combination k1 - k0
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (by push_cast at hpK'; exact hpK')
      · linarith
    have hAd' : β₁.A * β₂.d = β₂.A * β₁.d := by exact_mod_cast hAd
    have cop : ∀ (g : FMap (p ^ K)) (β : Branch), g.br c = some β → Nat.Coprime β.A β.d := by
      intro g β hβ
      exact Nat.Coprime.coprime_dvd_right (g.F2 c β hβ).2 (g.F1 c β hβ).2
    obtain ⟨hA, hd⟩ := UU3.reduced_eq (cop g₁ β₁ hβ₁) (cop g₂ β₂ hβ₂) (g₁.F1 c β₁ hβ₁).1 hAd'
    have hb : β₁.b = β₂.b := by
      rw [hA, hd] at k0
      have hd0 : (β₂.d : ℤ) ≠ 0 := by
        have := (g₂.F2 c β₂ hβ₂).1
        exact_mod_cast (show β₂.d ≠ 0 by omega)
      have := mul_left_cancel₀ hd0 k0
      linarith
    cases β₁; cases β₂
    simp only at hA hd hb
    subst hA hd hb
    rfl
  · have e1 : g₁.br c = none := Option.not_isSome_iff_eq_none.mp fun h => hc ((h₁.1 c).1 h)
    have e2 : g₂.br c = none := Option.not_isSome_iff_eq_none.mp fun h => hc ((h₂.1 c).1 h)
    rw [e1, e2]

end UU2

namespace PMapH

variable {p K : ℕ} (G : PMapH p K)

/-! ## `U_U2` Lemma 2 (return map, with halting classes) and uniqueness -/

open Classical in
/-- The return map $g_R$: H1's branch `UU3.retBr G.full c` on classes with `RetCls`, halt elsewhere. Finiteness of $\rho$ is not needed. -/
noncomputable def retFH : FMap (p ^ K) where
  br c := if G.RetCls c then some (UU3.retBr G.full c) else none
  two_le := G.full.two_le_pK
  F1 := by
    intro s β h
    split_ifs at h with hs
    · cases h
      exact ⟨(UU3.retA_spec G.full s).1, UU3.retA_coprime G.full s K⟩
  F2 := by
    intro s β h
    split_ifs at h with hs
    · cases h
      exact ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ G.prime.ne_zero),
        pow_dvd_pow p (UU2.retE_le G s hs)⟩
  F3 := by
    intro s β h
    split_ifs at h with hs
    · cases h
      show ((p ^ UU3.retE G.full s : ℕ) : ℤ) ∣ (UU3.retA G.full s : ℤ) * ((s : ℕ) : ℤ) + UU3.retB G.full s
      have hrep : G.full.rep s = (s : ℕ) ∨ G.full.rep s = (s : ℕ) + p ^ K := by
        unfold PMap.rep
        split_ifs with h0
        · right; show p ^ K = (s : ℕ) + p ^ K; omega
        · left; rfl
      have hdK : ((p ^ UU3.retE G.full s : ℕ) : ℤ) ∣ ((p ^ K : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (UU2.retE_le G s hs))
      have e : (UU3.retA G.full s : ℤ) * ((s : ℕ) : ℤ) + UU3.retB G.full s =
          ((p ^ UU3.retE G.full s : ℕ) : ℤ) * (G.full.retMap (G.full.rep s) : ℤ) -
            (UU3.retA G.full s : ℤ) * ((G.full.rep s : ℤ) - ((s : ℕ) : ℤ)) := by
        unfold UU3.retB; ring
      rw [e]
      apply dvd_sub (dvd_mul_right _ _)
      rcases hrep with hr | hr
      · rw [hr, sub_self, mul_zero]; exact dvd_zero _
      · rw [hr]; push_cast
        exact Dvd.dvd.mul_left (by simpa using hdK) _
  F4 := by
    intro s β h x hx hxs
    split_ifs at h with hs
    · cases h
      have hc : G.full.cls x = s := Fin.ext hxs
      have hR : G.RetCls (G.full.cls x) := by rw [hc]; exact hs
      have := UU2.ret_eq G x hx hR
      rw [hc] at this
      show ((p ^ UU3.retE G.full s : ℕ) : ℤ) ≤ (UU3.retA G.full s : ℤ) * (x : ℤ) + UU3.retB G.full s
      rw [← this]
      have h1 : (1 : ℤ) ≤ (G.full.retMap x : ℤ) := by exact_mod_cast G.full.retMap_pos x hx
      have h0 : (0 : ℤ) ≤ ((p ^ UU3.retE G.full s : ℕ) : ℤ) := by positivity
      nlinarith

end PMapH

namespace UU2

variable {p K : ℕ} (G : PMapH p K)

open Classical in
/-- The defining form of the branches of `retFH`. -/
lemma retFH_br_eq (c : Fin (p ^ K)) :
    G.retFH.br c = if G.RetCls c then some (UU3.retBr G.full c) else none := rfl

/-- A class that is not `RetCls` is a halting class of `retFH`. -/
lemma retFH_br_none (c : Fin (p ^ K)) (h : ¬ G.RetCls c) : G.retFH.br c = none := by
  rw [retFH_br_eq]; simp [h]

end UU2

namespace PMapH

variable {p K : ℕ} (G : PMapH p K)

lemma retFH_br (c : Fin (p ^ K)) (h : G.RetCls c) : G.retFH.br c = some (UU3.retBr G.full c) := by
  rw [UU2.retFH_br_eq]; simp [h]

lemma retFH_isReturnMap : G.IsReturnMap G.retFH := by
  refine ⟨fun c => ?_, fun u hu hc => ?_⟩
  · by_cases h : G.RetCls c
    · simp [G.retFH_br c h, h]
    · simp [UU2.retFH_br_none G c h, h]
  · have hb : G.retFH.br (G.retFH.cls u) = some (UU3.retBr G.full (G.full.cls u)) := G.retFH_br _ hc
    have h1 := (G.retFH.step_spec u hu hb).1
    have h2 := UU2.ret_eq G u hu hc
    have hD : ((p ^ UU3.retE G.full (G.full.cls u) : ℕ) : ℤ) ≠ 0 := by
      have : p ^ UU3.retE G.full (G.full.cls u) ≠ 0 := pow_ne_zero _ G.prime.ne_zero
      exact_mod_cast this
    have h3 : ((p ^ UU3.retE G.full (G.full.cls u) : ℕ) : ℤ) * (G.retFH.step u : ℤ) =
        ((p ^ UU3.retE G.full (G.full.cls u) : ℕ) : ℤ) * (G.full.retMap u : ℤ) := by
      rw [h2]; exact h1
    exact_mod_cast mul_left_cancel₀ hD h3

/-- There is only one map (as a structure) carrying the branches of the return map. -/
lemma isReturnMap_eq (g₁ g₂ : FMap (p ^ K)) (h₁ : G.IsReturnMap g₁) (h₂ : G.IsReturnMap g₂) : g₁ = g₂ := by
  have hb := UU2.br_eq G g₁ g₂ h₁ h₂
  cases g₁; cases g₂
  simp only at hb
  subst hb
  rfl

/-- The sequence of active points of $g_R$ is a sequence of active points of $g$: $R^i(n) = g^t(n)$. -/
lemma return_iterate (gR : FMap (p ^ K)) (hR : G.IsReturnMap gR) (n i : ℕ) (hn : 1 ≤ n)
    (hact : ∀ k < i, gR.Active (gR.step^[k] n)) :
    ∃ t, gR.step^[i] n = G.full.step^[t] n ∧ G.ActPre n t := by
  induction i with
  | zero => exact ⟨0, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ i ih =>
    obtain ⟨t, ht, hta⟩ := ih (fun k hk => hact k (by omega))
    obtain ⟨hm1, hmc⟩ := hact i (by omega)
    rw [ht] at hm1 hmc
    have hRc : G.RetCls (G.full.cls (G.full.step^[t] n)) := (hR.1 _).1 hmc
    obtain ⟨⟨-, hσ, -⟩, -, -⟩ := G.retCls_point _ hm1 hRc
    refine ⟨t + G.full.sig (G.full.cls (G.full.step^[t] n)), ?_, ?_⟩
    · rw [Function.iterate_succ_apply', ht, hR.2 _ hm1 hRc, PMap.retMap, add_comm,
        Function.iterate_add_apply]
    · exact (G.actPre_add n t _).2 ⟨hta, hσ⟩

end PMapH

theorem lemma2 : lemma2_stmt := by
  intro p K G _
  refine ⟨G.retFH, G.retFH_isReturnMap, fun c hc => ⟨UU3.retBr G.full c, G.retFH_br c hc, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show ((UU3.retA G.full c : ℕ) : ℚ) / ((p ^ UU3.retE G.full c : ℕ) : ℚ) = _
    exact (UU2.lam_eq_div G c hc).symm
  · exact UU3.retA_coprime G.full c _
  · exact (UU3.retA_spec G.full c).2.1
  · exact (G.lev_sig_bounds c hc).1
  · exact (G.lev_sig_bounds c hc).2
  · rfl
  · apply FMap.noNeutral_of_two_le_d
    intro s β h
    have hs : G.RetCls s := by
      by_contra hs
      rw [UU2.retFH_br_none G s hs] at h
      cases h
    rw [G.retFH_br s hs] at h
    cases h
    show 2 ≤ p ^ UU3.retE G.full s
    calc 2 ≤ p := G.prime.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ UU3.retE G.full s := Nat.pow_le_pow_right G.prime.pos (UU2.one_le_retE G s hs)

theorem return_unique : return_unique_stmt := by
  intro p K G g₁ g₂ h₁ h₂
  exact UU2.br_eq G g₁ g₂ h₁ h₂

end Collatz.Buchi.R3.H1h
