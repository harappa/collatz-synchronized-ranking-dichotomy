import CollatzProof.Buchi.R3.H1.U_U1

/-!
# `R3/H1`, module `U_U3`

The second lemma (the return map) and the uniqueness of the return map.

Construction: the branch of the class $c$ is $(A', b, p^e)$. $\lambda_{\sigma(c)}(u^*) = p^{\iota}A'$ (`lam_eq`), $e = -\iota$,
$b = p^eR(u^*) - A'u^*$. For a point $x$ of the same class, $p^eR(x) = A'x + b$ follows from the difference formula of the first lemma ($N = 0$, $s = \sigma$).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU3

variable {p K : ℕ} (G : PMap p K)

/-- The $A'$ (a chosen one) in $\lambda_{\sigma(c)}(u^*) = p^{\iota}A'$ for the class $c$. -/
noncomputable def retA (c : Fin (p ^ K)) : ℕ := Classical.choose (G.lam_eq (G.rep c) (G.sig c))

lemma retA_spec (c : Fin (p ^ K)) :
    1 ≤ retA G c ∧ ¬ p ∣ retA G c ∧
      G.lam (G.rep c) (G.sig c) = (p : ℚ) ^ (G.lev (G.rep c) (G.sig c)) * (retA G c : ℚ) :=
  Classical.choose_spec (G.lam_eq (G.rep c) (G.sig c))

/-- The exponent $e = -\iota_{\sigma(c)}(u^*)$ of the class $c$. -/
noncomputable def retE (c : Fin (p ^ K)) : ℕ := (-(G.lev (G.rep c) (G.sig c))).toNat

/-- The intercept $b = p^eR(u^*) - A'u^*$ of the class $c$. -/
noncomputable def retB (c : Fin (p ^ K)) : ℤ :=
  ((p ^ retE G c : ℕ) : ℤ) * (G.retMap (G.rep c) : ℤ) - (retA G c : ℤ) * (G.rep c : ℤ)

/-- The branch of the return map at the class $c$. -/
noncomputable def retBr (c : Fin (p ^ K)) : Branch := ⟨retA G c, retB G c, p ^ retE G c⟩

lemma lev_bounds (hall : G.AllSigmaFin) (c : Fin (p ^ K)) :
    1 ≤ -(G.lev (G.rep c) (G.sig c)) ∧ -(G.lev (G.rep c) (G.sig c)) ≤ K := by
  obtain ⟨-, hs, -⟩ := G.sig_spec c (hall c)
  have h := G.lev_sig_ge hall (G.rep c) (G.rep_pos c)
  rw [G.cls_rep] at h
  omega

lemma retE_cast (hall : G.AllSigmaFin) (c : Fin (p ^ K)) :
    ((retE G c : ℕ) : ℤ) = -(G.lev (G.rep c) (G.sig c)) := by
  have := (lev_bounds G hall c).1
  unfold retE
  omega

lemma one_le_retE (hall : G.AllSigmaFin) (c : Fin (p ^ K)) : 1 ≤ retE G c := by
  have h1 := retE_cast G hall c
  have h2 := (lev_bounds G hall c).1
  omega

lemma retE_le (hall : G.AllSigmaFin) (c : Fin (p ^ K)) : retE G c ≤ K := by
  have h1 := retE_cast G hall c
  have h2 := (lev_bounds G hall c).2
  omega

/-- The product of slopes in lowest terms, $A'/p^e$. -/
lemma lam_eq_div (hall : G.AllSigmaFin) (c : Fin (p ^ K)) :
    G.lam (G.rep c) (G.sig c) = (retA G c : ℚ) / ((p ^ retE G c : ℕ) : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast G.prime.ne_zero
  rw [(retA_spec G c).2.2]
  have hl : G.lev (G.rep c) (G.sig c) = -((retE G c : ℕ) : ℤ) := by
    rw [retE_cast G hall c]; ring
  rw [hl, zpow_neg, zpow_natCast]
  push_cast
  field_simp

/-- The difference of return values at points of the same class: $R(x) - R(u^*) = \lambda_\sigma(u^*)(x - u^*)$. -/
lemma ret_diff (hall : G.AllSigmaFin) (x : ℕ) (hx : 1 ≤ x) :
    ((G.retMap x : ℕ) : ℚ) - ((G.retMap (G.rep (G.cls x)) : ℕ) : ℚ) =
      G.lam (G.rep (G.cls x)) (G.sig (G.cls x)) * ((G.rep (G.cls x) : ℚ) - (x : ℚ)) * (-1) := by
  set c := G.cls x with hc
  have hcr : G.cls (G.rep c) = c := G.cls_rep c
  have hmod : G.rep c % p ^ (K + 0) = x % p ^ (K + 0) := by
    have := congrArg Fin.val (hcr.trans hc)
    simpa [PMap.cls, PMap.clsJ] using this
  obtain ⟨hs1, hs, hmin⟩ := G.sig_spec c (hall c)
  have hlev : ∀ l < G.sig c, -((0 : ℕ) : ℤ) ≤ G.lev (G.rep c) l := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp [G.lev_zero]
    · simpa using hmin l hl0 hl
  obtain ⟨-, h2, -⟩ := lemma1 p K G 0 (G.sig c) (G.rep c) x (G.rep_pos c) hx hmod hlev
  have := h2 (G.sig c) le_rfl
  unfold PMap.retMap
  rw [hcr]
  linear_combination -this

/-- The formula of the branch of the return map: $p^eR(x) = A'x + b$ at positive points $x$ of the class $c$. -/
lemma ret_eq (hall : G.AllSigmaFin) (x : ℕ) (hx : 1 ≤ x) :
    ((p ^ retE G (G.cls x) : ℕ) : ℤ) * (G.retMap x : ℤ) =
      (retA G (G.cls x) : ℤ) * (x : ℤ) + retB G (G.cls x) := by
  have hd := ret_diff G hall x hx
  rw [lam_eq_div G hall] at hd
  have hD : ((p ^ retE G (G.cls x) : ℕ) : ℚ) ≠ 0 := by
    have : p ^ retE G (G.cls x) ≠ 0 := pow_ne_zero _ G.prime.ne_zero
    exact_mod_cast this
  have hq : ((p ^ retE G (G.cls x) : ℕ) : ℚ) * (G.retMap x : ℚ) =
      (retA G (G.cls x) : ℚ) * (x : ℚ) +
        (((p ^ retE G (G.cls x) : ℕ) : ℚ) * (G.retMap (G.rep (G.cls x)) : ℚ) -
          (retA G (G.cls x) : ℚ) * (G.rep (G.cls x) : ℚ)) := by
    field_simp at hd
    linear_combination hd
  unfold retB
  exact_mod_cast hq

lemma retA_coprime (c : Fin (p ^ K)) (e : ℕ) : Nat.Coprime (retA G c) (p ^ e) := by
  apply Nat.Coprime.pow_right
  exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd G.prime).2 (retA_spec G c).2.1))

/-- The return map $g_R \in \mathcal F(p^K)$. -/
noncomputable def retF (hall : G.AllSigmaFin) : FMap (p ^ K) where
  br c := some (retBr G c)
  two_le := G.two_le_pK
  F1 s β h := by
    cases h
    exact ⟨(retA_spec G s).1, retA_coprime G s K⟩
  F2 s β h := by
    cases h
    exact ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ G.prime.ne_zero),
      pow_dvd_pow p (retE_le G hall s)⟩
  F3 s β h := by
    cases h
    show ((p ^ retE G s : ℕ) : ℤ) ∣ (retA G s : ℤ) * ((s : ℕ) : ℤ) + retB G s
    have hrep : G.rep s = (s : ℕ) ∨ G.rep s = (s : ℕ) + p ^ K := by
      unfold PMap.rep
      split_ifs with h0
      · right; show p ^ K = (s : ℕ) + p ^ K; omega
      · left; rfl
    have hdK : ((p ^ retE G s : ℕ) : ℤ) ∣ ((p ^ K : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (retE_le G hall s))
    have e : (retA G s : ℤ) * ((s : ℕ) : ℤ) + retB G s =
        ((p ^ retE G s : ℕ) : ℤ) * (G.retMap (G.rep s) : ℤ) -
          (retA G s : ℤ) * ((G.rep s : ℤ) - ((s : ℕ) : ℤ)) := by
      unfold retB; ring
    rw [e]
    apply dvd_sub (dvd_mul_right _ _)
    rcases hrep with hr | hr
    · rw [hr, sub_self, mul_zero]; exact dvd_zero _
    · rw [hr]; push_cast
      exact Dvd.dvd.mul_left (by simpa using hdK) _
  F4 s β h x hx hxs := by
    cases h
    have hc : G.cls x = s := Fin.ext hxs
    have := ret_eq G hall x hx
    rw [hc] at this
    show ((p ^ retE G s : ℕ) : ℤ) ≤ (retA G s : ℤ) * (x : ℤ) + retB G s
    rw [← this]
    have h1 : (1 : ℤ) ≤ (G.retMap x : ℤ) := by exact_mod_cast G.retMap_pos x hx
    have h0 : (0 : ℤ) ≤ ((p ^ retE G s : ℕ) : ℤ) := by positivity
    nlinarith

lemma retF_cls (hall : G.AllSigmaFin) (x : ℕ) : (retF G hall).cls x = G.cls x := rfl

lemma retF_isReturnMap (hall : G.AllSigmaFin) : G.IsReturnMap (retF G hall) := by
  refine ⟨fun c => rfl, fun u hu => ?_⟩
  have h := ret_eq G hall u hu
  have hD : ((p ^ retE G (G.cls u) : ℕ) : ℤ) ≠ 0 := by
    have : p ^ retE G (G.cls u) ≠ 0 := pow_ne_zero _ G.prime.ne_zero
    exact_mod_cast this
  show (((retA G (G.cls u) : ℤ) * (u : ℤ) + retB G (G.cls u)) / ((p ^ retE G (G.cls u) : ℕ) : ℤ)).toNat =
    G.retMap u
  rw [← h, Int.mul_ediv_cancel_left _ hD]
  simp

/-- The one-step formula of a map of $\mathcal F(p^K)$ (a restatement of `FMap.step_spec`). -/
lemma fstep_eq (g : FMap (p ^ K)) (c : Fin (p ^ K)) (β : Branch) (hβ : g.br c = some β)
    (x : ℕ) (hx : 1 ≤ x) (hxc : x % p ^ K = c) :
    (β.d : ℤ) * (g.step x : ℤ) = β.A * x + β.b := by
  have hc : g.cls x = c := Fin.ext hxc
  rw [← hc] at hβ
  exact (g.step_spec x hx hβ).1

/-- If two fractions in lowest terms are equal, their numerators and denominators are equal. -/
lemma reduced_eq {A₁ d₁ A₂ d₂ : ℕ} (h1 : Nat.Coprime A₁ d₁) (h2 : Nat.Coprime A₂ d₂)
    (hA₁ : 1 ≤ A₁) (h : A₁ * d₂ = A₂ * d₁) : A₁ = A₂ ∧ d₁ = d₂ := by
  have hA12 : A₁ ∣ A₂ := by
    have : A₁ ∣ A₂ * d₁ := ⟨d₂, by rw [← h]⟩
    exact h1.dvd_of_dvd_mul_right this
  have hA21 : A₂ ∣ A₁ := by
    have : A₂ ∣ A₁ * d₂ := ⟨d₁, by rw [h]⟩
    exact h2.dvd_of_dvd_mul_right this
  have hA : A₁ = A₂ := Nat.dvd_antisymm hA12 hA21
  refine ⟨hA, ?_⟩
  subst hA
  exact (Nat.eq_of_mul_eq_mul_left (by omega) h).symm

end UU3

/-- The second lemma of the written proof. -/
theorem lemma2 : lemma2_stmt := by
  intro p K G hall
  refine ⟨UU3.retF G hall, UU3.retF_isReturnMap G hall, fun c => ⟨UU3.retBr G c, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show ((UU3.retA G c : ℕ) : ℚ) / ((p ^ UU3.retE G c : ℕ) : ℚ) = _
    exact (UU3.lam_eq_div G hall c).symm
  · exact UU3.retA_coprime G c _
  · exact (UU3.retA_spec G c).2.1
  · exact (UU3.lev_bounds G hall c).1
  · exact (UU3.lev_bounds G hall c).2
  · rfl
  · apply FMap.noNeutral_of_two_le_d
    intro s β h
    cases h
    show 2 ≤ p ^ UU3.retE G s
    calc 2 ≤ p := G.prime.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ UU3.retE G s := Nat.pow_le_pow_right G.prime.pos (UU3.one_le_retE G hall s)

/-- There is only one map of $\mathcal F(p^K)$ with the branches of the return map. -/
theorem return_unique : return_unique_stmt := by
  intro p K G g₁ g₂ h₁ h₂
  funext c
  obtain ⟨β₁, hβ₁⟩ := Option.isSome_iff_exists.mp (h₁.1 c)
  obtain ⟨β₂, hβ₂⟩ := Option.isSome_iff_exists.mp (h₂.1 c)
  rw [hβ₁, hβ₂]
  have hpK := G.pK_pos
  -- Compare the two formulas at two points $x_0 = u^*$, $x_1 = u^* + p^K$
  have key : ∀ x, 1 ≤ x → x % p ^ K = c →
      (β₂.d : ℤ) * ((β₁.A : ℤ) * x + β₁.b) = (β₁.d : ℤ) * ((β₂.A : ℤ) * x + β₂.b) := by
    intro x hx hxc
    have e1 := UU3.fstep_eq g₁ c β₁ hβ₁ x hx hxc
    have e2 := UU3.fstep_eq g₂ c β₂ hβ₂ x hx hxc
    rw [h₁.2 x hx] at e1
    rw [h₂.2 x hx] at e2
    rw [← e1, ← e2]; ring
  have hx0 : G.rep c % p ^ K = c := congrArg Fin.val (G.cls_rep c)
  have hx1 : (G.rep c + p ^ K) % p ^ K = c := by rw [Nat.add_mod_right]; exact hx0
  have k0 := key (G.rep c) (G.rep_pos c) hx0
  have k1 := key (G.rep c + p ^ K) (by have := G.rep_pos c; omega) hx1
  push_cast at k1
  have hpK' : ((p ^ K : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpK.ne'
  have hAd : (β₁.A : ℤ) * β₂.d = (β₂.A : ℤ) * β₁.d := by
    have : ((p : ℤ) ^ K) * ((β₁.A : ℤ) * β₂.d - (β₂.A : ℤ) * β₁.d) = 0 := by linear_combination k1 - k0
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

namespace PMap

variable {p K : ℕ} (G : PMap p K)

/-- Iterates of the return map are iterates of $g$: $g_R^i(n) = g^t(n)$. -/
lemma return_iterate (gR : FMap (p ^ K)) (hR : G.IsReturnMap gR) (n i : ℕ) (hn : 1 ≤ n) :
    ∃ t, gR.step^[i] n = G.step^[t] n := by
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨G.sig (G.cls (G.step^[t] n)) + t, ?_⟩
    rw [Function.iterate_succ_apply', ht, hR.2 _ (G.iterate_pos n t hn), retMap,
      Function.iterate_add_apply]

/-- The one-step slope of $g_R$ is $\lambda_{\sigma}$: for the branch $\beta$ of $g_R$ at class $c$, $A_\beta/d_\beta = \lambda_{\sigma(u)}(u)$ ($u \equiv c$). -/
lemma return_slope (hall : G.AllSigmaFin) (gR : FMap (p ^ K)) (hR : G.IsReturnMap gR) (u : ℕ) (hu : 1 ≤ u)
    (β : Branch) (hβ : gR.br (G.cls u) = some β) :
    (β.A : ℚ) / (β.d : ℚ) = G.lam u (G.sig (G.cls u)) := by
  have hb := return_unique p K G gR (UU3.retF G hall) hR (UU3.retF_isReturnMap G hall)
  have h2 : gR.br (G.cls u) = some (UU3.retBr G (G.cls u)) := by rw [hb]; rfl
  rw [hβ] at h2
  cases h2
  show ((UU3.retA G (G.cls u) : ℕ) : ℚ) / ((p ^ UU3.retE G (G.cls u) : ℕ) : ℚ) = _
  rw [← UU3.lam_eq_div G hall, (G.sig_point hall u hu).2.2.2 _ le_rfl]

end PMap

end Collatz.Buchi.R3.H1
