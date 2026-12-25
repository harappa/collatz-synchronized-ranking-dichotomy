/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_PSTAR`.
Proves `pStar_eq`, `qStar_ne`, `qStar_oddDen`, `follows_pStar`, `walkQ_pStar`, `prodA_walkP`.
The upstream modules `U_CONG` and `U_AFF` are used, and the auxiliary lemmas of `U_AFF` (`walkQ_zero`, `walkQ_succ`, `walkQ_congr_walk`, `loop_walk`)
are copied into the namespace `UPSTAR` of this file.

-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_CONG
import CollatzProof.Buchi.R3.LevL.U_AFF

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UPSTAR

/-! ### Copies of the auxiliary lemmas `UAFF` of the module `U_AFF` -/

theorem walkQ_zero {M : ℕ} (g : FMap M) (p : ℕ → Fin M) (y : ℚ) : walkQ g p 0 y = y := rfl

theorem walkQ_succ {M : ℕ} (g : FMap M) (p : ℕ → Fin M) (t : ℕ) (y : ℚ) :
    walkQ g p (t + 1) y = phiQ g (p t) (walkQ g p t y) := rfl

theorem walkQ_congr_walk {M : ℕ} (g : FMap M) {p p' : ℕ → Fin M} :
    ∀ (i : ℕ), (∀ j, j < i → p j = p' j) → ∀ y, walkQ g p i y = walkQ g p' i y
  | 0, _, y => rfl
  | i + 1, h, y => by
    rw [walkQ_succ, walkQ_succ, walkQ_congr_walk g i (fun j hj => h j (by omega)) y, h i (by omega)]

theorem loop_walk {m : ℕ} (g : FMap (2 ^ m)) {L : ℕ} {p : ℕ → Fin (2 ^ m)} (hp : g.ClosedWalk L p) (n : ℕ) :
    g.Walk n (loopExt L p) := by
  obtain ⟨hL, hcl, hw⟩ := hp
  intro i _
  unfold loopExt
  have hr : i % L < L := Nat.mod_lt _ (by omega)
  have hdm := Nat.mod_add_div i L
  rcases Nat.lt_or_ge (i % L + 1) L with h | h
  · have hi : i + 1 = (i % L + 1) + L * (i / L) := by omega
    rw [hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]; exact hw _ (by omega)
  · have he : i % L + 1 = L := by omega
    have hi : i + 1 = L + L * (i / L) := by omega
    rw [hi, Nat.add_mul_mod_self_left, Nat.mod_self, ← hcl]
    have := hw (i % L) hr
    rwa [he] at this

/-! ### Concatenation of walks -/

theorem walkQ_walkApp_le {M : ℕ} (g : FMap M) (n : ℕ) (p q : ℕ → Fin M) (i : ℕ) (hi : i ≤ n) (y : ℚ) :
    walkQ g (walkApp n p q) i y = walkQ g p i y :=
  walkQ_congr_walk g i (fun j hj => by unfold walkApp; rw [ite_eq_left (by omega)]) y

theorem walkApp_shift {M : ℕ} (n : ℕ) (p q : ℕ → Fin M) : (fun i => walkApp n p q (n + i)) = q := by
  funext i; unfold walkApp; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem walkQ_walkApp_add {M : ℕ} (g : FMap M) (n : ℕ) (p q : ℕ → Fin M) (i : ℕ) (y : ℚ) :
    walkQ g (walkApp n p q) (n + i) y = walkQ g q i (walkQ g p n y) := by
  rw [walkQ_add, walkApp_shift, walkQ_walkApp_le g n p q n le_rfl]

theorem qStar_follows {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {ℓ L₂ : ℕ} {ϖ p₂ : ℕ → Fin (2 ^ m)}
    (h₂ : ExpandingWalk g L₂ p₂) (hϖ : g.Walk ℓ ϖ) (hℓ : ϖ ℓ = p₂ 0) : FollowsQ g ϖ ℓ (qStar g ℓ ϖ L₂ p₂) := by
  apply follows_walkBack g hd ϖ ℓ hϖ
  have := perPt_follows g hd h₂ 0 0 le_rfl
  rw [walkQ_zero] at this
  rw [hℓ]
  simpa [loopExt] using this

end UPSTAR

open UPSTAR

/-- $p^*_j = \xi_1 + (q^* - \xi_1)(2^{L_1}/\Pi_1)^j$. -/
theorem pStar_eq {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {L₁ ℓ L₂ : ℕ} {p₁ ϖ p₂ : ℕ → Fin (2 ^ m)}
    (h₁ : ExpandingWalk g L₁ p₁) (j : ℕ) :
    pStar g L₁ p₁ ℓ ϖ L₂ p₂ j =
      perPt g L₁ p₁ + (qStar g ℓ ϖ L₂ p₂ - perPt g L₁ p₁) * ((2 : ℚ) ^ L₁ / g.prodA L₁ p₁) ^ j := by
  unfold pStar; rw [walkBack_loop g hd h₁ j]; ring

/-- $\eta = q^* - \xi_1 \ne 0$ (the two walks differ at position $\ell$). -/
theorem qStar_ne {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {L₁ ℓ L₂ : ℕ} {p₁ ϖ p₂ : ℕ → Fin (2 ^ m)}
    (h₁ : ExpandingWalk g L₁ p₁) (h₂ : ExpandingWalk g L₂ p₂) (hϖ : g.Walk ℓ ϖ) (hℓ : ϖ ℓ = p₂ 0)
    (hne : ∀ i, i < L₁ → p₂ 0 ≠ p₁ i) : qStar g ℓ ϖ L₂ p₂ ≠ perPt g L₁ p₁ := by
  intro heq
  have hq := qStar_follows g hd h₂ hϖ hℓ
  rw [heq] at hq
  have h := follows_unique g hd hq (perPt_follows g hd h₁ ℓ) ℓ le_rfl
  rw [hℓ] at h
  exact hne (ℓ % L₁) (Nat.mod_lt _ (by have := h₁.1.1; omega)) h

/-- The denominator of $q^*$ is odd. -/
theorem qStar_oddDen {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {ℓ L₂ : ℕ} {ϖ p₂ : ℕ → Fin (2 ^ m)}
    (h₂ : ExpandingWalk g L₂ p₂) : Odd (qStar g ℓ ϖ L₂ p₂).den := by
  unfold qStar; exact walkBack_oddDen g hd ϖ ℓ (perPt_oddDen g hd h₂)

/-- $p^*_j$ follows $P_j$ for $d = jL_1 + \ell$ steps. -/
theorem follows_pStar {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {L₁ ℓ L₂ : ℕ} {p₁ ϖ p₂ : ℕ → Fin (2 ^ m)}
    (h₁ : ExpandingWalk g L₁ p₁) (h₂ : ExpandingWalk g L₂ p₂) (hϖ : g.Walk ℓ ϖ) (h0 : ϖ 0 = p₁ 0)
    (hℓ : ϖ ℓ = p₂ 0) (j : ℕ) :
    FollowsQ g (walkP L₁ p₁ ℓ ϖ L₂ p₂ j) (j * L₁ + ℓ) (pStar g L₁ p₁ ℓ ϖ L₂ p₂ j) := by
  have hq := qStar_follows g hd h₂ hϖ hℓ
  have hmod : loopExt L₁ p₁ (j * L₁) = p₁ 0 := by unfold loopExt; rw [Nat.mul_mod_left]
  have hp1 : FollowsQ g (loopExt L₁ p₁) (j * L₁) (pStar g L₁ p₁ ℓ ϖ L₂ p₂ j) := by
    apply follows_walkBack g hd _ _ (loop_walk g h₁.1 _)
    have := hq 0 (Nat.zero_le _)
    rw [walkQ_zero, h0] at this
    rwa [hmod]
  intro i hi
  rcases Nat.lt_or_ge i (j * L₁) with hlt | hge
  · unfold walkP
    rw [walkQ_walkApp_le g _ _ _ i hlt.le]
    have hP : walkApp (j * L₁) (loopExt L₁ p₁) (walkApp ℓ ϖ (loopExt L₂ p₂)) i = loopExt L₁ p₁ i := by
      unfold walkApp; rw [ite_eq_left hlt]
    rw [hP]; exact hp1 i hlt.le
  · obtain ⟨i', rfl⟩ : ∃ i', i = j * L₁ + i' := ⟨i - j * L₁, by omega⟩
    unfold walkP
    rw [walkQ_walkApp_add]
    have hw : walkQ g (loopExt L₁ p₁) (j * L₁) (pStar g L₁ p₁ ℓ ϖ L₂ p₂ j) = qStar g ℓ ϖ L₂ p₂ := by
      unfold pStar; exact walkQ_walkBack _ _ _ _
    rw [hw, walkQ_walkApp_le g ℓ _ _ i' (by omega)]
    have hP : walkApp (j * L₁) (loopExt L₁ p₁) (walkApp ℓ ϖ (loopExt L₂ p₂)) (j * L₁ + i') = ϖ i' := by
      unfold walkApp
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      split_ifs with h
      · rfl
      · have : i' = ℓ := by omega
        subst this; rw [hℓ]; unfold loopExt; simp
    rw [hP]; exact hq i' (by omega)

/-- $g^d(p^*_j) = \xi_2$. -/
theorem walkQ_pStar {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {L₁ ℓ L₂ : ℕ} {p₁ ϖ p₂ : ℕ → Fin (2 ^ m)}
    (h₁ : ExpandingWalk g L₁ p₁) (j : ℕ) :
    walkQ g (walkP L₁ p₁ ℓ ϖ L₂ p₂ j) (j * L₁ + ℓ) (pStar g L₁ p₁ ℓ ϖ L₂ p₂ j) = perPt g L₂ p₂ := by
  unfold walkP
  rw [walkQ_walkApp_add, walkQ_walkApp_le g ℓ _ _ ℓ le_rfl]
  unfold pStar qStar
  rw [walkQ_walkBack, walkQ_walkBack]

/-- The product along $P_j$ is $\Pi_1^j\cdot\Pi_\varpi$ ($\Pi_d$ in the written proof). -/
theorem prodA_walkP {m : ℕ} (g : FMap (2 ^ m)) {L₁ ℓ L₂ : ℕ} {p₁ ϖ p₂ : ℕ → Fin (2 ^ m)} (hL₁ : 1 ≤ L₁)
    (j : ℕ) : g.prodA (j * L₁ + ℓ) (walkP L₁ p₁ ℓ ϖ L₂ p₂ j) = g.prodA L₁ p₁ ^ j * g.prodA ℓ ϖ := by
  unfold FMap.prodA
  rw [Finset.prod_range_add]
  congr 1
  · have h1 : ∀ i ∈ Finset.range (j * L₁), g.coefA (walkP L₁ p₁ ℓ ϖ L₂ p₂ j i) = g.coefA (loopExt L₁ p₁ i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      unfold walkP walkApp; rw [ite_eq_left hi]
    rw [Finset.prod_congr rfl h1]
    clear h1
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      unfold loopExt
      congr 2
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    unfold walkP walkApp
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left hi]

end Collatz.Buchi.R3.LevL
