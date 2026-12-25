import CollatzProof.Buchi.R3.Paper2

/-! # Statement checks for H1–H4: forms with droppable hypotheses dropped

The declarations are in the namespace `Collatz.Buchi.R3.Sanity2.VA1`.

These are finite checks and counterexamples, not proofs of the main theorems. -/

/-! Statement checks. -/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Sanity2.VA1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3 Collatz.Buchi.R3.F7


/-! ## H1: the identity-map control (`PMap 2 1`; every class has the branch $(1,0,1)$) -/

def idBr : Fin (2 ^ 1) → Branch := fun _ => ⟨1, 0, 1⟩

def idG : H1.PMap 2 1 where
  br := idBr
  prime := Nat.prime_two
  one_le_K := le_rfl
  G1 _ := ⟨le_rfl, by simp [idBr]⟩
  F2 _ := ⟨le_rfl, by simp [idBr]⟩
  F3 _ := by simp [idBr]
  F4 _ x hx _ := by simp [idBr]; omega

lemma idG_step (x : ℕ) : idG.step x = x := by
  simp [H1.PMap.step, brApp, idG, idBr]

lemma idG_iter (x j : ℕ) : idG.step^[j] x = x := Function.iterate_fixed (idG_step x) j

lemma idG_lev (u i : ℕ) : idG.lev u i = 0 := by
  simp [H1.PMap.lev, H1.PMap.iota, idG, idBr]

lemma idG_noRet (u : ℕ) : ¬ idG.HasReturn u := by
  rintro ⟨s, _, h⟩
  rw [idG_lev] at h
  exact lt_irrefl _ h

lemma idG_notAll : ¬ idG.AllSigmaFin := fun h => idG_noRet _ (h 0)

lemma idG_sig (c : Fin (2 ^ 1)) : idG.sig c = 0 := by
  simp [H1.PMap.sig, idG_noRet]

lemma idG_ret (u : ℕ) : idG.retMap u = u := by
  simp [H1.PMap.retMap, idG_sig]

def idR : FMap (2 ^ 1) where
  br _ := some ⟨1, 0, 1⟩
  two_le := by norm_num
  F1 _ β h := by cases h; exact ⟨le_rfl, by simp⟩
  F2 _ β h := by cases h; exact ⟨le_rfl, one_dvd _⟩
  F3 _ β h := by cases h; simp
  F4 _ β h x hx _ := by cases h; push_cast; omega

lemma idR_ret : idG.IsReturnMap idR :=
  ⟨fun _ => rfl, fun u _ => by rw [idG_ret]; simp [FMap.step, idR]⟩

lemma idG_condB : idG.CondB := ⟨1, fun n j _ => by rw [idG_iter]; omega⟩

lemma idG_notCondR : ¬ idG.CondR := by
  rintro ⟨Φ, F, h⟩
  have hm : F.sup id + 1 ∉ F := fun hm => by
    have := Finset.le_sup (f := id) hm
    simp only [id_eq] at this
    omega
  have := h (F.sup id + 1) (by omega) hm
  rw [idG_step] at this
  exact lt_irrefl _ this

lemma idG_notCondA : ¬ idG.CondA := by
  rintro ⟨k, _, Φ, _, _, F, h⟩
  exact idG_notCondR ⟨Φ, F, h⟩

lemma idR_condC : idR.CondC := by
  intro L q _
  simp [FMap.prodA, FMap.prodD, FMap.coefA, FMap.coefD, idR]

/-- The hypothesis `AllSigmaFin` of `y5_1_2` cannot be dropped: without it the statement fails for the identity map (both (a) ⇔ (b) and (a) ⇔ (c$_R$) break). -/
theorem y5_1_2_needs_all :
    ¬ ∀ (p K : ℕ) (G : H1.PMap p K) (gR : FMap (p ^ K)), G.IsReturnMap gR →
      (G.CondA ↔ G.CondB) := fun h => idG_notCondA ((h 2 1 idG idR idR_ret).2 idG_condB)

theorem y5_1_2_needs_all' :
    ¬ ∀ (p K : ℕ) (G : H1.PMap p K) (gR : FMap (p ^ K)), G.IsReturnMap gR →
      (G.CondA ↔ gR.CondC) := fun h => idG_notCondA ((h 2 1 idG idR idR_ret).2 idR_condC)

/-- The identity map satisfies the left-hand side of `y5_1_1` (some class has $\sigma = \infty$): a concrete control example for the main theorem. -/
example : (∃ c, ¬ idG.SigmaFin c) ∧ ¬ idG.CondR := ⟨⟨0, idG_noRet _⟩, idG_notCondR⟩

/-! ## H1: the hypothesis `ReachFinite` of `sharp_answer` cannot be dropped (the example `H1.e1`) -/

theorem sharp_needs_reach :
    ¬ ∀ (K : ℕ) (G : H1.PMap 2 K), H1.IsPow2Mult G → ∀ k, 2 ≤ k →
      ∃ R : ℕ → ℕ → Prop, (∃ (τ : Type) (_ : Fintype τ) (N : DFA (ℕ × ℕ) τ), RelRecognizedBy k R N) ∧
        (∀ x y z, R x y → R y z → R x z) ∧ WellFounded R ∧
        ∃ F : Finset ℕ, ∀ n, 1 ≤ n → n ∉ F → R (G.step n) n := by
  intro h
  obtain ⟨G, hbr, hP, -⟩ := H1.e1
  obtain ⟨R, -, -, hwf, F, hF⟩ := h 1 G hP 2 le_rfl
  have hn : 2 * F.sup id + 1 ∉ F := fun hm => by
    have := Finset.le_sup (f := id) hm
    simp only [id_eq] at this
    omega
  have hstep : G.step (2 * F.sup id + 1) = 2 * F.sup id + 1 := by
    have hc : ((G.cls (2 * F.sup id + 1) : Fin (2 ^ 1)) : ℕ) = 1 := by
      simp [H1.PMap.cls, H1.PMap.clsJ]
    simp only [H1.PMap.step, hbr, H1.e1Br, hc]
    simp [brApp]
    omega
  have := hF _ (by omega) hn
  rw [hstep] at this
  exact (WellFounded.irrefl hwf).irrefl _ this

/-! ## H2: the hypothesis `1 ≤ K` of `prop74` can be dropped ($K = 0$ reduces to $K = 1$) -/

theorem prop74_wide : ∀ (K : ℕ) (e : ℕ → ℕ) (β : ℕ → ℤ),
    (∀ n : ℕ, 1 ≤ n → 1 ≤ H2.psiZ K e β n) →
    (∀ n : ℕ, 1 ≤ n → ∃ Y : ℕ, ∀ i : ℕ, (H2.psiMap K e β)^[i] n ≤ Y) →
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ, (H2.psiMap K e β)^[i] n ≤ C * (n + 1) := by
  intro K e β hpos hbdd
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hz : H2.psiZ 0 e β = H2.psiZ 1 (fun _ => e 0) (fun _ => β 0) := by
      funext n
      simp [H2.psiZ, Nat.mod_one]
    have hm : H2.psiMap 0 e β = H2.psiMap 1 (fun _ => e 0) (fun _ => β 0) := by
      funext n
      simp only [H2.psiMap, hz]
    rw [hm] at hbdd ⊢
    rw [hz] at hpos
    exact H2.prop74 1 _ _ le_rfl hpos hbdd
  · exact H2.prop74 K e β hK hpos hbdd

/-! ## H2: the fibre hypothesis of `rem46_plain` is not used in the proof (as designed; the form without it is `rem46_C`) -/

example : H2.rem46_C_stmt.{0} → H2.rem46_plain_stmt.{0} :=
  fun h _ _ _ hk _ _ hM _ => h hk hM

/-! ## H4: the hypothesis `1 ≤ K` of the bounded wait can be dropped (for $K = 0$, `DescWaitOff R 0 E` is false by upper density zero alone) -/

lemma not_descWait_zero (R : ℕ → ℕ → Prop) (E : Set ℕ) (hE : H4.UDZero E) :
    ¬ H4.DescWaitOff R 0 E := by
  intro hD
  have hsub : ∀ n, 2 < n → n ∈ E := by
    intro n hn
    by_contra h
    obtain ⟨j, h1, h2, _⟩ := hD n hn h
    omega
  obtain ⟨X0, hX⟩ := hE 2 (by norm_num)
  have hcnt : ∀ X, X - 2 - 1 ≤ H4.cnt E X := by
    intro X
    unfold H4.cnt
    have hfin : (E ∩ Set.Iio X).Finite := (Set.finite_Iio X).subset Set.inter_subset_right
    calc X - 2 - 1 = (Finset.Ioo 2 X).card := (Nat.card_Ioo 2 X).symm
      _ = (↑(Finset.Ioo 2 X) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (E ∩ Set.Iio X).ncard := Set.ncard_le_ncard (fun n hn => by
            simp only [Finset.coe_Ioo, Set.mem_Ioo] at hn
            exact ⟨hsub n hn.1, hn.2⟩) hfin
  have h1 := hX (X0 + 7) (by omega)
  have h2 := hcnt (X0 + 7)
  omega

theorem densS_wait_wide :
    ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k → ∀ K : ℕ,
      ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
        (∀ x y z, R x y → R y z → R x z) → WellFounded R →
        ∀ E : Set ℕ, H4.UDZero E → ¬ H4.DescWaitOff R K E := by
  intro σ _ k hk K R N hN htr hwf E hE
  rcases K with _ | K
  · exact not_descWait_zero R E hE
  · exact H4.densS_wait hk (K + 1) (by omega) hN htr hwf E hE

theorem densSUp_wait_wide :
    ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k → ∀ K : ℕ,
      ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
        (∀ x y z, R x y → R y z → R x z) → WellFounded R →
        ∀ E : Set ℕ, H4.UDZero E → ¬ H4.DescWaitOff R K E := by
  intro σ _ k hk K R A hA htr hwf E hE
  rcases K with _ | K
  · exact not_descWait_zero R E hE
  · exact H4.densSUp_wait hk (K + 1) (by omega) hA htr hwf E hE


/-! ## H2: the hypothesis `2 ≤ k` of `lexPre` is not used in the proof (the form without it goes through) -/

theorem lexPre_wide : ∀ (k m : ℕ), ∀ R : Fin m → ℕ → ℕ → Prop,
    (∀ i, R3.F34.l4_Rec k (R i)) → (∀ i, H2.IsStrictWeak (R i)) → (∀ i, WellFounded (R i)) →
      R3.F34.l4_Rec k (H2.lexProd R) ∧ (∀ x y z, H2.lexProd R x y → H2.lexProd R y z → H2.lexProd R x z) ∧
        WellFounded (H2.lexProd R) :=
  fun _ _ R hR hsw hwf => ⟨H2.lexProd_rec R hR, H2.lexProd_trans R hsw, H2.lexProd_wf R hsw hwf⟩

/-! ## H2: `3 ≤ n` in `prop71b_stmt` and `prop72b_stmt` can be weakened to `2 ≤ n` (the case $n = 2$ also holds) -/

example : H2.precF (H2.fMap 2) 2 := by
  have h1 : H2.fMap 2 = 1 := by decide
  have ht1 : H2.tau 1 = 1 := by
    simp [H2.tau, H2.V2]
  have ht2 : H2.tau 2 = 2 := by
    simp [H2.tau, H2.V2]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  rw [h1]
  exact ⟨le_rfl, by norm_num, Or.inl (by rw [ht1, ht2]; norm_num)⟩

example : ¬ H2.precF (H2.fMap 1) 1 := by
  have h1 : H2.fMap 1 = 1 := by decide
  rw [h1]; rintro ⟨-, -, h | h⟩ <;> omega

example : H2.precG (H2.gMap 2) 2 := by
  have h1 : H2.gMap 2 = 1 := by decide
  have p1 : H2.IsPow2 1 := ⟨0, rfl⟩
  have p2 : H2.IsPow2 2 := ⟨1, rfl⟩
  rw [h1]
  right
  simp [H2.thetaG, H2.phiG, p1, p2]

/-! ## H4: `1 ≤ q` in `ldge_liminf` can be dropped (for $q = 0$: if $p = 0$ the left-hand side is 0; if $p \ge 1$, `LDGe` is false) -/

theorem ldge_liminf_wide : ∀ (S : Set ℕ) (p q : ℕ), H4.LDGe S p q →
    (p : ENNReal) / (q : ENNReal) ≤
      Filter.liminf (fun X : ℕ => ((H4.cnt S X : ENNReal) / (X : ENNReal))) Filter.atTop := by
  intro S p q h
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · exfalso
      obtain ⟨X0, hX⟩ := h
      have := hX (X0 + 1) (by omega)
      simp at this
      omega
  · exact H4.ldge_liminf S p q hq h


end Collatz.Buchi.R3.Sanity2.VA1
