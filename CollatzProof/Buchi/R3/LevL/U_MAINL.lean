/-
Proposition `LevL.lev_stmt` and theorem `LevL.thmL_stmt`: implementation of the module `U_MAINL`. Proves `rank_big`, `thmL_holds`,
`thmL_eStar_holds`, without `sorry`. Written proof: the part on the map of a lemma (below, the map lemma), a further lemma, and theorem `LevL.thmL_stmt`.
Upstream, only the declarations of the modules `U_RANK`, `U_CONG`, `U_AFF`, `U_L12`, `U_L4`, `U_EXC`, `U_GRAPH`, `U_PSTAR` are used.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LevL.UMAINL`.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK
import CollatzProof.Buchi.R3.LevL.U_CONG
import CollatzProof.Buchi.R3.LevL.U_AFF
import CollatzProof.Buchi.R3.LevL.U_L12
import CollatzProof.Buchi.R3.LevL.U_L4
import CollatzProof.Buchi.R3.LevL.U_EXC
import CollatzProof.Buchi.R3.LevL.U_GRAPH
import CollatzProof.Buchi.R3.LevL.U_PSTAR

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UMAINL

/-- $t$ steps along a walk preserve 2-adic congruence, lowering it by $t$ (iteration of `cong2_phiQ`). -/
theorem cong2_walkQ {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (p : ℕ → Fin (2 ^ m)) :
    ∀ (t n : ℕ) (y y' : ℚ), Cong2 (n + t) y y' → Cong2 n (walkQ g p t y) (walkQ g p t y') := by
  intro t
  induction t with
  | zero => intro n y y' h; simpa [walkQ] using h
  | succ t ih =>
    intro n y y' h
    have h' : Cong2 ((n + 1) + t) y y' := by
      have : (n + 1) + t = n + (t + 1) := by omega
      rw [this]; exact h
    exact cong2_phiQ g hd (p t) (ih (n + 1) y y' h')

/-- Iterated one-step growth of the digit count: if the first $i$ points are all $\ge c_0$, then $\mathrm{len}(g^i(x)) \le \mathrm{len}(x) + \lambda i$. -/
theorem bitLen_iter_le {M : ℕ} (g : FMap M) (lam c₀ : ℕ)
    (hstep : ∀ y, c₀ ≤ y → R3.H2.bitLen (g.step y) ≤ R3.H2.bitLen y + lam) (x : ℕ) :
    ∀ i, (∀ l, l < i → c₀ ≤ g.step^[l] x) →
      R3.H2.bitLen (g.step^[i] x) ≤ R3.H2.bitLen x + lam * i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro h
    have h1 := ih (fun l hl => h l (by omega))
    have h2 := hstep (g.step^[i] x) (h i (by omega))
    rw [Function.iterate_succ_apply']
    calc R3.H2.bitLen (g.step (g.step^[i] x)) ≤ R3.H2.bitLen (g.step^[i] x) + lam := h2
      _ ≤ R3.H2.bitLen x + lam * i + lam := by omega
      _ = R3.H2.bitLen x + lam * (i + 1) := by ring

/-- If $x < 2^t$, the number of digits is at most $t$. -/
theorem bitLen_le_of_lt {x t : ℕ} (h : x < 2 ^ t) : R3.H2.bitLen x ≤ t :=
  (Nat.digits_length_le_iff (by norm_num) x).2 h

/-- If $a < \Pi$, then $(\Pi/a)^j \to \infty$: from some $j_0$ on, $K_c a^j \le \Pi^j$. -/
theorem growth (a P Kc : ℕ) (ha : 0 < a) (h : a < P) :
    ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → Kc * a ^ j ≤ P ^ j := by
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hy : (1 : ℚ) < (P : ℚ) / a := by
    rw [one_lt_div haQ]; exact_mod_cast h
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt (Kc : ℚ) hy
  refine ⟨j₀, fun j hj => ?_⟩
  have h1 : (Kc : ℚ) < ((P : ℚ) / a) ^ j := lt_of_lt_of_le hj₀ (pow_le_pow_right₀ hy.le hj)
  rw [div_pow, lt_div_iff₀ (by positivity)] at h1
  have : ((Kc * a ^ j : ℕ) : ℚ) < ((P ^ j : ℕ) : ℚ) := by push_cast; exact h1
  exact_mod_cast this.le

end UMAINL

open UMAINL in
/-- The main part of the proof of theorem `LevL.thmL_stmt` in the written proof: for every $n$ there is $x$ with $\mathrm{rk}(x) \ge \omega\cdot 2 + n$ (for an expanding component,
INF is also allowed). -/
theorem rank_big {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (R : ℕ → ℕ → Prop) (hR : DescOrd g R)
    (hwf : WellFounded R) {c₁ c₂ : Fin (2 ^ m)} (h₁ : ExpComp g c₁) (h₂ : ExpComp g c₂)
    (hr : Reach g c₁ c₂) (hn : ¬ SameComp g c₁ c₂) :
    ∀ n : ℕ, ∃ x : ℕ, Ordinal.omega0 * 2 + (n : Ordinal.{0}) ≤ rk R hwf x := by
  obtain ⟨L₁, p₁, ℓ, ϖ, L₂, p₂, hp₁, hp₂, hϖ, h0, hℓ, hne⟩ := exists_setup g c₁ c₂ h₁ h₂ hr hn
  have hL₁ : 1 ≤ L₁ := hp₁.1.1
  -- Constants not depending on $j$ ($\xi_1$, $\eta = q^* - \xi_1$ and $\Pi_1$ in the written proof)
  have hξ₁ : Odd (perPt g L₁ p₁).den := perPt_oddDen g hd hp₁
  have hη : Odd (qStar g ℓ ϖ L₂ p₂ - perPt g L₁ p₁).den :=
    Odd.of_dvd_nat ((qStar_oddDen g hd hp₂).mul hξ₁) (Rat.sub_den_dvd _ _)
  have hη0 : qStar g ℓ ϖ L₂ p₂ - perPt g L₁ p₁ ≠ 0 :=
    sub_ne_zero.2 (qStar_ne g hd hp₁ hp₂ hϖ hℓ hne)
  have hPodd : Odd (g.prodA L₁ p₁) := prodA_odd g hd L₁ p₁
  have hPgt : 2 ^ L₁ < g.prodA L₁ p₁ := prodA_gt g hd hp₁
  obtain ⟨C, j₁, hexc⟩ :=
    excess_point (perPt g L₁ p₁) (qStar g ℓ ϖ L₂ p₂ - perPt g L₁ p₁) hξ₁ hη hη0 L₁ (g.prodA L₁ p₁) hPodd hPgt
  obtain ⟨A₀, hL4⟩ := L4 g hd R hR hwf hp₂
  obtain ⟨lam, c₀, hstep⟩ := bitLen_step_le g hd
  obtain ⟨B, hB⟩ := desc_iter g R hR
  intro n
  -- $E := A_0 + \lambda n$; choose $j$ with $2(C+1)2^{jL_1 + \ell + E + 1} \le \Pi_1^j$, $j \ge j_1$, $j \ge n + 1$
  obtain ⟨j₀, hj₀⟩ := growth (2 ^ L₁) (g.prodA L₁ p₁) (2 * (C + 1) * 2 ^ (ℓ + (A₀ + lam * n) + 1))
    (by positivity) hPgt
  obtain ⟨j, hjj₀, hjj₁, hjn⟩ : ∃ j, j₀ ≤ j ∧ j₁ ≤ j ∧ n + 1 ≤ j :=
    ⟨max (max j₀ j₁) (n + 1), by omega, by omega, by omega⟩
  have hjL : j ≤ j * L₁ := Nat.le_mul_of_pos_right j hL₁
  obtain ⟨X₀, hX₀⟩ := iter_large g hd (j * L₁ + ℓ) (B + c₀ + 1)
  obtain ⟨K, x, hK, hx, hxne, hxcong, hxbd⟩ := hexc j hjj₁ (j * L₁ + ℓ + m) (X₀ + 1)
  -- $q_j = p^*_j$
  have hpeq := pStar_eq g hd (ℓ := ℓ) (L₂ := L₂) (ϖ := ϖ) (p₂ := p₂) hp₁ j
  rw [← hpeq] at hxne hxcong
  have hx1 : 1 ≤ x := by omega
  have hlarge : ∀ i, i ≤ j * L₁ + ℓ → B + c₀ + 1 ≤ g.step^[i] x := hX₀ x (by omega)
  -- $x$ follows $P_j$ for $d = jL_1 + \ell$ steps (step 2 of the map lemma in the written proof)
  have hfol := follows_pStar g hd hp₁ hp₂ hϖ h0 hℓ j
  have hcongd : Cong2 (j * L₁ + ℓ + m) (x : ℚ) (pStar g L₁ p₁ ℓ ϖ L₂ p₂ j) := cong2_mono hK hxcong
  have hnat := nat_follows g hd x hx1 (walkP L₁ p₁ ℓ ϖ L₂ p₂ j) (j * L₁ + ℓ) hfol hcongd
  have hzQ : ((g.step^[j * L₁ + ℓ] x : ℕ) : ℚ) =
      walkQ g (walkP L₁ p₁ ℓ ϖ L₂ p₂ j) (j * L₁ + ℓ) (x : ℚ) := (hnat (j * L₁ + ℓ) le_rfl).2
  have hξ₂ := walkQ_pStar g hd (ℓ := ℓ) (ϖ := ϖ) (L₂ := L₂) (p₂ := p₂) hp₁ j
  -- $z := g^d(x)$: $\nu_2(z - \xi_2) \ge K - d$ (step 3 of the map lemma in the written proof)
  have hzc : Cong2 (K - (j * L₁ + ℓ)) ((g.step^[j * L₁ + ℓ] x : ℕ) : ℚ) (perPt g L₂ p₂) := by
    rw [hzQ, ← hξ₂]
    apply cong2_walkQ g hd
    have : K - (j * L₁ + ℓ) + (j * L₁ + ℓ) = K := by omega
    rw [this]; exact hxcong
  -- $z \ne \xi_2$
  have hzne : ((g.step^[j * L₁ + ℓ] x : ℕ) : ℚ) ≠ perPt g L₂ p₂ := by
    rw [hzQ, ← hξ₂, walkQ_affine g _ _ (x : ℚ), walkQ_affine g _ _ (pStar g L₁ p₁ ℓ ϖ L₂ p₂ j)]
    intro h
    have h' := add_right_cancel h
    have hP0 : ((g.prodA (j * L₁ + ℓ) (walkP L₁ p₁ ℓ ϖ L₂ p₂ j) : ℕ) : ℚ) / 2 ^ (j * L₁ + ℓ) ≠ 0 :=
      div_ne_zero (by exact_mod_cast (prodA_odd g hd (j * L₁ + ℓ) _).pos.ne') (by positivity)
    exact hxne (mul_left_cancel₀ hP0 h')
  -- Number of digits: $\mathrm{len}(x) + E + d + 1 \le K$ (steps 4 and 5 of the map lemma in the written proof, the choice of $j$ in the proof of theorem `LevL.thmL_stmt`)
  have hbx : R3.H2.bitLen x + (A₀ + lam * n) + (j * L₁ + ℓ) + 1 ≤ K := by
    have hgr := hj₀ j hjj₀
    have hpow : 2 * (C + 1) * 2 ^ (ℓ + (A₀ + lam * n) + 1) * (2 ^ L₁) ^ j =
        (C + 1) * 2 ^ (j * L₁ + ℓ + (A₀ + lam * n) + 2) := by
      rw [← pow_mul]
      have : j * L₁ + ℓ + (A₀ + lam * n) + 2 = (ℓ + (A₀ + lam * n) + 1) + L₁ * j + 1 := by ring
      rw [this, pow_add, pow_add, pow_one]; ring
    rw [hpow] at hgr
    have h1 : (C + 1) * (x * 2 ^ (j * L₁ + ℓ + (A₀ + lam * n) + 2)) ≤ (C + 1) * 2 ^ K := by
      calc (C + 1) * (x * 2 ^ (j * L₁ + ℓ + (A₀ + lam * n) + 2))
          = x * ((C + 1) * 2 ^ (j * L₁ + ℓ + (A₀ + lam * n) + 2)) := by ring
        _ ≤ x * g.prodA L₁ p₁ ^ j := Nat.mul_le_mul_left _ hgr
        _ ≤ C * 2 ^ K := hxbd
        _ ≤ (C + 1) * 2 ^ K := Nat.mul_le_mul_right _ (Nat.le_succ C)
    have h2 : x * 2 ^ (j * L₁ + ℓ + (A₀ + lam * n) + 2) ≤ 2 ^ K := Nat.le_of_mul_le_mul_left h1 (by omega)
    have ht : j * L₁ + ℓ + (A₀ + lam * n) + 2 ≤ K := by
      have : 2 ^ (j * L₁ + ℓ + (A₀ + lam * n) + 2) ≤ 2 ^ K :=
        le_trans (Nat.le_mul_of_pos_left _ hx1) h2
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
    have h3 : x ≤ 2 ^ (K - (j * L₁ + ℓ + (A₀ + lam * n) + 2)) := by
      have : 2 ^ K = 2 ^ (K - (j * L₁ + ℓ + (A₀ + lam * n) + 2)) * 2 ^ (j * L₁ + ℓ + (A₀ + lam * n) + 2) := by
        rw [← pow_add, Nat.sub_add_cancel ht]
      rw [this] at h2
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)
    have h4 : x < 2 ^ (K - (j * L₁ + ℓ + (A₀ + lam * n) + 2) + 1) := by
      rw [pow_succ]; omega
    have := bitLen_le_of_lt h4
    omega
  -- `U_L4` for each $i \le n$: $\mathrm{rk}(g^i(x)) \ge \omega\cdot 2$ (steps 2 and 3 of the further lemma of the written proof)
  have hrk : ∀ i, i ≤ n → Ordinal.omega0 * 2 ≤ rk R hwf (g.step^[i] x) := by
    intro i hi
    have hid : i < j * L₁ + ℓ := by omega
    apply hL4 (g.step^[i] x) (g.step^[j * L₁ + ℓ] x) _ hzne
    · apply cong2_mono _ hzc
      have hbl := bitLen_iter_le g lam c₀ hstep x i (fun l hl => by
        have := hlarge l (by omega); omega)
      have : lam * i ≤ lam * n := Nat.mul_le_mul_left _ hi
      omega
    · have hdesc := hB (g.step^[i] x) (j * L₁ + ℓ - i) (by omega) (fun i' hi' => by
        rw [← Function.iterate_add_apply]
        have := hlarge (i' + i) (by omega); omega)
      rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hid.le] at hdesc
  -- The chain $x_n \prec \cdots \prec x_0$ (step 4 of the corresponding lemma of the written proof)
  have hch := rk_chain R hwf (fun i => g.step^[i] x) n (fun i hi => by
    have hdesc := hB (g.step^[i] x) 1 le_rfl (fun i' hi' => by
      have : i' = 0 := by omega
      subst this
      have := hlarge i (by omega); simp only [Function.iterate_zero, id_eq]; omega)
    simpa only [Function.iterate_succ_apply', Function.iterate_one, Function.iterate_zero, id_eq] using hdesc)
  refine ⟨x, ?_⟩
  calc Ordinal.omega0 * 2 + (n : Ordinal.{0}) ≤ rk R hwf (g.step^[n] x) + (n : Ordinal.{0}) :=
        add_le_add_left (hrk n le_rfl) _
    _ ≤ rk R hwf (g.step^[0] x) := hch
    _ = rk R hwf x := rfl

/-- Theorem `LevL.thmL_stmt`. -/
theorem thmL_holds : thmL_stmt := by
  intro m g hd c₁ c₂ h₁ h₂ hr hn R hR hwf
  exact (omega_mul_three_le_ht_iff R hwf).2 (rank_big g hd R hR hwf h₁.1 h₂.1 hr hn)

/-- The $e^*$ form of theorem `LevL.thmL_stmt`. -/
theorem thmL_eStar_holds : thmL_eStar_stmt := by
  intro m g hd he R hR hwf
  obtain ⟨c₁, c₂, h₁, h₂, hr, hn⟩ := (lemE_holds m g hd).1 he
  exact thmL_holds m g hd c₁ c₂ h₁ h₂ hr hn R hR hwf

end Collatz.Buchi.R3.LevL
