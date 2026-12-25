/-
Module `U_U13` of R5A.
The lemmas `loop_of_not_treeFinite` ((iii)⇒(i) of Lemma 2 and (⇒) of Lemma 4 of the written proof) and
`treeCheck_iff` (the check of the written proof), and the proofs of all `_stmt`s of the statement file `Statements.lean` (the assembly,
following the assembly plan of the written proof).
Route of `loop_of_not_treeFinite`: apply `koenig_point` of `U_U10` to $P\,n\,y :\iff$ "$\iota_l(y) \ge 0$ for $1 \le l \le n$" ($= \neg(\sigma(y) \le n)$, a property of classes
modulo $p^KM'^n$, `retLe_congr`) to get a coherent sequence $y_n$; take the levels of the virtual point $\iota_l := \iota_l(y_l)$ ($\ge 0$) and the classes
$c_l := y_{l+1,l} \bmod M$ (independent of $n \ge l$ by `lam_congr` and `cls_det_pow`); since there are infinitely many ladder times (minima of the later levels), the
pigeonhole principle for maps into a finite set (`Set.Infinite.exists_ne_map_eq_of_mapsTo`) gives ladder times $l < l'$ of the same class, and
$u := g^l(y_{l'+1})$, $t := l' - l$ is a nonnegative loop. The points of $\hat{\mathbb Z}_M$ of the written proof are not used.
Upstream lemmas come from the other modules. Added import: `CollatzProof.Buchi.R3.H1.U_U8`
(H1's `noExpanding_bounded` is used as is for (iv) of `r5A_dec_stmt`).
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
import CollatzProof.Buchi.R3.R5A.U_U7
import CollatzProof.Buchi.R3.R5A.U_U8
import CollatzProof.Buchi.R3.R5A.U_U9
import CollatzProof.Buchi.R3.R5A.U_U10
import CollatzProof.Buchi.R3.R5A.U_U11
import CollatzProof.Buchi.R3.R5A.U_U12
import CollatzProof.Buchi.R3.H1.U_U8

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU13

variable {p K M' : ℕ} (G : P2Map p K M')

/-- The representative $(u - 1) \bmod m + 1 \in [1, m]$ of the class modulo $m$ of a positive point $u$. -/
lemma rep_bounds (m u : ℕ) (hm : 0 < m) (hu : 1 ≤ u) :
    1 ≤ (u - 1) % m + 1 ∧ (u - 1) % m + 1 ≤ m ∧ Nat.ModEq m ((u - 1) % m + 1) u := by
  refine ⟨by omega, by have := Nat.mod_lt (u - 1) hm; omega, ?_⟩
  have h := (Nat.mod_modEq (u - 1) m).add_right 1
  have e : u - 1 + 1 = u := by omega
  rw [e] at h
  exact h

include G in
/-- The modulus $p^KM'^T$ is positive. -/
lemma MT_pos (T : ℕ) : 0 < p ^ K * M' ^ T :=
  Nat.mul_pos (pow_pos G.prime.pos K) (pow_pos (by have := G.two_le_M'; omega) T)

/-- $\neg(\sigma(y) \le n)$ means "$\iota_l(y) \ge 0$ for $1 \le l \le n$". -/
lemma not_retLe_iff (y n : ℕ) : ¬ G.RetLe y n ↔ ∀ l, 1 ≤ l → l ≤ n → 0 ≤ G.lev y l := by
  constructor
  · intro h l h1 h2
    by_contra hneg
    exact h ⟨l, h1, h2, not_le.mp hneg⟩
  · rintro h ⟨l, h1, h2, h3⟩
    exact absurd (h l h1 h2) (not_le.mpr h3)

open Classical in
/-- $S = \max\sigma$ is the least upper bound for which the check passes. -/
lemma sigMax_spec (hT : G.TreeFinite) :
    (∀ u, 1 ≤ u → G.RetLe u G.sigMax) ∧ ∀ S, (∀ u, 1 ≤ u → G.RetLe u S) → G.sigMax ≤ S := by
  have e : G.sigMax = Nat.find hT := by
    unfold P2Map.sigMax
    rw [dite_eq_left hT]
  rw [e]
  exact ⟨Nat.find_spec hT, fun S hS => Nat.find_min' hT hS⟩

/-- If the tree is finite, $S = \max\sigma \ge 1$. -/
lemma sigMax_pos (hT : G.TreeFinite) : 1 ≤ G.sigMax := by
  obtain ⟨h1, -⟩ := sigMax_spec G hT
  obtain ⟨s, hs1, hs2, -⟩ := h1 1 le_rfl
  omega

/-! ### Parts of the assembly -/

lemma condA_of_FG {N : ℕ} (h : G.FG N) : G.CondA :=
  G.condA_of_condA' (G.condA'_of_condA''Mod N (G.condA''Mod_of_FG N h))

lemma FG_of_gam (h : G.gam < 1) : ∃ N, G.FG N := by
  obtain ⟨L, hL, hlt⟩ := G.gam_lt_one_iff.mp h
  exact ⟨_, G.FG_of_lamMax_lt_one L hL hlt⟩

lemma gam_of_condA''Mod {N : ℕ} (h : G.CondA''Mod N) : G.gam < 1 :=
  G.gam_lt_one_iff.mpr (G.lamMax_lt_one_of_condA''Mod N h)

lemma gam_le_one_of_condB (h : G.CondB) : G.gam ≤ 1 := by
  obtain ⟨C, hC⟩ := h
  exact G.gam_le_one_of_bdd (C : ℚ) (fun L => G.lamMax_le_of_bound C hC L)

lemma one_lt_gam_of_witness (h : G.ExpLoop ∨ G.ExpTrunc) : 1 < G.gam := by
  rcases h with h | h
  · obtain ⟨T, hT, π, hπ, hk⟩ := G.growth_of_expLoop h
    exact G.one_lt_gam_of_sub T hT π hπ hk
  · obtain ⟨T, hT, π, hπ, hk⟩ := G.growth_of_expTrunc h
    exact G.one_lt_gam_of_sub T hT π hπ hk

lemma not_conds_of_one_lt_gam (h : 1 < G.gam) :
    ¬ G.CondB ∧ ¬ G.CondA ∧ ¬ G.CondA' ∧ ∀ N, ¬ G.CondA''Mod N := by
  have nB : ¬ G.CondB := fun hb => absurd (gam_le_one_of_condB G hb) (not_le.mpr h)
  have nA : ¬ G.CondA := fun ha => nB (G.condB_of_condA ha)
  have nA' : ¬ G.CondA' := fun ha => nA (G.condA_of_condA' ha)
  exact ⟨nB, nA, nA', fun N hN => nA' (G.condA'_of_condA''Mod N hN)⟩

/-- If the tree is finite, (b) ⇒ $\gamma < 1$ ((b) ⇒ (c$_R$) ⇒ $\gamma < 1$). -/
lemma gam_lt_one_of_condB_tree (hT : G.TreeFinite) (hb : G.CondB) : G.gam < 1 := by
  obtain ⟨gR, hR, -⟩ := G.truncRet_exists G.sigMax (sigMax_pos G hT)
  exact G.gam_lt_one_of_condC hT gR hR (G.condC_of_condB G.sigMax gR hR hb)

end UU13

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ## `U_U13` (⇒) of Lemmas 2 and 4, and the check -/

lemma loop_of_not_treeFinite (h : ¬ G.TreeFinite) : ∃ u t, 1 ≤ u ∧ G.NonnegLoopAt u t := by
  classical
  -- the property at level $n$: $\iota_l(y) \ge 0$ for $1 \le l \le n$.
  let P : ℕ → ℕ → Prop := fun n y => ∀ l, 1 ≤ l → l ≤ n → 0 ≤ G.lev y l
  have hcong : ∀ n y y', 1 ≤ y → 1 ≤ y' → Nat.ModEq ((p ^ K * M') ^ n) y y' → (P n y ↔ P n y') := by
    intro n y y' hy hy' hc
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact ⟨fun _ l h1 h2 => absurd h2 (by omega), fun _ l h1 h2 => absurd h2 (by omega)⟩
    · have hdvd : p ^ K * M' ^ n ∣ (p ^ K * M') ^ n := by
        rw [mul_pow]
        exact mul_dvd_mul (dvd_pow_self _ hn.ne') dvd_rfl
      have hr := G.retLe_congr n y y' hy hy' (Nat.ModEq.of_dvd hdvd hc)
      show (∀ l, 1 ≤ l → l ≤ n → 0 ≤ G.lev y l) ↔ (∀ l, 1 ≤ l → l ≤ n → 0 ≤ G.lev y' l)
      rw [← UU13.not_retLe_iff, ← UU13.not_retLe_iff]
      exact not_congr hr
  have hmono : ∀ n y, P (n + 1) y → P n y := fun n y hP l h1 h2 => hP l h1 (by omega)
  have hex : ∀ n, ∃ y, 1 ≤ y ∧ P n y := by
    intro n
    have h' : ¬ ∀ u, 1 ≤ u → G.RetLe u n := fun hall => h ⟨n, hall⟩
    push Not at h'
    obtain ⟨y, hy, hny⟩ := h'
    exact ⟨y, hy, (UU13.not_retLe_iff G y n).mp hny⟩
  obtain ⟨ys, hys, hco⟩ := G.koenig_point P hcong hmono hex
  -- chain of congruences: for $l \le n$, $y_n \equiv y_l \pmod{M^l}$.
  have hchain : ∀ l n, l ≤ n → Nat.ModEq ((p ^ K * M') ^ l) (ys n) (ys l) := by
    intro l n hln
    induction n, hln using Nat.le_induction with
    | base => exact Nat.ModEq.refl _
    | succ n hln ih => exact (Nat.ModEq.of_dvd (pow_dvd_pow _ hln) (hco n)).trans ih
  -- levels and classes of the virtual point.
  obtain ⟨ι, hι⟩ : ∃ ι : ℕ → ℤ, ∀ l, ι l = G.lev (ys l) l := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Fin (p ^ K * M'), ∀ l, c l = G.cls (G.step^[l] (ys (l + 1))) :=
    ⟨_, fun _ => rfl⟩
  have hι_eq : ∀ l n, l ≤ n → G.lev (ys n) l = ι l := by
    intro l n hln
    rw [hι l]
    exact (G.lam_congr l (ys n) (ys l) (hys n).1 (hys l).1 (hchain l n hln)).2
  have hι_nn : ∀ l, 0 ≤ ι l := by
    intro l
    rw [hι l]
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · subst h0; simp [P2Map.lev]
    · exact (hys l).2 l h0 le_rfl
  have hc_eq : ∀ l n, l + 1 ≤ n → G.cls (G.step^[l] (ys n)) = c l := by
    intro l n hln
    rw [hc l]
    exact G.cls_det_pow (l + 1) (ys (l + 1)) (ys n) (hys _).1 (hys _).1 (hchain (l + 1) n hln).symm l
      (by omega)
  -- ladder times (minima of the later levels).
  let Ld : Set ℕ := {l | ∀ j, l ≤ j → ι l ≤ ι j}
  have hLd : ∀ k, ∃ l ∈ Ld, k < l := by
    intro k
    have hQ : ∃ v : ℕ, ∃ j, k + 1 ≤ j ∧ ι j = (v : ℤ) :=
      ⟨(ι (k + 1)).toNat, k + 1, le_rfl, (Int.toNat_of_nonneg (hι_nn _)).symm⟩
    obtain ⟨j0, hj0, hv0⟩ := Nat.find_spec hQ
    refine ⟨j0, ?_, by omega⟩
    intro j hj
    have hmin := Nat.find_min' hQ ⟨j, by omega, (Int.toNat_of_nonneg (hι_nn j)).symm⟩
    rw [hv0]
    have := Int.toNat_of_nonneg (hι_nn j)
    omega
  have hinf : Ld.Infinite := Set.infinite_of_forall_exists_gt hLd
  obtain ⟨a, ha, b, hb, hab, hcab⟩ :=
    Set.Infinite.exists_ne_map_eq_of_mapsTo hinf (Set.mapsTo_univ c Ld) Set.finite_univ
  have key : ∀ l l', l ∈ Ld → l < l' → c l = c l' → ∃ u t, 1 ≤ u ∧ G.NonnegLoopAt u t := by
    intro l l' hl hll hcc
    refine ⟨G.step^[l] (ys (l' + 1)), l' - l, G.iterate_pos _ (hys _).1 l, by omega, ?_, ?_⟩
    · intro i hi1 hi2
      have hadd := G.lev_add (ys (l' + 1)) l i
      have e1 := hι_eq (l + i) (l' + 1) (by omega)
      have e2 := hι_eq l (l' + 1) (by omega)
      have h3 : ι l ≤ ι (l + i) := hl (l + i) (by omega)
      linarith
    · rw [← Function.iterate_add_apply, show l' - l + l = l' by omega,
        hc_eq l' (l' + 1) le_rfl, hc_eq l (l' + 1) (by omega)]
      exact hcc.symm
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact key a b ha hlt hcab
  · exact key b a hb hlt hcab.symm

lemma treeCheck_iff (T : ℕ) : G.TreeCheck T ↔ ∀ u, 1 ≤ u → G.RetLe u T := by
  constructor
  · intro h u hu
    obtain ⟨h1, h2, h3⟩ := UU13.rep_bounds _ u (UU13.MT_pos G T) hu
    exact (G.retLe_congr T _ u h1 hu h3).mp (h _ h1 h2)
  · intro h u hu _
    exact h u hu

end P2Map

/-! ## Proofs of the statements (assembly) -/

/-- Lemma 1′. -/
theorem lemma1p_thm : lemma1p_stmt :=
  fun _ _ _ G Np Q i u u' hu hu' hQ hN hc => G.lemma1p Np Q i u u' hu hu' hQ hN hc

/-- Lemmas 2 and 4 (positive-integer form). -/
theorem lemma24 : lemma24_stmt := fun _ _ _ G =>
  ⟨G.loop_of_not_treeFinite, fun ⟨u, t, hu, h⟩ => G.not_treeFinite_of_loop u t hu h⟩

/-- The return map $R_{\le S_0}$ exists (branches with $d_R \ge p$, no neutral cycle). -/
theorem truncRet_exists_thm : truncRet_exists_stmt := by
  intro p K M' G S0 hS0
  obtain ⟨gR, h1, h2⟩ := G.truncRet_exists S0 hS0
  exact ⟨gR, h1, h2, G.truncRet_noNeutral S0 gR h1 h2⟩

/-- The branches of the return map $R_{\le S_0}$ are unique. -/
theorem truncRet_unique_thm : truncRet_unique_stmt :=
  fun _ _ _ G S0 g₁ g₂ h₁ h₂ => G.truncRet_unique S0 g₁ g₂ h₁ h₂

/-- $\Lambda_L^{1/L} \to \gamma$ (Fekete). -/
theorem gam_tendsto_thm : gam_tendsto_stmt := fun _ _ _ G => G.gam_tendsto

/-- `r5B_1_stmt`. -/
theorem r5B_1 : r5B_1_stmt := fun _ _ _ G h => G.not_condR_of_neutral h

/-- `r5B_4_stmt`. -/
theorem r5B_4 : r5B_4_stmt := by
  intro p K M' G N h
  have h1 := G.condA''Mod_of_FG N h
  have h2 := G.condA'_of_condA''Mod N h1
  have h3 := G.condA_of_condA' h2
  exact ⟨h1, h3, h2, G.condB_of_condA h3⟩

/-- `r5C_2_stmt`. -/
theorem r5C_2 : r5C_2_stmt := fun _ _ _ G =>
  ⟨fun C hC L => G.lamMax_le_of_bound C hC L, UU13.gam_le_one_of_condB G, UU13.not_conds_of_one_lt_gam G⟩

/-- `r5C_3_stmt`. -/
theorem r5C_3 : r5C_3_stmt := fun _ _ _ G => G.gam_lt_one_iff

/-- `r5C_4_stmt`. -/
theorem r5C_4 : r5C_4_stmt := fun _ _ _ G h => UU13.one_lt_gam_of_witness G h

/-- `r5B_2_stmt`. -/
theorem r5B_2 : r5B_2_stmt := fun _ _ _ G h =>
  UU13.not_conds_of_one_lt_gam G (UU13.one_lt_gam_of_witness G (Or.inl h))

/-- `r5B_3_stmt`. -/
theorem r5B_3 : r5B_3_stmt := fun _ _ _ G h =>
  UU13.not_conds_of_one_lt_gam G (UU13.one_lt_gam_of_witness G (Or.inr h))

/-- `r5C_1_stmt`. -/
theorem r5C_1 : r5C_1_stmt := fun _ _ _ G =>
  ⟨UU13.FG_of_gam G, fun ⟨N, h⟩ => G.gam_lt_one_of_FG N h⟩

/-- `r5D_stmt`. -/
theorem r5D : r5D_stmt := fun _ _ _ G =>
  ⟨fun _ h => UU13.gam_of_condA''Mod G h,
    ⟨fun ⟨_, h⟩ => UU13.FG_of_gam G (UU13.gam_of_condA''Mod G h),
      fun ⟨N, h⟩ => ⟨N, G.condA''Mod_of_FG N h⟩⟩,
    ⟨fun ⟨N, h⟩ => G.gam_lt_one_of_FG N h, UU13.FG_of_gam G⟩⟩

/-- `r5I_stmt`. -/
theorem r5I : r5I_stmt := by
  intro p K M' G
  refine ⟨fun h => ?_, UU13.one_lt_gam_of_witness G⟩
  obtain ⟨r, hr, hL⟩ := G.pow_le_lamMax_of_one_lt_gam h
  obtain ⟨r', hr'1, hr'2⟩ : ∃ r' : ℚ, 1 < r' ∧ r' < r := ⟨(1 + r) / 2, by linarith, by linarith⟩
  let P : ℕ → ℕ → Prop := fun n y => ∀ i ≤ n, r' ^ i ≤ G.lam y i
  have hcong : ∀ n y y', 1 ≤ y → 1 ≤ y' → Nat.ModEq ((p ^ K * M') ^ n) y y' → (P n y ↔ P n y') := by
    intro n y y' hy hy' hc
    have e : ∀ i ≤ n, G.lam y i = G.lam y' i := fun i hi =>
      (G.lam_congr i y y' hy hy' (Nat.ModEq.of_dvd (pow_dvd_pow _ hi) hc)).1
    constructor
    · intro hP i hi
      rw [← e i hi]
      exact hP i hi
    · intro hP i hi
      rw [e i hi]
      exact hP i hi
  have hmono : ∀ n y, P (n + 1) y → P n y := fun n y hP i hi => hP i (by omega)
  have hex : ∀ n, ∃ y, 1 ≤ y ∧ P n y := fun n => G.pliss r r' hr'1 hr'2 hL n
  obtain ⟨ys, hys, hco⟩ := G.koenig_point P hcong hmono hex
  by_cases hb : ∃ m : ℤ, ∀ n l, l ≤ n → m ≤ G.lev (ys n) l
  · exact Or.inl (G.expLoop_of_ladder ys r' hr'1 hys hco hb)
  · push Not at hb
    exact G.witness_of_records ys r' hr'1 hys hco hb

/-- The consequence $\mathcal O \subseteq \{\gamma = 1\}$ of `r5I_stmt`. -/
theorem r5I_O : r5I_O_stmt := by
  intro p K M' G hO
  obtain ⟨-, hFG, -, hEL, hET⟩ := hO
  rcases lt_trichotomy G.gam 1 with h | h | h
  · exact absurd (UU13.FG_of_gam G h) hFG
  · exact h
  · rcases (r5I p K M' G).mp h with h' | h'
    · exact absurd h' hEL
    · exact absurd h' hET

/-- The corollary of `r5I_stmt`. -/
theorem r5I_cor : r5I_cor_stmt := by
  intro p K M' G
  refine ⟨fun hne => ?_, fun ⟨N, h⟩ => ⟨⟨N, G.condA''Mod_of_FG N h⟩, UU13.condA_of_FG G h⟩,
    fun h => ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (UU13.FG_of_gam G h)
    · exact Or.inr ((r5I p K M' G).mp h)
  · obtain ⟨nB, nA, -, -⟩ := UU13.not_conds_of_one_lt_gam G (UU13.one_lt_gam_of_witness G h)
    exact ⟨nA, nB⟩
  · rintro ⟨⟨N, hN⟩, hw⟩
    have h1 := G.gam_lt_one_of_FG N hN
    have h2 := UU13.one_lt_gam_of_witness G hw
    linarith

/-- `r5C_5_stmt`. -/
theorem r5C_5 : r5C_5_stmt := fun _ _ _ G =>
  ⟨fun hT => ⟨fun ha => UU13.gam_lt_one_of_condB_tree G hT (G.condB_of_condA ha),
      fun h => (UU13.FG_of_gam G h).elim fun _ hN => UU13.condA_of_FG G hN⟩,
    fun h => (UU13.FG_of_gam G h).elim fun N hN => ⟨N, G.condA''Mod_of_FG N hN⟩⟩

/-- The theorem on finite trees (`r5A_stmt`). -/
theorem r5A : r5A_stmt := by
  intro p K M' G hT
  have hS := UU13.sigMax_pos G hT
  have A_gam : G.CondA ↔ G.gam < 1 :=
    ⟨fun ha => UU13.gam_lt_one_of_condB_tree G hT (G.condB_of_condA ha),
      fun h => (UU13.FG_of_gam G h).elim fun _ hN => UU13.condA_of_FG G hN⟩
  refine ⟨⟨fun ha => ?_, G.condA_of_condA'⟩,
    ⟨fun ha => ?_, fun ⟨N, h⟩ => G.condA_of_condA' (G.condA'_of_condA''Mod N h)⟩,
    ⟨fun ha => ?_, fun ⟨_, h⟩ => G.condA_of_condA' (G.condA'_of_condA''Mod _ h)⟩,
    ⟨G.condB_of_condA, fun hb => A_gam.mpr (UU13.gam_lt_one_of_condB_tree G hT hb)⟩,
    fun gR hR => ⟨fun ha => G.condC_of_condB _ gR hR (G.condB_of_condA ha),
      fun hc => A_gam.mpr (G.gam_lt_one_of_condC hT gR hR hc)⟩,
    ⟨fun ha gR hR => G.condC_of_condB _ gR hR (G.condB_of_condA ha), fun hc => ?_⟩,
    ⟨fun ha => UU13.FG_of_gam G (A_gam.mp ha), fun ⟨_, h⟩ => UU13.condA_of_FG G h⟩⟩
  · obtain ⟨N, hN⟩ := UU13.FG_of_gam G (A_gam.mp ha)
    exact G.condA'_of_condA''Mod N (G.condA''Mod_of_FG N hN)
  · obtain ⟨N, hN⟩ := UU13.FG_of_gam G (A_gam.mp ha)
    exact ⟨N, G.condA''Mod_of_FG N hN⟩
  · obtain ⟨L, hL, hlt⟩ := G.gam_lt_one_iff.mp (A_gam.mp ha)
    refine ⟨L, G.condA''Mod_of_dvd _ _ (G.condA''Mod_of_FG _ (G.FG_of_lamMax_lt_one L hL hlt)) ?_ ?_⟩
    · rw [mul_pow, ← pow_mul, mul_comm K (L + 1)]
      exact mul_dvd_mul_left _ (pow_dvd_pow M' (Nat.le_mul_of_pos_right (L + 1) hS))
    · exact Nat.mul_pos (pow_pos G.prime.pos _) (pow_pos (by have := G.two_le_M'; omega) _)
  · obtain ⟨gR, hR, -⟩ := G.truncRet_exists G.sigMax hS
    exact A_gam.mpr (G.gam_lt_one_of_condC hT gR hR (hc gR hR))

/-- "Determined by a finite procedure" in the theorem on finite trees (`r5A_dec_stmt`). -/
theorem r5A_dec : r5A_dec_stmt := by
  intro p K M' G
  refine ⟨?_, fun T hT => ⟨T, (G.treeCheck_iff T).mp hT⟩,
    fun T ⟨u, t, hu, _, _, hl⟩ => G.not_treeFinite_of_loop u t hu hl, fun hT => ?_,
    fun m gR => Collatz.Buchi.R3.H1.noExpanding_bounded gR⟩
  · by_cases hT : G.TreeFinite
    · obtain ⟨S, hS⟩ := hT
      exact ⟨S, Or.inl ((G.treeCheck_iff S).mpr hS)⟩
    · obtain ⟨u, t, hu, hl⟩ := G.loop_of_not_treeFinite hT
      obtain ⟨h1, h2, h3⟩ := UU13.rep_bounds _ u (UU13.MT_pos G (t + 1)) hu
      exact ⟨t, Or.inr ⟨_, t, h1, h2, le_rfl, (G.nonnegLoop_congr u _ t hu h1 h3.symm hl).1⟩⟩
  · obtain ⟨h1, h2⟩ := UU13.sigMax_spec G hT
    exact ⟨(G.treeCheck_iff _).mpr h1, h1, fun T hTc => h2 T ((G.treeCheck_iff T).mp hTc)⟩

end Collatz.Buchi.R3.R5A
