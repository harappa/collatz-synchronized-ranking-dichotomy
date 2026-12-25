/-
Module `U_U8` of R5A.
Decay along orbits of the return map (4⇒5 of `r5A_stmt`, 5⇒$\gamma < 1$, and parts of case (α) of the argument for `r5I_stmt`).

* `trunc_decay`: the weights $a$ of SD's `potential` ($\Gamma(R_{\le S_0})$ has neither expanding nor neutral cycles), $\rho := 1 - 1/(M_Ra_{\max})$.
  Each step of the return (except the last) is an edge (SD `edge_of_step`), and $(A_R/d_R)\,a(c_{j+1}) \le \rho\,a(c_j)$. The slope of the last step is
  at most $\max A_R$. Hence $\lambda_{\tau_i} \le (a_{\max}A_{\max}/\rho + 1)\rho^i$.
* `gam_lt_one_of_condC`: with $S = $ `sigMax`, $L = Sn$, and the $i$ with $\tau_i \le L < \tau_{i+1}$ (`Nat.findGreatest`), we have $i \ge n$,
  $L - \tau_i \le S$, $\lambda_L \le C\rho^n s_B^S$ ($s_B := 1 + \sum_sA_s$). Taking $n$ large gives $\Lambda_L < 1$.
  That $\Gamma(R_{\le S})$ has no neutral cycle is not among the hypotheses, so it is obtained from `truncRet_unique` and `truncRet_exists` ($d_R \ge p$).
* `condC_of_condB`: iterates of $g_R$ are iterates of $g$, so $g_R$ also satisfies (b); then SD's `condB_to_condC`.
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

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU8

/-- Decay in one step: if $A a_1 < d a_0$, $1 \le d \le M_R$, $a_0 \le a_{\max}$, then
$(A/d)\,a_1 \le (1 - 1/(M_Ra_{\max}))\,a_0$. -/
lemma ratio_step (A d a0 a1 MR amax : ℕ) (hlt : A * a1 < d * a0) (hd1 : 1 ≤ d) (hdM : d ≤ MR)
    (ha0 : a0 ≤ amax) (hpos : 0 < MR * amax) :
    ((A : ℚ) / d) * a1 ≤ (1 - 1 / ((MR : ℚ) * amax)) * a0 := by
  have h1 : A * a1 + 1 ≤ d * a0 := hlt
  have h1' : (A : ℚ) * a1 + 1 ≤ d * a0 := by exact_mod_cast h1
  have hd : (0 : ℚ) < d := by exact_mod_cast hd1
  have hX : (0 : ℚ) < (MR : ℚ) * amax := by exact_mod_cast hpos
  have h2 : (d : ℚ) * a0 ≤ (MR : ℚ) * amax := by exact_mod_cast Nat.mul_le_mul hdM ha0
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  have h3 : (d : ℚ) * a0 / ((MR : ℚ) * amax) ≤ 1 := by rw [div_le_one hX]; exact h2
  have e : (1 - 1 / ((MR : ℚ) * amax)) * a0 * d = d * a0 - d * a0 / ((MR : ℚ) * amax) := by ring
  rw [e]
  linarith

end UU8

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ## `U_U8` Decay along orbits of the return map -/

/-- The time $\tau_i(u)$ of the $i$-th return. -/
noncomputable def recT (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => recT u i + G.sig (G.step^[recT u i] u)

lemma recT_spec (u : ℕ) (hu : 1 ≤ u) (S0 i : ℕ) (h : ∀ j < i, G.RetLe (G.step^[G.recT u j] u) S0) :
    G.lev u (G.recT u i) ≤ -(i : ℤ) ∧ G.recT u i ≤ i * S0 ∧
      ∀ l, l ≤ G.recT u i → G.lev u (G.recT u i) ≤ G.lev u l := by
  induction i with
  | zero =>
    have h0 : G.recT u 0 = 0 := rfl
    refine ⟨by simp [h0, P2Map.lev], by simp [h0], fun l hl => ?_⟩
    rw [h0] at hl ⊢
    obtain rfl : l = 0 := by omega
    exact le_rfl
  | succ i ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨hs1, hsS, hsneg, hsnn⟩ := G.sig_spec _ S0 (h i (by omega))
    have hrec : G.recT u (i + 1) = G.recT u i + G.sig (G.step^[G.recT u i] u) := rfl
    have hlv : G.lev u (G.recT u (i + 1)) = G.lev u (G.recT u i) +
        G.lev (G.step^[G.recT u i] u) (G.sig (G.step^[G.recT u i] u)) := by
      rw [hrec, G.lev_add]
    refine ⟨by rw [hlv]; push_cast; omega, by rw [hrec, add_mul, one_mul]; omega, fun l hl => ?_⟩
    rw [hlv]
    rcases le_or_gt l (G.recT u i) with hle | hlt
    · have := ih3 l hle; omega
    · obtain ⟨m, rfl⟩ : ∃ m, l = G.recT u i + m := ⟨l - G.recT u i, by omega⟩
      rw [G.lev_add]
      have hm1 : 1 ≤ m := by omega
      have hmσ : m ≤ G.sig (G.step^[G.recT u i] u) := by rw [hrec] at hl; omega
      rcases Nat.lt_or_ge m (G.sig (G.step^[G.recT u i] u)) with hlt' | hge'
      · have := hsnn m hm1 hlt'; omega
      · have hmeq : m = G.sig (G.step^[G.recT u i] u) := by omega
        rw [hmeq]

/-- On orbits of an $R_{\le S_0}$ without expanding cycles, the slope at the return times decreases exponentially. -/
lemma trunc_decay (S0 : ℕ) (gR : FMap (p ^ K * M' ^ S0)) (h : G.IsTruncRet S0 gR) (hc : gR.NoExpanding)
    (hn : gR.NoNeutral) :
    ∃ C ρ : ℚ, 0 < ρ ∧ ρ < 1 ∧ ∀ u, 1 ≤ u → ∀ i, (∀ j < i, G.RetLe (G.step^[G.recT u j] u) S0) →
      G.lam u (G.recT u i) ≤ C * ρ ^ i := by
  obtain ⟨a, ha1, hedge⟩ := gR.potential hc hn
  have hMR2 : 2 ≤ p ^ K * M' ^ S0 := gR.two_le
  obtain ⟨amax, hamax⟩ : ∃ amax : ℕ, amax = ∑ c, a c := ⟨_, rfl⟩
  have ha_le : ∀ c, a c ≤ amax := fun c => by
    rw [hamax]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  have hamax1 : 1 ≤ amax := le_trans (ha1 ⟨0, by omega⟩) (ha_le _)
  obtain ⟨Amax, hAmax⟩ : ∃ Amax : ℕ, Amax = ∑ c, gR.coefA c := ⟨_, rfl⟩
  have hA_le : ∀ c, gR.coefA c ≤ Amax := fun c => by
    rw [hAmax]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  have hX : (2 : ℚ) ≤ ((p ^ K * M' ^ S0 : ℕ) : ℚ) * amax := by
    have : 2 ≤ (p ^ K * M' ^ S0) * amax := le_trans hMR2 (Nat.le_mul_of_pos_right _ hamax1)
    exact_mod_cast this
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℚ, ρ = 1 - 1 / (((p ^ K * M' ^ S0 : ℕ) : ℚ) * amax) := ⟨_, rfl⟩
  have hinv : 0 < 1 / (((p ^ K * M' ^ S0 : ℕ) : ℚ) * amax) ∧
      1 / (((p ^ K * M' ^ S0 : ℕ) : ℚ) * amax) < 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by linarith)]; linarith
  have hρ0 : 0 < ρ := by rw [hρ]; linarith [hinv.2]
  have hρ1 : ρ < 1 := by rw [hρ]; linarith [hinv.1]
  have hCnn : (0 : ℚ) ≤ (amax : ℚ) * Amax / ρ := div_nonneg (by positivity) hρ0.le
  refine ⟨(amax : ℚ) * Amax / ρ + 1, ρ, hρ0, hρ1, fun u hu i hi => ?_⟩
  -- each step of the return
  have hstep : ∀ j < i, ∃ β, gR.br (gR.cls (G.step^[G.recT u j] u)) = some β ∧
      G.lam u (G.recT u (j + 1)) = G.lam u (G.recT u j) * ((β.A : ℚ) / β.d) ∧
      gR.step (G.step^[G.recT u j] u) = G.step^[G.recT u (j + 1)] u := by
    intro j hj
    have hy := G.iterate_pos u hu (G.recT u j)
    obtain ⟨h1, h2⟩ := h _ hy
    obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp (h1.mpr (hi j hj))
    have hrec : G.recT u (j + 1) = G.recT u j + G.sig (G.step^[G.recT u j] u) := rfl
    refine ⟨β, hβ, ?_, ?_⟩
    · rw [hrec, G.lam_add, G.truncRet_slope S0 gR h _ hy (hi j hj) β hβ]
    · rw [h2 (hi j hj), P2Map.retMap, hrec, ← Function.iterate_add_apply]
      congr 1
      omega
  -- telescoping: $\lambda_{\tau_n}\,a(c_n) \le \rho^n a(c_0)$ ($n < i$)
  have htel : ∀ n, n < i → G.lam u (G.recT u n) * (a (gR.cls (G.step^[G.recT u n] u)) : ℚ) ≤
      ρ ^ n * (a (gR.cls u) : ℚ) := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 : G.recT u 0 = 0 := rfl
      simp [h0, P2Map.lam]
    | succ n ih =>
      intro hn'
      obtain ⟨β, hβ, hlam, hst⟩ := hstep n (by omega)
      have hy := G.iterate_pos u hu (G.recT u n)
      have hy' := G.iterate_pos u hu (G.recT u (n + 1))
      have hact : gR.Active (G.step^[G.recT u n] u) := ⟨hy, by simp [FMap.ActiveClass, hβ]⟩
      have hact' : gR.ActiveClass (gR.cls (gR.step (G.step^[G.recT u n] u))) := by
        rw [hst]; exact (h _ hy').1.mpr (hi (n + 1) hn')
      have hE := gR.edge_of_step _ hact hact'
      rw [hst] at hE
      have hlt := hedge _ _ β hβ hE
      have hr := UU8.ratio_step β.A β.d _ _ (p ^ K * M' ^ S0) amax hlt (gR.F2 _ β hβ).1
        (Nat.le_of_dvd (by omega) (gR.F2 _ β hβ).2) (ha_le _) (by positivity)
      rw [← hρ] at hr
      have hl0 := G.lam_pos u (G.recT u n)
      rw [hlam]
      calc G.lam u (G.recT u n) * ((β.A : ℚ) / β.d) *
            (a (gR.cls (G.step^[G.recT u (n + 1)] u)) : ℚ)
          = G.lam u (G.recT u n) * (((β.A : ℚ) / β.d) *
            (a (gR.cls (G.step^[G.recT u (n + 1)] u)) : ℚ)) := by ring
        _ ≤ G.lam u (G.recT u n) * (ρ * (a (gR.cls (G.step^[G.recT u n] u)) : ℚ)) :=
          mul_le_mul_of_nonneg_left hr hl0.le
        _ = ρ * (G.lam u (G.recT u n) * (a (gR.cls (G.step^[G.recT u n] u)) : ℚ)) := by ring
        _ ≤ ρ * (ρ ^ n * (a (gR.cls u) : ℚ)) := mul_le_mul_of_nonneg_left (ih (by omega)) hρ0.le
        _ = ρ ^ (n + 1) * (a (gR.cls u) : ℚ) := by ring
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · subst hi0
    have h0 : G.recT u 0 = 0 := rfl
    simp only [h0, pow_zero, mul_one]
    simp only [P2Map.lam, Finset.range_zero, Finset.prod_empty]
    linarith
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    obtain ⟨β, hβ, hlam, -⟩ := hstep n (by omega)
    have ht := htel n (by omega)
    have ha_n : (1 : ℚ) ≤ (a (gR.cls (G.step^[G.recT u n] u)) : ℚ) := by exact_mod_cast ha1 _
    have hl0 := G.lam_pos u (G.recT u n)
    have hρn := pow_nonneg hρ0.le n
    have h1 : G.lam u (G.recT u n) ≤ ρ ^ n * amax := by
      calc G.lam u (G.recT u n) ≤ G.lam u (G.recT u n) * (a (gR.cls (G.step^[G.recT u n] u)) : ℚ) :=
            le_mul_of_one_le_right hl0.le ha_n
        _ ≤ ρ ^ n * (a (gR.cls u) : ℚ) := ht
        _ ≤ ρ ^ n * amax := mul_le_mul_of_nonneg_left (by exact_mod_cast ha_le _) hρn
    have h2 : (β.A : ℚ) / β.d ≤ Amax := by
      have hd1 : (1 : ℚ) ≤ β.d := by exact_mod_cast (gR.F2 _ β hβ).1
      have hA : β.A ≤ Amax := by rw [← gR.coefA_of hβ]; exact hA_le _
      calc (β.A : ℚ) / β.d ≤ β.A := div_le_self (by positivity) hd1
        _ ≤ Amax := by exact_mod_cast hA
    rw [hlam]
    have hq0 : (0 : ℚ) ≤ (β.A : ℚ) / β.d := by positivity
    calc G.lam u (G.recT u n) * ((β.A : ℚ) / β.d) ≤ (ρ ^ n * amax) * Amax :=
          mul_le_mul h1 h2 hq0 (by positivity)
      _ = ((amax : ℚ) * Amax / ρ) * ρ ^ (n + 1) := by field_simp; ring
      _ ≤ ((amax : ℚ) * Amax / ρ + 1) * ρ ^ (n + 1) := by
          have := pow_pos hρ0 (n + 1)
          nlinarith

lemma gam_lt_one_of_condC (hT : G.TreeFinite) (gR : FMap (p ^ K * M' ^ G.sigMax))
    (h : G.IsTruncRet G.sigMax gR) (hc : gR.CondC) : G.gam < 1 := by
  classical
  have hS : ∀ u, 1 ≤ u → G.RetLe u G.sigMax := by
    intro u hu
    have h1 : G.sigMax = Nat.find hT := by unfold P2Map.sigMax; rw [dite_eq_left hT]
    rw [h1]; exact Nat.find_spec hT u hu
  have hS1 : 1 ≤ G.sigMax := by
    obtain ⟨s, hs1, hsS, -⟩ := hS 1 le_rfl; omega
  obtain ⟨gR0, h0, hd0⟩ := G.truncRet_exists G.sigMax hS1
  have hbr := G.truncRet_unique G.sigMax gR gR0 h h0
  have hd : ∀ c β, gR.br c = some β → p ≤ β.d := fun c β hβ => hd0 c β (by rw [← hbr]; exact hβ)
  have hn := G.truncRet_noNeutral G.sigMax gR h hd
  obtain ⟨C, ρ, hρ0, hρ1, hdec⟩ := G.trunc_decay G.sigMax gR h hc hn
  -- the upper bound $s_B$ on slopes
  obtain ⟨sB, hsB⟩ : ∃ sB : ℚ, sB = 1 + ∑ s : Fin (p ^ K * M'), ((G.br s).A : ℚ) := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ s : Fin (p ^ K * M'), ((G.br s).A : ℚ) := Finset.sum_nonneg fun _ _ => by positivity
  have hsB1 : 1 ≤ sB := by rw [hsB]; linarith
  have hslope : ∀ s, G.slope s ≤ sB := by
    intro s
    unfold P2Map.slope
    have hd1 : (1 : ℚ) ≤ (G.br s).d := by exact_mod_cast (G.F2 s).1
    calc ((G.br s).A : ℚ) / (G.br s).d ≤ (G.br s).A := div_le_self (by positivity) hd1
      _ ≤ ∑ s' : Fin (p ^ K * M'), ((G.br s').A : ℚ) :=
          Finset.single_le_sum (f := fun s' => ((G.br s').A : ℚ)) (fun _ _ => by positivity)
            (Finset.mem_univ s)
      _ ≤ sB := by rw [hsB]; linarith
  have hlamB : ∀ y m, G.lam y m ≤ sB ^ m := by
    intro y m
    unfold P2Map.lam
    calc ∏ l ∈ Finset.range m, G.slope (G.cls (G.step^[l] y)) ≤ ∏ _l ∈ Finset.range m, sB :=
          Finset.prod_le_prod₀ (fun _ _ => by unfold P2Map.slope; positivity) (fun _ _ => hslope _)
      _ = sB ^ m := by rw [Finset.prod_const, Finset.card_range]
  -- $\tau_i \ge i$
  have hτ : ∀ u, 1 ≤ u → ∀ i, i ≤ G.recT u i := by
    intro u hu i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have := (G.sig_spec _ _ (hS _ (G.iterate_pos u hu (G.recT u i)))).1
      show i + 1 ≤ G.recT u i + G.sig (G.step^[G.recT u i] u)
      omega
  -- $\lambda_{Sn} \le C\rho^ns_B^S$
  have hbound : ∀ n u, 1 ≤ u → G.lam u (G.sigMax * n) ≤ C * ρ ^ n * sB ^ G.sigMax := by
    intro n u hu
    obtain ⟨i, hi⟩ : ∃ i, i = Nat.findGreatest (fun i => G.recT u i ≤ G.sigMax * n) (G.sigMax * n) :=
      ⟨_, rfl⟩
    have h00 : G.recT u 0 = 0 := rfl
    have hiL : G.recT u i ≤ G.sigMax * n := by
      rw [hi]
      exact Nat.findGreatest_spec (m := 0) (P := fun i => G.recT u i ≤ G.sigMax * n) (Nat.zero_le _)
        (by rw [h00]; exact Nat.zero_le _)
    have hiL' : G.sigMax * n < G.recT u (i + 1) := by
      by_contra hne'
      have hne := Nat.le_of_not_lt hne'
      by_cases hi1 : i + 1 ≤ G.sigMax * n
      · exact Nat.findGreatest_is_greatest (P := fun i => G.recT u i ≤ G.sigMax * n) (k := i + 1)
          (by rw [← hi]; omega) hi1 hne
      · have := hτ u hu (i + 1); omega
    have hall : ∀ j < i + 1, G.RetLe (G.step^[G.recT u j] u) G.sigMax :=
      fun j _ => hS _ (G.iterate_pos u hu _)
    have hsp := G.recT_spec u hu G.sigMax (i + 1) hall
    have hni : n ≤ i := by
      have h1 := hsp.2.1
      have h2 : G.sigMax * n < G.sigMax * (i + 1) := by
        rw [Nat.mul_comm G.sigMax (i + 1)]; omega
      have := Nat.lt_of_mul_lt_mul_left h2
      omega
    have hrec : G.recT u (i + 1) = G.recT u i + G.sig (G.step^[G.recT u i] u) := rfl
    have hσ := (G.sig_spec _ G.sigMax (hS _ (G.iterate_pos u hu (G.recT u i)))).2.1
    have hgap : G.sigMax * n - G.recT u i ≤ G.sigMax := by omega
    have hsplit : G.lam u (G.sigMax * n) =
        G.lam u (G.recT u i) * G.lam (G.step^[G.recT u i] u) (G.sigMax * n - G.recT u i) := by
      rw [← G.lam_add]; congr 1; omega
    have hdi := hdec u hu i (fun j _ => hS _ (G.iterate_pos u hu _))
    have hl1 := G.lam_pos u (G.recT u i)
    have hl2 := G.lam_pos (G.step^[G.recT u i] u) (G.sigMax * n - G.recT u i)
    have hCpos : 0 ≤ C := by
      by_contra hneg'
      have hneg := lt_of_not_ge hneg'
      have : C * ρ ^ i < 0 := mul_neg_of_neg_of_pos hneg (pow_pos hρ0 i)
      linarith
    have hB2 : G.lam (G.step^[G.recT u i] u) (G.sigMax * n - G.recT u i) ≤ sB ^ G.sigMax :=
      le_trans (hlamB _ _) (pow_le_pow_right₀ hsB1 hgap)
    have hsS : 0 ≤ sB ^ G.sigMax := pow_nonneg (by linarith) _
    rw [hsplit]
    calc G.lam u (G.recT u i) * G.lam (G.step^[G.recT u i] u) (G.sigMax * n - G.recT u i)
        ≤ (C * ρ ^ i) * sB ^ G.sigMax := mul_le_mul hdi hB2 hl2.le (mul_nonneg hCpos (pow_nonneg hρ0.le i))
      _ ≤ (C * ρ ^ n) * sB ^ G.sigMax := by
          apply mul_le_mul_of_nonneg_right _ hsS
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1.le hni) hCpos
  -- take $n$ large
  have hsS : 0 < sB ^ G.sigMax := pow_pos (by linarith) _
  have hXpos : 0 < (|C| + 1) * sB ^ G.sigMax := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℚ) < 1 / ((|C| + 1) * sB ^ G.sigMax) by positivity)
    hρ1
  refine G.gam_lt_one_iff.mpr ⟨G.sigMax * (n + 1), Nat.mul_pos hS1 (Nat.succ_pos n), ?_⟩
  obtain ⟨x, hx1, -, hx⟩ := (G.lamMax_spec (G.sigMax * (n + 1))).2
  rw [← hx]
  have hb := hbound (n + 1) x hx1
  have hlt1 : ρ ^ n * ((|C| + 1) * sB ^ G.sigMax) < 1 := by
    rw [lt_div_iff₀ hXpos] at hn; exact hn
  have hCρ : C * ρ ≤ |C| + 1 := by
    have e1 : C * ρ ≤ |C| * ρ := mul_le_mul_of_nonneg_right (le_abs_self C) hρ0.le
    have e2 : |C| * ρ ≤ |C| := mul_le_of_le_one_right (abs_nonneg C) hρ1.le
    linarith
  have hρn := pow_nonneg hρ0.le n
  have h1 : C * ρ ^ (n + 1) * sB ^ G.sigMax ≤ ρ ^ n * ((|C| + 1) * sB ^ G.sigMax) := by
    calc C * ρ ^ (n + 1) * sB ^ G.sigMax = ρ ^ n * ((C * ρ) * sB ^ G.sigMax) := by ring
      _ ≤ ρ ^ n * ((|C| + 1) * sB ^ G.sigMax) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCρ hsS.le) hρn
  linarith

lemma condC_of_condB (S0 : ℕ) (gR : FMap (p ^ K * M' ^ S0)) (h : G.IsTruncRet S0 gR) (hb : G.CondB) :
    gR.CondC := by
  apply gR.condB_to_condC
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, fun n j hn hact => ?_⟩
  have key : ∀ j, (∀ i < j, gR.Active (gR.step^[i] n)) → ∃ m, gR.step^[j] n = G.step^[m] n := by
    intro j
    induction j with
    | zero => intro _; exact ⟨0, rfl⟩
    | succ j ih =>
      intro hact'
      obtain ⟨m, hm⟩ := ih (fun i hi => hact' i (by omega))
      obtain ⟨hpos, hcl⟩ := hact' j (by omega)
      have hr : G.RetLe (gR.step^[j] n) S0 := ((h _ hpos).1).mp hcl
      refine ⟨G.sig (gR.step^[j] n) + m, ?_⟩
      rw [Function.iterate_succ_apply', (h _ hpos).2 hr, P2Map.retMap, Function.iterate_add_apply, ← hm]
  obtain ⟨m, hm⟩ := key j hact
  rw [hm]
  exact hC n m hn

end P2Map

end Collatz.Buchi.R3.R5A
