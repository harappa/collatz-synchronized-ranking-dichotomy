import CollatzProof.Buchi.R3.H1.U_U3
import CollatzProof.Buchi.R3.H1.U_U5

/-!
# `R3/H1`, module `U_U6a`

The weight $\psi$ and descent (the potential and the "claim" of the written proof, in the rational version). The definitions
`Emax`, `wt`, `psi`, `PotHyp` are in `Defs.lean`. The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H1.UU6a`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU6a

variable {p K : ℕ} (G : PMap p K)

lemma sig_le_Sbig (c : Fin (p ^ K)) : G.sig c ≤ G.Sbig :=
  Finset.le_sup (f := G.sig) (Finset.mem_univ c)

lemma one_le_Sbig (hall : G.AllSigmaFin) : 1 ≤ G.Sbig :=
  le_trans (G.sig_spec ⟨0, G.pK_pos⟩ (hall _)).1 (sig_le_Sbig G _)

lemma h_le_sup (h : Fin (p ^ K) → ℕ) (c : Fin (p ^ K)) :
    (h c : ℚ) ≤ ((Finset.univ.sup h : ℕ) : ℚ) := by
  exact_mod_cast Finset.le_sup (f := h) (Finset.mem_univ c)

lemma lam_one (n : ℕ) : G.lam n 1 = G.slope (G.cls n) := by
  simp [PMap.lam]

lemma slope_nonneg (s : Fin (p ^ K)) : 0 ≤ G.slope s := by
  unfold PMap.slope; positivity

/-- The weight shifted by one step: $w_L(g(n))\,A_s/d_s = r\,w_{L+1}(n)$. -/
lemma wt_shift (h : Fin (p ^ K) → ℕ) (r : ℚ) (hr : r ≠ 0) (n L : ℕ) :
    G.wt h r (G.step n) L * G.slope (G.cls n) = r * G.wt h r n (L + 1) := by
  unfold PMap.wt
  have e1 : G.lam n (L + 1) = G.slope (G.cls n) * G.lam (G.step n) L := by
    rw [show L + 1 = 1 + L by omega, G.lam_add n 1 L, lam_one]
    rfl
  have e2 : G.step^[L + 1] n = G.step^[L] (G.step n) := Function.iterate_succ_apply _ _ _
  rw [e1, e2, pow_succ]
  have hrL : r ^ L ≠ 0 := pow_ne_zero _ hr
  field_simp

/-- Decay of the weight at record times: $\lambda_{\tau_l}(n)h(n_{\tau_l}) \le q_0^l h(n)$. -/
lemma lam_recT_le (h : Fin (p ^ K) → ℕ) (r q0 : ℚ) (j : ℕ) (H : G.PotHyp h r q0 j) (n : ℕ) (hn : 1 ≤ n) :
    ∀ l, G.lam n (G.recT n l) * (h (G.cls (G.step^[G.recT n l] n)) : ℚ) ≤ q0 ^ l * (h (G.cls n) : ℚ) := by
  intro l
  induction l with
  | zero => simp [PMap.recT, G.lam_zero]
  | succ l ih =>
    set v := G.step^[G.recT n l] n with hv
    have hv1 : 1 ≤ v := G.iterate_pos n _ hn
    have hsucc : G.recT n (l + 1) = G.recT n l + G.sig (G.cls v) := rfl
    have hmap := G.recT_succ_map H.hall n hn l
    rw [← hv] at hmap
    rw [hmap, hsucc, G.lam_add, ← hv]
    have he := H.edge v hv1
    have hl0 : 0 < G.lam n (G.recT n l) := G.lam_pos n _
    calc G.lam n (G.recT n l) * G.lam v (G.sig (G.cls v)) * (h (G.cls (G.retMap v)) : ℚ)
        = G.lam n (G.recT n l) * (G.lam v (G.sig (G.cls v)) * (h (G.cls (G.retMap v)) : ℚ)) := by ring
      _ ≤ G.lam n (G.recT n l) * (q0 * (h (G.cls v) : ℚ)) := by gcongr
      _ = q0 * (G.lam n (G.recT n l) * (h (G.cls v) : ℚ)) := by ring
      _ ≤ q0 * (q0 ^ l * (h (G.cls n) : ℚ)) := by gcongr; exact H.q0nn
      _ = q0 ^ (l + 1) * (h (G.cls n) : ℚ) := by ring

/-- $\lambda_k(u) \le E^{\times}$ ($k \le \sigma(u)$). -/
lemma lam_le_Emax (hall : G.AllSigmaFin) (u : ℕ) (hu : 1 ≤ u) (k : ℕ) (hk : k ≤ G.sig (G.cls u)) :
    G.lam u k ≤ G.Emax := by
  obtain ⟨-, -, -, hlam⟩ := G.sig_point hall u hu
  rw [hlam k hk]
  unfold PMap.Emax
  refine Finset.le_sup'_of_le _ (Finset.mem_univ (G.cls u)) ?_
  exact Finset.le_sup' (fun L => G.lam (G.rep (G.cls u)) L) (Finset.mem_range.mpr (by omega))

/-- The estimate of the weight on the overflowing interval: if $\tau_j(n) < L \le \tau_{j+1}(n)$, then $w_L(n) \le h(n)$. -/
lemma wt_overflow (h : Fin (p ^ K) → ℕ) (r q0 : ℚ) (j : ℕ) (H : G.PotHyp h r q0 j) (n : ℕ) (hn : 1 ≤ n)
    (L : ℕ) (hL1 : G.recT n j < L) (hL2 : L ≤ G.recT n (j + 1)) :
    G.wt h r n L ≤ (h (G.cls n) : ℚ) := by
  set τ := G.recT n j with hτ
  set u := G.step^[τ] n with hu
  have hu1 : 1 ≤ u := G.iterate_pos n _ hn
  have hsucc : G.recT n (j + 1) = τ + G.sig (G.cls u) := rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hL1
  have hk : k + 1 ≤ G.sig (G.cls u) := by omega
  -- Decomposition of λ
  have hlam : G.lam n (τ + k + 1) = G.lam n τ * G.lam u (k + 1) := by
    rw [add_assoc, G.lam_add]
  have hE := lam_le_Emax G H.hall u hu1 (k + 1) hk
  have hlu0 : 0 < G.lam u (k + 1) := G.lam_pos u _
  have hEnn : 0 ≤ G.Emax := le_trans hlu0.le hE
  have hrec := lam_recT_le G h r q0 j H n hn j
  rw [← hτ, ← hu] at hrec
  have hhu : (1 : ℚ) ≤ (h (G.cls u) : ℚ) := by exact_mod_cast H.h1 _
  have hlt0 : 0 < G.lam n τ := G.lam_pos n _
  have hlτ : G.lam n τ ≤ q0 ^ j * (h (G.cls n) : ℚ) := by
    calc G.lam n τ = G.lam n τ * 1 := by ring
      _ ≤ G.lam n τ * (h (G.cls u) : ℚ) := by gcongr
      _ ≤ _ := hrec
  have hq0j : 0 ≤ q0 ^ j * (h (G.cls n) : ℚ) := le_trans hlt0.le hlτ
  set Hm : ℚ := ((Finset.univ.sup h : ℕ) : ℚ) with hHm
  have hHle : (h (G.cls (G.step^[τ + k + 1] n)) : ℚ) ≤ Hm := h_le_sup h _
  have hnum : G.lam n (τ + k + 1) * (h (G.cls (G.step^[τ + k + 1] n)) : ℚ) ≤
      (h (G.cls n) : ℚ) * (q0 ^ j * G.Emax * Hm) := by
    rw [hlam]
    calc G.lam n τ * G.lam u (k + 1) * (h (G.cls (G.step^[τ + k + 1] n)) : ℚ)
        ≤ (q0 ^ j * (h (G.cls n) : ℚ)) * G.Emax * Hm := by
          gcongr
      _ = (h (G.cls n) : ℚ) * (q0 ^ j * G.Emax * Hm) := by ring
  -- Powers of r
  have hr0 := H.r0
  have hr1 := H.r1
  have hLle : τ + k + 1 ≤ (j + 1) * G.Sbig := by
    have := G.recT_le H.hall n (j + 1)
    omega
  have hpow : r ^ ((j + 1) * G.Sbig) ≤ r ^ (τ + k + 1) := pow_le_pow_of_le_one hr0.le hr1.le hLle
  have hpos : 0 < r ^ ((j + 1) * G.Sbig) := pow_pos hr0 _
  have hhn0 : (0 : ℚ) ≤ (h (G.cls n) : ℚ) := by positivity
  have hX : 0 ≤ (h (G.cls n) : ℚ) * (q0 ^ j * G.Emax * Hm) := by
    have : 0 ≤ Hm := by rw [hHm]; positivity
    have := mul_nonneg (mul_nonneg (pow_nonneg H.q0nn j) hEnn) this
    exact mul_nonneg hhn0 this
  unfold PMap.wt
  calc G.lam n (τ + k + 1) * (h (G.cls (G.step^[τ + k + 1] n)) : ℚ) / r ^ (τ + k + 1)
      ≤ (h (G.cls n) : ℚ) * (q0 ^ j * G.Emax * Hm) / r ^ (τ + k + 1) := by gcongr
    _ ≤ (h (G.cls n) : ℚ) * (q0 ^ j * G.Emax * Hm) / r ^ ((j + 1) * G.Sbig) :=
        div_le_div_of_nonneg_left hX hpos hpow
    _ ≤ (h (G.cls n) : ℚ) * r ^ ((j + 1) * G.Sbig) / r ^ ((j + 1) * G.Sbig) := by
        gcongr; exact H.overflow
    _ = (h (G.cls n) : ℚ) := by field_simp

lemma wt_le_psi (h : Fin (p ^ K) → ℕ) (r : ℚ) (j n L : ℕ) (hL : L ≤ G.recT n j) :
    G.wt h r n L ≤ G.psi h r j n := by
  unfold PMap.psi
  exact Finset.le_sup' (G.wt h r n) (Finset.mem_range.mpr (by omega))

end UU6a

namespace PMap

variable {p K : ℕ} (G : PMap p K)

/-- From (c$_R$) to a potential: apply `potential` (`SyncDicho`) to $g_R$. -/
lemma edge_of_condC (hall : G.AllSigmaFin) (gR : FMap (p ^ K)) (hR : G.IsReturnMap gR) (hc : gR.CondC) :
    ∃ h : Fin (p ^ K) → ℕ, (∀ c, 1 ≤ h c) ∧ ∃ q0 : ℚ, 0 ≤ q0 ∧ q0 < 1 ∧
      ∀ u, 1 ≤ u → G.lam u (G.sig (G.cls u)) * (h (G.cls (G.retMap u)) : ℚ) ≤ q0 * (h (G.cls u) : ℚ) := by
  obtain ⟨g', hR', -, hnn'⟩ := lemma2 p K G hall
  have hbr := return_unique p K G g' gR hR' hR
  have hgg : g' = gR := by
    cases g'; cases gR
    simp only at hbr
    subst hbr
    rfl
  subst hgg
  obtain ⟨a, ha1, hedge⟩ := g'.potential hc hnn'
  set D : ℕ := ∑ c, g'.coefD c * a c with hDdef
  have hD : ∀ c, g'.coefD c * a c ≤ D := fun c =>
    Finset.single_le_sum (f := fun c => g'.coefD c * a c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  have hcoefD : ∀ c, 1 ≤ g'.coefD c := by
    intro c
    cases hb : g'.br c with
    | none => simp [FMap.coefD, hb]
    | some β => rw [g'.coefD_of hb]; exact (g'.F2 c β hb).1
  have hD1 : 1 ≤ D := by
    have := hD ⟨0, G.pK_pos⟩
    have h1 := hcoefD ⟨0, G.pK_pos⟩
    have h2 := ha1 ⟨0, G.pK_pos⟩
    nlinarith
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD1
  have hDq1 : (1 : ℚ) ≤ D := by exact_mod_cast hD1
  refine ⟨a, ha1, 1 - 1 / (D : ℚ), ?_, ?_, ?_⟩
  · rw [sub_nonneg]; exact div_le_one_of_le₀ hDq1 hDq.le
  · have : 0 < 1 / (D : ℚ) := by positivity
    linarith
  · intro u hu
    have hclsE : ∀ x, g'.cls x = G.cls x := fun x => Fin.ext rfl
    obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp (hR'.1 (G.cls u))
    have hslope := G.return_slope hall g' hR' u hu β hβ
    have hstep := hR'.2 u hu
    have hact : g'.Active u := ⟨hu, by rw [hclsE]; exact hR'.1 _⟩
    have hactt : g'.ActiveClass (g'.cls (g'.step u)) := hR'.1 _
    have he := g'.edge_of_step u hact hactt
    rw [hclsE, hclsE, hstep] at he
    have hlt := hedge _ _ β hβ he
    have hd1 : 1 ≤ β.d := (g'.F2 _ β hβ).1
    have hdq : (0 : ℚ) < β.d := by exact_mod_cast hd1
    have hDc : β.d * a (G.cls u) ≤ D := by
      have := hD (G.cls u); rwa [g'.coefD_of hβ] at this
    rw [← hslope]
    have hlt' : (β.A : ℚ) * (a (G.cls (G.retMap u)) : ℚ) + 1 ≤ (β.d : ℚ) * (a (G.cls u) : ℚ) := by
      have : β.A * a (G.cls (G.retMap u)) + 1 ≤ β.d * a (G.cls u) := hlt
      exact_mod_cast this
    have hDc' : (β.d : ℚ) * (a (G.cls u) : ℚ) ≤ D := by exact_mod_cast hDc
    set x : ℚ := (a (G.cls (G.retMap u)) : ℚ)
    set y : ℚ := (a (G.cls u) : ℚ)
    have hy0 : (0 : ℚ) ≤ y := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hdq]
    have : y * β.d / D ≤ 1 := by rw [div_le_one hDq]; linarith
    have e : (1 - 1 / (D : ℚ)) * y * β.d = y * β.d - y * β.d / D := by ring
    rw [e]
    linarith

/-- The choice of $r$ and $j$: $r = 1 - (1 - q_0)/(2S)$, and $j$ odd and large enough. -/
lemma exists_params (hall : G.AllSigmaFin) (h : Fin (p ^ K) → ℕ) (h1 : ∀ c, 1 ≤ h c) (q0 : ℚ)
    (hq0 : 0 ≤ q0) (hq1 : q0 < 1)
    (hedge : ∀ u, 1 ≤ u → G.lam u (G.sig (G.cls u)) * (h (G.cls (G.retMap u)) : ℚ) ≤ q0 * (h (G.cls u) : ℚ)) :
    ∃ r : ℚ, ∃ j : ℕ, G.PotHyp h r q0 j := by
  set S := G.Sbig with hSdef
  have hS : 1 ≤ S := UU6a.one_le_Sbig G hall
  have hSq : (1 : ℚ) ≤ S := by exact_mod_cast hS
  set x : ℚ := (1 - q0) / (2 * S) with hx
  have hx0 : 0 < x := by rw [hx]; apply div_pos <;> linarith
  have hxS : (S : ℚ) * x = (1 - q0) / 2 := by rw [hx]; field_simp
  have hx1 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ (by linarith)]; nlinarith
  set r : ℚ := 1 - x with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  set ρ : ℚ := r ^ S with hρ
  have hρge : (1 + q0) / 2 ≤ ρ := by
    have := one_add_mul_le_pow (a := -x) (by linarith) S
    rw [hρ, hr, sub_eq_add_neg]
    have e : (1 : ℚ) + (S : ℚ) * -x = (1 + q0) / 2 := by
      rw [mul_neg, hxS]; ring
    linarith
  have hρq : q0 < ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  set C : ℚ := G.Emax * ((Finset.univ.sup h : ℕ) : ℚ) with hC
  have hpowρ : ∀ j : ℕ, r ^ ((j + 1) * S) = ρ ^ (j + 1) := by
    intro j; rw [hρ, ← pow_mul, mul_comm]
  have hassoc : ∀ j : ℕ, q0 ^ j * G.Emax * ((Finset.univ.sup h : ℕ) : ℚ) = q0 ^ j * C := by
    intro j; rw [hC]; ring
  rcases le_or_gt C 0 with hC0 | hC0
  · refine ⟨r, 1, ⟨hall, h1, hr0, hr1, hq0, hedge, ?_, le_rfl⟩⟩
    rw [hassoc, hpowρ]
    have : q0 ^ 1 * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hC0
    have : 0 < ρ ^ (1 + 1) := by positivity
    linarith
  · have hratio1 : q0 / ρ < 1 := by rw [div_lt_one hρ0]; exact hρq
    have hratio0 : 0 ≤ q0 / ρ := by positivity
    obtain ⟨j0, hj0⟩ := exists_pow_lt_of_lt_one (div_pos hρ0 hC0) hratio1
    refine ⟨r, j0 + 1, ⟨hall, h1, hr0, hr1, hq0, hedge, ?_, by omega⟩⟩
    rw [hassoc, hpowρ]
    have hq : q0 = (q0 / ρ) * ρ := by field_simp
    have hle : (q0 / ρ) ^ (j0 + 1) ≤ (q0 / ρ) ^ j0 :=
      pow_le_pow_of_le_one hratio0 hratio1.le (by omega)
    calc q0 ^ (j0 + 1) * C = (q0 / ρ) ^ (j0 + 1) * C * ρ ^ (j0 + 1) := by
          conv_lhs => rw [hq]
          rw [mul_pow]; ring
      _ ≤ (q0 / ρ) ^ j0 * C * ρ ^ (j0 + 1) := by gcongr
      _ ≤ (ρ / C) * C * ρ ^ (j0 + 1) := by gcongr
      _ = ρ ^ (j0 + 1 + 1) := by field_simp; ring

set_option linter.unusedVariables false in
lemma psi_ge (h : Fin (p ^ K) → ℕ) (r q0 : ℚ) (j : ℕ) (H : G.PotHyp h r q0 j) (n : ℕ) :
    (h (G.cls n) : ℚ) ≤ G.psi h r j n := by
  have := UU6a.wt_le_psi G h r j n 0 (Nat.zero_le _)
  unfold wt at this
  simpa [G.lam_zero] using this

/-- The "claim" of the written proof: $\psi(g(n))\,A_s/d_s \le r\,\psi(n)$. -/
lemma psi_desc (h : Fin (p ^ K) → ℕ) (r q0 : ℚ) (j : ℕ) (H : G.PotHyp h r q0 j) (n : ℕ) (hn : 1 ≤ n) :
    G.psi h r j (G.step n) * G.slope (G.cls n) ≤ r * G.psi h r j n := by
  obtain ⟨L, hLmem, hLeq⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := G.recT (G.step n) j))
    (G.wt h r (G.step n))
  have hL : L ≤ G.recT (G.step n) j := by
    have := Finset.mem_range.mp hLmem; omega
  have hpsi : G.psi h r j (G.step n) = G.wt h r (G.step n) L := hLeq
  rw [hpsi, UU6a.wt_shift G h r H.r0.ne' n L]
  apply mul_le_mul_of_nonneg_left _ H.r0.le
  -- w_{L+1}(n) ≤ ψ(n)
  rcases le_or_gt 0 (G.iota (G.cls n)) with hι | hι
  · have := G.recT_step_nonneg H.hall n hn hι j H.j1
    exact UU6a.wt_le_psi G h r j n (L + 1) (by omega)
  · have heq := G.recT_step_neg H.hall n hn hι j
    by_cases hin : L + 1 ≤ G.recT n j
    · exact UU6a.wt_le_psi G h r j n (L + 1) hin
    · have hov := UU6a.wt_overflow G h r q0 j H n hn (L + 1) (by omega) (by omega)
      exact le_trans hov (G.psi_ge h r q0 j H n)

end PMap

end Collatz.Buchi.R3.H1
