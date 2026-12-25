/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_A3b`.
Written proof: `LexMax.aff_lb3`.
* `lexmax_inAff`: $\alpha_r = 3^{a_{j^*}(r)}/2^{j^*(r)}$, $\beta_r = T^{j^*(r)}(r) - \alpha_rr$, $\tau_r = j^*(r)$. By `T_iter_lift`,
  $\alpha_rz + \beta_r = T^{j^*(z)}(z)$ for every $z$ in the class (including 0), and by `jstar_mod`, $\tau_r = j^*(z)$.
* Lower side: the set over which the infimum is taken is nonempty for $N \ge 163 = \mathrm{lexBound}(1)$ (LEXMAX with $m = 1$). For each $R$,
  the explicit form of `LexMax.aff_lb2` (`aff_lb2_explicit_pos`, `aff_lb2_explicit`) and monotonicity of the right-hand side in $N$. Finally
  the comparison with $N^{-1.0073-\varepsilon}$ (`Real.log_le_rpow_div`).
* Upper side: the same assembly as `lexmax_cor_num` ($m(N) := \max\{m \mid \mathrm{lexBound}\,m \le N\}$, $\mathrm{mgf}(1/2)^{m+1}$).
  The `cStarAffPos` versions are `cStarAffPos_le` and `le_cStarAffPos` (proved here).
-/
import CollatzProof.Buchi.R3.LexMax.U_A3a
import CollatzProof.Buchi.R3.LexMax.U_L4
import CollatzProof.Buchi.R3.LexMax.U_L1

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax.UA3b

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## The linear potential of LEXMAX -/

/-- The coefficient $\alpha_r = 3^{a_{j^*}(r)}/2^{j^*(r)}$. -/
noncomputable def lmα (m r : ℕ) : ℝ := (3 : ℝ) ^ oddCnt r (jstar r m) / (2 : ℝ) ^ jstar r m

/-- The constant term $\beta_r = T^{j^*(r)}(r) - \alpha_r r$. -/
noncomputable def lmβ (m r : ℕ) : ℝ := ((Collatz.Buchi.T^[jstar r m] r : ℕ) : ℝ) - lmα m r * r

/-- For every $z$ in the class, $\Phi(z) = T^{j^*(z)}(z)$. -/
theorem lm_phi (m z : ℕ) :
    lmα m (z % 2 ^ m) * z + lmβ m (z % 2 ^ m) = ((Collatz.Buchi.T^[jstar z m] z : ℕ) : ℝ) := by
  set r := z % 2 ^ m with hr
  set q := z / 2 ^ m with hq
  have hj : jstar z m = jstar r m := jstar_mod z m
  set j := jstar r m with hjdef
  have hjm : j ≤ m := jstar_le r m
  have hlift := T_iter_lift m r q j hjm
  have hzq : r + 2 ^ m * q = z := Nat.mod_add_div z (2 ^ m)
  rw [hzq] at hlift
  rw [hj, hlift]
  have hz : (z : ℝ) = (r : ℝ) + (2 : ℝ) ^ m * (q : ℝ) := by exact_mod_cast hzq.symm
  have h2m : (2 : ℝ) ^ m = (2 : ℝ) ^ j * (2 : ℝ) ^ (m - j) := by
    rw [← pow_add]; congr 1; omega
  unfold lmβ lmα
  rw [← hjdef, hz, h2m]
  push_cast
  have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp
  ring

/-! ## The set of the infimum and the bridge for `cStarAffPos` -/

/-- The set of `cStarAffPos` is bounded below (by 0). -/
theorem bdd_pos (k N : ℕ) :
    BddBelow {d : ℝ | ∃ R : ℕ → ℕ → Prop, OClass k N R ∧ InAffPos R ∧ ldens (EPrec R) = d} := by
  refine ⟨0, ?_⟩
  rintro d ⟨R, -, -, rfl⟩
  exact ldens_nonneg _

theorem cStarAffPos_le (k N : ℕ) (R : ℕ → ℕ → Prop) (hR : OClass k N R) (hA : InAffPos R) (c : ℝ)
    (h : UDLeR (EPrec R) c) : cStarAffPos k N ≤ c :=
  (csInf_le (bdd_pos k N) ⟨R, hR, hA, rfl⟩).trans (ldens_le _ _ h)

theorem le_cStarAffPos (k N : ℕ) (hne : ∃ R, OClass k N R ∧ InAffPos R) (c : ℝ)
    (h : ∀ R, OClass k N R → InAffPos R → c ≤ ldens (EPrec R)) : c ≤ cStarAffPos k N := by
  obtain ⟨R0, h0, h0'⟩ := hne
  refine le_csInf ⟨_, R0, h0, h0', rfl⟩ ?_
  rintro d ⟨R, hR, hA, rfl⟩
  exact h R hR hA

end Collatz.Buchi.R3.LexMax.UA3b

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

theorem lexmax_inAff : lexmax_inAff_stmt := by
  intro m
  refine ⟨m, UA3b.lmα m, UA3b.lmβ m, fun r => jstar r m, fun r _ => by unfold UA3b.lmα; positivity, ?_⟩
  intro y x
  unfold lexRel key AffRel
  dsimp only
  rw [UA3b.lm_phi m y, UA3b.lm_phi m x, ← jstar_mod y m, ← jstar_mod x m]
  simp only [Nat.cast_lt, Nat.cast_inj]

end Collatz.Buchi.R3.LexMax

namespace Collatz.Buchi.R3.LexMax.UA3b

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## Upper side: the same assembly as `lexmax_cor_num` -/

theorem lt_lexBound (k : ℕ) : k < lexBound k := by
  unfold lexBound
  have h1 : k < 3 ^ (k + 1) := (Nat.lt_pow_self (by norm_num)).trans
    (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h2 : 1 ≤ (Nat.choose (k + 2) 2) ^ 2 := Nat.one_le_pow _ _ (Nat.choose_pos (by omega))
  have h3 : 3 ^ (k + 1) + 2 ^ k + 7 ≤ (Nat.choose (k + 2) 2) ^ 2 * (3 ^ (k + 1) + 2 ^ k + 7) :=
    Nat.le_mul_of_pos_left _ h2
  have h4 : k < (Nat.choose (k + 2) 2) ^ 2 * (3 ^ (k + 1) + 2 ^ k + 7) :=
    lt_of_lt_of_le (lt_of_lt_of_le h1 ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) h3
  exact lt_of_lt_of_le h4 (Nat.le_add_left _ _)

theorem lexBound_one : lexBound 1 = 163 := by decide

theorem mgf_pos (l : ℝ) : 0 < mgf l := by
  unfold mgf
  positivity

theorem mgf_pow_eq (l : ℝ) (n : ℕ) :
    mgf l ^ n = ((4 : ℝ) ^ n) ^ Real.logb 4 (mgf l) := by
  have h4 : (4 : ℝ) ^ Real.logb 4 (mgf l) = mgf l :=
    Real.rpow_logb (by norm_num) (by norm_num) (mgf_pos l)
  rw [← Real.rpow_natCast (4 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), h4, Real.rpow_natCast]

/-- The assembly of the upper side: if `c N` is at most $\mathrm{mgf}(1/2)^{m+1}$ for each window of LEXMAX, then $c(N) \le N^{-1/40+\varepsilon}$. -/
theorem upper_assembly (c : ℕ → ℝ)
    (hc : ∀ N m : ℕ, 1 ≤ m → lexBound m ≤ N → c N ≤ mgf (1 / 2) ^ (m + 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → c N ≤ (N : ℝ) ^ (-(1 / 40 : ℝ) + ε) := by
  intro ε hε
  obtain ⟨C, hC⟩ := lexBound_growth
  set L := Real.logb 4 (mgf (1 / 2)) with hL
  have hL0 : L < -(1 / 40) := mgf_half_logb
  set Cr : ℝ := (C : ℝ) + 1 with hCr
  have hCr0 : 0 < Cr := by positivity
  refine ⟨max (lexBound 1) ⌈Cr ^ (-L / ε)⌉₊, fun N hN => ?_⟩
  have hN1 : lexBound 1 ≤ N := le_of_max_le_left hN
  have hN2 : ⌈Cr ^ (-L / ε)⌉₊ ≤ N := le_of_max_le_right hN
  have hNge1 : 1 ≤ N := by rw [lexBound_one] at hN1; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNge1
  set m := Nat.findGreatest (fun k => lexBound k ≤ N) N with hmdef
  have hm1 : 1 ≤ m := Nat.le_findGreatest hNge1 hN1
  have hmN : lexBound m ≤ N := Nat.findGreatest_spec (P := fun k => lexBound k ≤ N) hNge1 hN1
  have hNlt : N < lexBound (m + 1) := by
    by_contra hcon
    replace hcon := Nat.le_of_not_lt hcon
    have hle : m + 1 ≤ N := le_trans (lt_lexBound (m + 1)).le hcon
    exact Nat.findGreatest_is_greatest (P := fun k => lexBound k ≤ N) (Nat.lt_succ_self m) hle hcon
  have hcs : c N ≤ mgf (1 / 2) ^ (m + 1) := hc N m hm1 hmN
  have hNr : (N : ℝ) ≤ Cr * (4 : ℝ) ^ (m + 1) := by
    have h1 : N ≤ C * 4 ^ (m + 1) := (hNlt.le).trans (hC (m + 1))
    have h2 : (N : ℝ) ≤ (C : ℝ) * (4 : ℝ) ^ (m + 1) := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by positivity
    nlinarith
  have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by positivity
  have hNL : Cr ^ L * mgf (1 / 2) ^ (m + 1) ≤ (N : ℝ) ^ L := by
    rw [mgf_pow_eq (1 / 2) (m + 1), ← Real.mul_rpow hCr0.le h4pos]
    exact Real.rpow_le_rpow_of_nonpos hNpos hNr (by linarith)
  have hNe : Cr ^ (-L) ≤ (N : ℝ) ^ ε := by
    have hc' : Cr ^ (-L / ε) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN2)
    have := Real.rpow_le_rpow (Real.rpow_nonneg hCr0.le _) hc' hε.le
    rwa [← Real.rpow_mul hCr0.le, div_mul_cancel₀ _ hε.ne'] at this
  have hprod : Cr ^ L * Cr ^ (-L) = 1 := by
    rw [← Real.rpow_add hCr0, add_neg_cancel, Real.rpow_zero]
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge1
  calc c N ≤ mgf (1 / 2) ^ (m + 1) := hcs
    _ = (Cr ^ L * mgf (1 / 2) ^ (m + 1)) * Cr ^ (-L) := by
        rw [mul_comm (Cr ^ L), mul_assoc, hprod, mul_one]
    _ ≤ (N : ℝ) ^ L * (N : ℝ) ^ ε :=
        mul_le_mul hNL hNe (Real.rpow_nonneg hCr0.le _) (Real.rpow_nonneg hNpos.le _)
    _ = (N : ℝ) ^ (L + ε) := (Real.rpow_add hNpos _ _).symm
    _ ≤ (N : ℝ) ^ (-(1 / 40 : ℝ) + ε) := Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)

/-! ## Lower side: the right-hand side of the explicit form and $N^{-1.0073-\varepsilon}$ -/

/-- The right-hand side of the explicit form of `LexMax.aff_lb2`, $f(x) = (x+2)^{-1.0073}/(37(7.7\log(x+2)+17.4)^2)$. -/
noncomputable def fexp (x : ℝ) : ℝ :=
  (x + 2) ^ (-(10073 / 10000 : ℝ)) / (37 * (77 / 10 * Real.log (x + 2) + 87 / 5) ^ 2)

/-- $f$ is nonincreasing on $[0, \infty)$. -/
theorem fexp_anti (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : fexp y ≤ fexp x := by
  unfold fexp
  have hx2 : 0 < x + 2 := by linarith
  have hlx : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
  have hl : Real.log (x + 2) ≤ Real.log (y + 2) := Real.log_le_log hx2 (by linarith)
  apply div_le_div₀ (Real.rpow_nonneg hx2.le _)
    (Real.rpow_le_rpow_of_nonpos hx2 (by linarith) (by norm_num)) (by positivity)
  have h1 : 77 / 10 * Real.log (x + 2) + 87 / 5 ≤ 77 / 10 * Real.log (y + 2) + 87 / 5 := by linarith
  have h2 : (0 : ℝ) ≤ 77 / 10 * Real.log (x + 2) + 87 / 5 := by positivity
  have := pow_le_pow_left₀ h2 h1 2
  linarith

/-- Comparison of exponents: if $0 < \varepsilon \le 1$, then $N^{-1.0073-\varepsilon} \le f(N)$ for large $N$. -/
theorem lower_asymp (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ (-(10073 / 10000 : ℝ) - ε) ≤ fexp N := by
  set δ : ℝ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by linarith
  set K : ℝ := 77 / 10 * (2 / δ) + 87 / 5 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨max 2 ⌈(13 * K) ^ (1 / δ)⌉₊, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_of_max_le_left hN
  have hN3 : ⌈(13 * K) ^ (1 / δ)⌉₊ ≤ N := le_of_max_le_right hN
  set x : ℝ := (N : ℝ) with hxdef
  have hx2 : (2 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hN2
  have hx0 : 0 < x := by linarith
  set u : ℝ := x ^ δ with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow (by linarith) hδ0.le
  -- $u \ge 13K$
  have hu13 : 13 * K ≤ u := by
    have hc : (13 * K) ^ (1 / δ) ≤ x := (Nat.le_ceil _).trans (by rw [hxdef]; exact_mod_cast hN3)
    have := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hc hδ0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ0.ne', Real.rpow_one] at this
  -- $\log(x+2) \le 2u/\delta$
  have hlog : Real.log (x + 2) ≤ 2 / δ * u := by
    have h1 := Real.log_le_rpow_div (x := x + 2) (by linarith) hδ0
    have h2 : (x + 2) ^ δ ≤ (2 * x) ^ δ := Real.rpow_le_rpow (by linarith) (by linarith) hδ0.le
    have h3 : (2 * x) ^ δ = (2 : ℝ) ^ δ * u := Real.mul_rpow (by norm_num) hx0.le
    have h4 : (2 : ℝ) ^ δ ≤ 2 := by
      calc (2 : ℝ) ^ δ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
        _ = 2 := Real.rpow_one 2
    have h5 : (x + 2) ^ δ ≤ 2 * u := by
      rw [h3] at h2; nlinarith
    calc Real.log (x + 2) ≤ (x + 2) ^ δ / δ := h1
      _ ≤ (2 * u) / δ := div_le_div_of_nonneg_right h5 hδ0.le
      _ = 2 / δ * u := by ring
  set D : ℝ := 77 / 10 * Real.log (x + 2) + 87 / 5 with hD
  have hlog0 : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
  have hD0 : 0 < D := by positivity
  have hDK : D ≤ K * u := by
    rw [hD, hK]
    have : (87 / 5 : ℝ) ≤ 87 / 5 * u := by nlinarith
    nlinarith
  -- $(x+2)^a \le 4x^a$
  set a : ℝ := 10073 / 10000 with ha
  have hxa : (x + 2) ^ a ≤ 4 * x ^ a := by
    have h1 : (x + 2) ^ a ≤ (2 * x) ^ a := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h2 : (2 * x) ^ a = (2 : ℝ) ^ a * x ^ a := Real.mul_rpow (by norm_num) hx0.le
    have h3 : (2 : ℝ) ^ a ≤ 4 := by
      calc (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have h4 : 0 ≤ x ^ a := Real.rpow_nonneg hx0.le _
    rw [h2] at h1; nlinarith
  -- The left-hand side $= 1/(x^a u^4)$, the right-hand side $= 1/((x+2)^a\cdot 37D^2)$
  have hL : x ^ (-a - ε) = 1 / (x ^ a * u ^ 4) := by
    have h1 : x ^ ε = u ^ 4 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; rw [hδ]; push_cast; ring
    rw [show -a - ε = -(a + ε) by ring, Real.rpow_neg hx0.le, Real.rpow_add hx0, h1, one_div]
  have hR : fexp x = 1 / ((x + 2) ^ a * (37 * D ^ 2)) := by
    unfold fexp
    rw [← hD, Real.rpow_neg (by linarith), ← ha]
    field_simp
  rw [hL, hR]
  have hxa0 : 0 < (x + 2) ^ a := Real.rpow_pos_of_pos (by linarith) _
  apply one_div_le_one_div_of_le (by positivity)
  -- $(x+2)^a\cdot 37D^2 \le 148K^2u^2x^a \le x^au^4$
  have hxa' : 0 ≤ x ^ a := Real.rpow_nonneg hx0.le _
  have hD2 : D ^ 2 ≤ (K * u) ^ 2 := pow_le_pow_left₀ hD0.le hDK 2
  have hu2 : 148 * K ^ 2 ≤ u ^ 2 := by nlinarith
  calc (x + 2) ^ a * (37 * D ^ 2) ≤ (4 * x ^ a) * (37 * (K * u) ^ 2) := by
        apply mul_le_mul hxa (by nlinarith) (by positivity) (by positivity)
    _ = x ^ a * u ^ 2 * (148 * K ^ 2) := by ring
    _ ≤ x ^ a * u ^ 2 * u ^ 2 := by
        apply mul_le_mul_of_nonneg_left hu2 (by positivity)
    _ = x ^ a * u ^ 4 := by ring

/-- The assembly of the lower side: if `c N` is at least $f(N)$ (for $N \ge 163$), then $N^{-1.0073-\varepsilon} \le c(N)$. -/
theorem lower_assembly (c : ℕ → ℝ) (hc : ∀ N : ℕ, 163 ≤ N → fexp N ≤ c N) :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ (-(10073 / 10000 : ℝ) - ε) ≤ c N := by
  intro ε hε
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  obtain ⟨N0, hN0⟩ := lower_asymp ε' hε'0 (min_le_right _ _)
  refine ⟨max N0 163, fun N hN => ?_⟩
  have hNa : N0 ≤ N := le_of_max_le_left hN
  have hNb : 163 ≤ N := le_of_max_le_right hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  calc (N : ℝ) ^ (-(10073 / 10000 : ℝ) - ε) ≤ (N : ℝ) ^ (-(10073 / 10000 : ℝ) - ε') :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left ε 1])
    _ ≤ fexp N := hN0 N hNa
    _ ≤ c N := hc N hNb

/-- `p = 0` of `PadRecognizedBy`. -/
theorem rel_of_pad {σ : Type} (R : ℕ → ℕ → Prop) (M : DFA (ℕ × ℕ) σ) (h : PadRecognizedBy 2 R M) :
    RelRecognizedBy 2 R M := by
  intro y x
  simpa using h y x 0

/-- LEXMAX with $m = 1$ belongs to `OClass 2 N` for $N \ge 163$. -/
theorem lex1_inO (N : ℕ) (hN : 163 ≤ N) : OClass 2 N (lexRel 1) :=
  OClass_mono 2 (lexBound 1) N _ (by rw [lexBound_one]; exact hN) (lexmax_inO 1 le_rfl)

/-- Each window of LEXMAX gives the upper-side condition for `OClass ∧ InAff`. -/
theorem lex_upper (N m : ℕ) (hm : 1 ≤ m) (hmN : lexBound m ≤ N) :
    OClass 2 N (lexRel m) ∧ InAff (lexRel m) ∧ UDLeR (EPrec (lexRel m)) (mgf (1 / 2) ^ (m + 1)) :=
  ⟨OClass_mono 2 (lexBound m) N _ hmN (lexmax_inO m hm), lexmax_inAff m,
    lexmax_density m hm (1 / 2) (by norm_num)⟩

end Collatz.Buchi.R3.LexMax.UA3b

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

theorem aff_lb3 : aff_lb3_stmt := by
  refine ⟨UA3b.lower_assembly (cStarAff 2) ?_, UA3b.upper_assembly (cStarAff 2) ?_⟩
  · intro N hN
    refine le_cStarAff 2 N ⟨lexRel 1, UA3b.lex1_inO N hN, lexmax_inAff 1⟩ _ ?_
    intro R hR hA
    obtain ⟨σ, hσ, M, hcard, hPad, -, -⟩ := hR
    obtain ⟨m, α, β, τ, hα, hRA⟩ := hA
    have hRe : R = AffRel m α β τ := by
      funext y x; exact propext (hRA y x)
    subst hRe
    have h := aff_lb2_explicit m α β τ hα M (UA3b.rel_of_pad _ M hPad)
    refine le_trans ?_ (ldens_ge _ _ h)
    exact UA3b.fexp_anti _ _ (Nat.cast_nonneg _) (by exact_mod_cast hcard)
  · intro N m hm hmN
    obtain ⟨h1, h2, h3⟩ := UA3b.lex_upper N m hm hmN
    exact cStarAff_le 2 N _ h1 h2 _ h3

theorem aff_lb3_pos : aff_lb3_pos_stmt := by
  refine ⟨UA3b.lower_assembly (cStarAffPos 2) ?_, UA3b.upper_assembly (cStarAffPos 2) ?_⟩
  · intro N hN
    refine UA3b.le_cStarAffPos 2 N
      ⟨lexRel 1, UA3b.lex1_inO N hN, InAffPos_of_InAff _ (lexmax_inAff 1)⟩ _ ?_
    intro R hR hA
    obtain ⟨σ, hσ, M, hcard, hPad, -, -⟩ := hR
    obtain ⟨m, α, β, τ, hα, hRA⟩ := hA
    have h := aff_lb2_explicit_pos m α β τ hα M R (UA3b.rel_of_pad _ M hPad) hRA
    refine le_trans ?_ (ldens_ge _ _ h)
    exact UA3b.fexp_anti _ _ (Nat.cast_nonneg _) (by exact_mod_cast hcard)
  · intro N m hm hmN
    obtain ⟨h1, h2, h3⟩ := UA3b.lex_upper N m hm hmN
    exact UA3b.cStarAffPos_le 2 N _ h1 (InAffPos_of_InAff _ h2) _ h3

end Collatz.Buchi.R3.LexMax
