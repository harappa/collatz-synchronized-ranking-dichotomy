/-
Implementation of module `U_GAMMA` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: lemma `F28a.gammaA_stmt`(b)(c) in the written proof, and $m_\dagger$ of the proof of (b).
The outside input is Corollary 2.3 of Matveev (2000) (the hypothesis `MatveevCor23Hyp`; the base `TransCh.matveev23` is used with $B = m$).
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.F28a.UGAMMA`.
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.TransCh.U_Mat23
import CollatzProof.Buchi.R3.ChainDio.U_DioB

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

/-- $\delta(m)$ is attained. -/
theorem delta2_spec (m : ℕ) : ∃ n : ℕ, delta2 m = Int.natAbs ((2 : ℤ) ^ m - 3 ^ n) := by
  obtain ⟨n, hn⟩ := Nat.sInf_mem
    (Set.range_nonempty fun n : ℕ => Int.natAbs ((2 : ℤ) ^ m - 3 ^ n))
  exact ⟨n, hn.symm⟩

/-- For $m \ge 1$, the minimum is attained at some $n \le m$ (so that Matveev can be used with $B = m$).
If $n > m$, then $\lvert 2^m - 3^m\rvert = 3^m - 2^m < 3^n - 2^m$, contradicting minimality. -/
theorem delta2_spec_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ n : ℕ, n ≤ m ∧ delta2 m = Int.natAbs ((2 : ℤ) ^ m - 3 ^ n) := by
  -- the hypothesis $m \ge 1$ is not needed (for every $m$ the minimum is attained at some $n \le m$)
  have _ := hm
  obtain ⟨n, hn⟩ := delta2_spec m
  refine ⟨n, ?_, hn⟩
  by_contra hlt
  replace hlt := not_le.mp hlt
  have h1 : delta2 m ≤ Int.natAbs ((2 : ℤ) ^ m - 3 ^ m) := Nat.sInf_le ⟨m, rfl⟩
  have h23 : (2 : ℤ) ^ m ≤ 3 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h33 : (3 : ℤ) ^ m < 3 ^ n := pow_lt_pow_right₀ (by norm_num) hlt
  have e1 : ((Int.natAbs ((2 : ℤ) ^ m - 3 ^ m) : ℕ) : ℤ) = 3 ^ m - 2 ^ m := by
    rw [Int.natCast_natAbs, abs_of_nonpos (by linarith)]; ring
  have e2 : ((Int.natAbs ((2 : ℤ) ^ m - 3 ^ n) : ℕ) : ℤ) = 3 ^ n - 2 ^ m := by
    rw [Int.natCast_natAbs, abs_of_neg (by linarith)]; ring
  have h1' : ((delta2 m : ℕ) : ℤ) ≤ 3 ^ m - 2 ^ m := by rw [← e1]; exact_mod_cast h1
  have h2' : ((delta2 m : ℕ) : ℤ) = 3 ^ n - 2 ^ m := by rw [← e2, hn]
  linarith

theorem delta2_le (m n : ℕ) : delta2 m ≤ Int.natAbs ((2 : ℤ) ^ m - 3 ^ n) :=
  Nat.sInf_le ⟨n, rfl⟩

theorem delta2_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ delta2 m := by
  obtain ⟨n, hn⟩ := delta2_spec m
  rw [hn, Nat.one_le_iff_ne_zero, Ne, Int.natAbs_eq_zero, sub_eq_zero]
  intro h
  have hN : (2 : ℕ) ^ m = 3 ^ n := by exact_mod_cast h
  have hd : 2 ∣ (3 : ℕ) ^ n := hN ▸ dvd_pow_self 2 (by omega : m ≠ 0)
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd
  omega

theorem delta2_le_iff (m x : ℕ) : delta2 m ≤ x ↔ ∃ n : ℕ, |(2 : ℤ) ^ m - 3 ^ n| ≤ x := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := delta2_spec m
    refine ⟨n, ?_⟩
    rw [← Int.natCast_natAbs, ← hn]
    exact_mod_cast h
  · rintro ⟨n, hn⟩
    have h1 := delta2_le m n
    rw [← Int.natCast_natAbs] at hn
    have : Int.natAbs ((2 : ℤ) ^ m - 3 ^ n) ≤ x := by exact_mod_cast hn
    omega

namespace UGAMMA

/-- The set for $m_\dagger$ is nonempty: use $\log y = o(y)$ with $y = em$. -/
theorem mDagger_set_nonempty :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → kappa0 * Real.logb 2 (Real.exp 1 * m) ≤ (m : ℝ) / 2 := by
  have hk : 0 < kappa0 := lt_of_lt_of_le one_pos one_le_kappa0
  have l2 : (1 : ℝ) / 2 ≤ Real.log 2 := ChainDio.UDioB.half_le_log_two
  have l2p : 0 < Real.log 2 := by linarith
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hc : 0 < Real.log 2 / (2 * Real.exp 1 * kappa0) := by positivity
  have hev := Real.isLittleO_log_id_atTop.bound hc
  have ht : Filter.Tendsto (fun m : ℕ => Real.exp 1 * (m : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop he tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (ht.eventually hev)
  refine ⟨M, fun m hm => ?_⟩
  have h := hM m hm
  simp only [Real.norm_eq_abs, id] at h
  have hpos : 0 ≤ Real.exp 1 * (m : ℝ) := by positivity
  rw [abs_of_nonneg hpos] at h
  have hle : Real.log (Real.exp 1 * m) ≤
      Real.log 2 / (2 * Real.exp 1 * kappa0) * (Real.exp 1 * m) :=
    le_trans (le_abs_self _) h
  rw [Real.logb, mul_div_assoc', div_le_iff₀ l2p]
  calc kappa0 * Real.log (Real.exp 1 * m)
      ≤ kappa0 * (Real.log 2 / (2 * Real.exp 1 * kappa0) * (Real.exp 1 * m)) :=
        mul_le_mul_of_nonneg_left hle hk.le
    _ = (m : ℝ) / 2 * Real.log 2 := by field_simp

/-- At the minimizing $n$, $3^n \le 3\cdot2^m$ and $2^m \le 3\cdot3^n$ (compare with $n \pm 1$). -/
theorem min_ratio {m n : ℕ} (hn : delta2 m = Int.natAbs ((2 : ℤ) ^ m - 3 ^ n)) :
    (3 : ℤ) ^ n ≤ 3 * 2 ^ m ∧ (2 : ℤ) ^ m ≤ 3 * 3 ^ n := by
  have hz : ((delta2 m : ℕ) : ℤ) = |(2 : ℤ) ^ m - 3 ^ n| := by rw [hn, Int.natCast_natAbs]
  have hle : ∀ k : ℕ, ((delta2 m : ℕ) : ℤ) ≤ |(2 : ℤ) ^ m - 3 ^ k| := fun k => by
    rw [← Int.natCast_natAbs]; exact_mod_cast delta2_le m k
  have h2 : (0 : ℤ) < 2 ^ m := by positivity
  constructor
  · by_contra hc
    replace hc := not_le.mp hc
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp only [pow_zero] at hc
      linarith
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have e : (3 : ℤ) ^ (k + 1) = 3 * 3 ^ k := by ring
      rw [e] at hc hz
      have h3 : (0 : ℤ) < 3 ^ k := by positivity
      have h1 := hle k
      rw [hz, abs_of_neg (show (2 : ℤ) ^ m - 3 * 3 ^ k < 0 by linarith),
        abs_of_neg (show (2 : ℤ) ^ m - 3 ^ k < 0 by linarith)] at h1
      linarith
  · by_contra hc
    replace hc := not_le.mp hc
    have h3 : (0 : ℤ) < 3 ^ n := by positivity
    have h1 := hle (n + 1)
    have e : (3 : ℤ) ^ (n + 1) = 3 * 3 ^ n := by ring
    rw [e, hz, abs_of_pos (show (0 : ℤ) < 2 ^ m - 3 ^ n by linarith),
      abs_of_pos (show (0 : ℤ) < 2 ^ m - 3 * 3 ^ n by linarith)] at h1
    linarith

/-- If $w \ge 1/3$, then $\lvert\ln w\rvert \le 3\lvert 1 - w\rvert$
($\ln w \le w - 1$ for $w \ge 1$; $-\ln w \le 1/w - 1 = (1-w)/w \le 3(1-w)$ for $w < 1$). -/
theorem abs_log_le_three_mul {w : ℝ} (hw0 : 0 < w) (hw1 : 1 / 3 ≤ w) :
    |Real.log w| ≤ 3 * |1 - w| := by
  rcases le_or_gt 1 w with h | h
  · have h0 : 0 ≤ Real.log w := Real.log_nonneg h
    rw [abs_of_nonneg h0, abs_of_nonpos (by linarith)]
    have := Real.log_le_sub_one_of_pos hw0
    linarith
  · have h0 : Real.log w < 0 := Real.log_neg hw0 h
    rw [abs_of_neg h0, abs_of_pos (by linarith)]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hw0)
    rw [Real.log_inv] at h1
    have hinv : w⁻¹ - 1 ≤ 3 * (1 - w) := by
      rw [inv_eq_one_div, div_sub_one (ne_of_gt hw0), div_le_iff₀ hw0]
      nlinarith [mul_nonneg (sub_nonneg.2 h.le) (by linarith : (0 : ℝ) ≤ 3 * w - 1)]
    linarith

end UGAMMA

/-- The property of $m_\dagger$ (the set is nonempty: $\log_2(em) = o(m)$). -/
theorem mDagger_spec : ∀ m : ℕ, mDagger ≤ m → kappa0 * Real.logb 2 (Real.exp 1 * m) ≤ (m : ℝ) / 2 :=
  Nat.sInf_mem UGAMMA.mDagger_set_nonempty

/-- **Lemma `F28a.gammaA_stmt`**. At the minimizing $n$ ($n \le m$, $w := 3^n/2^m \in [1/3, 3]$),
$\delta(m) = 2^m\lvert 1 - w\rvert \ge 2^m\lvert\ln w\rvert/3$ and $\lvert\ln w\rvert = \lvert m\ln2 - n\ln3\rvert > (em)^{-\kappa_0}$
(Matveev, $B = m$). -/
theorem gammaA_thm : gammaA_stmt := by
  intro hM m hm
  obtain ⟨n, hn⟩ := delta2_spec m
  obtain ⟨hr1, hr2⟩ := UGAMMA.min_ratio hn
  have hm0 : m ≠ 0 := by omega
  have hnm : n ≤ m := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    have h1 : (3 : ℤ) ^ (m + 1) ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hlt
    have h2 : (2 : ℤ) ^ m < 3 ^ m := pow_lt_pow_left₀ (by norm_num) (by norm_num) hm0
    have e : (3 : ℤ) ^ (m + 1) = 3 * 3 ^ m := by ring
    linarith
  have hA : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hr2' : (2 : ℝ) ^ m ≤ 3 * 3 ^ n := by exact_mod_cast hr2
  have hδR : (delta2 m : ℝ) = |(2 : ℝ) ^ m - 3 ^ n| := by
    have hz : ((delta2 m : ℕ) : ℤ) = |(2 : ℤ) ^ m - 3 ^ n| := by rw [hn, Int.natCast_natAbs]
    have h' : (((delta2 m : ℕ) : ℤ) : ℝ) = ((|(2 : ℤ) ^ m - 3 ^ n| : ℤ) : ℝ) := by rw [hz]
    push_cast at h'
    exact h'
  have hδpos : (0 : ℝ) < delta2 m := by exact_mod_cast (delta2_pos hm)
  set w := (3 : ℝ) ^ n / (2 : ℝ) ^ m with hw
  have hw0 : 0 < w := by positivity
  have hw1 : 1 / 3 ≤ w := by rw [hw, le_div_iff₀ hA]; linarith
  have hδw : (delta2 m : ℝ) = (2 : ℝ) ^ m * |1 - w| := by
    rw [hδR, hw]
    have e : (2 : ℝ) ^ m - 3 ^ n = (2 : ℝ) ^ m * (1 - 3 ^ n / 2 ^ m) := by field_simp
    rw [e, abs_mul, abs_of_pos hA]
  have hlogw : Real.log w = (n : ℝ) * Real.log 3 - (m : ℝ) * Real.log 2 := by
    rw [hw, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hΛ0 := ChainDio.UDioB.log_lin_ne_zero n m hm
  have hΛ : (((m : ℕ) : ℤ) : ℝ) * Real.log 2 + ((-(n : ℤ) : ℤ) : ℝ) * Real.log 3 ≠ 0 := by
    push_cast
    intro h0
    apply hΛ0
    linarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hmat := matveev23 hM (m : ℤ) (-(n : ℤ)) hΛ (m : ℝ) hmR
    (by push_cast; exact (abs_of_nonneg (by linarith)).le)
    (by push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]; exact hnR)
  have hcast : (((m : ℕ) : ℤ) : ℝ) * Real.log 2 + ((-(n : ℤ) : ℤ) : ℝ) * Real.log 3 =
      -Real.log w := by
    rw [hlogw]; push_cast; ring
  rw [hcast, abs_neg] at hmat
  have hpos : 0 < |Real.log w| := abs_pos.mpr (by rw [hlogw]; exact hΛ0)
  have hem : 0 < Real.exp 1 * (m : ℝ) := by
    have := Real.exp_pos 1
    positivity
  have hP0 : 0 < (Real.exp 1 * (m : ℝ)) ^ kappa0 := Real.rpow_pos_of_pos hem _
  have hlow : ((Real.exp 1 * (m : ℝ)) ^ kappa0)⁻¹ < |Real.log w| := by
    rw [← Real.rpow_neg hem.le, Real.rpow_def_of_pos hem, ← Real.exp_log hpos]
    apply Real.exp_lt_exp.mpr
    linarith
  have h3 := UGAMMA.abs_log_le_three_mul hw0 hw1
  have key : (2 : ℝ) ^ m * ((Real.exp 1 * (m : ℝ)) ^ kappa0)⁻¹ < 3 * (delta2 m : ℝ) := by
    rw [hδw]
    calc (2 : ℝ) ^ m * ((Real.exp 1 * (m : ℝ)) ^ kappa0)⁻¹ < (2 : ℝ) ^ m * |Real.log w| :=
          mul_lt_mul_of_pos_left hlow hA
      _ ≤ (2 : ℝ) ^ m * (3 * |1 - w|) := mul_le_mul_of_nonneg_left h3 hA.le
      _ = 3 * ((2 : ℝ) ^ m * |1 - w|) := by ring
  rw [div_lt_iff₀ hδpos]
  calc (2 : ℝ) ^ m = (Real.exp 1 * (m : ℝ)) ^ kappa0 *
        ((2 : ℝ) ^ m * ((Real.exp 1 * (m : ℝ)) ^ kappa0)⁻¹) := by field_simp
    _ < (Real.exp 1 * (m : ℝ)) ^ kappa0 * (3 * (delta2 m : ℝ)) :=
        mul_lt_mul_of_pos_left key hP0
    _ = 3 * (Real.exp 1 * (m : ℝ)) ^ kappa0 * delta2 m := by ring

/-- A step in the proof of (b) of the lemma of module `U_GAMMA`: if $m \ge 1$ and $\delta(m) \le x$, then $m < \max(m_\dagger, 2\log_2(3x))$. -/
theorem gamma_m_lt (hM : MatveevCor23Hyp) {m x : ℕ} (hm : 1 ≤ m) (hδ : delta2 m ≤ x) :
    (m : ℝ) < max (mDagger : ℝ) (2 * Real.logb 2 (3 * x)) := by
  have hA := gammaA_thm hM m hm
  have hδ1 : 1 ≤ delta2 m := delta2_pos hm
  have hδpos : (0 : ℝ) < delta2 m := by exact_mod_cast hδ1
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast (le_trans hδ1 hδ)
  have hδx : (delta2 m : ℝ) ≤ x := by exact_mod_cast hδ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hem : 0 < Real.exp 1 * (m : ℝ) := by
    have := Real.exp_pos 1
    positivity
  have hP0 : 0 < (Real.exp 1 * (m : ℝ)) ^ kappa0 := Real.rpow_pos_of_pos hem _
  rw [div_lt_iff₀ hδpos] at hA
  have h2 : (2 : ℝ) ^ m < 3 * x * (Real.exp 1 * (m : ℝ)) ^ kappa0 := by
    calc (2 : ℝ) ^ m < 3 * (Real.exp 1 * (m : ℝ)) ^ kappa0 * delta2 m := hA
      _ ≤ 3 * (Real.exp 1 * (m : ℝ)) ^ kappa0 * x := by gcongr
      _ = 3 * x * (Real.exp 1 * (m : ℝ)) ^ kappa0 := by ring
  have hlog : (m : ℝ) < Real.logb 2 (3 * x) + kappa0 * Real.logb 2 (Real.exp 1 * m) := by
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (ne_of_gt (by linarith : (0 : ℝ) < 3 * x)) (ne_of_gt hP0),
      Real.logb_rpow_eq_mul_logb_of_pos hem] at h
    exact h
  by_cases hmd : mDagger ≤ m
  · have h1 := mDagger_spec m hmd
    have h3 : (m : ℝ) < 2 * Real.logb 2 (3 * x) := by linarith
    exact lt_of_lt_of_le h3 (le_max_right _ _)
  · replace hmd := not_le.mp hmd
    have h3 : (m : ℝ) < mDagger := by exact_mod_cast hmd
    exact lt_of_lt_of_le h3 (le_max_left _ _)

namespace UGAMMA

/-- $\{m \ge 1 \mid \delta(m) \le x\}$ is finite (`gamma_m_lt`). -/
theorem mset_finite (hM : MatveevCor23Hyp) (x : ℕ) :
    Set.Finite {m : ℕ | 1 ≤ m ∧ delta2 m ≤ x} := by
  apply (Set.finite_lt_nat ⌈max (mDagger : ℝ) (2 * Real.logb 2 (3 * x))⌉₊).subset
  rintro m ⟨hm, hδ⟩
  exact Nat.lt_ceil.mpr (gamma_m_lt hM hm hδ)

theorem rset_sub (x : ℕ) :
    {r : ℝ | ∃ m : ℕ, 1 ≤ m ∧ delta2 m ≤ x ∧ r = (2 : ℝ) ^ m / (delta2 m : ℝ) + 1} ⊆
      (fun m : ℕ => (2 : ℝ) ^ m / (delta2 m : ℝ) + 1) '' {m : ℕ | 1 ≤ m ∧ delta2 m ≤ x} := by
  rintro r ⟨m, hm, hδ, rfl⟩
  exact ⟨m, ⟨hm, hδ⟩, rfl⟩

theorem gset_bdd (hM : MatveevCor23Hyp) (x : ℕ) :
    BddAbove ({1} ∪ {r : ℝ | ∃ m : ℕ, 1 ≤ m ∧ delta2 m ≤ x ∧
      r = (2 : ℝ) ^ m / (delta2 m : ℝ) + 1}) :=
  ((Set.finite_singleton 1).union (((mset_finite hM x).image _).subset (rset_sub x))).bddAbove

theorem one_le_Gamma0 (hM : MatveevCor23Hyp) (x : ℕ) : 1 ≤ Gamma0 x :=
  le_csSup (gset_bdd hM x) (Set.mem_union_left _ (Set.mem_singleton 1))

theorem le_Gamma0 (hM : MatveevCor23Hyp) {m x : ℕ} (hm : 1 ≤ m) (hδ : delta2 m ≤ x) :
    (2 : ℝ) ^ m / (delta2 m : ℝ) + 1 ≤ Gamma0 x :=
  le_csSup (gset_bdd hM x) (Set.mem_union_right _ ⟨m, hm, hδ, rfl⟩)

/-- $\Gamma_0(x) \le 1 + 3\bigl(e\max(m_\dagger, 2\log_2(3x))\bigr)^{\kappa_0}$. -/
theorem Gamma0_le (hM : MatveevCor23Hyp) (x : ℕ) :
    Gamma0 x ≤ 1 + 3 * (Real.exp 1 * max (mDagger : ℝ) (2 * Real.logb 2 (3 * x))) ^ kappa0 := by
  have hk : 0 ≤ kappa0 := le_trans zero_le_one one_le_kappa0
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hM0 : (0 : ℝ) ≤ max (mDagger : ℝ) (2 * Real.logb 2 (3 * x)) :=
    le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  apply csSup_le ⟨1, Set.mem_union_left _ (Set.mem_singleton 1)⟩
  rintro r (hr | ⟨m, hm, hδ, rfl⟩)
  · have hr' : r = 1 := hr
    subst hr'
    have : 0 ≤ (Real.exp 1 * max (mDagger : ℝ) (2 * Real.logb 2 (3 * x))) ^ kappa0 :=
      Real.rpow_nonneg (by positivity) _
    linarith
  · have hA := gammaA_thm hM m hm
    have hlt := gamma_m_lt hM hm hδ
    have hmono : (Real.exp 1 * m) ^ kappa0 ≤
        (Real.exp 1 * max (mDagger : ℝ) (2 * Real.logb 2 (3 * x))) ^ kappa0 :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hlt.le he.le) hk
    linarith

theorem Gamma0_mono (hM : MatveevCor23Hyp) : Monotone Gamma0 := by
  intro x x' hxx'
  apply csSup_le_csSup (gset_bdd hM x') ⟨1, Set.mem_union_left _ (Set.mem_singleton 1)⟩
  apply Set.union_subset_union_right
  rintro r ⟨m, hm, hδ, hr⟩
  exact ⟨m, hm, le_trans hδ hxx', hr⟩

/-- $\ln 3 > 1$ ($e < 3$: `Real.exp_bound'` with $n = 3$). -/
theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- $\log\Gamma_0(x) \le C\log\log(x+3)$ ($C \ge 0$): $\max(m_\dagger, 2\log_2(3x)) \le (m_\dagger + 8)\log(x+3)$,
$\Gamma_0 \le 4(eAL)^{\kappa_0}$, and the constant term is absorbed using $\log\log 3 > 0$. -/
theorem logGamma0_le (hM : MatveevCor23Hyp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ, Real.log (Gamma0 x) ≤ C * Real.log (Real.log ((x : ℝ) + 3)) := by
  have hk1 := one_le_kappa0
  have hk : 0 ≤ kappa0 := by linarith
  have l2 : (1 : ℝ) / 2 ≤ Real.log 2 := ChainDio.UDioB.half_le_log_two
  have l3 := one_lt_log_three
  have he1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hmd0 : (0 : ℝ) ≤ mDagger := Nat.cast_nonneg _
  set A : ℝ := (mDagger : ℝ) + 8 with hAdef
  have hA8 : 8 ≤ A := by rw [hAdef]; linarith
  have heA : 1 ≤ Real.exp 1 * A := by nlinarith
  have hlogeA : 0 ≤ Real.log (Real.exp 1 * A) := Real.log_nonneg heA
  set K : ℝ := Real.log 4 + kappa0 * Real.log (Real.exp 1 * A) with hKdef
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  set c0 := Real.log (Real.log 3) with hc0def
  have hc0 : 0 < c0 := Real.log_pos l3
  refine ⟨K / c0 + kappa0, by positivity, fun x => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  set L := Real.log ((x : ℝ) + 3) with hL
  have hL3 : Real.log 3 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hL1 : 1 ≤ L := by linarith
  have hlogL : c0 ≤ Real.log L := Real.log_le_log (by linarith) hL3
  have hM2 : 2 * Real.logb 2 (3 * x) ≤ 8 * L := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, mul_zero, Real.logb_zero]
      linarith
    · have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast h0
      have h3x : Real.log (3 * x) ≤ 2 * L := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < 3 * x)
          (by linarith : (3 : ℝ) * x ≤ 3 * (x + 3))
        have e : Real.log (3 * ((x : ℝ) + 3)) = Real.log 3 + L :=
          Real.log_mul (by norm_num) (by positivity)
        linarith
      have h3x0 : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
      have h' : Real.logb 2 (3 * x) ≤ 2 * Real.log (3 * x) := by
        rw [Real.logb, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
  have hMle : max (mDagger : ℝ) (2 * Real.logb 2 (3 * x)) ≤ A * L := by
    apply max_le
    · have : (mDagger : ℝ) ≤ mDagger * L := le_mul_of_one_le_right hmd0 hL1
      nlinarith
    · nlinarith
  have hM0 : (0 : ℝ) ≤ max (mDagger : ℝ) (2 * Real.logb 2 (3 * x)) :=
    le_trans hmd0 (le_max_left _ _)
  have hG := Gamma0_le hM x
  have hG1 := one_le_Gamma0 hM x
  have heAL : 1 ≤ Real.exp 1 * (A * L) := by nlinarith
  have hpow : (Real.exp 1 * max (mDagger : ℝ) (2 * Real.logb 2 (3 * x))) ^ kappa0 ≤
      (Real.exp 1 * (A * L)) ^ kappa0 :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hMle (by linarith)) hk
  have hpow1 : 1 ≤ (Real.exp 1 * (A * L)) ^ kappa0 := Real.one_le_rpow heAL hk
  have hG4 : Gamma0 x ≤ 4 * (Real.exp 1 * (A * L)) ^ kappa0 := by linarith
  have hlog := Real.log_le_log (by linarith) hG4
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by linarith),
    show Real.exp 1 * (A * L) = (Real.exp 1 * A) * L by ring,
    Real.log_mul (by positivity) (by positivity)] at hlog
  have hKc : K ≤ K / c0 * Real.log L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
    nlinarith
  calc Real.log (Gamma0 x) ≤ K + kappa0 * Real.log L := by rw [hKdef]; linarith
    _ ≤ K / c0 * Real.log L + kappa0 * Real.log L := by linarith
    _ = (K / c0 + kappa0) * Real.log L := by ring

end UGAMMA

/-- **Lemma `F28a.gammaB_stmt`**: finite (`gamma_m_lt`), nondecreasing (the set grows), $\log\Gamma_0(x) \le C\log\log(x+3)$,
and the ratio tends to 0 by $\log\log(X+3) \le \log2 + \log\log X$ ($X \ge 3$) and $\log u/u \to 0$. -/
theorem gammaB_thm : gammaB_stmt := by
  intro hM
  obtain ⟨C, hC0, hC⟩ := UGAMMA.logGamma0_le hM
  refine ⟨UGAMMA.mset_finite hM, UGAMMA.Gamma0_mono hM, ⟨C, hC⟩, ?_⟩
  have hφ : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t1 : Filter.Tendsto (fun X : ℕ => Real.log 2 / Real.log (X : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hφ
  have t2 : Filter.Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ))
      Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hφ
    simpa [Function.comp_def] using h
  have t3 : Filter.Tendsto
      (fun X : ℕ => C * ((Real.log 2 + Real.log (Real.log (X : ℝ))) / Real.log (X : ℝ)))
      Filter.atTop (nhds 0) := by
    have h := (t1.add t2).const_mul C
    simp only [add_zero, mul_zero] at h
    refine h.congr (fun X => ?_)
    rw [add_div]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t3
  · exact Filter.Eventually.of_forall (fun X =>
      div_nonneg (Real.log_nonneg (UGAMMA.one_le_Gamma0 hM X)) (Real.log_natCast_nonneg X))
  · filter_upwards [Filter.eventually_ge_atTop 3] with X hX
    have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
    have hlX : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
    have hl2X : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by linarith)
    have h1 : Real.log ((X : ℝ) + 3) ≤ Real.log 2 + Real.log X := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    have hlX3 : 0 < Real.log ((X : ℝ) + 3) := Real.log_pos (by linarith)
    have h2 : Real.log (Real.log ((X : ℝ) + 3)) ≤ Real.log 2 + Real.log (Real.log X) := by
      rw [← Real.log_mul (by norm_num) (ne_of_gt hlX)]
      exact Real.log_le_log hlX3 (by linarith)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_trans (hC X) (mul_le_mul_of_nonneg_left h2 hC0)) hlX.le

/-- **Lemma `F28a.gammaC_stmt`**: since $x + 1 > \delta(m)$, $2^m + x \le (2^m/\delta(m) + 1)(x+1) \le \Gamma_0(x)(x+1)$. -/
theorem gammaC_thm : gammaC_stmt := by
  intro hM m x hm hδ
  have hle := UGAMMA.le_Gamma0 hM hm hδ
  have hδpos : (0 : ℝ) < delta2 m := by exact_mod_cast delta2_pos hm
  have hδx : (delta2 m : ℝ) ≤ x := by exact_mod_cast hδ
  have hA : (0 : ℝ) < 2 ^ m := by positivity
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have h1 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m / delta2 m * (x + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδpos]
    nlinarith
  calc (2 : ℝ) ^ m + x ≤ ((2 : ℝ) ^ m / delta2 m + 1) * (x + 1) := by
        have e : ((2 : ℝ) ^ m / delta2 m + 1) * (x + 1) = (2 : ℝ) ^ m / delta2 m * (x + 1) + (x + 1) := by
          ring
        rw [e]
        linarith
    _ ≤ Gamma0 x * (x + 1) := mul_le_mul_of_nonneg_right hle (by linarith)

end Collatz.Buchi.R3.F28a
