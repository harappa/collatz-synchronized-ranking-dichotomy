/-
Module `U_U7` of H5: Corollary `H5.opt*` (c).
Upstream modules: `U_U2` (`kn_spec`, `kn_le`), `U_U5c` (`cnt`), `U_U6` (`optB`).
Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H5.U7`.
Written proof: $\binom n{k_n} = 2^{hn - O(\log n)}$, the $n$ of `H5.cnt` in each band, and the upper bound of (b).
For the comparison of binomial coefficients with entropy, $\binom nj j^j(n-j)^{n-j} \le n^n \le (n+1)\binom nj j^j(n-j)^{n-j}$
(the term $\binom ni j^i(n-j)^{n-i}$ of the binomial expansion is largest at $i = j$) is shown in natural numbers and combined with the real identity
$e^{nH(j/n)}j^j(n-j)^{n-j} = n^n$.
-/
import CollatzProof.Buchi.R3.H5.U_U2
import CollatzProof.Buchi.R3.H5.U_U5c
import CollatzProof.Buchi.R3.H5.U_U6

set_option autoImplicit false

namespace Collatz.Buchi.R3.H5.U7

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5 Filter Topology

/-! ## The largest term of the binomial expansion -/

/-- The term $a_i = \binom ni j^i(n-j)^{n-i}$ of the binomial expansion. -/
def term (n j i : ℕ) : ℕ := n.choose i * j ^ i * (n - j) ^ (n - i)

lemma term_step (n j i : ℕ) (hi : i < n) :
    term n j (i + 1) * ((i + 1) * (n - j)) = term n j i * ((n - i) * j) := by
  unfold term
  obtain ⟨r, hr⟩ : ∃ r, n - i = r + 1 := ⟨n - (i + 1), by omega⟩
  have hr' : n - (i + 1) = r := by omega
  rw [hr, hr']
  have hc := Nat.choose_succ_right_eq n i
  rw [hr] at hc
  calc n.choose (i + 1) * j ^ (i + 1) * (n - j) ^ r * ((i + 1) * (n - j))
      = (n.choose (i + 1) * (i + 1)) * j ^ (i + 1) * (n - j) ^ (r + 1) := by ring
    _ = (n.choose i * (r + 1)) * j ^ (i + 1) * (n - j) ^ (r + 1) := by rw [hc]
    _ = n.choose i * j ^ i * (n - j) ^ (r + 1) * ((r + 1) * j) := by ring

lemma term_up {n j i : ℕ} (hjn : j < n) (hij : i < j) : term n j i ≤ term n j (i + 1) := by
  have hs := term_step n j i (by omega)
  have hle : (i + 1) * (n - j) ≤ (n - i) * j := by
    obtain ⟨s, rfl⟩ : ∃ s, j = i + 1 + s := ⟨j - (i + 1), by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, n = i + 1 + s + r := ⟨n - (i + 1 + s), by omega⟩
    have e1 : i + 1 + s + r - (i + 1 + s) = r := by omega
    have e2 : i + 1 + s + r - i = s + r + 1 := by omega
    rw [e1, e2]; nlinarith
  have hpos : 0 < (i + 1) * (n - j) := Nat.mul_pos (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc term n j i * ((i + 1) * (n - j)) ≤ term n j i * ((n - i) * j) := Nat.mul_le_mul_left _ hle
    _ = _ := hs.symm

lemma term_down {n j i : ℕ} (hjn : j < n) (hij : j ≤ i) (hin : i < n) :
    term n j (i + 1) ≤ term n j i := by
  have hs := term_step n j i hin
  have hle : (n - i) * j ≤ (i + 1) * (n - j) := by
    obtain ⟨s, rfl⟩ : ∃ s, i = j + s := ⟨i - j, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, n = j + s + 1 + r := ⟨n - (j + s + 1), by omega⟩
    have e1 : j + s + 1 + r - (j + s) = r + 1 := by omega
    have e2 : j + s + 1 + r - j = s + 1 + r := by omega
    rw [e1, e2]; nlinarith
  have hpos : 0 < (i + 1) * (n - j) := Nat.mul_pos (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc term n j (i + 1) * ((i + 1) * (n - j)) = term n j i * ((n - i) * j) := hs
    _ ≤ term n j i * ((i + 1) * (n - j)) := Nat.mul_le_mul_left _ hle

lemma term_le {n j : ℕ} (hjn : j < n) : ∀ i, i ≤ n → term n j i ≤ term n j j := by
  have hup : ∀ d, d ≤ j → term n j (j - d) ≤ term n j j := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := term_up hjn (show j - (d + 1) < j by omega)
      rw [show j - (d + 1) + 1 = j - d by omega] at h1
      exact h1.trans (ih (by omega))
  have hdown : ∀ d, j + d ≤ n → term n j (j + d) ≤ term n j j := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := term_down hjn (show j ≤ j + d by omega) (show j + d < n by omega)
      rw [show j + d + 1 = j + (d + 1) by omega] at h1
      exact h1.trans (ih (by omega))
  intro i hi
  rcases le_total i j with h | h
  · have := hup (j - i) (by omega)
    rwa [show j - (j - i) = i by omega] at this
  · have := hdown (i - j) (by omega)
    rwa [show j + (i - j) = i by omega] at this

lemma term_sum {n j : ℕ} (hj : j ≤ n) : ∑ i ∈ Finset.range (n + 1), term n j i = n ^ n := by
  have h := add_pow j (n - j) n
  rw [Nat.add_sub_cancel' hj] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  simp only [term, Nat.cast_id]
  ring

lemma term_le_pow {n j : ℕ} (hj : j ≤ n) : term n j j ≤ n ^ n := by
  rw [← term_sum hj]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

lemma pow_le_term {n j : ℕ} (hjn : j < n) : n ^ n ≤ (n + 1) * term n j j := by
  rw [← term_sum hjn.le]
  calc ∑ i ∈ Finset.range (n + 1), term n j i ≤ ∑ _i ∈ Finset.range (n + 1), term n j j :=
        Finset.sum_le_sum (fun i hi => term_le hjn i (by simp at hi; omega))
    _ = (n + 1) * term n j j := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ## The entropy identity -/

lemma entropy_identity {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    Real.exp (n * Real.binEntropy ((j : ℝ) / n)) * ((j : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j)) =
      (n : ℝ) ^ n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  have hmR : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - j by omega)
  have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by rw [Nat.cast_sub hjn.le]
  have h1 : 1 - (j : ℝ) / n = ((n - j : ℕ) : ℝ) / n := by rw [hcast]; field_simp
  have hH : (n : ℝ) * Real.binEntropy ((j : ℝ) / n) =
      n * Real.log n - j * Real.log j - ((n - j : ℕ) : ℝ) * Real.log ((n - j : ℕ) : ℝ) := by
    unfold Real.binEntropy
    rw [h1, inv_div, inv_div, Real.log_div hn.ne' hjR.ne', Real.log_div hn.ne' hmR.ne']
    field_simp
    rw [hcast]
    ring
  rw [hH]
  have e1 : (j : ℝ) ^ j = Real.exp (j * Real.log j) := by rw [Real.exp_nat_mul, Real.exp_log hjR]
  have e2 : ((n - j : ℕ) : ℝ) ^ (n - j) = Real.exp (((n - j : ℕ) : ℝ) * Real.log ((n - j : ℕ) : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hmR]
  have e3 : (n : ℝ) ^ n = Real.exp (n * Real.log n) := by rw [Real.exp_nat_mul, Real.exp_log hn]
  rw [e1, e2, e3, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end Collatz.Buchi.R3.H5.U7

namespace Collatz.Buchi.R3.H5

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5.U7 Filter Topology

universe u

lemma choose_le_exp_entropy (n j : ℕ) (hj : j ≤ n) :
    (n.choose j : ℝ) ≤ Real.exp (n * Real.binEntropy ((j : ℝ) / n)) := by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · subst h0; simp
  rcases eq_or_lt_of_le hj with hjn | hjn
  · subst hjn
    have : (j : ℝ) / j = 1 := div_self (by exact_mod_cast hj0.ne')
    rw [this]; simp
  have hP : (0 : ℝ) < (j : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j) := by
    have : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - j by omega)
    positivity
  have hnat : (n.choose j : ℝ) * ((j : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j)) ≤ (n : ℝ) ^ n := by
    have := term_le_pow hj
    unfold term at this
    exact_mod_cast (by simpa [mul_assoc] using this)
  rw [← entropy_identity hj0 hjn] at hnat
  exact le_of_mul_le_mul_right hnat hP

lemma exp_entropy_le_choose (n j : ℕ) (hj : j ≤ n) :
    Real.exp (n * Real.binEntropy ((j : ℝ) / n)) ≤ (n + 1) * (n.choose j : ℝ) := by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · subst h0; simp
  rcases eq_or_lt_of_le hj with hjn | hjn
  · subst hjn
    have : (j : ℝ) / j = 1 := div_self (by exact_mod_cast hj0.ne')
    rw [this]; simp
  have hP : (0 : ℝ) < (j : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j) := by
    have : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - j by omega)
    positivity
  have hnat : (n : ℝ) ^ n ≤ ((n : ℝ) + 1) * (n.choose j : ℝ) * ((j : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j)) := by
    have := pow_le_term hjn
    unfold term at this
    exact_mod_cast (by simpa [mul_assoc] using this)
  rw [← entropy_identity hj0 hjn] at hnat
  exact le_of_mul_le_mul_right hnat hP

lemma kn_real (n : ℕ) :
    (n : ℝ) * (Real.log 2 / Real.log 3) ≤ kn n ∧ (kn n : ℝ) < n * (Real.log 2 / Real.log 3) + 1 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨h1, h2⟩ := kn_spec n
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ hl3]
    have : ((2 : ℝ) ^ n) ≤ (3 : ℝ) ^ kn n := by exact_mod_cast h1
    have := Real.log_le_log (by positivity) this
    rwa [Real.log_pow, Real.log_pow] at this
  · rcases Nat.eq_zero_or_pos (kn n) with h0 | hpos
    · rw [h0]; push_cast
      have : 0 ≤ (n : ℝ) * (Real.log 2 / Real.log 3) :=
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg (by norm_num)) hl3.le)
      linarith
    · have h3 := h2 (kn n - 1) (by omega)
      have : ((3 : ℝ) ^ (kn n - 1)) < (2 : ℝ) ^ n := by exact_mod_cast h3
      have := Real.log_lt_log (by positivity) this
      rw [Real.log_pow, Real.log_pow] at this
      have hc : ((kn n - 1 : ℕ) : ℝ) = (kn n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hc] at this
      have : (kn n : ℝ) - 1 < n * (Real.log 2 / Real.log 3) := by
        rw [← mul_div_assoc, lt_div_iff₀ hl3]; linarith
      linarith

lemma limsup_ge_of_frequently {u : ℕ → ℝ} {c M : ℝ} (hb : ∀ n, 0 ≤ u n ∧ u n ≤ M)
    (h : ∀ ε > 0, ∃ᶠ n in Filter.atTop, c - ε ≤ u n) : c ≤ Filter.limsup u Filter.atTop := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨M, fun n => (hb n).2⟩
  exact le_of_forall_sub_le (fun ε hε => le_limsup_of_frequently_le (h ε hε) hbdd)

lemma limsup_le_of_eventually {u : ℕ → ℝ} {c M : ℝ} (hb : ∀ n, 0 ≤ u n ∧ u n ≤ M)
    (h : ∀ ε > 0, ∀ᶠ n in Filter.atTop, u n ≤ c + ε) : Filter.limsup u Filter.atTop ≤ c := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop u :=
    (isBoundedUnder_of ⟨0, fun n => (hb n).1⟩ : IsBoundedUnder (· ≥ ·) atTop u).isCoboundedUnder_le
  exact le_of_forall_pos_le_add (fun ε hε => limsup_le_of_le hcob (h ε hε))

namespace U7

lemma FCount_le_pow (k B : ℕ) (R : ℕ → ℕ → Prop) (n : ℕ) : FCount k B R n ≤ k ^ n := by
  unfold FCount
  have hsub : {z | FailsTest k B R n z} ⊆ ((Finset.range (k ^ n) : Finset ℕ) : Set ℕ) := by
    intro z hz
    simp only [Finset.coe_range, Set.mem_Iio]
    exact hz.2.1
  calc Set.ncard {z | FailsTest k B R n z}
      ≤ Set.ncard ((Finset.range (k ^ n) : Finset ℕ) : Set ℕ) :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = k ^ n := by rw [Set.ncard_coe_finset, Finset.card_range]

lemma kn_div_tendsto :
    Tendsto (fun n : ℕ => ((kn n : ℕ) : ℝ) / n) atTop (𝓝 (Real.log 2 / Real.log 3)) := by
  set ρ := Real.log 2 / Real.log 3
  have hup : Tendsto (fun n : ℕ => ρ + 1 / (n : ℝ)) atTop (𝓝 ρ) := by
    simpa using (tendsto_const_nhds (x := ρ)).add tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hnR]
    linarith [(kn_real n).1]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hnR, add_mul, one_div, inv_mul_cancel₀ hnR.ne']
    linarith [(kn_real n).2]

lemma log_div_tendsto : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr (fun n => ?_)
  simp

lemma log_succ_div_tendsto : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h.congr (fun n => ?_)
  simp

/-- The comparison sequence from below (at most `rate` at the $n$ of the bands of `H5.cnt`). -/
noncomputable def gLow (k d : ℕ) (n : ℕ) : ℝ :=
  Real.logb 2 ((k : ℝ) / 2) + Real.binEntropy (((kn n : ℕ) : ℝ) / n) / Real.log 2 -
    (Real.log ((n : ℝ) + 1) / n + d * (Real.log n / n)) / Real.log 2

/-- The comparison sequence from above ($R_<$; at least `rate` for $n \ge 200$). -/
noncomputable def gUp (k : ℕ) (n : ℕ) : ℝ :=
  Real.logb 2 ((k : ℝ) / 2) + Real.binEntropy (((kn n : ℕ) : ℝ) / n) / Real.log 2 +
    Real.log 11 / n / Real.log 2

lemma binEnt_tendsto :
    Tendsto (fun n : ℕ => Real.binEntropy (((kn n : ℕ) : ℝ) / n) / Real.log 2) atTop (𝓝 hEnt) :=
  ((Real.binEntropy_continuous.tendsto _).comp kn_div_tendsto).div_const _

lemma gLow_tendsto (k d : ℕ) : Tendsto (gLow k d) atTop (𝓝 (Real.logb 2 ((k : ℝ) / 2) + hEnt)) := by
  have hE : Tendsto (fun n : ℕ => (Real.log ((n : ℝ) + 1) / n + d * (Real.log n / n)) / Real.log 2)
      atTop (𝓝 0) := by
    simpa using (log_succ_div_tendsto.add (log_div_tendsto.const_mul (d : ℝ))).div_const (Real.log 2)
  have := ((tendsto_const_nhds (x := Real.logb 2 ((k : ℝ) / 2))).add binEnt_tendsto).sub hE
  rw [sub_zero] at this
  exact this

lemma gUp_tendsto (k : ℕ) : Tendsto (gUp k) atTop (𝓝 (Real.logb 2 ((k : ℝ) / 2) + hEnt)) := by
  have hE : Tendsto (fun n : ℕ => Real.log 11 / n / Real.log 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 11)).div_const (Real.log 2)
  have := ((tendsto_const_nhds (x := Real.logb 2 ((k : ℝ) / 2))).add binEnt_tendsto).add hE
  rw [add_zero] at this
  exact this

lemma cast_half {k : ℕ} (hev : Even k) : (((k / 2 : ℕ)) : ℝ) = (k : ℝ) / 2 := by
  rw [Nat.cast_div (even_iff_two_dvd.mp hev) (by norm_num)]
  norm_num

lemma rate_eq (k B : ℕ) (R : ℕ → ℕ → Prop) (n : ℕ) :
    rate k B R n = Real.log (1 + (FCount k B R n : ℝ)) / (n * Real.log 2) := by
  unfold rate
  rw [Real.logb, div_div, mul_comm (Real.log 2)]

lemma rate_ge_gLow {k B : ℕ} (hk : 2 ≤ k) (hev : Even k) {R : ℕ → ℕ → Prop} {n d : ℕ} (hn : 1 ≤ n)
    (h : (k / 2) ^ n * n.choose (kn n) ≤ n ^ d * FCount k B R n) : gLow k d n ≤ rate k B R n := by
  set F := FCount k B R n with hFdef
  have hkn := kn_le n
  have hCpos := Nat.choose_pos hkn
  have hFpos : 1 ≤ F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · rw [h0, mul_zero] at h
      have : 0 < (k / 2) ^ n * n.choose (kn n) := Nat.mul_pos (pow_pos (by omega) n) hCpos
      omega
    · exact h0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hK2pos : (0 : ℝ) < (k : ℝ) / 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hCR : (0 : ℝ) < (n.choose (kn n) : ℝ) := by exact_mod_cast hCpos
  have hFR : (1 : ℝ) ≤ (F : ℝ) := by exact_mod_cast hFpos
  have hR : ((k : ℝ) / 2) ^ n * (n.choose (kn n) : ℝ) ≤ (n : ℝ) ^ d * (F : ℝ) := by
    rw [← cast_half hev]
    exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have hE := exp_entropy_le_choose n (kn n) hkn
  have hlogE := Real.log_le_log (Real.exp_pos _) hE
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity)] at hlogE
  have hlogF : Real.log (F : ℝ) ≤ Real.log (1 + (F : ℝ)) := Real.log_le_log (by linarith) (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : n * Real.log ((k : ℝ) / 2) + n * Real.binEntropy (((kn n : ℕ) : ℝ) / n) -
      Real.log ((n : ℝ) + 1) - d * Real.log n ≤ Real.log (1 + (F : ℝ)) := by
    linarith
  have hg : gLow k d n = (n * Real.log ((k : ℝ) / 2) + n * Real.binEntropy (((kn n : ℕ) : ℝ) / n) -
      Real.log ((n : ℝ) + 1) - d * Real.log n) / (n * Real.log 2) := by
    unfold gLow
    rw [Real.logb]
    field_simp
    ring
  rw [hg, rate_eq]
  exact div_le_div_of_nonneg_right key (by positivity)

lemma rate_le_gUp {k : ℕ} (hk : 2 ≤ k) (hev : Even k) (B : ℕ) {n : ℕ} (hn : 200 ≤ n)
    (hB : optB_stmt) : rate k B (· < ·) n ≤ gUp k n := by
  set F := FCount k B (· < ·) n with hFdef
  have hkn := kn_le n
  have hF := hB k hk hev B n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := ((k : ℝ) / 2) ^ n with hadef
  set E : ℝ := Real.exp (n * Real.binEntropy (((kn n : ℕ) : ℝ) / n)) with hEdef
  have hK2 : (1 : ℝ) ≤ (k : ℝ) / 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have ha : 1 ≤ a := one_le_pow₀ hK2
  have hH : 0 ≤ Real.binEntropy (((kn n : ℕ) : ℝ) / n) := by
    apply Real.binEntropy_nonneg (by positivity)
    rw [div_le_one hnR]
    exact_mod_cast hkn
  have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hnR.le hH)
  have hCE := choose_le_exp_entropy n (kn n) hkn
  have hFR : (F : ℝ) ≤ 5 * (a + 1) * (n.choose (kn n) : ℝ) := by
    rw [hadef, ← cast_half hev]
    exact_mod_cast hF
  have h11 : 1 + (F : ℝ) ≤ 11 * a * E := by
    have h1 : (F : ℝ) ≤ 5 * (a + 1) * E :=
      hFR.trans (mul_le_mul_of_nonneg_left hCE (by positivity))
    nlinarith
  have hlog := Real.log_le_log (by positivity) h11
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    hadef, hEdef, Real.log_pow, Real.log_exp] at hlog
  have hg : gUp k n = (Real.log 11 + n * Real.log ((k : ℝ) / 2) +
      n * Real.binEntropy (((kn n : ℕ) : ℝ) / n)) / (n * Real.log 2) := by
    unfold gUp
    rw [Real.logb]
    field_simp
    ring
  rw [hg, rate_eq]
  exact div_le_div_of_nonneg_right hlog (by positivity)

end U7

lemma rate_bdd (k B : ℕ) (hk : 2 ≤ k) (R : ℕ → ℕ → Prop) (n : ℕ) :
    0 ≤ rate k B R n ∧ rate k B R n ≤ Real.logb 2 (2 * k) := by
  have hF := U7.FCount_le_pow k B R n
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hF1 : (1 : ℝ) ≤ 1 + (FCount k B R n : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) (FCount k B R n)
    linarith
  have hlog0 : 0 ≤ Real.logb 2 (1 + (FCount k B R n : ℝ)) := Real.logb_nonneg (by norm_num) hF1
  have h2k : 0 ≤ Real.logb 2 (2 * k) := Real.logb_nonneg (by norm_num) (by linarith)
  refine ⟨div_nonneg hlog0 (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · unfold rate
    rw [h0, Nat.cast_zero, div_zero]
    exact h2k
  · unfold rate
    rw [div_le_iff₀ (by exact_mod_cast hn)]
    have hbound : (1 : ℝ) + (FCount k B R n : ℝ) ≤ (2 * k) ^ n := by
      have hkn : (FCount k B R n : ℝ) ≤ (k : ℝ) ^ n := by exact_mod_cast hF
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ n := one_le_pow₀ (by linarith)
      have h2 : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ (by norm_num) (by omega)
      calc (1 : ℝ) + (FCount k B R n : ℝ) ≤ 2 * (k : ℝ) ^ n := by linarith
        _ ≤ 2 ^ n * (k : ℝ) ^ n := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (2 * k) ^ n := by rw [mul_pow]
    calc Real.logb 2 (1 + (FCount k B R n : ℝ)) ≤ Real.logb 2 ((2 * k) ^ n) :=
          (Real.logb_le_logb (by norm_num) (by linarith) (by positivity)).mpr hbound
      _ = n * Real.logb 2 (2 * k) := Real.logb_pow _ _ _
      _ = Real.logb 2 (2 * k) * n := mul_comm _ _

/-- The first half of (c) from `H5.cnt`. -/
lemma optC_lower_of_cnt : cnt_stmt.{u} → optC_lower_stmt.{u} := by
  intro hcnt τ _ k hk hev R N hN ht hwf B
  obtain ⟨C, d, T0, hband⟩ := hcnt hk hev hN ht hwf B
  refine limsup_ge_of_frequently (M := Real.logb 2 (2 * k)) (fun n => rate_bdd k B hk R n) ?_
  intro ε hε
  have hev' : ∀ᶠ n in atTop, Real.logb 2 ((k : ℝ) / 2) + hEnt - ε ≤ U7.gLow k d n :=
    (U7.gLow_tendsto k d).eventually_const_le (by linarith)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev'
  rw [frequently_atTop]
  intro a
  obtain ⟨n, hn1, hn2, hn3⟩ := hband (max (max a T0) (max N1 1)) (by omega)
  exact ⟨n, by omega, (hN1 n (by omega)).trans (U7.rate_ge_gLow hk hev (by omega) hn3)⟩

/-- Equality from (b) and the first half of (c) ($R_<$ belongs to the class by (a)). -/
lemma optC_eq_of_optB : optB_stmt → optC_lower_stmt.{0} → optC_eq_stmt := by
  intro hB hL k hk hev B
  apply le_antisymm
  · refine limsup_le_of_eventually (M := Real.logb 2 (2 * k)) (fun n => rate_bdd k B hk _ n) ?_
    intro ε hε
    have h1 : ∀ᶠ n in atTop, U7.gUp k n ≤ Real.logb 2 ((k : ℝ) / 2) + hEnt + ε :=
      (U7.gUp_tendsto k).eventually_le_const (by linarith)
    filter_upwards [h1, eventually_ge_atTop 200] with n hn1 hn2
    exact (U7.rate_le_gUp hk hev B hn2 hB).trans hn1
  · exact hL hk hev (lt_relRecognized hk) (fun x y z h1 h2 => lt_trans h1 h2) wellFounded_lt B

/-- **Corollary `H5.opt*` (c), first half**. -/
theorem optC_lower : optC_lower_stmt.{u} := optC_lower_of_cnt cnt

/-- **Corollary `H5.opt*` (c), second half**. -/
theorem optC_eq : optC_eq_stmt := optC_eq_of_optB optB optC_lower.{0}

end Collatz.Buchi.R3.H5
