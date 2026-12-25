import CollatzProof.Buchi.R3.H7.Defs
import CollatzProof.Buchi.R3.H7.U_L
import CollatzProof.Buchi.R3.H7.U_W

/-!
# Implementation of the module `U_T` of `H7`

The lemma `target_pow2` of the written proof (the common target, base $2^e$), combined with `target` of `F12` (bases that are not powers of 2)
into `target_all`. Upstream are the modules `U_L` (`land_L`) and `U_W` (`mant2`).

Difference from the written proof: $N_0 := F_0 + j_* + (A_0 + 3^{s_0}p)$ (instead of the written proof's $\lceil\log_2(A_0 + 3^{s_0}p)\rceil$,
$2^n > n$ is used; the role is the same, to get $u \ge p$).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H7

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.F12

namespace UT

/-- $\log_{2^e} x = \log_2 x / e$. -/
lemma logb_pow_two (e : ℕ) (x : ℝ) : Real.logb ((2 : ℝ) ^ e) x = Real.logb 2 x / e := by
  unfold Real.logb
  rw [Real.log_pow, div_div, mul_comm]

/-- $\delta_p := \log_k(1 + 1/p)$ lies in $(0, 1]$ ($k \ge 2$, $p \ge 1$). -/
lemma delta_mem {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    0 < Real.logb k (1 + 1 / (p : ℝ)) ∧ Real.logb k (1 + 1 / (p : ℝ)) ≤ 1 := by
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h1p : 0 < 1 / (p : ℝ) := by positivity
  constructor
  · exact Real.logb_pos hkR (by linarith)
  · have h1 : 1 + 1 / (p : ℝ) ≤ k := by
      have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hpR]; exact_mod_cast hp
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h := (Real.logb_le_logb hkR (by positivity) (by linarith)).mpr h1
    rwa [Real.logb_self_eq_one hkR] at h

/-- The lower bound for $u \ge p$: if $2^Fb \le 2^{j_*}(A_0 + 3^{s_0}v)$ and $F \ge j_* + (A_0 + 3^{s_0}p)$, then $v \ge p$. -/
lemma v_ge_p {A s b p v j jstar F : ℕ} (hb : 1 ≤ b) (hj : j ≤ jstar)
    (hF : jstar + (A + 3 ^ s * p) ≤ F) (hT : T^[j] (A + 3 ^ s * v) = 2 ^ F * b) : p ≤ v := by
  have h1 : 2 ^ F * b ≤ 2 ^ jstar * (A + 3 ^ s * v) := by
    rw [← hT]
    calc T^[j] (A + 3 ^ s * v) ≤ 2 ^ j * (A + 3 ^ s * v) := h7_T_iter_le j _
      _ ≤ 2 ^ jstar * (A + 3 ^ s * v) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hj)
  have h2 : 2 ^ F = 2 ^ jstar * 2 ^ (F - jstar) := by rw [← pow_add]; congr 1; omega
  have h3 : 2 ^ (F - jstar) ≤ A + 3 ^ s * v := by
    have h4 : 2 ^ jstar * 2 ^ (F - jstar) ≤ 2 ^ jstar * (A + 3 ^ s * v) := by
      calc 2 ^ jstar * 2 ^ (F - jstar) = 2 ^ F := h2.symm
        _ ≤ 2 ^ F * b := Nat.le_mul_of_pos_right _ hb
        _ ≤ _ := h1
    exact Nat.le_of_mul_le_mul_left h4 (by positivity)
  have h5 : A + 3 ^ s * p < 2 ^ (F - jstar) := by
    calc A + 3 ^ s * p < 2 ^ (A + 3 ^ s * p) := Nat.lt_two_pow_self
      _ ≤ 2 ^ (F - jstar) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6 : 3 ^ s * p < 3 ^ s * v + 1 := by omega
  by_contra hc
  have : 3 ^ s * v + 1 ≤ 3 ^ s * p := by
    have := Nat.mul_le_mul_left (3 ^ s) (show v + 1 ≤ p by omega)
    have h0 : 1 ≤ 3 ^ s := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  omega

end UT

/-- **The lemma `target_pow2`** (written proof): the base-$2^e$ version of `target` of `F12`. -/
theorem target_pow2 {k : ℕ} (hk : PowTwoBase k) {ι : Type*} [Finite ι] [Nonempty ι]
    (ω : ι → List ℕ) (hω : ∀ i, Dig k (ω i)) {L : ℕ} (hL : ∀ i, (ω i).length = L) {p g ν b : ℕ}
    (hp : 1 ≤ p) (hg : 1 ≤ g) (hb : 1 ≤ b) (hb3 : ¬ 3 ∣ b) :
    ∃ C, ∀ F0, ∃ f u, F0 ≤ f ∧ StartsWith k p u ∧ nd k u % g = ν % g ∧
      ∀ i, T^[C] (wv k (ω i) u) = 2 ^ f * b := by
  have hk2 : 2 ≤ k := hk.two_le
  obtain ⟨e, he, hke⟩ := hk
  have hkdec : k = 2 ^ e * 3 ^ 0 * 1 := by rw [hke]; ring
  -- `F12.arm` and `F12.merge` ($\lambda = 1$)
  choose a h ha using fun i => arm hkdec (ω i)
  obtain ⟨d, r, A0, s0, -, -, -, -, -, hmerge⟩ := merge 1 (by norm_num) a h
  -- The arguments of the landing lemma
  set δ : ℝ := Real.logb k (1 + 1 / (p : ℝ)) with hδ
  obtain ⟨hδ0, hδ1⟩ := UT.delta_mem hk2 hp
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set c : ℝ := Real.logb 2 p + e * ((ν : ℝ) - nd k p) + e * δ / 2 with hc
  set η : ℝ := e * δ / 4 with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨jstar, hland⟩ := land_L A0 s0 b r (2 ^ d) (e * g) hb hb3 Nat.one_le_two_pow
    (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) c η hη0
  refine ⟨e * L + d + jstar, fun F0 => ?_⟩
  obtain ⟨v, j, F, hj, hNF, hT, z, hz⟩ := hland (F0 + jstar + (A0 + 3 ^ s0 * p))
  set u := r + 2 ^ d * v with hu
  have hpv : p ≤ v := UT.v_ge_p hb hj (by omega) hT
  have hpu : p ≤ u := by
    have : v ≤ 2 ^ d * v := Nat.le_mul_of_pos_left v (by positivity)
    omega
  have hwin : StartsWith k p u ∧ nd k u % g = ν % g := by
    -- The window (`mant2`)
    refine (mant2 hk2 hp hpu hg).mpr ?_
    have hkR : (k : ℝ) = (2 : ℝ) ^ e := by rw [hke]; push_cast; ring
    have heR0 : (e : ℝ) ≠ 0 := by positivity
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have huR : ((u : ℕ) : ℝ) = (r : ℝ) + ((2 ^ d : ℕ) : ℝ) * v := by rw [hu]; push_cast; ring
    -- $\Psi(u)/g = z + \theta/g$, $\theta := \delta/2 + \epsilon/e$
    set ε : ℝ := Real.logb 2 ((r : ℝ) + ((2 ^ d : ℕ) : ℝ) * v) - c - ((e * g : ℕ) : ℝ) * z with hε
    have hεb : |ε| < η := hz
    set θ : ℝ := δ / 2 + ε / e with hθ
    have hθlo : δ / 4 < θ := by
      have h1 : -η < ε := (abs_lt.mp hεb).1
      have h2 : -(δ / 4) < ε / e := by
        rw [lt_div_iff₀ (by positivity)]; rw [hη] at h1; linarith
      rw [hθ]; linarith
    have hθhi : θ < 3 * δ / 4 := by
      have h1 : ε < η := (abs_lt.mp hεb).2
      have h2 : ε / e < δ / 4 := by
        rw [div_lt_iff₀ (by positivity)]; rw [hη] at h1; linarith
      rw [hθ]; linarith
    have hΨ : (Real.logb k u - Real.logb k p - ((ν : ℝ) - nd k p)) / g = z + θ / g := by
      rw [hkR, UT.logb_pow_two, UT.logb_pow_two, huR]
      have hl : Real.logb 2 ((r : ℝ) + ((2 ^ d : ℕ) : ℝ) * v) =
          ε + c + ((e * g : ℕ) : ℝ) * z := by rw [hε]; ring
      rw [hl, hc, hθ]
      push_cast
      field_simp
      ring
    rw [hΨ]
    have hf : Int.fract ((z : ℝ) + θ / g) = θ / g := by
      rw [Int.fract_eq_iff]
      refine ⟨div_nonneg (by linarith) (by linarith), ?_, z, by ring⟩
      rw [div_lt_one (by linarith)]
      linarith
    rw [hf]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  refine ⟨F - (jstar - j), u, by omega, hwin.1, hwin.2, fun i => ?_⟩
  · -- Padding the number of steps: $C = (j_* - j) + j + d + eL$
    have hC : e * L + d + jstar = (jstar - j) + (j + (d + e * L)) := by omega
    rw [hC, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
    have hai := ha i u
    rw [hL i, one_pow, mul_one] at hai
    rw [hai, hu]
    have hm := hmerge i v
    rw [mul_one, mul_one] at hm
    rw [hm, hT]
    exact h7_T_iter_two_pow_mul (by omega) b

/-- **The common target (every base $k \ge 2$)**: `target` of `F12` (bases that are not powers of 2) combined with `target_pow2`. -/
theorem target_all {k : ℕ} (hk : 2 ≤ k) {ι : Type*} [Finite ι] [Nonempty ι]
    (ω : ι → List ℕ) (hω : ∀ i, Dig k (ω i)) {L : ℕ} (hL : ∀ i, (ω i).length = L) {p g ν b : ℕ}
    (hp : 1 ≤ p) (hg : 1 ≤ g) (hb : 1 ≤ b) (hb3 : ¬ 3 ∣ b) :
    ∃ C, ∀ F0, ∃ f u, F0 ≤ f ∧ StartsWith k p u ∧ nd k u % g = ν % g ∧
      ∀ i, T^[C] (wv k (ω i) u) = 2 ^ f * b := by
  rcases notPowTwo_or_powTwoBase hk with h | h
  · exact target h ω hω hL hp hg hb hb3
  · exact target_pow2 h ω hω hL hp hg hb hb3

end Collatz.Buchi.R3.H7
