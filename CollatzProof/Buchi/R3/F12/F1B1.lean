import CollatzProof.Buchi.R3.F12.F0E

/-!
# Module `F12.F1B1` of `R3/F12` (`F12.f1_land`)

Proves `F12.f1_land`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F12

open Collatz.Buchi Collatz.Buchi.TopShort

/-! ### Auxiliary lemmas (names begin with `f1b1_`) -/

lemma f1b1_wv_append (k : ℕ) (w α : List ℕ) (u : ℕ) :
    wv k (w ++ α) u = wv k w (wv k α u) := by
  unfold wv
  rw [Nat.ofDigits_append, List.length_append, pow_add]
  ring

lemma f1b1_le_wv (k : ℕ) (w : List ℕ) (u : ℕ) : k ^ w.length * u ≤ wv k w u := by
  unfold wv; omega

lemma f1b1_wv_lt {k : ℕ} (hk : 2 ≤ k) {w : List ℕ} (hw : Dig k w) (u : ℕ) :
    wv k w u < k ^ w.length * (u + 1) := by
  unfold wv
  have := Nat.ofDigits_lt_base_pow_length (b := k) (l := w) (by omega) hw
  rw [mul_add, mul_one]; omega

/-- $2^{g}W \equiv -1$ modulo $3^N$ ($3 \nmid W$): 2 is a primitive root modulo $3^N$. -/
lemma f1b1_gg (N W : ℕ) (hW : ¬ 3 ∣ W) : ∃ gg, 3 ^ N ∣ 2 ^ gg * W + 1 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exact ⟨0, by rw [hN, pow_zero]; exact one_dvd _⟩
  have h1 : padicValNat 3 1 = 0 := padicValNat_one_right 3
  have hN' : padicValNat 3 1 + 1 ≤ N := by rw [h1]; omega
  have hW3 : W % 3 = 1 ∨ W % 3 = 2 := by omega
  rcases hW3 with h | h
  · obtain ⟨i, -, hi⟩ := exists_pow_neg_one 1 N (2 * W) one_ne_zero hN' (by rw [h1]; omega)
    refine ⟨2 * i + 1, Nat.dvd_of_mod_eq_zero ?_⟩
    have e : 2 ^ (2 * i + 1) * W = (4 ^ 1) ^ i * (2 * W) := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [e]; exact hi
  · obtain ⟨i, -, hi⟩ := exists_pow_neg_one 1 N W one_ne_zero hN' (by rw [h1]; omega)
    refine ⟨2 * i, Nat.dvd_of_mod_eq_zero ?_⟩
    have e : 2 ^ (2 * i) * W = (4 ^ 1) ^ i * W := by
      rw [pow_mul]; norm_num
    rw [e]; exact hi

lemma f1b1_pow32 (C : ℕ) : ∃ N, ∀ n, N ≤ n → C * 2 ^ n ≤ 3 ^ n := by
  obtain ⟨J, -, hJ⟩ := exists_J C
  refine ⟨J, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact hJ.le
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    have : C * (2 ^ n * 2) = (C * 2 ^ n) * 2 := by ring
    rw [this]
    calc (C * 2 ^ n) * 2 ≤ 3 ^ n * 2 := Nat.mul_le_mul_right _ ih
      _ ≤ 3 ^ n * 3 := Nat.mul_le_mul_left _ (by norm_num)

/-- Composition of merging and steering (steps S1 and S3). -/
lemma f1b1_dyn {k e c k1 : ℕ} (hk : k = 2 ^ e * 3 ^ c * k1) (hk1 : k1 % 2 = 1) {Q : ℕ}
    (hQ : Nat.Coprime Q 6) {ι : Type*} [Finite ι] [Nonempty ι] (ξ : ι → List ℕ) {Nx : ℕ}
    (hL : ∀ i, (ξ i).length = Nx) (hQd : Q ∣ k1 ^ Nx) (ct : ℕ) :
    ∃ d r A s, r < 2 ^ d ∧ 1 ≤ s ∧ A % Q = ct % Q ∧
      ∀ i v, T^[e * Nx + d] (wv k (ξ i) (r + 2 ^ d * v)) = A + 3 ^ s * k1 ^ Nx * v := by
  have hlam : k1 ^ Nx % 2 = 1 := by rw [Nat.pow_mod, hk1, one_pow]; rfl
  choose a h ha using fun i => arm hk (ξ i)
  obtain ⟨d, r, A, s, -, hr, -, -, hs, hM⟩ := merge (k1 ^ Nx) hlam a h
  obtain ⟨ℓ, rs, A', s', hrs, hss, hA', hS⟩ := steer hQ hQd hlam A s ct
  refine ⟨d + ℓ, r + 2 ^ d * rs, A', s', ?_, by omega, hA', ?_⟩
  · have h1 : r + 2 ^ d * rs < 2 ^ d * (rs + 1) := by rw [mul_add, mul_one]; omega
    have h2 : 2 ^ d * (rs + 1) ≤ 2 ^ d * 2 ^ ℓ := Nat.mul_le_mul_left _ hrs
    rw [pow_add]; omega
  · intro i v
    have e1 : e * Nx + (d + ℓ) = ℓ + (d + e * Nx) := by ring
    rw [e1, Function.iterate_add_apply, Function.iterate_add_apply]
    have e2 : r + 2 ^ d * rs + 2 ^ (d + ℓ) * v = r + 2 ^ d * (rs + 2 ^ ℓ * v) := by
      rw [pow_add]; ring
    rw [e2]
    have h0 := ha i (r + 2 ^ d * (rs + 2 ^ ℓ * v))
    rw [hL i] at h0
    rw [h0, hM i, hS v]

/-- If $D u + c^- = E y + c^+$, then for large $y$, $\lvert\log_k u - \log_k y - (\log_k E - \log_k D)\rvert \le \eta$. -/
lemma f1b1_logapprox {k : ℕ} (hk : 2 ≤ k) {D E : ℕ} (hD : 1 ≤ D) (hE : 1 ≤ E) (cp cm P : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ Y0, ∀ y u : ℕ, Y0 ≤ y → D * u + cm = E * y + cp →
      P ≤ u ∧ |Real.logb k u - Real.logb k y - (Real.logb k E - Real.logb k D)| ≤ η := by
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have h1 : 1 < (k : ℝ) ^ η := Real.one_lt_rpow hkR hη
  have h2 : (k : ℝ) ^ (-η) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hkR (by linarith)
  have h2' : 0 < (k : ℝ) ^ (-η) := Real.rpow_pos_of_pos (by linarith) _
  set μ := min ((k : ℝ) ^ η - 1) (1 - (k : ℝ) ^ (-η)) with hμdef
  have hμ : 0 < μ := lt_min (by linarith) (by linarith)
  refine ⟨D * P + cm + 1 + ⌈((cp : ℝ) + cm) / μ⌉₊, fun y u hy hdu => ?_⟩
  have hyE : y ≤ E * y := Nat.le_mul_of_pos_left y hE
  have hPu : P ≤ u := by
    by_contra h
    push Not at h
    have : D * u + D ≤ D * P := by
      have := Nat.mul_le_mul_left D (show u + 1 ≤ P by omega)
      linarith
    omega
  refine ⟨hPu, ?_⟩
  have hyR : ((cp : ℝ) + cm) / μ ≤ y :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈((cp : ℝ) + cm) / μ⌉₊ ≤ y by omega))
  have hcμ : (cp : ℝ) + cm ≤ μ * y := by rwa [div_le_iff₀ hμ, mul_comm] at hyR
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hu0' : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0] at hdu; omega
    · exact h0
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu0'
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hE0 : (0 : ℝ) < E := by exact_mod_cast (show 0 < E by omega)
  have hEy : (y : ℝ) ≤ E * y := by exact_mod_cast hyE
  have hdur : (D : ℝ) * u + cm = E * y + cp := by exact_mod_cast hdu
  have hcp0 : (0 : ℝ) ≤ cp := Nat.cast_nonneg _
  have hcm0 : (0 : ℝ) ≤ cm := Nat.cast_nonneg _
  have hμ1 : μ ≤ (k : ℝ) ^ η - 1 := min_le_left _ _
  have hμ2 : μ ≤ 1 - (k : ℝ) ^ (-η) := min_le_right _ _
  have hup : (D : ℝ) * u ≤ (E * y) * (k : ℝ) ^ η := by
    have h3 : (cp : ℝ) ≤ ((k : ℝ) ^ η - 1) * (E * y) := by
      have : μ * y ≤ ((k : ℝ) ^ η - 1) * (E * y) :=
        mul_le_mul hμ1 hEy hy0.le (by linarith)
      linarith
    nlinarith
  have hlo : (E * y) * (k : ℝ) ^ (-η) ≤ (D : ℝ) * u := by
    have h3 : (cm : ℝ) ≤ (1 - (k : ℝ) ^ (-η)) * (E * y) := by
      have : μ * y ≤ (1 - (k : ℝ) ^ (-η)) * (E * y) :=
        mul_le_mul hμ2 hEy hy0.le (by linarith)
      linarith
    nlinarith
  have hl1 := Real.logb_le_logb_of_le hkR (by positivity) hup
  have hl2 := Real.logb_le_logb_of_le hkR (by positivity) hlo
  have hkpos : (0 : ℝ) < k := by linarith
  have hkne : (k : ℝ) ≠ 1 := by linarith
  rw [Real.logb_mul hD0.ne' hu0.ne', Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul hE0.ne' hy0.ne', Real.logb_rpow hkpos hkne] at hl1 hl2
  rw [abs_le]
  constructor <;> linarith

/-- The rotation window (steps S4 and S13): choosing $t \ge T_0$ and $\eta > 0$, if $y$ begins with $kp$,
$\lvert y\rvert \equiv \nu_y \pmod g$, and $\log_k u$ is within $\eta$ of $\log_k y + O_1t\beta + c_1$, then
$u$ begins with $p$ and $\lvert u\rvert \equiv \lvert p\rvert \pmod g$. -/
lemma f1b1_window {k p g : ℕ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hg : 1 ≤ g) (νy : ℕ) {β : ℝ}
    (hβ : Irrational β) (c1 : ℝ) {O1 : ℕ} (hO1 : 1 ≤ O1) (T0 : ℕ) :
    ∃ t, T0 ≤ t ∧ ∃ η : ℝ, 0 < η ∧ ∀ y u : ℕ, p ≤ u → StartsWith k (k * p + 0) y →
      nd k y % g = νy % g →
      |Real.logb k u - Real.logb k y - (((O1 * t : ℕ) : ℝ) * β + c1)| ≤ η →
      StartsWith k p u ∧ nd k u % g = nd k p % g := by
  have hpp1 : 1 ≤ k * p + 0 := by nlinarith
  have hppgt : p < k * p + 0 := by nlinarith
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hg1R : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hppR : (0 : ℝ) < ((k * p + 0 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k * p + 0 by omega)
  have hppgtR : (p : ℝ) < ((k * p + 0 : ℕ) : ℝ) := by exact_mod_cast hppgt
  set ℓx := Real.logb k (1 + 1 / (p : ℝ)) / g with hℓx
  set ℓy := Real.logb k (1 + 1 / ((k * p + 0 : ℕ) : ℝ)) / g with hℓy
  have hinv : 1 / ((k * p + 0 : ℕ) : ℝ) < 1 / (p : ℝ) := one_div_lt_one_div_of_lt hpR hppgtR
  have hinv0 : 0 < 1 / ((k * p + 0 : ℕ) : ℝ) := by positivity
  have hℓ : ℓy < ℓx :=
    div_lt_div_of_pos_right (Real.logb_lt_logb hkR (by linarith) (by linarith)) hgR
  have hℓy0 : 0 < ℓy := div_pos (Real.logb_pos hkR (by linarith)) hgR
  have hℓx1 : ℓx < 1 := by
    have hp1 : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_one hpR]; exact_mod_cast hp
    have h2 : Real.logb k (1 + 1 / (p : ℝ)) ≤ Real.logb k 2 :=
      Real.logb_le_logb_of_le hkR (by positivity) (by linarith)
    have h3 : Real.logb k 2 < 1 := by
      rw [← Real.logb_self_eq_one hkR]
      exact Real.logb_lt_logb hkR (by norm_num) (by exact_mod_cast (show 2 < k by omega))
    have hpinv : (0:ℝ) < 1 / (p : ℝ) := by positivity
    have h4 : 0 ≤ Real.logb k (1 + 1 / (p : ℝ)) := (Real.logb_pos hkR (by linarith)).le
    calc ℓx ≤ Real.logb k (1 + 1 / (p : ℝ)) := div_le_self h4 hg1R
      _ < 1 := by linarith
  set δ := ℓx - ℓy with hδ
  have hδ0 : 0 < δ := by linarith
  set cst := (c1 + Real.logb k ((k * p + 0 : ℕ) : ℝ) + ((νy : ℝ) - nd k (k * p + 0)) -
    Real.logb k p) / g with hcst
  set α := (O1 : ℝ) * β / g with hαdef
  have hα : Irrational α := (hβ.natCast_mul (by omega)).div_natCast (by omega)
  obtain ⟨t, ht, hft⟩ := rot hα cst (δ / 3) (2 * δ / 3) (by linarith) (by linarith) (by linarith) T0
  refine ⟨t, ht, g * δ / 4, div_pos (mul_pos hgR hδ0) (by norm_num), ?_⟩
  intro y u hpu hys hyn he
  have hyp : k * p + 0 ≤ y := by
    obtain ⟨w', -, rfl⟩ := hys
    unfold wv
    have : k * p + 0 ≤ k ^ w'.length * (k * p + 0) :=
      Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    omega
  have hθy := (mant hk hpp1 hyp hg).mp ⟨hys, hyn⟩
  apply (mant hk hp hpu hg).mpr
  set θy := (Real.logb k y - Real.logb k ((k * p + 0 : ℕ) : ℝ) - ((νy : ℝ) - nd k (k * p + 0))) / g
    with hθydef
  set θx := (Real.logb k u - Real.logb k p - (((nd k p : ℕ) : ℝ) - nd k p)) / g with hθxdef
  set E := Real.logb k u - Real.logb k y - (((O1 * t : ℕ) : ℝ) * β + c1) with hE
  have key : θx = θy + (cst + t * α) + E / g := by
    rw [hθxdef, hθydef, hcst, hαdef, hE]
    push_cast
    field_simp
    ring
  have hEg : |E / g| ≤ δ / 4 := by
    rw [abs_div, abs_of_pos hgR, div_le_iff₀ hgR]
    linarith
  rw [abs_le] at hEg
  have hfy0 : 0 ≤ Int.fract θy := Int.fract_nonneg _
  have hfr : Int.fract θx = Int.fract θy + Int.fract (cst + t * α) + E / g := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith [hft.1], by linarith [hft.2], ⌊θy⌋ + ⌊cst + t * α⌋, ?_⟩
    rw [key]
    push_cast
    have h1 := Int.self_sub_fract θy
    have h2 := Int.self_sub_fract (cst + t * α)
    linarith
  rw [hfr]
  linarith [hft.2]

/-- The product of a power of 3 and a power of an odd number `k1` is coprime to 2. -/
lemma f1b1_cop2 {k1 : ℕ} (hk1 : ¬ 2 ∣ k1) (a b : ℕ) : Nat.Coprime (3 ^ a * k1 ^ b) 2 := by
  apply Nat.Coprime.mul_left
  · exact Nat.Coprime.pow_left _ (by norm_num)
  · exact Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hk1).symm

/-- **`F12.f1_land`** (steps S1–S5 and S13, module `F12.F1B1`): merge the family of $x$, choose $g$ and $n$, and return the residue imposed on $y$
(the class $Y_x$ modulo $3^{R_3}\ell_x$). For every sufficiently large $y$ satisfying that residue, the prefix $pp'$ and the digit-count class,
there is $x$ with $T^t x = y$ ($K \le t \le C_x$), $a < x$ and $R(a, x)$ for every $a$ in $F$, and $x(p+1) < y$.
The returned residue satisfies the hypotheses of `F12.f1_ycons` (it can be pinned by $\omega_{\mathrm{hi}}$; for $3 \nmid k$ it can be passed to `F12.f1_pin3`). -/
theorem f1_land {τ : Type*} [Fintype τ] {k : ℕ} (hk : NotPowTwo k) {B K : ℕ} (hK : 1 ≤ K)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) {p dstar : ℕ} (hp : 1 ≤ p)
    (hq : Recurrent (dstep N) (fun d => d < k) (topSt N k p)) (hd : Nat.Coprime dstar k)
    {g : ℕ} (hg : LoopGen (dstep N) (fun d => d < k) (topSt N k p) g)
    {F : Finset ℕ} {w : List ℕ} (hF : WellFormed k B p dstar R F w) (κ : List ℕ) (hκ : Dig k κ)
    (c0 : ℕ) :
    ∃ p' R3 lx j Yx Y0 Cx, p' < k ∧ Nat.Coprime lx 3 ∧ lx ∣ k ^ j ∧ (3 ∣ k → 3 ^ R3 ∣ k ^ j) ∧
      c0 ≤ R3 ∧ 1 ≤ R3 ∧
      Yx ≡ Nat.ofDigits k (w ++ κ) [MOD Nat.gcd (3 ^ R3 * lx) (k ^ (w.length + κ.length))] ∧
      (¬ 3 ∣ k → Yx ≡ wv k w p [MOD 3 ^ c0]) ∧
      ∀ y, Y0 ≤ y → y ≡ Yx [MOD 3 ^ R3 * lx] → StartsWith k (k * p + p') y →
        nd k y % g = (w.length + nd k p) % g →
        ∃ x t, T^[t] x = y ∧ K ≤ t ∧ t ≤ Cx ∧ (∀ a ∈ F, a < x ∧ R x a) ∧ x * (p + 1) < y := by
  classical
  clear hq hκ
  have hk2 : 2 ≤ k := hk.1
  have hk3 : 3 ≤ k := by
    have h := hk.2 1
    rw [pow_one] at h
    omega
  obtain ⟨hwd, hFa, hhead, hI3⟩ := hF
  -- decomposition of the base k = 2^e 3^c k1
  obtain ⟨e, k', hk'2, hke⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show k ≠ 0 by omega) 2 (by norm_num)
  have hk'0 : k' ≠ 0 := by rintro rfl; omega
  obtain ⟨c, k1, hk13, hk'e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk'0 3 (by norm_num)
  have hkd : k = 2 ^ e * 3 ^ c * k1 := by rw [hke, hk'e, mul_assoc]
  have hk12 : ¬ 2 ∣ k1 := fun h => hk'2 (hk'e ▸ Dvd.dvd.mul_left h _)
  have hk1odd : k1 % 2 = 1 := by omega
  have hk1d : k1 ∣ k := ⟨2 ^ e * 3 ^ c, by rw [hkd]; ring⟩
  have hk1cop3 : Nat.Coprime k1 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hk13).symm
  have hk1cop2 : Nat.Coprime k1 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hk12).symm
  have hc0 : ¬ 3 ∣ k → c = 0 := by
    intro h3
    by_contra hc
    exact h3 ((dvd_pow_self 3 hc).trans ⟨2 ^ e * k1, by rw [hkd]; ring⟩)
  -- the generator of the periods and the common length (S1)
  set q := topSt N k p with hqdef
  obtain ⟨hg1, -, hgL⟩ := hg
  obtain ⟨Λ, hΛ, hρ⟩ := hgL q ⟨0, [], by simp, rfl, rfl⟩ κ.length
  let ι := {σ : Set τ // ∃ n, g ∣ n ∧ ReachIn (dstep N) (fun d => d < k) q n σ}
  have : Finite ι := inferInstance
  have : Nonempty ι := ⟨⟨q, 0, dvd_zero _, [], by simp, rfl, rfl⟩⟩
  choose ρ hρd hρl hρf using fun σ : ι => hρ σ.1 σ.2
  set M1 := w.length + κ.length with hM1
  obtain ⟨Nx, hNx⟩ : ∃ Nx, Nx = w.length + Λ := ⟨_, rfl⟩
  let ξ : ι → List ℕ := fun σ => w ++ (ρ σ).reverse
  have hξL : ∀ σ, (ξ σ).length = Nx := by
    intro σ; simp [ξ, hρl σ, hNx]
  have hξd : ∀ σ, Dig k (ξ σ) := by
    intro σ
    refine Dig.append hwd ?_
    intro d hd
    exact hρd σ d (List.mem_reverse.mp hd)
  have hM1Nx : M1 ≤ Nx := by omega
  set Q1 := k1 ^ M1 with hQ1
  have hQ1d : Q1 ∣ k1 ^ Nx := pow_dvd_pow k1 hM1Nx
  have hQ1cop6 : Nat.Coprime Q1 6 := by
    have : (6 : ℕ) = 2 * 3 := by norm_num
    rw [this]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_left _ hk1cop2) (Nat.Coprime.pow_left _ hk1cop3)
  -- S2: the exponent of 2^gg
  set W := Nat.ofDigits k (w ++ κ) with hW
  obtain ⟨gg, hgg3, hggp⟩ : ∃ gg, (3 ∣ k → 3 ^ (c * M1) ∣ 2 ^ gg * W + 1) ∧
      (¬ 3 ∣ k → 3 ^ c0 ∣ 2 ^ gg * wv k w p + 1) := by
    by_cases h3 : 3 ∣ k
    · obtain ⟨w0, hw0⟩ : ∃ w0, w = dstar :: w0 := by
        cases w with
        | nil => simp at hhead
        | cons a w0 => simp at hhead; exact ⟨w0, by rw [hhead]⟩
      have hW3 : ¬ 3 ∣ W := by
        intro h
        have hdk : ¬ 3 ∣ dstar := by
          intro h'
          have := Nat.dvd_gcd h' h3
          rw [hd] at this
          omega
        apply hdk
        have e1 : W = dstar + k * Nat.ofDigits k (w0 ++ κ) := by
          rw [hW, hw0, List.cons_append, Nat.ofDigits_cons]
        rw [e1] at h
        exact (Nat.dvd_add_left (Dvd.dvd.mul_right h3 _)).mp h
      obtain ⟨gg, hgg⟩ := f1b1_gg (c * M1) W hW3
      exact ⟨gg, fun _ => hgg, fun h => absurd h3 h⟩
    · obtain ⟨gg, hgg⟩ := f1b1_gg c0 (wv k w p) (hI3 h3)
      exact ⟨gg, fun h => absurd h h3, fun _ => hgg⟩
  -- S1 and S3: merging and steering
  obtain ⟨d', r', A', s', hr', hs', hA', hT⟩ :=
    f1b1_dyn hkd hk1odd hQ1cop6 ξ hξL hQ1d (2 ^ gg * W)
  set lam := k1 ^ Nx with hlam
  have hlam1 : 1 ≤ lam := Nat.one_le_pow _ _ (by omega)
  set O1 := Nat.totient Q1 with hO1
  have hO1pos : 1 ≤ O1 := Nat.totient_pos.mpr (pow_pos (by omega) _)
  -- S4: n (rotation)
  obtain ⟨N1, hN1⟩ := f1b1_pow32 (2 * k ^ Nx * 2 ^ (d' + gg) * (p + 1))
  set c1 : ℝ := ((d' + gg : ℕ) : ℝ) * Real.logb k 2 - (s' : ℝ) * Real.logb k 3 - Real.logb k lam
    with hc1
  obtain ⟨t, ht0, η, hη, hwin⟩ := f1b1_window hk3 hp hg1 (w.length + nd k p)
    (irr_logb_two_thirds hk2) c1 hO1pos (K + c0 + c * M1 + N1)
  set n := O1 * t with hn
  have hnt : t ≤ n := Nat.le_mul_of_pos_left t hO1pos
  have hnK : K ≤ n := by omega
  have hnc0 : c0 ≤ n := by omega
  have hncM : c * M1 ≤ n := by omega
  have hnN1 : N1 ≤ n := by omega
  -- S5: the target residue of y
  set R3 := n + s' with hR3
  set M := 3 ^ R3 * lam with hM
  have hMeq : M = 3 ^ n * (3 ^ s' * lam) := by rw [hM, hR3, pow_add, mul_assoc]
  have hMpos : 0 < M := by positivity
  have hcopM2 : Nat.Coprime M 2 := f1b1_cop2 hk12 R3 Nx
  have hcop2M : Nat.Coprime (2 ^ (n + gg)) M := Nat.Coprime.pow_left _ hcopM2.symm
  have hcop32 : ∀ a b : ℕ, Nat.Coprime (3 ^ a) (2 ^ b) := fun a b => Nat.Coprime.pow a b (by norm_num)
  obtain ⟨Yx, -, hYx⟩ :=
    Nat.exists_mul_mod_eq_of_coprime (3 ^ n * (A' + 1) + M * 2 ^ n - 2 ^ n) hcop2M hMpos.ne'
  have hkey : ∀ Y, Y ≡ Yx [MOD M] → 2 ^ n * (2 ^ gg * Y + 1) ≡ 3 ^ n * (A' + 1) [MOD M] := by
    intro Y hY
    have h1 : 2 ^ (n + gg) * Y ≡ 3 ^ n * (A' + 1) + M * 2 ^ n - 2 ^ n [MOD M] :=
      (Nat.ModEq.mul_left _ hY).trans hYx
    have h2 := Nat.ModEq.add_right (2 ^ n) h1
    have e1 : 2 ^ n * (2 ^ gg * Y + 1) = 2 ^ (n + gg) * Y + 2 ^ n := by rw [pow_add]; ring
    have hM2 : 2 ^ n ≤ M * 2 ^ n := Nat.le_mul_of_pos_left _ hMpos
    have e2 : 3 ^ n * (A' + 1) + M * 2 ^ n - 2 ^ n + 2 ^ n = 3 ^ n * (A' + 1) + M * 2 ^ n := by
      omega
    rw [e1]
    rw [e2] at h2
    refine h2.trans ?_
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  have hdiv3 : ∀ Y, Y ≡ Yx [MOD M] → 3 ^ n ∣ 2 ^ gg * Y + 1 := by
    intro Y hY
    have h := hkey Y hY
    rw [hMeq] at h
    have h' := Nat.ModEq.of_mul_right _ h
    have h0 : 3 ^ n ∣ 2 ^ n * (2 ^ gg * Y + 1) :=
      Nat.modEq_zero_iff_dvd.mp (h'.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
    exact Nat.Coprime.dvd_of_dvd_mul_left (hcop32 n n) h0
  -- (b): Yx ≡ [κw] modulo Q1
  have hcQ : Yx ≡ W [MOD Q1] := by
    have hQM : Q1 ∣ M := hQ1d.trans (dvd_mul_left _ _)
    have h := (hkey Yx (Nat.ModEq.refl _)).of_dvd hQM
    have hcop2Q : Nat.Coprime 2 Q1 :=
      Nat.Coprime.symm (Nat.Coprime.pow_left _ hk1cop2)
    have hcop3Q : Nat.Coprime 3 Q1 :=
      Nat.Coprime.symm (Nat.Coprime.pow_left _ hk1cop3)
    have h2n : 2 ^ n ≡ 1 [MOD Q1] := by
      rw [hn, pow_mul]
      simpa using (Nat.ModEq.pow_totient hcop2Q).pow t
    have h3n : 3 ^ n ≡ 1 [MOD Q1] := by
      rw [hn, pow_mul]
      simpa using (Nat.ModEq.pow_totient hcop3Q).pow t
    have h4 : 2 ^ gg * Yx + 1 ≡ A' + 1 [MOD Q1] := by
      have := ((h2n.mul_right (2 ^ gg * Yx + 1)).symm.trans h).trans (h3n.mul_right (A' + 1))
      simpa using this
    have h5 : 2 ^ gg * Yx ≡ 2 ^ gg * W [MOD Q1] := (Nat.ModEq.add_right_cancel' 1 h4).trans hA'
    exact Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.symm (Nat.Coprime.pow_left _ hcop2Q)) h5
  -- (c): Yx ≡ [κw] modulo 3^(c M1)
  have hc3 : Yx ≡ W [MOD 3 ^ (c * M1)] := by
    by_cases h3 : 3 ∣ k
    · have ha : 3 ^ (c * M1) ∣ 2 ^ gg * Yx + 1 :=
        (pow_dvd_pow 3 hncM).trans (hdiv3 Yx (Nat.ModEq.refl _))
      have h5 : 2 ^ gg * Yx + 1 ≡ 2 ^ gg * W + 1 [MOD 3 ^ (c * M1)] :=
        (Nat.modEq_zero_iff_dvd.mpr ha).trans (Nat.modEq_zero_iff_dvd.mpr (hgg3 h3)).symm
      exact Nat.ModEq.cancel_left_of_coprime (hcop32 _ _) (Nat.ModEq.add_right_cancel' 1 h5)
    · rw [hc0 h3, zero_mul, pow_zero]
      exact Nat.modEq_one
  have hcG : Yx ≡ W [MOD Nat.gcd M (k ^ M1)] := by
    have hboth : Yx ≡ W [MOD 3 ^ (c * M1) * Q1] :=
      (Nat.modEq_and_modEq_iff_modEq_mul
        (Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ hk1cop3.symm))).mp ⟨hc3, hcQ⟩
    apply hboth.of_dvd
    have hkM : k ^ M1 = 2 ^ (e * M1) * (3 ^ (c * M1) * Q1) := by
      rw [hkd, mul_pow, mul_pow, ← pow_mul, ← pow_mul, hQ1]; ring
    have hG1 : Nat.Coprime (Nat.gcd M (k ^ M1)) (2 ^ (e * M1)) :=
      Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) hcopM2)
    refine Nat.Coprime.dvd_of_dvd_mul_left hG1 ?_
    rw [← hkM]
    exact Nat.gcd_dvd_right _ _
  -- ¬ 3 ∣ k: Yx ≡ w(p) modulo 3^c0
  have hc3p : ¬ 3 ∣ k → Yx ≡ wv k w p [MOD 3 ^ c0] := by
    intro h3
    have ha : 3 ^ c0 ∣ 2 ^ gg * Yx + 1 :=
      (pow_dvd_pow 3 hnc0).trans (hdiv3 Yx (Nat.ModEq.refl _))
    have h5 : 2 ^ gg * Yx + 1 ≡ 2 ^ gg * wv k w p + 1 [MOD 3 ^ c0] :=
      (Nat.modEq_zero_iff_dvd.mpr ha).trans (Nat.modEq_zero_iff_dvd.mpr (hggp h3)).symm
    exact Nat.ModEq.cancel_left_of_coprime (hcop32 _ _) (Nat.ModEq.add_right_cancel' 1 h5)
  -- preparation for S13: size estimates
  have hD1 : 1 ≤ 3 ^ (n + s') * lam := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hE1 : 1 ≤ 2 ^ (n + (d' + gg)) := Nat.one_le_two_pow
  obtain ⟨Y0', hY0'⟩ := f1b1_logapprox hk2 hD1 hE1 (3 ^ (n + s') * lam * r' + 2 ^ (d' + n))
    (2 ^ d' * 3 ^ n * (A' + 1)) p hη
  have hEDlog : Real.logb k ((2 ^ (n + (d' + gg)) : ℕ) : ℝ) -
      Real.logb k ((3 ^ (n + s') * lam : ℕ) : ℝ) = ((n : ℕ) : ℝ) * Real.logb k (2 / 3) + c1 := by
    have hlam0 : (lam : ℝ) ≠ 0 := by exact_mod_cast (show lam ≠ 0 by omega)
    push_cast
    rw [Real.logb_pow, Real.logb_mul (by positivity) hlam0, Real.logb_pow,
      Real.logb_div (by norm_num) (by norm_num), hc1]
    push_cast
    ring
  refine ⟨0, R3, lam, Nx + R3, Yx, Y0' + 3 ^ n * (A' + 1) + 1, gg + n + (e * Nx + d'),
    by omega, Nat.Coprime.pow_left _ hk1cop3, ?_, ?_, by omega, by omega, hcG, hc3p, ?_⟩
  · exact (pow_dvd_pow_of_dvd hk1d Nx).trans (pow_dvd_pow k (by omega))
  · intro h3
    exact (pow_dvd_pow_of_dvd h3 R3).trans (pow_dvd_pow k (by omega))
  intro y hyY0 hyc hys hyn
  have hy1 : 1 ≤ y := by omega
  -- the claim of S5: Z is an integer and Z ≡ A'
  obtain ⟨m, hm⟩ := hdiv3 y hyc
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hm; omega
    · exact h0
  have hmod : 2 ^ n * m ≡ A' + 1 [MOD 3 ^ s' * lam] := by
    have h := hkey y hyc
    rw [hMeq, hm] at h
    have e1 : 2 ^ n * (3 ^ n * m) = 3 ^ n * (2 ^ n * m) := by ring
    rw [e1] at h
    exact Nat.ModEq.mul_left_cancel' (by positivity) h
  have h2m : 1 ≤ 2 ^ n * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 ^ n * m - 1 := ⟨_, rfl⟩
  have hZ1 : Z + 1 = 2 ^ n * m := by omega
  have h3Z : 3 ^ n * (Z + 1) = 2 ^ n * (2 ^ gg * y + 1) := by rw [hZ1, hm]; ring
  have hZA : A' ≤ Z := by
    have h1 : y + 1 ≤ 2 ^ gg * y + 1 := by
      have := Nat.le_mul_of_pos_left y (show 0 < 2 ^ gg by positivity); omega
    have h2 : 2 ^ gg * y + 1 ≤ 2 ^ n * (2 ^ gg * y + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h3 : 3 ^ n * (A' + 1) < 3 ^ n * (Z + 1) := by omega
    have := Nat.lt_of_mul_lt_mul_left h3
    omega
  have hZmod : Z ≡ A' [MOD 3 ^ s' * lam] :=
    Nat.ModEq.add_right_cancel' 1 (by rw [hZ1]; exact hmod)
  obtain ⟨v', hv'⟩ := (Nat.modEq_iff_dvd' hZA).mp hZmod.symm
  have hZv : Z = A' + 3 ^ s' * lam * v' := by omega
  -- u_x and x
  obtain ⟨u, hu⟩ : ∃ u, u = r' + 2 ^ d' * v' := ⟨_, rfl⟩
  have hid : 3 ^ (n + s') * lam * u + 2 ^ d' * 3 ^ n * (A' + 1) =
      2 ^ (n + (d' + gg)) * y + (3 ^ (n + s') * lam * r' + 2 ^ (d' + n)) := by
    zify at hZv hZ1 hm hu ⊢
    rw [hu]
    linear_combination (-(2 ^ d' * 3 ^ n : ℤ)) * hZv + (2 ^ d' * 3 ^ n : ℤ) * hZ1 -
      (2 ^ d' * 2 ^ n : ℤ) * hm
  obtain ⟨hpu, habs⟩ := hY0' y u (by omega) hid
  rw [hEDlog] at habs
  obtain ⟨hst, hnd⟩ := hwin y u hpu hys hyn habs
  obtain ⟨α, hαd, hαu⟩ := hst
  have hts := topSt_wv hk2 N hαd hp
  rw [← hαu] at hts
  have hgα : g ∣ α.length := by
    rw [hts.2] at hnd
    have h1 : nd k p + α.length ≡ nd k p + 0 [MOD g] := by rw [add_zero]; exact hnd
    exact (Nat.modEq_zero_iff_dvd).mp (Nat.ModEq.add_left_cancel' _ h1)
  let σx : ι := ⟨topSt N k u, α.length, hgα, α.reverse,
    fun d hd => hαd d (List.mem_reverse.mp hd), by simp, hts.1.symm⟩
  have hu1 : 1 ≤ u := by omega
  set V := wv k (ρ σx).reverse u with hV
  have hxV : wv k (ξ σx) u = wv k w V := f1b1_wv_append k w _ u
  have hρrd : Dig k (ρ σx).reverse := fun d hd => hρd σx d (List.mem_reverse.mp hd)
  have htopV : topSt N k V = topSt N k p := by
    rw [hV, (topSt_wv hk2 N hρrd hu1).1, List.reverse_reverse]
    exact hρf σx
  have hV1 : 1 ≤ V := by
    have := f1b1_le_wv k (ρ σx).reverse u
    have : u ≤ k ^ (ρ σx).reverse.length * u :=
      Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    omega
  refine ⟨wv k (ξ σx) u, gg + n + (e * Nx + d'), ?_, by omega, le_rfl, ?_, ?_⟩
  · -- S13: T^t x = y
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hu, hT σx v', ← hZv, hZ]
    rw [AutoWF.T_iter_mersenne_mul n m hm1 n le_rfl, Nat.sub_self, pow_zero, mul_one]
    have : 3 ^ n * m - 1 = 2 ^ gg * y := by omega
    rw [this, T_iter_two_pow_mul]
  · -- checks 2 and 3: R(a, x) and a < x
    intro a ha
    obtain ⟨hga, hak, hRa⟩ := hFa a ha
    have ha1 : 1 ≤ a := hga.1.1
    rw [hxV]
    refine ⟨?_, (pres hk2 hN hwd hV1 hp ha1 hak htopV).mpr hRa⟩
    have h1 := f1b1_le_wv k w V
    have h2 : k ^ w.length ≤ k ^ w.length * V := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · -- check 4: x (p + 1) < y
    have hxlt : wv k (ξ σx) u < k ^ Nx * (u + 1) := by
      have := f1b1_wv_lt hk2 (hξd σx) u
      rwa [hξL σx] at this
    have hu2 : u + 1 ≤ 2 ^ d' * (Z + 1) := by
      have h1 : v' ≤ Z := by
        have : v' ≤ 3 ^ s' * lam * v' := Nat.le_mul_of_pos_left _ (by positivity)
        omega
      have h2 : r' + 1 ≤ 2 ^ d' := hr'
      have h3 : 2 ^ d' * (v' + 1) ≤ 2 ^ d' * (Z + 1) := Nat.mul_le_mul_left _ (by omega)
      have h4 : 2 ^ d' * (v' + 1) = 2 ^ d' * v' + 2 ^ d' := by ring
      rw [hu]
      omega
    have hy2 : 2 ^ gg * y + 1 ≤ 2 * 2 ^ gg * y := by
      have : 1 ≤ 2 ^ gg * y := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h4 : 2 * 2 ^ gg * y = 2 ^ gg * y + 2 ^ gg * y := by ring
      omega
    have hC := hN1 n hnN1
    have hlt : 3 ^ n * (wv k (ξ σx) u * (p + 1)) < 3 ^ n * y := by
      calc 3 ^ n * (wv k (ξ σx) u * (p + 1))
          < 3 ^ n * (k ^ Nx * (u + 1) * (p + 1)) := by
            apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
            exact Nat.mul_lt_mul_of_pos_right hxlt (by omega)
        _ ≤ 3 ^ n * (k ^ Nx * (2 ^ d' * (Z + 1)) * (p + 1)) := by
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_left _ hu2
        _ = k ^ Nx * 2 ^ d' * (p + 1) * (3 ^ n * (Z + 1)) := by ring
        _ = k ^ Nx * 2 ^ d' * (p + 1) * (2 ^ n * (2 ^ gg * y + 1)) := by rw [h3Z]
        _ ≤ k ^ Nx * 2 ^ d' * (p + 1) * (2 ^ n * (2 * 2 ^ gg * y)) := by
            apply Nat.mul_le_mul_left
            exact Nat.mul_le_mul_left _ hy2
        _ = (2 * k ^ Nx * 2 ^ (d' + gg) * (p + 1)) * 2 ^ n * y := by rw [pow_add]; ring
        _ ≤ 3 ^ n * y := Nat.mul_le_mul_right _ hC
    exact Nat.lt_of_mul_lt_mul_left hlt

end Collatz.Buchi.R3.F12
