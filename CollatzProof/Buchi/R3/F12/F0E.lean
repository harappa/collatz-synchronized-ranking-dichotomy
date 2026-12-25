import CollatzProof.Buchi.R3.F12.F0A
import CollatzProof.Buchi.R3.F12.F0B
import CollatzProof.Buchi.R3.F12.F0C
import CollatzProof.Buchi.R3.F12.F0D

/-!
# Module `F12.F0E` of `R3/F12` (`F12.target`)

Proves `F12.target`.

Outline of the proof: `F12.arm` (the arms) → `F12.merge` (merging with $\lambda = k''^L$) →
`F12.steer` (moving the constant to the target class modulo $\lambda$) → `F12.tail_odd` ($\mu = v_3(\mathrm{ord}_\lambda 2) + 1$ odd steps,
making the constant $-1$ modulo $3^\mu$) → `F12.exp_crt` ($2^fb \equiv A'' \pmod{3^S\lambda}$ along an arithmetic progression of $f$).
The mantissa condition does not use `F12.mant`: the real number $x_f = Qb2^f/P$ is put into the window $(p + 1/4, p + 3/4)k^m$ (`F12.rot`), and
$\lvert u - x_f\rvert \le R_0 + QA''/P \le k^m/4$ gives $u \in [pk^m, (p+1)k^m)$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F12

open Collatz.Buchi Collatz.Buchi.TopShort

/-- Decomposition of the base, $k = 2^e3^ck''$ with $\gcd(k'', 6) = 1$. -/
private lemma decomp_k {k : ℕ} (hk : 2 ≤ k) :
    ∃ e c k'', k = 2 ^ e * 3 ^ c * k'' ∧ Nat.Coprime k'' 6 := by
  have hk0 : k ≠ 0 := by omega
  have h1 := Nat.ordProj_mul_ordCompl_eq_self k 2
  have hc2' : Nat.Coprime 2 (k / 2 ^ k.factorization 2) := Nat.coprime_ordCompl Nat.prime_two hk0
  set k1 := k / 2 ^ k.factorization 2 with hk1def
  have hk10 : k1 ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; omega
  have h2 := Nat.ordProj_mul_ordCompl_eq_self k1 3
  have hc3 : Nat.Coprime 3 (k1 / 3 ^ k1.factorization 3) := Nat.coprime_ordCompl Nat.prime_three hk10
  set k'' := k1 / 3 ^ k1.factorization 3
  have hc2 : Nat.Coprime 2 k'' := hc2'.coprime_dvd_right (Dvd.intro_left _ h2)
  refine ⟨k.factorization 2, k1.factorization 3, k'', ?_, ?_⟩
  · rw [mul_assoc, h2, h1]
  · rw [show (6 : ℕ) = 2 * 3 by norm_num]
    exact Nat.Coprime.mul_right hc2.symm hc3.symm

/-- $2^{m_0}b \equiv -1$ modulo $3^N$ ($3 \nmid b$). -/
private lemma exists_m0 {b : ℕ} (hb3 : ¬ 3 ∣ b) (N : ℕ) (hN : 1 ≤ N) :
    ∃ m0, (2 ^ m0 * b + 1) % 3 ^ N = 0 := by
  have hv : padicValNat 3 1 = 0 := padicValNat_one_right 3
  rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with h | h
  · obtain ⟨i, -, hi⟩ := exists_pow_neg_one 1 N (2 * b) one_ne_zero (by rw [hv]; omega)
      (by rw [hv]; omega)
    refine ⟨2 * i + 1, ?_⟩
    have e : 2 ^ (2 * i + 1) * b = (4 ^ 1) ^ i * (2 * b) := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [e]; exact hi
  · obtain ⟨i, -, hi⟩ := exists_pow_neg_one 1 N b one_ne_zero (by rw [hv]; omega)
      (by rw [hv]; omega)
    refine ⟨2 * i, ?_⟩
    have e : 2 ^ (2 * i) * b = (4 ^ 1) ^ i * b := by
      rw [pow_mul]; norm_num
    rw [e]; exact hi

/-- Number of digits: if $pk^m \le u < (p+1)k^m$ and $p \ge 1$, then $\lvert u\rvert = \lvert p\rvert + m$. -/
private lemma nd_of_bounds {k p m u : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (h1 : p * k ^ m ≤ u)
    (h2 : u < (p + 1) * k ^ m) : nd k u = nd k p + m := by
  have hk1 : 1 < k := by omega
  have hp0 : p ≠ 0 := by omega
  have hD : 1 ≤ nd k p := by
    unfold nd
    rw [Nat.digits_def' hk1 (by omega)]; simp
  have hlo : k ^ (nd k p - 1) ≤ p := by
    have := (Nat.lt_digits_length_iff hk1 p (k := nd k p - 1)).mp (by unfold nd at hD ⊢; omega)
    exact this
  have hhi : p < k ^ nd k p := Nat.lt_base_pow_length_digits hk1
  apply le_antisymm
  · unfold nd
    rw [Nat.digits_length_le_iff hk1]
    calc u < (p + 1) * k ^ m := h2
      _ ≤ k ^ nd k p * k ^ m := Nat.mul_le_mul_right _ hhi
      _ = k ^ (nd k p + m) := by rw [pow_add]
  · have : nd k p + m - 1 < (Nat.digits k u).length := by
      rw [Nat.lt_digits_length_iff hk1]
      calc k ^ (nd k p + m - 1) = k ^ (nd k p - 1) * k ^ m := by
            rw [← pow_add]; congr 1; omega
        _ ≤ p * k ^ m := Nat.mul_le_mul_right _ hlo
        _ ≤ u := h1
    unfold nd at this hD ⊢; omega

/-- If $pk^m \le u < (p+1)k^m$, then $u$ begins with $p$ (with a word of length $m$). -/
private lemma startsWith_of_bounds {k p m u : ℕ} (hk : 2 ≤ k) (h1 : p * k ^ m ≤ u)
    (h2 : u < (p + 1) * k ^ m) : ∃ w, Dig k w ∧ w.length = m ∧ u = wv k w p := by
  refine ⟨lw k m (u - p * k ^ m), lw_dig (by omega) _ _, lw_length _ _ _, ?_⟩
  unfold wv
  rw [lw_length, ofDigits_lw hk, Nat.mod_eq_of_lt (by rw [add_mul, one_mul] at h2; omega)]
  rw [mul_comm]; omega

set_option maxHeartbeats 1000000 in
/-- The mantissa window (real part): by the rotation $\{c + t\alpha\}$, put $x_f = Qb2^f/P$ into the window $(p + 1/4, p + 3/4)k^m$
($m \equiv \nu - \lvert p\rvert \pmod g$), and make the error of $u = R_0 + Q(2^fb - A)/P$ at most $k^m/4$. -/
private lemma window {k : ℕ} (hk : NotPowTwo k) {p g ν b A Pf Q R0 f0 Ω : ℕ} (hp : 1 ≤ p) (hg : 1 ≤ g)
    (hb : 1 ≤ b) (hPf : 1 ≤ Pf) (hQ : 1 ≤ Q) (hΩ : 1 ≤ Ω) (F0 : ℕ) :
    ∃ t, F0 ≤ f0 + Ω * t ∧ A < 2 ^ (f0 + Ω * t) * b ∧
      (Pf ∣ 2 ^ (f0 + Ω * t) * b - A →
        StartsWith k p (R0 + Q * ((2 ^ (f0 + Ω * t) * b - A) / Pf)) ∧
        nd k (R0 + Q * ((2 ^ (f0 + Ω * t) * b - A) / Pf)) % g = ν % g) := by
  have hk2 : 2 ≤ k := hk.1
  have hkR : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0R : (0 : ℝ) < k := by linarith
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0R : (0 : ℝ) < p := by linarith
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0R : (0 : ℝ) < g := by linarith
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hPfR : (1 : ℝ) ≤ Pf := by exact_mod_cast hPf
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hγ : Irrational (Real.logb k 2) := irr_logb_two hk
  have hα : Irrational ((Ω : ℝ) * Real.logb k 2 / g) :=
    (hγ.natCast_mul (by omega)).div_natCast (by omega)
  set γ := Real.logb k 2 with hγdef
  set j0 : ℕ := g * nd k p + ν % g - nd k p with hj0
  set L1 := Real.logb k ((Q : ℝ) * b / Pf) with hL1
  set c := ((f0 : ℝ) * γ + L1 - Real.logb k p - j0) / g with hc
  set a := (Real.logb k ((p : ℝ) + 1 / 4) - Real.logb k p) / g with ha
  set bb := (Real.logb k ((p : ℝ) + 3 / 4) - Real.logb k p) / g with hbb
  set Err : ℝ := R0 + Q * A / Pf with hErr
  have hErr0 : 0 ≤ Err := by positivity
  set Bnd : ℝ := Pf * (p + 1) * (4 * Err + (k : ℝ) ^ j0) with hBnd
  have ha0 : 0 ≤ a := by
    apply div_nonneg _ hg0R.le
    have := Real.logb_le_logb_of_le hkR hp0R (by linarith : (p : ℝ) ≤ p + 1 / 4)
    linarith
  have hab : a < bb := by
    apply div_lt_div_of_pos_right _ hg0R
    have := Real.logb_lt_logb hkR (by linarith : (0 : ℝ) < p + 1 / 4)
      (by linarith : (p : ℝ) + 1 / 4 < p + 3 / 4)
    linarith
  have hbb1 : bb ≤ 1 := by
    rw [div_le_one hg0R]
    have h1 : Real.logb k ((p : ℝ) + 3 / 4) < Real.logb k ((p : ℝ) * k) :=
      Real.logb_lt_logb hkR (by linarith) (by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        nlinarith)
    rw [Real.logb_mul hp0R.ne' hk0R.ne', Real.logb_self_eq_one hkR] at h1
    linarith
  obtain ⟨t, ht0, htw⟩ := rot hα c a bb ha0 hab hbb1 (max F0 (max (A + 1) ⌈Bnd⌉₊))
  set f := f0 + Ω * t with hf
  have htf : t ≤ f := by
    have : t ≤ Ω * t := Nat.le_mul_of_pos_left t (by omega)
    omega
  have hfF0 : F0 ≤ f := by omega
  have hfA : A + 1 ≤ f := by omega
  have hfB : ⌈Bnd⌉₊ ≤ f := by omega
  have h2f : f < 2 ^ f := Nat.lt_two_pow_self
  refine ⟨t, hfF0, ?_, ?_⟩
  · calc A < 2 ^ f := by omega
      _ ≤ 2 ^ f * b := Nat.le_mul_of_pos_right _ (by omega)
  intro hdvd
  -- real estimates
  have h2fR : Bnd ≤ (2 : ℝ) ^ f := by
    have h1 : Bnd ≤ (⌈Bnd⌉₊ : ℝ) := Nat.le_ceil Bnd
    have h2 : (⌈Bnd⌉₊ : ℝ) ≤ (f : ℝ) := by exact_mod_cast hfB
    have h3 : (f : ℝ) < (2 : ℝ) ^ f := by exact_mod_cast h2f
    linarith
  set xf : ℝ := Q * b * 2 ^ f / Pf with hxf
  have hxf0 : 0 < xf := by positivity
  have hxfB : ((p : ℝ) + 1) * (4 * Err + (k : ℝ) ^ j0) ≤ xf := by
    rw [hxf, le_div_iff₀ (by linarith)]
    have hQb : (1 : ℝ) ≤ Q * b := by nlinarith
    have h2p : (0 : ℝ) < 2 ^ f := by positivity
    calc ((p : ℝ) + 1) * (4 * Err + (k : ℝ) ^ j0) * Pf = Bnd := by rw [hBnd]; ring
      _ ≤ 2 ^ f := h2fR
      _ ≤ Q * b * 2 ^ f := by nlinarith
  have hlogxf : Real.logb k xf = f * γ + L1 := by
    have e : xf = 2 ^ f * ((Q : ℝ) * b / Pf) := by rw [hxf]; ring
    rw [e, Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
  set ψ := (Real.logb k xf - Real.logb k p - j0) / g with hψ
  have hψeq : c + t * ((Ω : ℝ) * γ / g) = ψ := by
    rw [hψ, hlogxf, hc, hf]
    push_cast
    field_simp
    ring
  rw [hψeq] at htw
  have hψ0 : 0 ≤ ψ := by
    apply div_nonneg _ hg0R.le
    have hkj : (0 : ℝ) < (k : ℝ) ^ j0 := by positivity
    have h1 : (p : ℝ) * (k : ℝ) ^ j0 ≤ xf := by nlinarith
    have h2 := Real.logb_le_logb_of_le hkR (by positivity) h1
    rw [Real.logb_mul hp0R.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one hkR] at h2
    linarith
  set n := ⌊ψ⌋ with hn
  have hn0 : 0 ≤ n := Int.floor_nonneg.mpr hψ0
  set θ := Int.fract ψ with hθ
  have hψnθ : ψ = n + θ := by rw [hθ, ← Int.self_sub_floor]; ring
  set nn := n.toNat with hnn
  have hnnR : ((nn : ℕ) : ℝ) = (n : ℝ) := by
    rw [hnn]; exact_mod_cast Int.toNat_of_nonneg hn0
  set m := j0 + g * nn with hm
  have hlogm : Real.logb k xf - m = Real.logb k p + g * θ := by
    have e1 : Real.logb k xf = Real.logb k p + j0 + g * ψ := by
      rw [hψ]; field_simp; ring
    rw [e1, hψnθ, hm]; push_cast; rw [hnnR]; ring
  have hθa : a < θ := htw.1
  have hθb : θ < bb := htw.2
  have hlo : Real.logb k ((p : ℝ) + 1 / 4) < Real.logb k (xf / (k : ℝ) ^ m) := by
    rw [Real.logb_div hxf0.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one hkR, mul_one,
      hlogm]
    have : a * g < θ * g := mul_lt_mul_of_pos_right hθa hg0R
    rw [ha, div_mul_cancel₀ _ hg0R.ne'] at this
    linarith
  have hhi : Real.logb k (xf / (k : ℝ) ^ m) < Real.logb k ((p : ℝ) + 3 / 4) := by
    rw [Real.logb_div hxf0.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one hkR, mul_one,
      hlogm]
    have : θ * g < bb * g := mul_lt_mul_of_pos_right hθb hg0R
    rw [hbb, div_mul_cancel₀ _ hg0R.ne'] at this
    linarith
  have hkm : (0 : ℝ) < (k : ℝ) ^ m := by positivity
  have hx1 : ((p : ℝ) + 1 / 4) * (k : ℝ) ^ m < xf := by
    have := (Real.logb_lt_logb_iff hkR (by linarith) (by positivity)).mp hlo
    rwa [lt_div_iff₀ hkm] at this
  have hx2 : xf < ((p : ℝ) + 3 / 4) * (k : ℝ) ^ m := by
    have := (Real.logb_lt_logb_iff hkR (by positivity) (by linarith)).mp hhi
    rwa [div_lt_iff₀ hkm] at this
  have hErrk : 4 * Err < (k : ℝ) ^ m := by
    have hkj : (0 : ℝ) < (k : ℝ) ^ j0 := by positivity
    have h3 : ((p : ℝ) + 3 / 4) * (k : ℝ) ^ m ≤ ((p : ℝ) + 1) * (k : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right (by linarith) hkm.le
    have h1 : ((p : ℝ) + 1) * (4 * Err + (k : ℝ) ^ j0) < ((p : ℝ) + 1) * (k : ℝ) ^ m := by
      linarith
    have h2 := lt_of_mul_lt_mul_left h1 (by linarith)
    linarith
  -- the difference between u and x_f
  set v := (2 ^ f * b - A) / Pf with hv
  have hAf : A ≤ 2 ^ f * b := by
    have : A < 2 ^ f * b := by
      calc A < 2 ^ f := by omega
        _ ≤ 2 ^ f * b := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hvPf : Pf * v = 2 ^ f * b - A := by rw [hv]; exact Nat.mul_div_cancel' hdvd
  have hvR : (Pf : ℝ) * v = 2 ^ f * b - A := by
    have := congrArg (fun z : ℕ => (z : ℝ)) hvPf
    simp only [Nat.cast_mul, Nat.cast_sub hAf, Nat.cast_pow, Nat.cast_ofNat] at this
    exact this
  set u := R0 + Q * v with hu
  have hvR' : (v : ℝ) = (2 ^ f * b - A) / Pf := by
    rw [eq_div_iff (by linarith : (Pf : ℝ) ≠ 0)]; linarith
  have huR : (u : ℝ) = R0 + Q * ((2 ^ f * b - A) / Pf) := by
    rw [hu]; push_cast; rw [hvR']
  have hux1 : (u : ℝ) ≤ xf + Err := by
    rw [huR, hxf, hErr]
    have : (Q : ℝ) * ((2 ^ f * b - A) / Pf) = Q * b * 2 ^ f / Pf - Q * A / Pf := by ring
    rw [this]
    have : 0 ≤ (Q : ℝ) * A / Pf := by positivity
    linarith
  have hux2 : xf - Err ≤ (u : ℝ) := by
    rw [huR, hxf, hErr]
    have : (Q : ℝ) * ((2 ^ f * b - A) / Pf) = Q * b * 2 ^ f / Pf - Q * A / Pf := by ring
    rw [this]
    have : (0 : ℝ) ≤ R0 := by positivity
    linarith
  have hu1R : (p : ℝ) * (k : ℝ) ^ m ≤ u := by linarith
  have hu2R : (u : ℝ) < ((p : ℝ) + 1) * (k : ℝ) ^ m := by linarith
  have hu1 : p * k ^ m ≤ u := by exact_mod_cast hu1R
  have hu2 : u < (p + 1) * k ^ m := by exact_mod_cast hu2R
  obtain ⟨w, hw, hwl, huw⟩ := startsWith_of_bounds hk2 hu1 hu2
  refine ⟨⟨w, hw, huw⟩, ?_⟩
  rw [nd_of_bounds hk2 hp hu1 hu2, hm]
  have e : nd k p + (j0 + g * nn) = g * (nd k p + nn) + ν % g := by
    have : nd k p ≤ g * nd k p := Nat.le_mul_of_pos_left _ (by omega)
    rw [hj0, mul_add]; omega
  rw [e, Nat.mul_add_mod, Nat.mod_mod]

/-- **`F12.target`** (it also replaces steps S9–S11 of `F12.f1_ycons`, with target $b = 1$ and prefix $pp'$):
$k$ is not a power of 2. For a finite nonempty family of words $\{\omega_i\}$ of equal length, $p \ge 1$, $g \ge 1$, a class $\nu$,
and $b \ge 1$ with $3 \nmid b$, there is $C$ independent of $f$ such that for arbitrarily large $f$ there is
$u$ beginning with $p$ with $\lvert u\rvert \equiv \nu \pmod g$ and $T^C(\omega_i(u)) = 2^fb$ for every $i$.
(Since the lengths are equal, the number of steps $C_\omega$ is common to the family. Eligibility is derived by the caller via `F12.good_of_reach` and `F12.good_two_pow_mul`.) -/
theorem target {k : ℕ} (hk : NotPowTwo k) {ι : Type*} [Finite ι] [Nonempty ι] (ω : ι → List ℕ)
    (hω : ∀ i, Dig k (ω i)) {L : ℕ} (hL : ∀ i, (ω i).length = L) {p g ν b : ℕ} (hp : 1 ≤ p)
    (hg : 1 ≤ g) (hb : 1 ≤ b) (hb3 : ¬ 3 ∣ b) :
    ∃ C, ∀ F0, ∃ f u, F0 ≤ f ∧ StartsWith k p u ∧ nd k u % g = ν % g ∧
      ∀ i, T^[C] (wv k (ω i) u) = 2 ^ f * b := by
  obtain ⟨e, c, k'', hkdec, hk''⟩ := decomp_k hk.1
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = k'' ^ L := ⟨_, rfl⟩
  have hlam6 : Nat.Coprime lam 6 := hlam ▸ Nat.Coprime.pow_left L hk''
  have hlam2 : Nat.Coprime lam 2 := Nat.Coprime.coprime_dvd_right (by norm_num) hlam6
  have hlam3 : Nat.Coprime lam 3 := Nat.Coprime.coprime_dvd_right (by norm_num) hlam6
  have hlamodd : lam % 2 = 1 := by
    rcases Nat.even_or_odd lam with h | h
    · exfalso
      have := Nat.Coprime.coprime_dvd_right (even_iff_two_dvd.mp h) hlam2.symm
      simp at this
    · exact Nat.odd_iff.mp h
  have hlam0 : lam ≠ 0 := by intro h; rw [h] at hlamodd; simp at hlamodd
  -- `F12.arm` and `F12.merge`
  choose a h ha using fun i => arm hkdec (ω i)
  obtain ⟨d, r1, A, s, -, -, -, -, -, hmerge⟩ := merge lam hlamodd a h
  -- preparing the exponent stage
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = padicValNat 3 (orderOf (2 : ZMod lam)) + 1 := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ := exists_m0 hb3 μ (by omega)
  have h3μlam : Nat.Coprime (3 ^ μ) lam := Nat.Coprime.pow_left μ hlam3.symm
  obtain ⟨x0, -, hx0⟩ := Nat.exists_mul_mod_eq_of_coprime (2 ^ μ * (2 ^ m0 * b + 1)) h3μlam hlam0
  set cc := x0 + lam - 1 with hcc
  -- `F12.steer`
  obtain ⟨ℓ, r2, A', s', -, -, hA'c, hsteer⟩ := steer (m := lam) (lam := lam) hlam6 dvd_rfl hlamodd A s cc
  set P := 3 ^ s' * lam with hP
  have hPodd : P % 2 = 1 := by
    rw [hP, Nat.mul_mod, Nat.pow_mod, hlamodd]; norm_num
  -- `F12.tail_odd`
  obtain ⟨r3, A'', -, htaileq, htail⟩ := tail_odd μ A' P hPodd
  -- the residue of A''
  have hA''lam : A'' ≡ 2 ^ m0 * b [MOD lam] := by
    have h1 : 2 ^ μ * (A'' + 1) ≡ 3 ^ μ * (cc + 1) [MOD lam] := by
      rw [htaileq]
      apply Nat.ModEq.mul_left
      apply Nat.ModEq.add_right
      have hPr : P * r3 ≡ 0 [MOD lam] := by
        rw [hP]; exact (Nat.modEq_zero_iff_dvd).mpr (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _)
      calc A' + P * r3 ≡ cc + 0 [MOD lam] := Nat.ModEq.add hA'c hPr
        _ = cc := by rw [add_zero]
    have h2 : 3 ^ μ * (cc + 1) ≡ 2 ^ μ * (2 ^ m0 * b + 1) [MOD lam] := by
      have e : cc + 1 = x0 + lam := by rw [hcc]; omega
      rw [e]
      calc 3 ^ μ * (x0 + lam) ≡ 3 ^ μ * (x0 + 0) [MOD lam] :=
            Nat.ModEq.mul_left _ (Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
        _ = 3 ^ μ * x0 := by rw [add_zero]
        _ ≡ 2 ^ μ * (2 ^ m0 * b + 1) [MOD lam] := hx0
    have h3 := h1.trans h2
    have h4 := Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.pow_right μ hlam2 : Nat.gcd lam (2 ^ μ) = 1) h3
    exact Nat.ModEq.add_right_cancel' 1 h4
  have hA''3 : (A'' + 1) % 3 ^ μ = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    have : 3 ^ μ ∣ 2 ^ μ * (A'' + 1) := by rw [htaileq]; exact Dvd.intro _ rfl
    exact (Nat.Coprime.pow μ μ (by norm_num : Nat.Coprime 3 2)).dvd_of_dvd_mul_left this
  -- `F12.exp_crt`
  obtain ⟨S, hS⟩ : ∃ S, S = μ + s' := ⟨_, rfl⟩
  have hb3S : Nat.Coprime b (3 ^ S) :=
    Nat.Coprime.pow_right S ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hb3).symm
  obtain ⟨binv, -, hbinv⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hb3S (by positivity)
  set c3 := A'' * binv with hc3
  have hc3b : c3 * b ≡ A'' [MOD 3 ^ S] := by
    have : c3 * b = A'' * (b * binv) := by rw [hc3]; ring
    rw [this]
    calc A'' * (b * binv) ≡ A'' * 1 [MOD 3 ^ S] := Nat.ModEq.mul_left _ hbinv
      _ = A'' := mul_one _
  have hcμ : c3 ≡ 2 ^ m0 [MOD 3 ^ (padicValNat 3 (orderOf (2 : ZMod lam)) + 1)] := by
    rw [← hμ]
    have h1 : c3 * b ≡ A'' [MOD 3 ^ μ] := Nat.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) hc3b
    have h2 : c3 * b + 1 ≡ 2 ^ m0 * b + 1 [MOD 3 ^ μ] := by
      calc c3 * b + 1 ≡ A'' + 1 [MOD 3 ^ μ] := Nat.ModEq.add_right 1 h1
        _ ≡ 0 [MOD 3 ^ μ] := hA''3
        _ ≡ 2 ^ m0 * b + 1 [MOD 3 ^ μ] := hm0.symm
    have h3 := Nat.ModEq.add_right_cancel' 1 h2
    exact Nat.ModEq.cancel_right_of_coprime
      (Nat.Coprime.pow_left μ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hb3)) h3
  obtain ⟨f0, Ω, hΩ, hexp⟩ := exp_crt hlam6 S c3 m0 (by omega) hcμ
  set Pf := 3 ^ μ * P with hPf
  have hPfeq : Pf = 3 ^ S * lam := by rw [hPf, hP, hS, pow_add, mul_assoc]
  have hcong : ∀ t, 2 ^ (f0 + Ω * t) * b ≡ A'' [MOD Pf] := by
    intro t
    rw [hPfeq]
    apply (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow_left S hlam3.symm)).mp
    constructor
    · exact (Nat.ModEq.mul_right b (hexp t).1).trans hc3b
    · exact (Nat.ModEq.mul_right b (hexp t).2).trans hA''lam.symm
  have hPf1 : 1 ≤ Pf := by
    rw [hPfeq]; exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by positivity) hlam0)
  -- assembly
  refine ⟨μ + (ℓ + (d + e * L)), fun F0 => ?_⟩
  obtain ⟨t, hF0, hAf, hwin⟩ := window hk (ν := ν) (A := A'') (Pf := Pf) (Q := 2 ^ d * 2 ^ ℓ * 2 ^ μ)
    (R0 := r1 + 2 ^ d * (r2 + 2 ^ ℓ * r3)) (f0 := f0) hp hg hb hPf1
    (Nat.one_le_iff_ne_zero.mpr (by positivity)) hΩ F0
  set f := f0 + Ω * t with hf
  have hdvd : Pf ∣ 2 ^ f * b - A'' := (Nat.modEq_iff_dvd' hAf.le).mp (hcong t).symm
  obtain ⟨hst, hnd⟩ := hwin hdvd
  set v := (2 ^ f * b - A'') / Pf with hv
  have hvPf : Pf * v = 2 ^ f * b - A'' := by rw [hv]; exact Nat.mul_div_cancel' hdvd
  refine ⟨f, r1 + 2 ^ d * (r2 + 2 ^ ℓ * r3) + 2 ^ d * 2 ^ ℓ * 2 ^ μ * v, hF0, hst, hnd, fun i => ?_⟩
  have hu : r1 + 2 ^ d * (r2 + 2 ^ ℓ * r3) + 2 ^ d * 2 ^ ℓ * 2 ^ μ * v =
      r1 + 2 ^ d * (r2 + 2 ^ ℓ * (r3 + 2 ^ μ * v)) := by ring
  rw [hu, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
  have hai := ha i (r1 + 2 ^ d * (r2 + 2 ^ ℓ * (r3 + 2 ^ μ * v)))
  rw [hL i, ← hlam] at hai
  rw [hai, hmerge i, hsteer, htail]
  have : 3 ^ μ * P * v = 2 ^ f * b - A'' := by rw [← hvPf, hPf]
  rw [this]; omega

end Collatz.Buchi.R3.F12
