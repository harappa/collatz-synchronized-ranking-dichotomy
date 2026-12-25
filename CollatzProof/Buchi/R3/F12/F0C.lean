import CollatzProof.Buchi.R3.F12.Defs

/-!
# Module `F12.F0C` of `R3/F12` (steering and exponents)

Proves lemmas on steering and exponents.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F12

open Collatz.Buchi Collatz.Buchi.TopShort

/-! ### Expanding one step -/

private lemma f0cd_T_even (q y : ℕ) : T (2 * q + 2 * y) = q + y := by
  unfold T; split <;> omega

private lemma f0cd_T_odd (q y : ℕ) : T (2 * q + 1 + 2 * y) = 3 * q + 2 + 3 * y := by
  unfold T; split <;> omega

private lemma f0cd_odd_P {lam : ℕ} (hlam : lam % 2 = 1) (s : ℕ) : 3 ^ s * lam % 2 = 1 := by
  have h3 : Odd (3 ^ s) := Odd.pow (by decide)
  exact Nat.odd_iff.mp (h3.mul (Nat.odd_iff.mpr hlam))

/-! ### The steering reachability relation -/

/-- From `(A, s)` one can advance some number of steps to `(A', s')`, restricting the 2-adic class. -/
private def f0cd_SR (lam A s A' s' : ℕ) : Prop :=
  s ≤ s' ∧ ∃ ℓ r, r < 2 ^ ℓ ∧
    ∀ v, T^[ℓ] (A + 3 ^ s * lam * (r + 2 ^ ℓ * v)) = A' + 3 ^ s' * lam * v

private lemma f0cd_SR_refl (lam A s : ℕ) : f0cd_SR lam A s A s :=
  ⟨le_rfl, 0, 0, by simp, fun v => by simp⟩

private lemma f0cd_SR_trans {lam A s A1 s1 A2 s2 : ℕ} (h1 : f0cd_SR lam A s A1 s1)
    (h2 : f0cd_SR lam A1 s1 A2 s2) : f0cd_SR lam A s A2 s2 := by
  obtain ⟨hs1, ℓ1, r1, hr1, hT1⟩ := h1
  obtain ⟨hs2, ℓ2, r2, hr2, hT2⟩ := h2
  refine ⟨hs1.trans hs2, ℓ1 + ℓ2, r1 + 2 ^ ℓ1 * r2, ?_, fun v => ?_⟩
  · have h := Nat.mul_le_mul_left (2 ^ ℓ1) (show r2 + 1 ≤ 2 ^ ℓ2 by omega)
    rw [pow_add]
    rw [mul_add, mul_one] at h
    omega
  · rw [add_comm ℓ1 ℓ2, Function.iterate_add_apply]
    have e : A + 3 ^ s * lam * (r1 + 2 ^ ℓ1 * r2 + 2 ^ (ℓ2 + ℓ1) * v) =
        A + 3 ^ s * lam * (r1 + 2 ^ ℓ1 * (r2 + 2 ^ ℓ2 * v)) := by ring
    rw [e, hT1, hT2]

/-- An even step: `2 A' = A + P b`. -/
private lemma f0cd_SR_even {lam : ℕ} (hlam : lam % 2 = 1) (A s : ℕ) :
    ∃ A' b, A + 3 ^ s * lam * b = 2 * A' ∧ f0cd_SR lam A s A' s := by
  have hP := f0cd_odd_P hlam s
  set P := 3 ^ s * lam with hPdef
  set b := A % 2 with hb
  have hq : (A + P * b) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one A with h | h
    · rw [hb, h]; simpa using h
    · rw [hb, h, mul_one]; omega
  obtain ⟨q, hq2⟩ : ∃ q, A + P * b = 2 * q := ⟨(A + P * b) / 2, by omega⟩
  refine ⟨q, b, hq2, le_rfl, 1, b, ?_, fun v => ?_⟩
  · have : b < 2 := Nat.mod_lt _ (by norm_num)
    simpa using this
  · simp only [Function.iterate_one, pow_one]
    have e : A + P * (b + 2 * v) = 2 * q + 2 * (P * v) := by
      rw [mul_add, ← add_assoc, hq2]; ring
    rw [e, f0cd_T_even]

/-- An odd step: `2 A' = 3 (A + P b) + 1`, `s' = s + 1`. -/
private lemma f0cd_SR_odd {lam : ℕ} (hlam : lam % 2 = 1) (A s : ℕ) :
    ∃ A' b, 2 * A' = 3 * (A + 3 ^ s * lam * b) + 1 ∧ f0cd_SR lam A s A' (s + 1) := by
  have hP := f0cd_odd_P hlam s
  set P := 3 ^ s * lam with hPdef
  set b := (A + 1) % 2 with hb
  have hq : (A + P * b) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one A with h | h
    · have : b = 1 := by rw [hb]; omega
      rw [this, mul_one]; omega
    · have : b = 0 := by rw [hb]; omega
      rw [this, mul_zero, add_zero]; exact h
  obtain ⟨q, hq2⟩ : ∃ q, A + P * b = 2 * q + 1 := ⟨(A + P * b) / 2, by omega⟩
  refine ⟨3 * q + 2, b, by rw [hq2]; ring, by omega, 1, b, ?_, fun v => ?_⟩
  · have : b < 2 := Nat.mod_lt _ (by norm_num)
    simpa using this
  · simp only [Function.iterate_one, pow_one]
    have e : A + P * (b + 2 * v) = 2 * q + 1 + 2 * (P * v) := by
      rw [mul_add, ← add_assoc, hq2]; ring
    rw [e, f0cd_T_odd, hPdef]; ring

/-! ### Reachability modulo `m` -/

/-- From the class `x` modulo `m` one can steer to the class `y` (for any `s`). -/
private def f0cd_Q (m lam : ℕ) (x y : ZMod m) : Prop :=
  ∀ A s : ℕ, (A : ZMod m) = x → ∃ A' s' : ℕ, f0cd_SR lam A s A' s' ∧ (A' : ZMod m) = y

private lemma f0cd_Q_refl (m lam : ℕ) (x : ZMod m) : f0cd_Q m lam x x :=
  fun A s hA => ⟨A, s, f0cd_SR_refl lam A s, hA⟩

private lemma f0cd_Q_trans {m lam : ℕ} {x y z : ZMod m} (h1 : f0cd_Q m lam x y)
    (h2 : f0cd_Q m lam y z) : f0cd_Q m lam x z := by
  intro A s hA
  obtain ⟨A1, s1, hS1, hA1⟩ := h1 A s hA
  obtain ⟨A2, s2, hS2, hA2⟩ := h2 A1 s1 hA1
  exact ⟨A2, s2, f0cd_SR_trans hS1 hS2, hA2⟩

private lemma f0cd_P_zero {m lam : ℕ} (hml : m ∣ lam) (s : ℕ) :
    ((3 ^ s * lam : ℕ) : ZMod m) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact Dvd.dvd.mul_left hml _

private lemma f0cd_Q_E {m lam : ℕ} (hml : m ∣ lam) (hlam : lam % 2 = 1)
    (h2 : IsUnit (2 : ZMod m)) (x y : ZMod m) (hxy : 2 * y = x) : f0cd_Q m lam x y := by
  intro A s hA
  obtain ⟨A', b, he, hS⟩ := f0cd_SR_even hlam A s
  refine ⟨A', s, hS, ?_⟩
  have hc := congrArg (fun n : ℕ => (n : ZMod m)) he
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc
  have h0 := f0cd_P_zero hml s
  simp only [Nat.cast_mul] at h0
  rw [h0, zero_mul, add_zero, hA, ← hxy] at hc
  exact (h2.mul_left_cancel hc).symm

private lemma f0cd_Q_O {m lam : ℕ} (hml : m ∣ lam) (hlam : lam % 2 = 1)
    (h2 : IsUnit (2 : ZMod m)) (x y : ZMod m) (hxy : 2 * y = 3 * x + 1) : f0cd_Q m lam x y := by
  intro A s hA
  obtain ⟨A', b, he, hS⟩ := f0cd_SR_odd hlam A s
  refine ⟨A', s + 1, hS, ?_⟩
  have hc := congrArg (fun n : ℕ => (n : ZMod m)) he
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hc
  have h0 := f0cd_P_zero hml s
  simp only [Nat.cast_mul] at h0
  rw [h0, zero_mul, add_zero, hA, ← hxy] at hc
  exact h2.mul_left_cancel hc

/-- **`F12.steer`**: $\gcd(m, 6) = 1$, $m \mid \lambda$, $\lambda$ odd.
The expression $A + 3^s\lambda u$, after restricting the 2-adic class of $u$ and advancing $\ell$ steps, becomes $A' + 3^{s'}\lambda v$,
and $A' \bmod m$ can be made equal to any class `c` (the group generated by the even and odd maps $x/2$, $(3x+1)/2$ acts transitively on $\mathbb Z/m$). -/
theorem steer {m lam : ℕ} (hm : Nat.Coprime m 6) (hml : m ∣ lam) (hlam : lam % 2 = 1) (A s c : ℕ) :
    ∃ ℓ r A' s', r < 2 ^ ℓ ∧ s ≤ s' ∧ A' % m = c % m ∧
      ∀ v, T^[ℓ] (A + 3 ^ s * lam * (r + 2 ^ ℓ * v)) = A' + 3 ^ s' * lam * v := by
  have hm0 : m ≠ 0 := by
    rintro rfl; rw [Nat.coprime_zero_left] at hm; omega
  have : NeZero m := ⟨hm0⟩
  have hc2 : Nat.Coprime 2 m := (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 6) hm).symm
  have hc6 : Nat.Coprime 6 m := hm.symm
  have hu2 : IsUnit (2 : ZMod m) := by
    have := (ZMod.unitOfCoprime 2 hc2).isUnit
    rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at this
  have hu6 : IsUnit (6 : ZMod m) := by
    have := (ZMod.unitOfCoprime 6 hc6).isUnit
    rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at this
  -- the inverse of 2
  obtain ⟨w, hw⟩ : ∃ w : ZMod m, 2 * w = 1 := by
    obtain ⟨u, hu⟩ := hu2
    exact ⟨(u⁻¹ : (ZMod m)ˣ), by rw [← hu]; exact u.mul_inv⟩
  have hQE := f0cd_Q_E hml hlam hu2
  have hQO := f0cd_Q_O hml hlam hu2
  -- x ↦ w^n x
  have hQw : ∀ (x : ZMod m) (n : ℕ), f0cd_Q m lam x (w ^ n * x) := by
    intro x n
    induction n with
    | zero => simpa using f0cd_Q_refl m lam x
    | succ n ih =>
      refine f0cd_Q_trans ih (hQE _ _ ?_)
      rw [pow_succ, show 2 * (w ^ n * w * x) = (2 * w) * (w ^ n * x) by ring, hw, one_mul]
  -- w^(φ-1) = 2
  have hφ : 0 < Nat.totient m := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)
  have h2φ : (2 : ZMod m) ^ Nat.totient m = 1 := by
    have h := Nat.ModEq.pow_totient hc2
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    simpa using this
  have hwφ : w ^ (Nat.totient m - 1) = 2 := by
    have e1 : w ^ Nat.totient m = 1 := by
      have : (2 * w) ^ Nat.totient m = 1 := by rw [hw, one_pow]
      rwa [mul_pow, h2φ, one_mul] at this
    calc w ^ (Nat.totient m - 1) = w ^ (Nat.totient m - 1) * (2 * w) := by rw [hw, mul_one]
      _ = 2 * w ^ (Nat.totient m - 1 + 1) := by ring
      _ = 2 := by rw [Nat.sub_add_cancel hφ, e1, mul_one]
  have hQ2 : ∀ x : ZMod m, f0cd_Q m lam x (2 * x) := by
    intro x; have := hQw x (Nat.totient m - 1); rwa [hwφ] at this
  have hQ3 : ∀ x : ZMod m, f0cd_Q m lam x (3 * x + 1) := by
    intro x
    have h1 : f0cd_Q m lam x (w * (3 * x + 1)) :=
      hQO _ _ (by rw [← mul_assoc, hw, one_mul])
    have h2 := hQ2 (w * (3 * x + 1))
    rw [← mul_assoc, hw, one_mul] at h2
    exact f0cd_Q_trans h1 h2
  -- f x = 6 x + 1
  set f : ZMod m → ZMod m := fun x => 6 * x + 1 with hf
  have hQf : ∀ x : ZMod m, f0cd_Q m lam x (f x) := by
    intro x
    have h := f0cd_Q_trans (hQ2 x) (hQ3 (2 * x))
    simp only [hf]
    convert h using 1; ring
  have hQfn : ∀ (x : ZMod m) (n : ℕ), f0cd_Q m lam x (f^[n] x) := by
    intro x n
    induction n with
    | zero => exact f0cd_Q_refl m lam x
    | succ n ih => rw [Function.iterate_succ_apply']; exact f0cd_Q_trans ih (hQf _)
  have hfinj : Function.Injective f := by
    intro a b hab
    simp only [hf] at hab
    exact hu6.mul_left_cancel (add_right_cancel hab)
  have hper : ∀ x : ZMod m, ∃ N, 1 ≤ N ∧ f^[N] x = x := by
    intro x
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, ?_⟩
      apply hfinj.iterate i
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le, heq]
    · refine ⟨i - j, by omega, ?_⟩
      apply hfinj.iterate j
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le, heq]
  have hQ1 : ∀ x : ZMod m, f0cd_Q m lam x (x + 1) := by
    intro x
    obtain ⟨N, hN, hNx⟩ := hper x
    have h1 := hQfn x (N - 1)
    have h2 := f0cd_Q_trans (hQ3 (f^[N - 1] x)) (hQ2 (3 * f^[N - 1] x + 1))
    have this : f (f^[N - 1] x) = x := by
      rw [← Function.iterate_succ_apply' f (N - 1) x, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hN, hNx]
    have e : ∀ y, 2 * (3 * y + 1) = f y + 1 := fun y => by simp only [hf]; ring
    rw [e, this] at h2
    exact f0cd_Q_trans h1 h2
  have hQn : ∀ (x : ZMod m) (n : ℕ), f0cd_Q m lam x (x + n) := by
    intro x n
    induction n with
    | zero => simpa using f0cd_Q_refl m lam x
    | succ n ih =>
      have := f0cd_Q_trans ih (hQ1 _)
      simpa [add_assoc] using this
  have hQall : ∀ x y : ZMod m, f0cd_Q m lam x y := by
    intro x y
    have := hQn x (y - x).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  obtain ⟨A', s', hS, hA'⟩ := hQall (A : ZMod m) (c : ZMod m) A s rfl
  obtain ⟨hs, ℓ, r, hr, hT⟩ := hS
  exact ⟨ℓ, r, A', s', hr, hs, (ZMod.natCast_eq_natCast_iff' _ _ _).mp hA', hT⟩

/-- **`F12.tail_odd`**: after $\mu$ consecutive odd steps, the constant is $-1$ modulo $3^\mu$
($2^\mu(A'+1) = 3^\mu(A + Pr + 1)$). Modulo $m$ ($m \mid P$), this is the $\mu$-fold composition of $(3x+1)/2$. -/
theorem tail_odd (μ A P : ℕ) (hP : P % 2 = 1) :
    ∃ r A', r < 2 ^ μ ∧ 2 ^ μ * (A' + 1) = 3 ^ μ * (A + P * r + 1) ∧
      ∀ v, T^[μ] (A + P * (r + 2 ^ μ * v)) = A' + 3 ^ μ * P * v := by
  induction μ generalizing A P with
  | zero => exact ⟨0, A, by simp, by simp, fun v => by simp⟩
  | succ μ ih =>
    set b := (A + 1) % 2 with hb
    have hb2 : b < 2 := Nat.mod_lt _ (by norm_num)
    have hodd : (A + P * b) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one A with h | h
      · have : b = 1 := by rw [hb]; omega
        rw [this, mul_one]; omega
      · have : b = 0 := by rw [hb]; omega
        rw [this, mul_zero, add_zero]; exact h
    obtain ⟨q, hq⟩ : ∃ q, A + P * b = 2 * q + 1 := ⟨(A + P * b) / 2, by omega⟩
    obtain ⟨r', A'', hr', heq, hT⟩ := ih (3 * q + 2) (3 * P) (by omega)
    refine ⟨b + 2 * r', A'', ?_, ?_, fun v => ?_⟩
    · rw [pow_succ]; omega
    · have e : A + P * (b + 2 * r') + 1 = (A + P * b) + 2 * P * r' + 1 := by ring
      rw [e, hq, pow_succ, pow_succ, mul_comm (2 ^ μ) 2, mul_assoc, heq]
      ring
    · rw [Function.iterate_succ_apply]
      have e : A + P * (b + 2 * r' + 2 ^ (μ + 1) * v) =
          2 * q + 1 + 2 * (P * (r' + 2 ^ μ * v)) := by
        have e2 : A + P * (b + 2 * r' + 2 ^ (μ + 1) * v) =
            (A + P * b) + 2 * (P * (r' + 2 ^ μ * v)) := by ring
        rw [e2, hq]
      rw [e, f0cd_T_odd]
      have e3 : 3 * q + 2 + 3 * (P * (r' + 2 ^ μ * v)) = 3 * q + 2 + 3 * P * (r' + 2 ^ μ * v) := by
        ring
      rw [e3, hT]; ring

/-- **`F12.exp_crt`**: $\gcd(\lambda', 6) = 1$, $o = \mathrm{ord}_{\lambda'}2$,
$\nu = v_3(o)$, $S \ge \nu + 1$. If $c_3 \equiv 2^{m_0} \pmod{3^{\nu+1}}$, then along some arithmetic progression $f = f_0 + \Omega t$
every $f$ satisfies $2^f \equiv c_3 \pmod{3^S}$ and $2^f \equiv 2^{m_0} \pmod{\lambda'}$. -/
theorem exp_crt {lam' : ℕ} (hl : Nat.Coprime lam' 6) (S c3 m0 : ℕ)
    (hS : padicValNat 3 (orderOf (2 : ZMod lam')) + 1 ≤ S)
    (hc : c3 ≡ 2 ^ m0 [MOD 3 ^ (padicValNat 3 (orderOf (2 : ZMod lam')) + 1)]) :
    ∃ f0 Ω, 1 ≤ Ω ∧ ∀ t, 2 ^ (f0 + Ω * t) ≡ c3 [MOD 3 ^ S] ∧
      2 ^ (f0 + Ω * t) ≡ 2 ^ m0 [MOD lam'] := by
  set o := orderOf (2 : ZMod lam') with ho
  set ν := padicValNat 3 o with hν
  have hl0 : lam' ≠ 0 := by
    rintro rfl; rw [Nat.coprime_zero_left] at hl; omega
  have : NeZero lam' := ⟨hl0⟩
  have hc2 : Nat.Coprime 2 lam' := (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 6) hl).symm
  have hcoe : ((ZMod.unitOfCoprime 2 hc2 : (ZMod lam')ˣ) : ZMod lam') = 2 := by
    rw [ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
  have ho0 : o ≠ 0 := by
    have h := orderOf_pos (ZMod.unitOfCoprime 2 hc2)
    rw [← orderOf_units, hcoe] at h
    omega
  have h2o : 2 ^ o ≡ 1 [MOD lam'] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact pow_orderOf_eq_one _
  set φ := Nat.totient (3 ^ S) with hφdef
  have hφ0 : 0 < φ := Nat.totient_pos.mpr (by positivity)
  have h23 : Nat.Coprime 2 (3 ^ S) := Nat.Coprime.pow_right S (by norm_num)
  have h2φ : 2 ^ φ ≡ 1 [MOD 3 ^ S] := Nat.ModEq.pow_totient h23
  set u := c3 * 2 ^ (m0 * (φ - 1)) with hu
  have h2u : 2 ^ m0 * u ≡ c3 [MOD 3 ^ S] := by
    have e : 2 ^ m0 * u = c3 * (2 ^ φ) ^ m0 := by
      obtain ⟨ψ, hψ⟩ : ∃ ψ, φ = ψ + 1 := ⟨φ - 1, by omega⟩
      rw [hu, hψ, Nat.add_sub_cancel]; ring
    rw [e]
    calc c3 * (2 ^ φ) ^ m0 ≡ c3 * 1 ^ m0 [MOD 3 ^ S] := Nat.ModEq.mul_left _ (h2φ.pow m0)
      _ = c3 := by rw [one_pow, mul_one]
  have hu1 : u % 3 ^ (ν + 1) = 1 := by
    have hd : 3 ^ (ν + 1) ∣ 3 ^ S := pow_dvd_pow 3 hS
    have h1 : 2 ^ m0 * u ≡ 2 ^ m0 * 1 [MOD 3 ^ (ν + 1)] := by
      rw [mul_one]; exact (Nat.ModEq.of_dvd hd h2u).trans hc
    have hcop : Nat.gcd (3 ^ (ν + 1)) (2 ^ m0) = 1 :=
      Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 3 2)
    have h2 := Nat.ModEq.cancel_left_of_coprime hcop h1
    have hlt : 1 < 3 ^ (ν + 1) := Nat.one_lt_pow (by omega) (by norm_num)
    rw [h2, Nat.mod_eq_of_lt hlt]
  obtain ⟨i, -, hi⟩ := TopShort.pow_surj3 o S ho0 hS u hu1
  have h4 : (4 : ℕ) ^ o = 2 ^ (2 * o) := by rw [pow_mul]; norm_num
  rw [h4] at hi
  refine ⟨m0 + 2 * o * i, o * φ, Nat.one_le_iff_ne_zero.mpr (by positivity), fun t => ⟨?_, ?_⟩⟩
  · have e : 2 ^ (m0 + 2 * o * i + o * φ * t) = 2 ^ m0 * (2 ^ (2 * o)) ^ i * (2 ^ φ) ^ (o * t) := by
      ring
    rw [e]
    calc 2 ^ m0 * (2 ^ (2 * o)) ^ i * (2 ^ φ) ^ (o * t)
        ≡ 2 ^ m0 * u * 1 ^ (o * t) [MOD 3 ^ S] :=
          Nat.ModEq.mul (Nat.ModEq.mul_left _ hi) (h2φ.pow _)
      _ = 2 ^ m0 * u := by rw [one_pow, mul_one]
      _ ≡ c3 [MOD 3 ^ S] := h2u
  · have e : 2 ^ (m0 + 2 * o * i + o * φ * t) = 2 ^ m0 * (2 ^ o) ^ (2 * i + φ * t) := by ring
    rw [e]
    calc 2 ^ m0 * (2 ^ o) ^ (2 * i + φ * t) ≡ 2 ^ m0 * 1 ^ (2 * i + φ * t) [MOD lam'] :=
          Nat.ModEq.mul_left _ (h2o.pow _)
      _ = 2 ^ m0 := by rw [one_pow, mul_one]

end Collatz.Buchi.R3.F12
