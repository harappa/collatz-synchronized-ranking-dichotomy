import CollatzProof.Buchi.R3.H4.Defs
import CollatzProof.Buchi.R3.H4.U_U4

/-!
# Module `U_U5` of `R3/H4`: parity words for each candidate, and refinement of progressions

Upstream: `U_U4` (`slope_steer`).
Route (one candidate, `single`): writing `k^j 2^Nm = 2^M o` (`o` odd), the number `x = q + k^j X` with `X ≡ X0 (mod 2^Nm)` satisfies
`x ≡ c (mod 2^M)` (`c := (q + k^j X0) mod 2^M`), so the first `M` steps are determined by the parities of `c`
(`aff_add`: `2^M T^M (c + 2^M m) = 3^{e0} (c + 2^M m) + s0`, `T^M (c + 2^M m) = T^M c + 3^{e0} m`);
the class making the next `J` steps odd and the last `d` steps even (`T^M x = 2^J λ - 1`, `3^J λ ≡ 1 (mod 2^d)`) is pulled back by `TopShort.lift`
to a progression in `X`. The slope window and `G 2^n ≤ 3^e` are satisfied at once by `slope_steer` (`u = 3^{e0} k^j V0`, `w = 2^{M+d}`,
`J0 = 2 G 2^{M+d}`). The list of candidates is handled by induction, refining the modulus `2^Nm → 2^{Nm + J + d}`
(the properties of earlier candidates are inherited by the finer progression). The hypothesis `q < k^j` is not used in the proof.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

namespace UU5

/-- The property that the candidate `p` satisfies on the progression `X ≡ X0 (mod 2^Nm)` (the part of the conclusion of `steer_candidates` for one candidate). -/
def Good (k V0 A B G d : ℕ) (p : ℕ × ℕ) (Nm X0 : ℕ) : Prop :=
  ∃ n e s E : ℕ, d ≤ n ∧ G * 2 ^ n ≤ 3 ^ e ∧
    A * k ^ E * 2 ^ n < 3 ^ e * k ^ p.1 * V0 ∧ 3 ^ e * k ^ p.1 * V0 < B * k ^ E * 2 ^ n ∧
    ∀ X, X ≡ X0 [MOD 2 ^ Nm] →
      2 ^ n * T^[n] (p.2 + k ^ p.1 * X) = 3 ^ e * (p.2 + k ^ p.1 * X) + s ∧
      ∀ i, n - d ≤ i → i ≤ n → T^[i] (p.2 + k ^ p.1 * X) = 2 ^ (n - i) * T^[n] (p.2 + k ^ p.1 * X)

/-- Inheritance by finer progressions. -/
lemma good_mono {k V0 A B G d : ℕ} {p : ℕ × ℕ} {Nm X0 Nm' X0' : ℕ} (hN : Nm ≤ Nm')
    (hX : X0' ≡ X0 [MOD 2 ^ Nm]) (h : Good k V0 A B G d p Nm X0) : Good k V0 A B G d p Nm' X0' := by
  obtain ⟨n, e, s, E, h1, h2, h3, h4, h5⟩ := h
  refine ⟨n, e, s, E, h1, h2, h3, h4, fun X hXc => h5 X ?_⟩
  have : X ≡ X0' [MOD 2 ^ Nm] :=
    Nat.ModEq.of_dvd (pow_dvd_pow 2 hN) hXc
  exact this.trans hX

/-- The affine form and the Terras translation, with the same exponent `e`. -/
lemma aff_add (n : ℕ) : ∀ y, ∃ e s, 2 ^ n * T^[n] y = 3 ^ e * y + s ∧
    ∀ m, T^[n] (y + 2 ^ n * m) = T^[n] y + 3 ^ e * m := by
  induction n with
  | zero => intro y; exact ⟨0, 0, by simp, fun m => by simp⟩
  | succ n ih =>
    intro y
    obtain ⟨e, s, h1, h2⟩ := ih (T y)
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy
    · refine ⟨e, 2 * s, ?_, ?_⟩
      · have hT : 2 * T y = y := by unfold T; split_ifs; omega
        rw [Function.iterate_succ_apply, pow_succ]
        calc 2 ^ n * 2 * T^[n] (T y) = 2 * (2 ^ n * T^[n] (T y)) := by ring
          _ = 2 * (3 ^ e * T y + s) := by rw [h1]
          _ = 3 ^ e * (2 * T y) + 2 * s := by ring
          _ = 3 ^ e * y + 2 * s := by rw [hT]
      · intro m
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, AutoWF.T_add_two_pow, hy,
          pow_zero, one_mul, h2]
    · refine ⟨e + 1, 3 ^ e + 2 * s, ?_, ?_⟩
      · have hT : 2 * T y = 3 * y + 1 := by unfold T; split_ifs <;> omega
        rw [Function.iterate_succ_apply, pow_succ]
        calc 2 ^ n * 2 * T^[n] (T y) = 2 * (2 ^ n * T^[n] (T y)) := by ring
          _ = 2 * (3 ^ e * T y + s) := by rw [h1]
          _ = 3 ^ e * (2 * T y) + 2 * s := by ring
          _ = 3 ^ e * (3 * y + 1) + 2 * s := by rw [hT]
          _ = 3 ^ (e + 1) * y + (3 ^ e + 2 * s) := by ring
      · intro m
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, AutoWF.T_add_two_pow, hy,
          pow_one, h2, pow_succ]
        ring

lemma aux32 : ∀ J : ℕ, (J + 2) * 2 ^ J ≤ 2 * 3 ^ J := by
  intro J
  induction J with
  | zero => simp
  | succ J ih =>
    rw [pow_succ, pow_succ]
    have h0 : 0 < 2 ^ J := by positivity
    nlinarith

lemma pow_bound (K J : ℕ) (hJ : 2 * K ≤ J) : K * 2 ^ J ≤ 3 ^ J := by
  have h := aux32 J
  have h2 : 2 * K * 2 ^ J ≤ (J + 2) * 2 ^ J := Nat.mul_le_mul_right _ (by omega)
  have : 2 * (K * 2 ^ J) ≤ 2 * 3 ^ J := by
    calc 2 * (K * 2 ^ J) = 2 * K * 2 ^ J := by ring
      _ ≤ (J + 2) * 2 ^ J := h2
      _ ≤ 2 * 3 ^ J := h
  omega

/-- `T^[l] (2^d μ) = 2^(d-l) μ` (`l ≤ d`). -/
lemma T_iter_two_pow_le (d μ l : ℕ) (hl : l ≤ d) : T^[l] (2 ^ d * μ) = 2 ^ (d - l) * μ := by
  have e : 2 ^ d * μ = 2 ^ l * (2 ^ (d - l) * μ) := by
    rw [← mul_assoc, ← pow_add, show l + (d - l) = d by omega]
  rw [e, T_iter_two_pow_mul]

/-- One candidate: refine the progression to obtain the property of the candidate. -/
lemma single {k : ℕ} (hk : 2 ≤ k) (j q V0 A B G d : ℕ) (hV0 : 1 ≤ V0) (hA : 1 ≤ A) (hAB : A < B)
    (Nm X0 : ℕ) : ∃ Nm' X0', Nm ≤ Nm' ∧ X0' ≡ X0 [MOD 2 ^ Nm] ∧
      Good k V0 A B G d (j, q) Nm' X0' := by
  have hkj : k ^ j * 2 ^ Nm ≠ 0 := by
    have : 0 < k ^ j := pow_pos (by omega) j
    positivity
  obtain ⟨M, o, ho, hMo⟩ := Nat.exists_eq_two_pow_mul_odd hkj
  set c := (q + k ^ j * X0) % 2 ^ M with hc
  have hclt : c < 2 ^ M := Nat.mod_lt _ (by positivity)
  obtain ⟨e0, s0, ha1, ha2⟩ := aff_add M c
  have hu : 1 ≤ 3 ^ e0 * k ^ j * V0 :=
    Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos (by omega) j)) hV0
  obtain ⟨J, E, hJ, hlo, hhi⟩ := slope_steer hk (3 ^ e0 * k ^ j * V0) (2 ^ (M + d)) A B hu
    (Nat.one_le_two_pow) hA hAB (2 * (G * 2 ^ (M + d)))
  -- l0: 3^J l0 ≡ 1 (mod 2^d), l0 ≥ 1
  obtain ⟨E0, hE0⟩ := lift (k := 2) (u := 3 ^ J) (m := 0) (Λ := d) (t1 := 0) (τ := 1)
    le_rfl (Nat.Coprime.pow_left J (by decide)) (Nat.zero_le _) (by simp [Nat.ModEq])
  set l0 := E0 + 2 ^ d with hl0
  have hl0mod : 3 ^ J * l0 ≡ 1 [MOD 2 ^ d] := by
    have h1 : 3 ^ J * l0 = 0 + 3 ^ J * 2 ^ 0 * E0 + 2 ^ d * 3 ^ J := by rw [hl0]; ring
    rw [h1]
    have : 2 ^ d * 3 ^ J ≡ 0 [MOD 2 ^ d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simp only [zero_add, pow_zero, mul_one] at hE0 ⊢
    simpa using Nat.ModEq.add hE0 this
  set r := 2 ^ J * l0 - 1 with hr
  have hr1 : r + 1 = 2 ^ J * l0 := by
    have : 1 ≤ 2 ^ J * l0 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  obtain ⟨m0, hm0⟩ := lift (k := 2) (u := 3 ^ e0) (m := 0) (Λ := J + d) (t1 := T^[M] c) (τ := r)
    le_rfl (Nat.Coprime.pow_left e0 (by decide)) (Nat.zero_le _)
    (by rw [pow_zero]; exact Nat.modEq_one)
  rw [pow_zero, mul_one] at hm0
  set ρ := c + 2 ^ M * m0 with hρ
  have hρM : ρ % 2 ^ M = c := by rw [hρ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hclt]
  have hbase : q + k ^ j * X0 ≡ ρ [MOD 2 ^ M] := by
    unfold Nat.ModEq; rw [hρM]
  obtain ⟨Y0, hY0⟩ := lift (k := 2) (u := o) (m := M) (Λ := M + (J + d)) (t1 := q + k ^ j * X0)
    (τ := ρ) le_rfl (Nat.coprime_two_right.mpr ho) (by omega) hbase
  refine ⟨Nm + (J + d), X0 + 2 ^ Nm * Y0, by omega, ?_, ?_⟩
  · have : 2 ^ Nm * Y0 ≡ 0 [MOD 2 ^ Nm] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have h := Nat.ModEq.add_left X0 this
    rwa [add_zero] at h
  have hX0' : q + k ^ j * (X0 + 2 ^ Nm * Y0) = q + k ^ j * X0 + o * 2 ^ M * Y0 := by
    have : k ^ j * (2 ^ Nm * Y0) = (k ^ j * 2 ^ Nm) * Y0 := by ring
    rw [mul_add, this, hMo]; ring
  refine ⟨M + J + d, e0 + J, 3 ^ J * s0 + 2 ^ M * (3 ^ J - 2 ^ J), E, by omega, ?_, ?_, ?_, ?_⟩
  · -- G 2^n ≤ 3^e
    have h := pow_bound (G * 2 ^ (M + d)) J hJ
    have h3 : 1 ≤ 3 ^ e0 := Nat.one_le_pow _ _ (by norm_num)
    calc G * 2 ^ (M + J + d) = G * 2 ^ (M + d) * 2 ^ J := by
          rw [show M + J + d = (M + d) + J by ring, pow_add]; ring
      _ ≤ 3 ^ J := h
      _ ≤ 3 ^ e0 * 3 ^ J := Nat.le_mul_of_pos_left _ (by positivity)
      _ = 3 ^ (e0 + J) := by rw [pow_add]
  · calc A * k ^ E * 2 ^ (M + J + d) = A * k ^ E * 2 ^ (M + d) * 2 ^ J := by
          rw [show M + J + d = (M + d) + J by ring, pow_add]; ring
      _ < 3 ^ e0 * k ^ j * V0 * 3 ^ J := hlo
      _ = 3 ^ (e0 + J) * k ^ (j, q).1 * V0 := by rw [pow_add]; ring
  · calc 3 ^ (e0 + J) * k ^ (j, q).1 * V0 = 3 ^ e0 * k ^ j * V0 * 3 ^ J := by rw [pow_add]; ring
      _ < B * k ^ E * 2 ^ (M + d) * 2 ^ J := hhi
      _ = B * k ^ E * 2 ^ (M + J + d) := by
          rw [show M + J + d = (M + d) + J by ring, pow_add]; ring
  intro X hX
  show 2 ^ (M + J + d) * T^[M + J + d] (q + k ^ j * X) =
      3 ^ (e0 + J) * (q + k ^ j * X) + (3 ^ J * s0 + 2 ^ M * (3 ^ J - 2 ^ J)) ∧
    ∀ i, M + J + d - d ≤ i → i ≤ M + J + d →
      T^[i] (q + k ^ j * X) = 2 ^ (M + J + d - i) * T^[M + J + d] (q + k ^ j * X)
  -- The class of x
  have hx : q + k ^ j * X ≡ ρ [MOD 2 ^ M * 2 ^ (J + d)] := by
    have h1 : k ^ j * X ≡ k ^ j * (X0 + 2 ^ Nm * Y0) [MOD k ^ j * 2 ^ (Nm + (J + d))] :=
      Nat.ModEq.mul_left' _ hX
    have e1 : k ^ j * 2 ^ (Nm + (J + d)) = 2 ^ M * 2 ^ (J + d) * o := by
      rw [pow_add, ← mul_assoc, hMo]; ring
    rw [e1] at h1
    have h2 := Nat.ModEq.add_left q (Nat.ModEq.of_mul_right o h1)
    rw [hX0'] at h2
    rw [pow_add] at hY0
    exact h2.trans hY0
  set x := q + k ^ j * X with hxdef
  have hxM : x % 2 ^ M = c := by
    have := Nat.ModEq.of_mul_right (2 ^ (J + d)) hx
    unfold Nat.ModEq at this; rw [this, hρM]
  obtain ⟨m, hm⟩ : ∃ m, m = x / 2 ^ M := ⟨_, rfl⟩
  have hxdec : x = c + 2 ^ M * m := by rw [hm, ← hxM]; exact (Nat.mod_add_div x _).symm
  have hmq : m ≡ m0 [MOD 2 ^ (J + d)] := by
    have h1 := hx
    rw [hxdec, hρ] at h1
    exact Nat.ModEq.mul_left_cancel' (by positivity) (Nat.ModEq.add_left_cancel' c h1)
  have hTM : T^[M] x = T^[M] c + 3 ^ e0 * m := by rw [hxdec, ha2]
  have h2M : 2 ^ M * T^[M] x = 3 ^ e0 * x + s0 := by
    rw [hTM, mul_add, ha1, hxdec]; ring
  have hTMr : T^[M] x ≡ r [MOD 2 ^ (J + d)] := by
    rw [hTM]
    exact (Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ hmq)).trans hm0
  have hTM1 : T^[M] x + 1 ≡ 2 ^ J * l0 [MOD 2 ^ J * 2 ^ d] := by
    rw [← hr1, ← pow_add]; exact Nat.ModEq.add_right 1 hTMr
  have hdvdJ : 2 ^ J ∣ T^[M] x + 1 := by
    have h := Nat.ModEq.of_mul_right (2 ^ d) hTM1
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨lam, hlam⟩ := hdvdJ
  have hlampos : 1 ≤ lam := by
    rcases Nat.eq_zero_or_pos lam with h0 | h0
    · rw [h0] at hlam; omega
    · exact h0
  have hlammod : lam ≡ l0 [MOD 2 ^ d] := by
    rw [hlam] at hTM1; exact Nat.ModEq.mul_left_cancel' (by positivity) hTM1
  have hTM' : T^[M] x = 2 ^ J * lam - 1 := by omega
  have hTMJ : T^[J] (T^[M] x) = 3 ^ J * lam - 1 := by
    rw [hTM', AutoWF.T_iter_mersenne_mul J lam hlampos J le_rfl]; simp
  have h3mod : 3 ^ J * lam ≡ 1 [MOD 2 ^ d] := (Nat.ModEq.mul_left _ hlammod).trans hl0mod
  have h3pos : 1 ≤ 3 ^ J * lam := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨μ, hμ⟩ := (Nat.modEq_iff_dvd' h3pos).mp h3mod.symm
  have hMJ : T^[M + J] x = 2 ^ d * μ := by
    rw [show M + J = J + M by ring, Function.iterate_add_apply, hTMJ, hμ]
  have hTn : T^[M + J + d] x = μ := by
    rw [show M + J + d = d + (M + J) by ring, Function.iterate_add_apply, hMJ, T_iter_two_pow_mul]
  rw [hTn]
  refine ⟨?_, ?_⟩
  · -- 2^n μ = 3^(e0+J) x + s
    have h2d : 2 ^ d * μ + 1 = 3 ^ J * lam := by omega
    have hJle : 2 ^ J ≤ 3 ^ J := Nat.pow_le_pow_left (by norm_num) J
    have hlamx : 2 ^ J * lam = T^[M] x + 1 := by omega
    have key : 2 ^ (M + J + d) * μ + 2 ^ M * 2 ^ J =
        3 ^ (e0 + J) * x + (3 ^ J * s0 + 2 ^ M * (3 ^ J - 2 ^ J)) + 2 ^ M * 2 ^ J := by
      have e1 : 2 ^ (M + J + d) * μ + 2 ^ M * 2 ^ J = 2 ^ M * 2 ^ J * (2 ^ d * μ + 1) := by
        rw [pow_add, pow_add]; ring
      have e2 : 2 ^ M * (3 ^ J - 2 ^ J) + 2 ^ M * 2 ^ J = 2 ^ M * 3 ^ J := by
        rw [← mul_add, Nat.sub_add_cancel hJle]
      rw [e1, h2d]
      calc 2 ^ M * 2 ^ J * (3 ^ J * lam) = 3 ^ J * (2 ^ M * (2 ^ J * lam)) := by ring
        _ = 3 ^ J * (2 ^ M * T^[M] x + 2 ^ M) := by rw [hlamx]; ring
        _ = 3 ^ J * (3 ^ e0 * x + s0) + 2 ^ M * 3 ^ J := by rw [h2M]; ring
        _ = 3 ^ (e0 + J) * x + 3 ^ J * s0 + (2 ^ M * (3 ^ J - 2 ^ J) + 2 ^ M * 2 ^ J) := by
          rw [e2, pow_add]; ring
        _ = _ := by ring
    exact Nat.add_right_cancel key
  · intro i hi1 hi2
    have hsplit : i = (i - (M + J)) + (M + J) := by omega
    rw [hsplit, Function.iterate_add_apply, hMJ, T_iter_two_pow_le d μ _ (by omega)]
    congr 2
    omega

end UU5

open UU5 in
/-- For all of finitely many candidates `(j, q)` (`q < k^j`), on a common progression `X ≡ X0 (mod 2^Nm)`:
the first `n` steps of `x = q + k^j X` are affine (`2^n T^n x = 3^e x + s`), the last `d` steps are even,
the slope satisfies the window condition `A k^E 2^n < 3^e k^j V0 < B k^E 2^n`, and the growth satisfies `G 2^n ≤ 3^e`. -/
theorem steer_candidates {k : ℕ} (hk : 2 ≤ k) (cands : List (ℕ × ℕ))
    (hc : ∀ p ∈ cands, p.2 < k ^ p.1) (V0 A B G d : ℕ) (hV0 : 1 ≤ V0) (hA : 1 ≤ A) (hAB : A < B) :
    ∃ Nm X0 : ℕ, ∀ p ∈ cands, ∃ n e s E : ℕ, d ≤ n ∧ G * 2 ^ n ≤ 3 ^ e ∧
      A * k ^ E * 2 ^ n < 3 ^ e * k ^ p.1 * V0 ∧ 3 ^ e * k ^ p.1 * V0 < B * k ^ E * 2 ^ n ∧
      ∀ X, X ≡ X0 [MOD 2 ^ Nm] →
        2 ^ n * T^[n] (p.2 + k ^ p.1 * X) = 3 ^ e * (p.2 + k ^ p.1 * X) + s ∧
        ∀ i, n - d ≤ i → i ≤ n → T^[i] (p.2 + k ^ p.1 * X) = 2 ^ (n - i) * T^[n] (p.2 + k ^ p.1 * X) := by
  clear hc
  suffices h : ∃ Nm X0 : ℕ, ∀ p ∈ cands, Good k V0 A B G d p Nm X0 from h
  induction cands with
  | nil => exact ⟨0, 0, fun p hp => absurd hp (List.not_mem_nil)⟩
  | cons p rest ih =>
    obtain ⟨Nm, X0, hrest⟩ := ih
    obtain ⟨Nm', X0', hN, hX, hp⟩ := single hk p.1 p.2 V0 A B G d hV0 hA hAB Nm X0
    refine ⟨Nm', X0', fun p' hp' => ?_⟩
    rcases List.mem_cons.mp hp' with h | h
    · subst h; exact hp
    · exact good_mono hN hX (hrest p' h)

namespace UU5

/-- `[a, a + Q)` contains a point congruent to `X0`. -/
lemma exists_rep (a Q X0 : ℕ) (hQ : 1 ≤ Q) : ∃ r, r < Q ∧ a + r ≡ X0 [MOD Q] := by
  have ha := Nat.mod_add_div a Q
  have hal := Nat.mod_lt a (show 0 < Q by omega)
  have hxl := Nat.mod_lt X0 (show 0 < Q by omega)
  generalize hP : Q * (a / Q) = P at ha
  by_cases h : a % Q ≤ X0 % Q
  · refine ⟨X0 % Q - a % Q, by omega, ?_⟩
    have e : a + (X0 % Q - a % Q) = X0 % Q + Q * (a / Q) := by rw [hP]; omega
    unfold Nat.ModEq; rw [e, Nat.add_mul_mod_self_left, Nat.mod_mod]
  · refine ⟨X0 % Q + Q - a % Q, by omega, ?_⟩
    have e : a + (X0 % Q + Q - a % Q) = X0 % Q + Q * (a / Q + 1) := by
      rw [Nat.mul_add, mul_one, hP]; omega
    unfold Nat.ModEq; rw [e, Nat.add_mul_mod_self_left, Nat.mod_mod]

end UU5

open UU5 in
/-- The number of points of a progression in a window: `[a, a + W)` contains at least `W / Q` numbers `X ≡ X0 (mod Q)` (`Q ≥ 1`). -/
theorem count_progression (a W Q X0 : ℕ) (hQ : 1 ≤ Q) :
    W / Q ≤ ((Finset.Ico a (a + W)).filter (fun X => X ≡ X0 [MOD Q])).card := by
  obtain ⟨r, hr, hcong⟩ := exists_rep a Q X0 hQ
  have hQW : Q * (W / Q) ≤ W := Nat.mul_div_le W Q
  have key := Finset.card_le_card_of_injOn (s := Finset.range (W / Q))
    (t := (Finset.Ico a (a + W)).filter (fun X => X ≡ X0 [MOD Q]))
    (fun i => a + r + Q * i) ?_ ?_
  · simpa using key
  · intro i hi
    simp only [Finset.coe_range, Set.mem_Iio] at hi
    simp only [Finset.coe_filter, Finset.mem_Ico]
    have h1 : Q * (i + 1) ≤ Q * (W / Q) := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add, mul_one] at h1
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : Q * i ≡ 0 [MOD Q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have h2 := Nat.ModEq.add_left (a + r) this
    rw [add_zero] at h2
    exact h2.trans hcong
  · intro i _ i' _ h
    simp only at h
    have : Q * i = Q * i' := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this

end Collatz.Buchi.R3.H4
