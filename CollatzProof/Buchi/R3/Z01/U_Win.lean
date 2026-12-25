/-
Implementation of the module `U_Win` (no markers of gaps in the proofs).
The lemma on windows of the written proof. The starting position of the periodic part is written $\pi_0$ (the Lean name is `p0`).

Route (auxiliary lemmas in the namespace `…Z01.UWin`):
* The sequence of numerators: if $z = a/b$ ($b$ = the reduced denominator, odd), then $\sigma^p(z) = N_p/b$ and $2N_{p+1} = N_p - d_p b$
  ($d_p$ is the parity of $N_p$). Even for a non-reduced representation the digit is the parity of $N_p$ (a copy of `num_emod_two_of_eq` of `U_Q2`).
  $\gcd(N_p, b) = 1$ is preserved, and since $b \ge 3$, $N_p \ne 0, -b$.
* Reaching (`Nseq_reach`): while $N_p \notin (-b, 0)$, either $\lvert N_p\rvert$ strictly decreases or the next one enters $(-b, 0)$.
  Once inside, it stays (`Nseq_stay`). $c_p := -N_p \in (0, D)$ ($p \ge \pi_0$) of the written proof, $2c_{p+1} = c_p + d_pD$.
* Period: by $2^kc_{p+k} \equiv c_p \pmod D$ (`pow_mul_c`) and Euler's theorem $2^{\varphi(D)} \equiv 1$,
  the period is $P = \varphi(D)$ (the written proof only says "purely periodic"; here the period is explicit).
* Covering (`cover_half`): if there is $f$ with $2^fy \equiv c_{\pi_0} \pmod D$, then $y$ occurs as a value at arbitrarily late positions.
  $f$ is obtained by applying `two_pow_cover` of the module `U_PrimRoot` to $x := c_{\pi_0}y^{\varphi(D)-1}$ ($\equiv 1 \bmod E$)
  ("the set of values is $c_{\pi_0}\langle 2\rangle$" and "$\langle 2\rangle \supseteq \{x \equiv 1 \bmod E\}$" of the written proof, written with Euler powers instead of
  inverses).
* The core of windows (`window_core`, independent of direction): if the sequence of values $c$ "takes every value in $(0,D)$ congruent to $c_{\pi_0}$ modulo $E$ at arbitrarily late
  positions", then when $2^J(E+1) < D$, for every $V < 2^J$ there are arbitrarily late positions $p$ with $VD < 2^Jc_p < (V+1)D$.
  The version reading from the top (module `U_MWT`) can use the same core, with the covering lemma rewritten in the direction $c_{p+1} \equiv 2c_p$.
* Words: $2^Jc_{p+J} = c_p + Dv_{p,J}$ (`pow_mul_c_bv`); from $0 < c_p < D$, $v_{p,J} = V$; injectivity of binary values (`bv_inj`).
-/
import CollatzProof.Buchi.R3.Z01.Defs
import CollatzProof.Buchi.R3.Z01.U_PrimRoot
import CollatzProof.Buchi.R3.Z01.U_Q2

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UWin

/-! ### Representations and parities (a copy of auxiliary lemmas of `U_Q2`, the implementation of the module `U_Q2`) -/

theorem num_mul_eq {q : ℚ} {a b : ℤ} (hb : b ≠ 0) (h : q = a / b) : q.num * b = a * q.den := by
  have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [Rat.num_div_den]; exact h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [div_eq_div_iff hd hb'] at hq
  exact_mod_cast hq

theorem isCoprime_num_den (q : ℚ) : IsCoprime q.num (q.den : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  simpa [Int.gcd] using q.reduced

theorem oddDen_of_eq {q : ℚ} {a b : ℤ} (hb : b % 2 = 1) (h : q = a / b) : OddDen q := by
  have hb0 : b ≠ 0 := by omega
  have e := num_mul_eq hb0 h
  have hdvd : (q.den : ℤ) ∣ q.num * b := ⟨a, by rw [e]; ring⟩
  have hdb : (q.den : ℤ) ∣ b := (isCoprime_num_den q).symm.dvd_of_dvd_mul_left hdvd
  obtain ⟨c, hc⟩ := hdb
  have hodd : Odd b := Int.odd_iff.mpr hb
  rw [hc] at hodd
  have h1 : Odd (q.den : ℤ) := Int.Odd.of_mul_left hodd
  have h2 : Odd q.den := by exact_mod_cast h1
  exact Nat.odd_iff.mp h2

theorem num_emod_two_of_eq {q : ℚ} {a b : ℤ} (hb : b % 2 = 1) (h : q = a / b) :
    q.num % 2 = a % 2 := by
  have hb0 : b ≠ 0 := by omega
  have e := num_mul_eq hb0 h
  have hq : OddDen q := oddDen_of_eq hb h
  have hd : (q.den : ℤ) % 2 = 1 := by unfold OddDen at hq; omega
  have e1 : (q.num * b) % 2 = q.num % 2 := by
    rw [Int.mul_emod, hb, mul_one, Int.emod_emod]
  have e2 : (a * (q.den : ℤ)) % 2 = a % 2 := by
    rw [Int.mul_emod, hd, mul_one, Int.emod_emod]
  rw [← e1, e, e2]

/-! ### Numerators of iterates of $\sigma$ -/

/-- The numerator of $\sigma^p(z) = N_p/b$ ($b$ a fixed odd number, $N_0 = a$). -/
def Nseq (b a : ℤ) : ℕ → ℤ
  | 0 => a
  | p + 1 => if Nseq b a p % 2 = 0 then Nseq b a p / 2 else (Nseq b a p - b) / 2

theorem Nseq_succ {b : ℤ} (hb : b % 2 = 1) (a : ℤ) (p : ℕ) :
    2 * Nseq b a (p + 1) = Nseq b a p - (if Nseq b a p % 2 = 0 then 0 else 1) * b := by
  simp only [Nseq]
  split_ifs with h <;> omega

theorem sig_iter_eq {b a : ℤ} (hb : b % 2 = 1) {z : ℚ} (hz : z = a / b) (p : ℕ) :
    sig^[p] z = (Nseq b a p : ℚ) / b := by
  induction p with
  | zero => simpa [Nseq] using hz
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih]
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    have hp := num_emod_two_of_eq hb (rfl : (Nseq b a p : ℚ) / b = Nseq b a p / b)
    have e := Nseq_succ hb a p
    unfold sig par
    rw [hp]
    split_ifs at e ⊢ with h
    · have e' : (Nseq b a p : ℚ) = 2 * (Nseq b a (p + 1) : ℚ) := by exact_mod_cast (by omega)
      rw [e', eq_div_iff hb0]
      field_simp
      ring
    · have e' : (Nseq b a p : ℚ) = 2 * (Nseq b a (p + 1) : ℚ) + b := by exact_mod_cast (by omega)
      rw [e', eq_div_iff hb0]
      field_simp
      ring

theorem dig_eq {b a : ℤ} (hb : b % 2 = 1) {z : ℚ} (hz : z = a / b) (p : ℕ) :
    dig z p = decide (Nseq b a p % 2 ≠ 0) := by
  unfold dig
  rw [num_emod_two_of_eq hb (sig_iter_eq hb hz p)]

theorem Nseq_coprime {b a : ℤ} (hb : b % 2 = 1) (h : IsCoprime a b) (p : ℕ) :
    IsCoprime (Nseq b a p) b := by
  induction p with
  | zero => simpa [Nseq] using h
  | succ p ih =>
    have e := Nseq_succ hb a p
    have h1 := ih.add_mul_left_left (-(if Nseq b a p % 2 = 0 then 0 else 1))
    have h2 : Nseq b a p + b * (-(if Nseq b a p % 2 = 0 then 0 else 1)) = 2 * Nseq b a (p + 1) := by
      rw [e]; ring
    rw [h2] at h1
    exact h1.of_mul_left_right

theorem ne_of_coprime {b N : ℤ} (hb3 : 3 ≤ b) (h : IsCoprime N b) : N ≠ 0 ∧ N ≠ -b := by
  constructor
  · rintro rfl
    have := Int.isUnit_iff.mp (isCoprime_zero_left.mp h)
    omega
  · rintro rfl
    have := Int.isUnit_iff.mp (isCoprime_self.mp ((IsCoprime.neg_left_iff _ _).mp h))
    omega

/-- Reaching: $N_p$ eventually enters $(-b, 0)$. -/
theorem Nseq_reach {b a : ℤ} (hb : b % 2 = 1) (hb3 : 3 ≤ b) (h : IsCoprime a b) :
    ∃ p0, -b < Nseq b a p0 ∧ Nseq b a p0 < 0 := by
  have key : ∀ m : ℕ, ∀ p, -(m : ℤ) ≤ Nseq b a p → Nseq b a p ≤ m →
      ∃ p0, -b < Nseq b a p0 ∧ Nseq b a p0 < 0 := by
    intro m
    induction m with
    | zero =>
      intro p h1 h2
      exact absurd (by omega) (ne_of_coprime hb3 (Nseq_coprime hb h p)).1
    | succ m ih =>
      intro p h1 h2
      by_cases hin : -b < Nseq b a p ∧ Nseq b a p < 0
      · exact ⟨p, hin⟩
      by_cases hin' : -b < Nseq b a (p + 1) ∧ Nseq b a (p + 1) < 0
      · exact ⟨p + 1, hin'⟩
      have hne := ne_of_coprime hb3 (Nseq_coprime hb h p)
      have e := Nseq_succ hb a p
      apply ih (p + 1) <;> split_ifs at e <;> push_cast at h1 h2 <;> omega
  exact key (Nseq b a 0).natAbs 0 (by omega) (by omega)

/-- Once inside, it stays. -/
theorem Nseq_stay {b a : ℤ} (hb : b % 2 = 1) {p0 : ℕ} (h0 : -b < Nseq b a p0 ∧ Nseq b a p0 < 0) :
    ∀ p, p0 ≤ p → -b < Nseq b a p ∧ Nseq b a p < 0 := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base => exact h0
  | succ p _ ih =>
    have e := Nseq_succ hb a p
    split_ifs at e <;> omega

/-! ### Binary values -/

/-- The value of the lower $J$ digits, $\sum_{i<J} f(i)2^i$. -/
def bv (f : ℕ → Bool) (J : ℕ) : ℕ := ∑ i ∈ Finset.range J, if f i then 2 ^ i else 0

theorem bv_succ (f : ℕ → Bool) (J : ℕ) : bv f (J + 1) = bv f J + (if f J then 2 ^ J else 0) :=
  Finset.sum_range_succ _ _

theorem bv_lt (f : ℕ → Bool) : ∀ J, bv f J < 2 ^ J
  | 0 => by simp [bv]
  | J + 1 => by
    rw [bv_succ, pow_succ]
    have := bv_lt f J
    split_ifs <;> omega

theorem bv_inj {f g : ℕ → Bool} : ∀ J, bv f J = bv g J → ∀ i, i < J → f i = g i
  | 0 => fun _ i hi => absurd hi (Nat.not_lt_zero _)
  | J + 1 => by
    intro h i hi
    rw [bv_succ, bv_succ] at h
    have hf := bv_lt f J
    have hg := bv_lt g J
    have htop : f J = g J := by
      cases hfJ : f J <;> cases hgJ : g J
      · rfl
      · rw [hfJ, hgJ] at h; simp at h; omega
      · rw [hfJ, hgJ] at h; simp at h; omega
      · rfl
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [htop] at h
      exact bv_inj J (by omega) i hi
    · exact htop

/-! ### Congruences of the sequence of values $c$ -/

section Seq
variable {c : ℕ → ℕ} {D p0 : ℕ}

theorem pow_mul_c (hrec : ∀ p, p0 ≤ p → 2 * c (p + 1) ≡ c p [MOD D]) {p : ℕ} (hp : p0 ≤ p) :
    ∀ k, 2 ^ k * c (p + k) ≡ c p [MOD D]
  | 0 => by simp [Nat.ModEq.refl]
  | k + 1 => by
    have h1 := hrec (p + k) (by omega)
    have h2 := pow_mul_c hrec hp k
    have e : 2 ^ (k + 1) * c (p + (k + 1)) = 2 ^ k * (2 * c (p + k + 1)) := by
      rw [show p + (k + 1) = p + k + 1 by omega]; ring
    rw [e]
    exact (h1.mul_left _).trans h2

theorem eq_of_modEq_lt {x y : ℕ} (h : x ≡ y [MOD D]) (hx : x < D) (hy : y < D) : x = y := by
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

theorem coprime_two (hD : D % 2 = 1) : Nat.Coprime 2 D :=
  Nat.coprime_comm.mp (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hD))

/-- Period $\varphi(D)$. -/
theorem c_periodic (hD : D % 2 = 1) (hrec : ∀ p, p0 ≤ p → 2 * c (p + 1) ≡ c p [MOD D])
    (hlt : ∀ p, p0 ≤ p → c p < D) {p : ℕ} (hp : p0 ≤ p) : c (p + Nat.totient D) = c p := by
  have h1 := pow_mul_c hrec hp (Nat.totient D)
  have h2 : 2 ^ Nat.totient D * c (p + Nat.totient D) ≡ 1 * c (p + Nat.totient D) [MOD D] :=
    (Nat.ModEq.pow_totient (coprime_two hD)).mul_right _
  rw [one_mul] at h2
  exact eq_of_modEq_lt (h2.symm.trans h1) (hlt _ (by omega)) (hlt _ hp)

/-- Covering (in the direction of reading from the bottom: $2c_{p+1} \equiv c_p$). If there is $f$ with $2^fy \equiv c_{\pi_0}$, then $y$
occurs as a value at arbitrarily late positions. -/
theorem cover_half (hD : D % 2 = 1) (hrec : ∀ p, p0 ≤ p → 2 * c (p + 1) ≡ c p [MOD D])
    (hlt : ∀ p, p0 ≤ p → c p < D) {y f : ℕ} (hy : y < D) (hf : 2 ^ f * y ≡ c p0 [MOD D]) (q : ℕ) :
    ∃ p, q ≤ p ∧ p0 ≤ p ∧ c p = y := by
  have hD0 : 0 < D := by omega
  have hP : 0 < Nat.totient D := Nat.totient_pos.mpr hD0
  set k := f + q * Nat.totient D with hk
  have hkq : q ≤ k := by
    have : q ≤ q * Nat.totient D := Nat.le_mul_of_pos_right q hP
    omega
  have h1 := pow_mul_c hrec le_rfl k
  have hPq : (2 ^ Nat.totient D) ^ q ≡ 1 [MOD D] := by
    have := (Nat.ModEq.pow_totient (coprime_two hD)).pow q
    rwa [one_pow] at this
  have h2 : 2 ^ k * y ≡ c p0 [MOD D] := by
    have e : 2 ^ k * y = (2 ^ Nat.totient D) ^ q * (2 ^ f * y) := by
      rw [hk, pow_add, pow_mul]; ring
    rw [e]
    have := hPq.mul_right (2 ^ f * y)
    rw [one_mul] at this
    exact this.trans hf
  have h3 : 2 ^ k * c (p0 + k) ≡ 2 ^ k * y [MOD D] := h1.trans h2.symm
  have hcop : Nat.gcd D (2 ^ k) = 1 :=
    Nat.Coprime.pow_right k (Nat.coprime_comm.mp (coprime_two hD))
  have h4 := Nat.ModEq.cancel_left_of_coprime hcop h3
  refine ⟨p0 + k, by omega, by omega, eq_of_modEq_lt h4 (hlt _ (by omega)) hy⟩

/-- $2^Jc_{p+J} = c_p + D\,v_{p,J}$ ($v_{p,J}$ is the value of the $J$ digits from position $p$). -/
theorem pow_mul_c_bv (hrec : ∀ p, p0 ≤ p → 2 * c (p + 1) = c p + (c p % 2) * D)
    (d : ℕ → Bool) (hd : ∀ p, p0 ≤ p → (d p = true ↔ c p % 2 = 1)) {p : ℕ} (hp : p0 ≤ p) :
    ∀ J, 2 ^ J * c (p + J) = c p + D * bv (fun i => d (p + i)) J
  | 0 => by simp [bv]
  | J + 1 => by
    have ih := pow_mul_c_bv hrec d hd hp J
    have e := hrec (p + J) (by omega)
    have hite : (if d (p + J) then 2 ^ J else 0) = 2 ^ J * (c (p + J) % 2) := by
      rcases Nat.mod_two_eq_zero_or_one (c (p + J)) with h0 | h1
      · have : d (p + J) = false := by
          cases hdj : d (p + J)
          · rfl
          · exact absurd ((hd _ (by omega)).mp hdj) (by omega)
        rw [this, h0]; simp
      · have : d (p + J) = true := (hd _ (by omega)).mpr h1
        rw [this, h1]; simp
    rw [bv_succ]
    rw [hite, show p + (J + 1) = p + J + 1 by omega, pow_succ]
    calc 2 ^ J * 2 * c (p + J + 1) = 2 ^ J * (2 * c (p + J + 1)) := by ring
      _ = 2 ^ J * (c (p + J) + c (p + J) % 2 * D) := by rw [e]
      _ = 2 ^ J * c (p + J) + D * (2 ^ J * (c (p + J) % 2)) := by ring
      _ = c p + D * (bv (fun i => d (p + i)) J + 2 ^ J * (c (p + J) % 2)) := by rw [ih]; ring

end Seq

/-! ### The core of windows (independent of direction) -/

/-- An interval $(VD/T, (V+1)D/T)$ of length greater than $E + 1$ contains integers of every class modulo $E$. -/
theorem interval_hit {D E T V c0 : ℕ} (hE : 0 < E) (hT : 0 < T) (hV : V < T) (hD : T * (E + 1) < D) :
    ∃ y, 0 < y ∧ y < D ∧ y ≡ c0 [MOD E] ∧ V * D < T * y ∧ T * y < (V + 1) * D := by
  set X := V * D / T with hXdef
  set r := (c0 + (E - 1) * (X + 1)) % E with hrdef
  have hX1 : T * X ≤ V * D := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hX2 : V * D < T * (X + 1) := Nat.lt_mul_div_succ _ hT
  have hr : r < E := Nat.mod_lt _ hE
  have hTr : T * (r + 1) ≤ T * E := Nat.mul_le_mul_left T hr
  have hVT : (V + 1) * D ≤ T * D := Nat.mul_le_mul_right D hV
  refine ⟨X + 1 + r, by positivity, ?_, ?_, ?_, ?_⟩
  · have : T * (X + 1 + r) < T * D := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  · have h1 : r ≡ c0 + (E - 1) * (X + 1) [MOD E] := Nat.mod_modEq _ _
    have h2 : X + 1 + r ≡ X + 1 + (c0 + (E - 1) * (X + 1)) [MOD E] := h1.add_left _
    have e : X + 1 + (c0 + (E - 1) * (X + 1)) = c0 + E * (X + 1) := by
      obtain ⟨E', rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    rw [e] at h2
    refine h2.trans ?_
    unfold Nat.ModEq
    exact Nat.add_mul_mod_self_left _ _ _
  · nlinarith
  · nlinarith

/-- The core of windows: if the sequence of values $c$ "takes every value in $(0, D)$ congruent to $c_{\pi_0}$ modulo $E$ at arbitrarily late positions", then
when $2^J(E+1) < D$, for every $V < 2^J$ there are arbitrarily late positions $p$ with $VD < 2^Jc_p < (V+1)D$. Independent of the reading direction. -/
theorem window_core {c : ℕ → ℕ} {D E p0 J : ℕ} (hE : 0 < E) (hJ : 2 ^ J * (E + 1) < D)
    (hcov : ∀ y, 0 < y → y < D → y ≡ c p0 [MOD E] → ∀ q, ∃ p, q ≤ p ∧ p0 ≤ p ∧ c p = y)
    {V : ℕ} (hV : V < 2 ^ J) (q : ℕ) :
    ∃ p, q ≤ p ∧ p0 ≤ p ∧ V * D < 2 ^ J * c p ∧ 2 ^ J * c p < (V + 1) * D := by
  obtain ⟨y, hy0, hyD, hyE, h1, h2⟩ := interval_hit (c0 := c p0) hE (by positivity) hV hJ
  obtain ⟨p, hq, hp0, hcp⟩ := hcov y hy0 hyD hyE q
  exact ⟨p, hq, hp0, by rw [hcp]; exact h1, by rw [hcp]; exact h2⟩

/-! ### From congruences modulo $E$ to coprimality modulo $D$ -/

theorem coprime_of_modEq {b0 μ' β y c0 : ℕ} (hμ : β + 1 ≤ μ')
    (hc : Nat.Coprime c0 (3 ^ μ' * b0)) (hy : y ≡ c0 [MOD 3 ^ (β + 1) * b0]) :
    Nat.Coprime y (3 ^ μ' * b0) := by
  have hED : 3 ^ (β + 1) * b0 ∣ 3 ^ μ' * b0 := Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 hμ) b0
  have hcE : Nat.Coprime c0 (3 ^ (β + 1) * b0) := Nat.Coprime.coprime_dvd_right hED hc
  have hyE : Nat.Coprime y (3 ^ (β + 1) * b0) := by
    unfold Nat.Coprime; rw [hy.gcd_eq]; exact hcE
  have h3 : Nat.Coprime y 3 :=
    Nat.Coprime.coprime_dvd_right (Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) b0) hyE
  have hb : Nat.Coprime y b0 := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) hyE
  exact Nat.Coprime.mul_right (Nat.Coprime.pow_right μ' h3) hb

/-- The exponent for covering: if $y \equiv c_0 \pmod E$ and $c_0$ is coprime to $D$, there is $f$ with $2^fy \equiv c_0 \pmod D$
(apply `two_pow_cover` of the module `U_PrimRoot` to $x := c_0y^{\varphi(D)-1}$). -/
theorem exists_two_pow_mul {b0 μ' y c0 : ℕ} (hb : b0 % 2 = 1) (h3 : ¬ 3 ∣ b0)
    (hμ : padicValNat 3 (orderOf (2 : ZMod b0)) + 1 ≤ μ')
    (hc : Nat.Coprime c0 (3 ^ μ' * b0))
    (hy : y ≡ c0 [MOD 3 ^ (padicValNat 3 (orderOf (2 : ZMod b0)) + 1) * b0]) :
    ∃ f, 2 ^ f * y ≡ c0 [MOD 3 ^ μ' * b0] := by
  set β := padicValNat 3 (orderOf (2 : ZMod b0)) with hβ
  set D := 3 ^ μ' * b0 with hDdef
  set E := 3 ^ (β + 1) * b0 with hEdef
  have hED : E ∣ D := Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 hμ) b0
  have hyc : Nat.Coprime y D := coprime_of_modEq hμ hc hy
  have hb0 : 0 < b0 := by omega
  have hD0 : 0 < D := by positivity
  have hP : 0 < Nat.totient D := Nat.totient_pos.mpr hD0
  have hyP : y ^ Nat.totient D ≡ 1 [MOD D] := Nat.ModEq.pow_totient hyc
  have hpow : y ^ (Nat.totient D - 1) * y = y ^ Nat.totient D := by
    rw [← pow_succ, Nat.sub_add_cancel hP]
  have hx : c0 * y ^ (Nat.totient D - 1) ≡ 1 [MOD E] := by
    have h1 : c0 * y ^ (Nat.totient D - 1) ≡ y * y ^ (Nat.totient D - 1) [MOD E] :=
      hy.symm.mul_right _
    have h2 : y * y ^ (Nat.totient D - 1) = y ^ Nat.totient D := by rw [mul_comm, hpow]
    rw [h2] at h1
    exact h1.trans (hyP.of_dvd hED)
  obtain ⟨f, hf⟩ := two_pow_cover hb h3 hμ hx
  refine ⟨f, ?_⟩
  have h1 : 2 ^ f * y ≡ c0 * y ^ (Nat.totient D - 1) * y [MOD D] := hf.mul_right y
  rw [mul_assoc, hpow] at h1
  have h2 : c0 * y ^ Nat.totient D ≡ c0 * 1 [MOD D] := hyP.mul_left c0
  rw [mul_one] at h2
  exact h1.trans h2

end UWin

/-! ## Module `U_Win` (from the bottom): the lemma on windows of the written proof -/

open UWin in
/-- The lemma on windows of the written proof: if the denominator is $D = 3^{\mu'}b_0$ (reduced) and $D > 2^J(E+1)$, every word of length $J$ occurs in the periodic part. -/
theorem window_all {z : ℚ} {b0 μ' J : ℕ} (hb : b0 % 2 = 1) (h3 : ¬ 3 ∣ b0)
    (hμ : padicValNat 3 (orderOf (2 : ZMod b0)) + 1 ≤ μ') (hD : z.den = 3 ^ μ' * b0)
    (hJ : 2 ^ J * (3 ^ (padicValNat 3 (orderOf (2 : ZMod b0)) + 1) * b0 + 1) < 3 ^ μ' * b0) :
    ∃ p0 P, 0 < P ∧ (∀ i, p0 ≤ i → dig z (i + P) = dig z i) ∧
      ∀ v : List Bool, v.length = J → ∃ p, p0 ≤ p ∧ ∀ i, i < J → dig z (p + i) = v.getD i false := by
  set β := padicValNat 3 (orderOf (2 : ZMod b0)) with hβ
  set D := z.den with hDdef
  set E := 3 ^ (β + 1) * b0 with hEdef
  have hb0 : 0 < b0 := by omega
  have hE : 0 < E := by positivity
  have hDodd : D % 2 = 1 := by
    rw [hD, Nat.mul_mod, Nat.pow_mod]; simp [hb]
  have hD3 : 3 ≤ D := by
    rw [hD]
    have : 3 ≤ 3 ^ μ' := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ μ' := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  set b : ℤ := (D : ℤ) with hbdef
  have hbodd : b % 2 = 1 := by omega
  have hb3 : 3 ≤ b := by omega
  have hz : z = (z.num : ℚ) / (b : ℚ) := by
    rw [hbdef, Int.cast_natCast, Rat.num_div_den]
  have hcop : IsCoprime z.num b := isCoprime_num_den z
  obtain ⟨p0, h0⟩ := Nseq_reach hbodd hb3 hcop
  have hstay := Nseq_stay hbodd h0
  set c : ℕ → ℕ := fun p => (-(Nseq b z.num p)).toNat with hcdef
  have hcz : ∀ p, p0 ≤ p → (c p : ℤ) = -Nseq b z.num p := by
    intro p hp
    have := hstay p hp
    simp only [hcdef]
    exact Int.toNat_of_nonneg (by omega)
  have hrange : ∀ p, p0 ≤ p → 0 < c p ∧ c p < D := by
    intro p hp
    have h1 := hcz p hp
    have h2 := hstay p hp
    omega
  have hdig : ∀ p, p0 ≤ p → (dig z p = true ↔ c p % 2 = 1) := by
    intro p hp
    rw [dig_eq hbodd hz p, decide_eq_true_iff]
    have := hcz p hp
    omega
  have hrecE : ∀ p, p0 ≤ p → 2 * c (p + 1) = c p + (c p % 2) * D := by
    intro p hp
    have e := Nseq_succ hbodd z.num p
    have h1 := hcz p hp
    have h2 := hcz (p + 1) (by omega)
    rcases Nat.mod_two_eq_zero_or_one (c p) with hm | hm <;> rw [hm] <;>
      split_ifs at e <;> omega
  have hrec : ∀ p, p0 ≤ p → 2 * c (p + 1) ≡ c p [MOD D] := by
    intro p hp
    unfold Nat.ModEq
    rw [hrecE p hp]
    exact Nat.add_mul_mod_self_right _ _ _
  have hlt : ∀ p, p0 ≤ p → c p < D := fun p hp => (hrange p hp).2
  have hc0 : Nat.Coprime (c p0) (3 ^ μ' * b0) := by
    rw [← hD]
    have h1 := (IsCoprime.neg_left_iff _ _).mpr (Nseq_coprime hbodd hcop p0)
    rw [← hcz p0 le_rfl] at h1
    exact Nat.isCoprime_iff_coprime.mp h1
  refine ⟨p0, Nat.totient D, Nat.totient_pos.mpr (by omega), ?_, ?_⟩
  · intro i hi
    have hper := c_periodic hDodd hrec hlt hi
    apply Bool.eq_iff_iff.mpr
    rw [hdig _ (by omega), hdig _ hi, hper]
  · intro v hv
    set V := bv (fun i => v.getD i false) J with hVdef
    have hVlt : V < 2 ^ J := bv_lt _ J
    have hcov : ∀ y, 0 < y → y < D → y ≡ c p0 [MOD E] → ∀ q, ∃ p, q ≤ p ∧ p0 ≤ p ∧ c p = y := by
      intro y _ hyD hyE q
      obtain ⟨f, hf⟩ := exists_two_pow_mul hb h3 hμ hc0 hyE
      rw [← hD] at hf
      exact cover_half hDodd hrec hlt hyD hf q
    have hJ' : 2 ^ J * (E + 1) < D := by rw [hD]; exact hJ
    obtain ⟨p', hq, _, h1, h2⟩ := window_core hE hJ' hcov hVlt (p0 + J)
    set p := p' - J with hpdef
    have hpp : p + J = p' := by omega
    have hp0 : p0 ≤ p := by omega
    have hbits := pow_mul_c_bv hrecE (dig z) hdig hp0 J
    rw [hpp] at hbits
    rw [hbits] at h1 h2
    have hcp := hrange p hp0
    set W := bv (fun i => dig z (p + i)) J with hWdef
    have hWV : W = V := by
      have hle : W ≤ V := by
        by_contra hc
        have : D * (V + 1) ≤ D * W := Nat.mul_le_mul_left D (by omega)
        nlinarith
      have hge : V ≤ W := by
        by_contra hc
        have : D * (W + 1) ≤ D * V := Nat.mul_le_mul_left D (by omega)
        nlinarith
      omega
    refine ⟨p, hp0, ?_⟩
    intro i hi
    exact bv_inj J hWV i hi

end Collatz.Buchi.R3.Z01
