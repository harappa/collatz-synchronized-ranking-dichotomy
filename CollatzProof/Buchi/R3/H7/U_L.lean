import CollatzProof.Buchi.R3.H7.Defs
import CollatzProof.Buchi.R3.H7.U_R

/-!
# Implementation of the module `U_L` of `H7`

The landing lemma (`land_L`) of the written proof. Upstream is the parity-word lemma
(`parity_word`, imported from the module `U_R`).

Differences from the written proof (the conclusion and the quantifier order are the same):

- The word is taken to be $\pi := 0^{z}1^{S}$ ($z$ even steps followed by $S$ odd steps). The written proof takes
  $1^{S-1}0^{t_S-(S-1)}1$. Both have a single "movable power of 2" in $c_\pi$; here
  $c_\pi = 2^{z}c_{1^S}$ ($3 \nmid c_{1^S}$), so the congruence becomes solving $2^{z}c_{1^S} \equiv 2^{G}b - 3^{S}A \pmod{3^M}$
  for $z$ (the right side is prime to 3 since $S \ge 1$).
- The period is taken as $\Phi := \varphi(3^M)$ (Euler's function) (the written proof uses $2\cdot3^{M-1}$; the same value, and only
  $2^{\Phi} \equiv 1$ is used). The solution of $2^{t} \equiv \Xi$ comes from `f1b1_gg` of `F12` applied with $W := (3^M-1)c\,Y^{\Phi-1}$.
- The logarithmic error is not split into the written proof's $\xi_1, \xi_2$; instead, from the difference of $Q := \alpha + \kappa v$ and $Q^* := \kappa 2^{G}b/3^{M}$,
  $\lvert Q - Q^*\rvert \le D$ ($D$ independent of $N_0$), applying $\log x \le x - 1$ to $Q/Q^*$ and $Q^*/Q$ gives
  $\lvert\log Q - \log Q^*\rvert \le 2D/Q^*$. $\log 2 \ge 1/2$ comes from $1 - 1/2 \le \log 2$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H7

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.F12

namespace UL

lemma oddCt_append (π π' : List Bool) : oddCt (π ++ π') = oddCt π + oddCt π' := by
  unfold oddCt; exact List.count_append

/-- The concatenation formula $c_{\pi\pi'} = 3^{S(\pi')}c_\pi + 2^{\lvert\pi\rvert}c_{\pi'}$. -/
lemma cw_append (π π' : List Bool) :
    cw (π ++ π') = 3 ^ oddCt π' * cw π + 2 ^ π.length * cw π' := by
  induction π with
  | nil => simp [cw]
  | cons b π ih =>
    rw [List.cons_append, cw_cons, cw_cons, ih, oddCt_append, List.length_cons, pow_succ]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; ring
    · simp only [↓reduceIte, pow_add]; ring

lemma cw_replicate_false (z : ℕ) : cw (List.replicate z false) = 0 := by
  induction z with
  | zero => rfl
  | succ z ih => rw [List.replicate_succ, cw_cons, ih]; simp

lemma oddCt_replicate_false (z : ℕ) : oddCt (List.replicate z false) = 0 := by
  simp [oddCt, List.count_replicate]

lemma oddCt_replicate_true (S : ℕ) : oddCt (List.replicate S true) = S := by
  simp [oddCt]

/-- $c_{1^{S+1}} \not\equiv 0 \pmod 3$. -/
lemma cw_replicate_true_mod (S : ℕ) : cw (List.replicate (S + 1) true) % 3 ≠ 0 := by
  induction S with
  | zero => decide
  | succ S ih =>
    rw [List.replicate_succ, cw_cons, oddCt_replicate_true]
    simp only [↓reduceIte]
    have : 3 ^ (S + 1) % 3 = 0 := by rw [pow_succ]; simp
    omega

lemma coprime_three_pow {Y M : ℕ} (hY : ¬ 3 ∣ Y) : Nat.Coprime Y (3 ^ M) :=
  Nat.Coprime.pow_right M
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hY))

/-- If $3 \nmid Y$, then $Y^{\varphi(3^M)} = 1$ modulo $3^M$. -/
lemma zmod_pow_totient {Y M : ℕ} (hY : ¬ 3 ∣ Y) :
    ((Y : ZMod (3 ^ M))) ^ Nat.totient (3 ^ M) = 1 := by
  have h := Nat.ModEq.pow_totient (coprime_three_pow (M := M) hY)
  have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  push_cast at h'
  exact h'

lemma zmod_three_pow (M : ℕ) : ((3 : ZMod (3 ^ M))) ^ M = 0 := by
  have := ZMod.natCast_self (3 ^ M)
  push_cast at this
  exact this

/-- 2 is a primitive root modulo $3^M$ (in the form used): if $3 \nmid c$ and $3 \nmid Y$, then $2^{z}c \equiv Y$ modulo $3^M$
for some $z < \varphi(3^M)$. -/
lemma exists_two_pow_mul_eq (M c Y : ℕ) (hM : 1 ≤ M) (hc : ¬ 3 ∣ c) (hY : ¬ 3 ∣ Y) :
    ∃ z, z < Nat.totient (3 ^ M) ∧ ((2 : ZMod (3 ^ M))) ^ z * c = Y := by
  set Φ := Nat.totient (3 ^ M) with hΦ
  have hΦpos : 0 < Φ := Nat.totient_pos.mpr (by positivity)
  have h3M : 1 ≤ 3 ^ M := Nat.one_le_pow _ _ (by norm_num)
  set W := (3 ^ M - 1) * c * Y ^ (Φ - 1) with hW
  have hW3 : ¬ 3 ∣ W := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
      · have h1 : 3 ∣ 3 ^ M := dvd_pow_self 3 (by omega)
        have : 3 ∣ 1 := by
          have := Nat.dvd_sub h1 h
          rwa [Nat.sub_sub_self h3M] at this
        omega
      · exact hc h
    · exact hY (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h)
  obtain ⟨gg, hgg⟩ := f1b1_gg M W hW3
  have hgg' := (ZMod.natCast_eq_zero_iff (2 ^ gg * W + 1) (3 ^ M)).mpr hgg
  rw [hW] at hgg'
  push_cast [Nat.cast_sub h3M] at hgg'
  have h3 := zmod_three_pow M
  have hYΦ := zmod_pow_totient (M := M) hY
  have h2Φ : ((2 : ZMod (3 ^ M))) ^ Φ = 1 := by
    have := zmod_pow_totient (Y := 2) (M := M) (by norm_num)
    push_cast at this; exact this
  have hq : ((Y : ZMod (3 ^ M))) ^ (Φ - 1) * Y = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hΦpos]; exact hYΦ
  have hmain : ((2 : ZMod (3 ^ M))) ^ gg * c = Y := by
    linear_combination (-(Y : ZMod (3 ^ M))) * hgg' +
      ((2 : ZMod (3 ^ M)) ^ gg * c * ((3 : ZMod (3 ^ M)) ^ M - 1)) * hq +
      ((2 : ZMod (3 ^ M)) ^ gg * c) * h3
  refine ⟨gg % Φ, Nat.mod_lt _ hΦpos, ?_⟩
  have : ((2 : ZMod (3 ^ M))) ^ gg = 2 ^ (gg % Φ) := by
    conv_lhs => rw [← Nat.div_add_mod gg Φ, pow_add, pow_mul, h2Φ, one_pow, one_mul]
  rw [← this, hmain]

/-- $\log_2 3$ is irrational. -/
lemma irr_logb_two_three : Irrational (Real.logb 2 3) := by
  have h := (irr_logb_two (notPowTwo_of_prime_dvd (k := 3) (by norm_num) Nat.prime_three
    (by norm_num) dvd_rfl)).inv
  rw [Real.inv_logb] at h
  simpa using h

/-- $\log 2 \ge 1/2$. -/
lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
  norm_num at this ⊢; linarith

/-- If $Q, Q^* > 0$, $\lvert Q - Q^*\rvert \le D$ and $2D \le Q^*$, then $\lvert\log Q - \log Q^*\rvert \le 2D/Q^*$. -/
lemma abs_log_sub_le {Q Qs D : ℝ} (hQs : 0 < Qs) (hD : |Q - Qs| ≤ D) (h2D : 2 * D ≤ Qs) :
    |Real.log Q - Real.log Qs| ≤ 2 * D / Qs := by
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) hD
  have hQlo : Qs / 2 ≤ Q := by
    have := (abs_le.mp hD).1; linarith
  have hQ : 0 < Q := by linarith
  have e1 : Real.log Q - Real.log Qs = Real.log (Q / Qs) := (Real.log_div hQ.ne' hQs.ne').symm
  have e2 : Real.log Qs - Real.log Q = Real.log (Qs / Q) := (Real.log_div hQs.ne' hQ.ne').symm
  have u1 : Real.log (Q / Qs) ≤ 2 * D / Qs := by
    refine le_trans (Real.log_le_sub_one_of_pos (div_pos hQ hQs)) ?_
    rw [div_sub_one hQs.ne', div_le_div_iff_of_pos_right hQs]
    have := (abs_le.mp hD).2; linarith
  have u2 : Real.log (Qs / Q) ≤ 2 * D / Qs := by
    refine le_trans (Real.log_le_sub_one_of_pos (div_pos hQs hQ)) ?_
    rw [div_sub_one hQ.ne', div_le_div_iff₀ hQ hQs]
    have h1 : Qs - Q ≤ D := by have := (abs_le.mp hD).1; linarith
    nlinarith
  rw [abs_le]; constructor <;> linarith

/-- If $\lvert Q - Q^*\rvert \le D$ and $D(8/\eta + 2) < Q^*$, then $\lvert\log_2 Q - \log_2 Q^*\rvert < \eta/2$. -/
lemma logb_close {Q Qs D η : ℝ} (hη : 0 < η) (hD0 : 0 ≤ D) (hQs : 0 < Qs) (hQD : |Q - Qs| ≤ D)
    (hK : D * (8 / η + 2) < Qs) : |Real.logb 2 Q - Real.logb 2 Qs| < η / 2 := by
  have ht : 0 < 8 / η := by positivity
  have hηt : η * (8 / η) = 8 := by field_simp
  have h2D : 2 * D ≤ Qs := by
    have : D * 2 ≤ D * (8 / η + 2) := mul_le_mul_of_nonneg_left (by linarith) hD0
    linarith
  have hDt : D * (8 / η) < Qs := by
    have : D * (8 / η) ≤ D * (8 / η + 2) := mul_le_mul_of_nonneg_left (by linarith) hD0
    linarith
  have h8 : 8 * D < η * Qs := by
    have := mul_lt_mul_of_pos_left hDt hη
    have e : η * (D * (8 / η)) = D * (η * (8 / η)) := by ring
    rw [e, hηt] at this; linarith
  have hratio : 2 * D / Qs < η / 4 := by
    rw [div_lt_iff₀ hQs]; linarith
  have hlog := abs_log_sub_le hQs hQD h2D
  have hl2 := half_le_log_two
  have e : Real.logb 2 Q - Real.logb 2 Qs = (Real.log Q - Real.log Qs) / Real.log 2 := by
    unfold Real.logb; ring
  have hl0 : (0 : ℝ) < Real.log 2 := by linarith
  rw [e, abs_div, abs_of_pos hl0, div_lt_iff₀ hl0]
  have h1 : |Real.log Q - Real.log Qs| < η / 4 := lt_of_le_of_lt hlog hratio
  have h2 : η / 4 ≤ η / 2 * Real.log 2 := by nlinarith
  linarith

end UL

theorem land_L (A s b α κ E : ℕ) (hb : 1 ≤ b) (hb3 : ¬ 3 ∣ b) (hκ : 1 ≤ κ) (hE : 1 ≤ E)
    (c η : ℝ) (hη : 0 < η) :
    ∃ jstar : ℕ, ∀ N0 : ℕ, ∃ v j F : ℕ, j ≤ jstar ∧ N0 ≤ F ∧
      T^[j] (A + 3 ^ s * v) = 2 ^ F * b ∧
      ∃ z : ℤ, |Real.logb 2 ((α : ℝ) + κ * v) - c - E * z| < η := by
  /- 1. $S$ and $n$ (fractional part). Independent of $N_0$. -/
  set θ : ℝ := Real.logb 2 3 with hθdef
  have hθ : Irrational θ := UL.irr_logb_two_three
  set β : ℝ := Real.logb 2 κ + Real.logb 2 b - s * θ with hβ
  obtain ⟨S, hS1, hfr⟩ := rot hθ.neg (β - c) 0 (min (η / 2) 1) le_rfl
    (lt_min (by linarith) one_pos) (min_le_right _ _) 1
  set n : ℤ := ⌊β - c + (S : ℝ) * -θ⌋ with hn
  have hfr' : 0 < β - S * θ - c - n ∧ β - S * θ - c - n < η / 2 := by
    have e : Int.fract (β - c + (S : ℝ) * -θ) = β - S * θ - c - n := by
      rw [← Int.self_sub_floor]; ring
    rw [e] at hfr
    exact ⟨hfr.1, lt_of_lt_of_le hfr.2 (min_le_left _ _)⟩
  set M := s + S with hM
  have hM1 : 1 ≤ M := by omega
  set Φ := Nat.totient (3 ^ M) with hΦ
  set jstar := S + Φ with hjstar
  set K1 : ℕ := 2 ^ jstar * (A + 3 ^ s * 2 ^ jstar) with hK1
  set D : ℝ := α + κ * 2 ^ jstar + κ * 2 ^ jstar * K1 with hD
  have hD0 : 0 ≤ D := by positivity
  set K : ℝ := D * 3 ^ M * (8 / η + 2) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨jstar, fun N0 => ?_⟩
  /- 2. $G$ (integer part). -/
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (K + K1) (by norm_num : (1 : ℝ) < 2)
  set H := jstar + N0 + L with hH
  have hE0 : (E : ℤ) ≠ 0 := by exact_mod_cast (show E ≠ 0 by omega)
  set r : ℕ := ((-n - H) % (E : ℤ)).toNat with hr
  have hr' : (r : ℤ) = (-n - H) % (E : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hE0)
  set G := H + r with hG
  obtain ⟨zz, hzz⟩ : ∃ zz : ℤ, (G : ℤ) + n = E * zz := by
    refine ⟨-((-n - H) / (E : ℤ)), ?_⟩
    have := Int.emod_def (-n - (H : ℤ)) (E : ℤ)
    push_cast [hG]; rw [hr', this]; ring
  /- 3. The congruence $2^{z}c_{1^S} \equiv 2^{G}b - 3^{S}A \pmod{3^M}$. -/
  set C := cw (List.replicate S true) with hC
  have hC3 : ¬ 3 ∣ C := by
    obtain ⟨S', rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
    have := UL.cw_replicate_true_mod S'
    omega
  set Y : ℕ := 2 ^ G * b + (3 ^ M - 1) * 3 ^ S * A with hY
  have hY3 : ¬ 3 ∣ Y := by
    intro h
    have h1 : 3 ∣ (3 ^ M - 1) * 3 ^ S * A :=
      Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _) _
    have h2 : 3 ∣ 2 ^ G * b := (Nat.dvd_add_left h1).mp h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h2 with h | h
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; omega
    · exact hb3 h
  obtain ⟨z0, hz0, hcong⟩ := UL.exists_two_pow_mul_eq M C Y hM1 hC3 hY3
  /- 4. Realize the word $\pi = 0^{z_0}1^{S}$ by lemma R. -/
  set π := List.replicate z0 false ++ List.replicate S true with hπ
  have hlen : π.length = z0 + S := by simp [hπ]
  have hodd : oddCt π = S := by
    rw [hπ, UL.oddCt_append, UL.oddCt_replicate_false, UL.oddCt_replicate_true]; simp
  have hcwπ : cw π = 2 ^ z0 * C := by
    rw [hπ, UL.cw_append, UL.cw_replicate_false, List.length_replicate]; simp [hC]
  have hP : (3 ^ s) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  obtain ⟨vπ, hvπ, hR⟩ := parity_word A (3 ^ s) hP π
  obtain ⟨-, -, hc⟩ := hR 0
  rw [hodd, hcwπ] at hc
  set j := π.length with hj
  have hjle : j ≤ jstar := by omega
  set x0 := A + 3 ^ s * vπ with hx0
  set Y0 := T^[j] x0 with hY0
  set F := G - j with hF
  have hGjF : G = j + F := by omega
  have hNF : N0 + L ≤ F := by omega
  /- 5. Landing. -/
  have hY0K1 : Y0 ≤ K1 := by
    have h1 : Y0 ≤ 2 ^ j * x0 := h7_T_iter_le j x0
    have h2 : 2 ^ j ≤ 2 ^ jstar := Nat.pow_le_pow_right (by norm_num) hjle
    have h3 : vπ ≤ 2 ^ jstar := le_trans hvπ.le h2
    have h4 : x0 ≤ A + 3 ^ s * 2 ^ jstar := by
      rw [hx0]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _
    calc Y0 ≤ 2 ^ j * x0 := h1
      _ ≤ 2 ^ jstar * (A + 3 ^ s * 2 ^ jstar) := Nat.mul_le_mul h2 h4
  have hK1L : K1 < 2 ^ L := by
    have : (K1 : ℝ) < 2 ^ L := by linarith
    exact_mod_cast this
  have hYlt : Y0 < 2 ^ F * b := by
    have h1 : 2 ^ L ≤ 2 ^ F := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ F ≤ 2 ^ F * b := Nat.le_mul_of_pos_right _ hb
    omega
  have hdvd : 3 ^ M ∣ 2 ^ F * b - Y0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hYlt.le, sub_eq_zero]
    have h3 := UL.zmod_three_pow M
    have hc' := congrArg (fun t : ℕ => (t : ZMod (3 ^ M))) hc
    have hcong' := hcong
    simp only [hY] at hcong'
    push_cast [hx0, Nat.cast_sub (Nat.one_le_pow M 3 (by norm_num))] at hc' hcong' ⊢
    -- $2$ is invertible modulo $3^M$
    have h2Φ : ((2 : ZMod (3 ^ M))) ^ Φ = 1 := by
      have := UL.zmod_pow_totient (Y := 2) (M := M) (by norm_num)
      push_cast at this; exact this
    have hΦpos : 0 < Φ := Nat.totient_pos.mpr (by positivity)
    have hu : ((2 : ZMod (3 ^ M)) ^ (Φ - 1)) ^ j * 2 ^ j = 1 := by
      rw [← mul_pow, ← pow_succ, Nat.sub_add_cancel hΦpos, h2Φ, one_pow]
    have hM' : ((3 : ZMod (3 ^ M))) ^ S * 3 ^ s = 3 ^ M := by rw [← pow_add, hM, add_comm]
    have hm : ((2 : ZMod (3 ^ M))) ^ j * (Y0 : ZMod (3 ^ M)) =
        2 ^ j * (2 ^ F * (b : ZMod (3 ^ M))) := by
      rw [hc', ← mul_assoc, ← pow_add, ← hGjF]
      linear_combination hcong' + ((vπ : ZMod (3 ^ M))) * hM' +
        ((vπ : ZMod (3 ^ M)) + 3 ^ S * A) * h3
    linear_combination (-((2 : ZMod (3 ^ M)) ^ (Φ - 1)) ^ j) * hm +
      ((Y0 : ZMod (3 ^ M)) - 2 ^ F * b) * hu
  obtain ⟨w, hw⟩ := hdvd
  set v := vπ + 2 ^ j * w with hv
  have hland : T^[j] (A + 3 ^ s * v) = 2 ^ F * b := by
    obtain ⟨-, hTw, -⟩ := hR w
    rw [hodd] at hTw
    have e : A + 3 ^ s * v = A + 3 ^ s * vπ + 2 ^ π.length * 3 ^ s * w := by rw [hv]; ring
    rw [e, hTw]
    have : 3 ^ S * 3 ^ s * w = 3 ^ M * w := by rw [← pow_add, hM, add_comm]
    rw [this, ← hw]
    omega
  refine ⟨v, j, F, hjle, by omega, hland, zz, ?_⟩
  /- 6. Logarithms. -/
  set Q : ℝ := (α : ℝ) + κ * (v : ℝ) with hQ
  set Qs : ℝ := κ * 2 ^ G * b / 3 ^ M with hQs
  have hκr : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h3Mr : (1 : ℝ) ≤ 3 ^ M := one_le_pow₀ (by norm_num)
  have hQspos : 0 < Qs := by positivity
  -- $3^M w = 2^F b - Y_0$ in the reals
  have hwr : (3 : ℝ) ^ M * w = 2 ^ F * b - Y0 := by
    have := congrArg (fun t : ℕ => (t : ℝ)) hw
    push_cast [Nat.cast_sub hYlt.le] at this
    linarith
  have hY0r : (Y0 : ℝ) ≤ K1 := by exact_mod_cast hY0K1
  have hvπr : (vπ : ℝ) ≤ 2 ^ jstar := by
    have : vπ ≤ 2 ^ jstar := le_trans hvπ.le (Nat.pow_le_pow_right (by norm_num) hjle)
    exact_mod_cast this
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ jstar := pow_le_pow_right₀ (by norm_num) hjle
  have h3M0 : (3 : ℝ) ^ M ≠ 0 := by positivity
  have hw' : (w : ℝ) = (2 ^ F * b - Y0) / 3 ^ M := by
    rw [eq_div_iff h3M0]; linarith [hwr]
  have hdiff : Q - Qs = α + κ * vπ - κ * 2 ^ j * Y0 / 3 ^ M := by
    rw [hQ, hQs, hv]
    push_cast
    rw [hw', hGjF, pow_add]
    field_simp
    ring
  have hQD : |Q - Qs| ≤ D := by
    rw [hdiff, hD]
    have hα : (0 : ℝ) ≤ α := Nat.cast_nonneg _
    have hY00 : (0 : ℝ) ≤ Y0 := Nat.cast_nonneg _
    have hvπ0 : (0 : ℝ) ≤ vπ := Nat.cast_nonneg _
    have p1 : (0 : ℝ) ≤ κ * 2 ^ jstar * K1 := by positivity
    have p2 : (0 : ℝ) ≤ κ * 2 ^ jstar := by positivity
    have p3 : (0 : ℝ) ≤ κ * vπ := by positivity
    have t1 : (κ : ℝ) * vπ ≤ κ * 2 ^ jstar := mul_le_mul_of_nonneg_left hvπr (by linarith)
    have t2 : (κ : ℝ) * 2 ^ j * Y0 / 3 ^ M ≤ κ * 2 ^ jstar * K1 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (κ : ℝ) * 2 ^ j * Y0 ≤ κ * 2 ^ jstar * K1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2j (by linarith)) hY0r hY00 (by positivity)
      have h2 : (κ : ℝ) * 2 ^ jstar * K1 * 1 ≤ κ * 2 ^ jstar * K1 * 3 ^ M :=
        mul_le_mul_of_nonneg_left h3Mr p1
      linarith
    have t0 : (0 : ℝ) ≤ κ * 2 ^ j * Y0 / 3 ^ M := by positivity
    rw [abs_le]; constructor <;> linarith
  -- $Q^* \ge 2^G/3^M$ and $K < 2^G$
  have hGL : (2 : ℝ) ^ L ≤ 2 ^ G := pow_le_pow_right₀ (by norm_num) (by omega)
  have hK2G : K < 2 ^ G := by
    have : (0 : ℝ) ≤ K1 := Nat.cast_nonneg _
    linarith
  have hQs_lo : (2 : ℝ) ^ G / 3 ^ M ≤ Qs := by
    rw [hQs, div_le_div_iff_of_pos_right (by positivity)]
    have : (1 : ℝ) * 2 ^ G * 1 ≤ κ * 2 ^ G * b :=
      mul_le_mul (mul_le_mul_of_nonneg_right hκr (by positivity)) hbr (by norm_num) (by positivity)
    linarith
  have hKQ : D * (8 / η + 2) < Qs := by
    have e : D * (8 / η + 2) = K / 3 ^ M := by rw [hK]; field_simp
    rw [e]
    exact lt_of_lt_of_le (div_lt_div_of_pos_right hK2G (by positivity)) hQs_lo
  have hε := UL.logb_close hη hD0 hQspos hQD hKQ
  -- $\log_2 Q^* = \beta - S\theta + G$
  have hQs_log : Real.logb 2 Qs = β - S * θ + G := by
    have hκ0 : (κ : ℝ) ≠ 0 := by linarith
    have hb0 : (b : ℝ) ≠ 0 := by linarith
    rw [hQs, Real.logb_div (by positivity) (by positivity), Real.logb_mul (by positivity) hb0,
      Real.logb_mul hκ0 (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), hβ, hM]
    push_cast; ring
  have key : Real.logb 2 Q - c - E * zz =
      (Real.logb 2 Q - Real.logb 2 Qs) + (β - S * θ - c - n) := by
    have : (E : ℝ) * zz = G + n := by exact_mod_cast hzz.symm
    rw [this, hQs_log]; ring
  rw [key]
  calc |(Real.logb 2 Q - Real.logb 2 Qs) + (β - S * θ - c - n)|
      ≤ |Real.logb 2 Q - Real.logb 2 Qs| + |β - S * θ - c - n| := abs_add_le _ _
    _ < η / 2 + η / 2 := by
        rw [abs_of_pos hfr'.1]; linarith [hfr'.2]
    _ = η := by ring

end Collatz.Buchi.R3.H7
