/-
Implementation of module `U_K3` of `R3/F28a` (additive cells over `TransCh.transCh`).
The upstream module is `U_GOOD`.


Source: in the written proof, the "auxiliary part (images of powers of 3)" of 2-adic richness, and the lemma of module `U_K3`.

Outline:
* `pow3_dense`: replace $c$ by $c' := c + 1 \ge 1$ (choosing one subclass), write $\omega = 2^a\omega'$ ($\omega'$ odd),
  $\nu := a + c'$, and take $n_1 \in M$ from the class $r_1 \bmod 2^{c'}$. With $g := 3^{\omega2^{c'}} = ((3^{\omega'})^2)^{2^{\nu-1}}$,
  repeated squaring from $(3^{\omega'})^2 = 1 + 2^3f$ ($f$ odd) gives $g^{2^i} = 1 + 2^{\nu+2+i}f_i$ ($f_i$ odd).
  This is the LTE form $\nu_2(3^{2^\nu} - 1) = \nu + 2$. By Hensel-type lifting (induction on $J$),
  if $w \equiv P := 3^{\omega n_1} \pmod{2^{\nu+2}}$, there is $t$ with $Pg^t \equiv w \pmod{2^{j'}}$ (in place of the written proof's "counting the order";
  a constructive form of the fact that $\langle g\rangle$ covers all of $\{u \equiv 1 \pmod{2^{\nu+2}}\}$). $n' := n_1 + 2^{c'}t$.
  Since $3^{\omega n} \bmod 2^{j'}$ is determined by $n \bmod 2^{j'}$ ($3^{2^{j'}} \equiv 1$), it is checked that $M' := \{n \in M \mid n \equiv n' \pmod{2^{j'}}\}$
  is dense in a class, and $n \ge N_0$ is taken by `classDense_infinite` (`U_GOOD`).
* `k3_family_rich`: as in the written proof's text. $\beta = 2^e\beta'$; `pow3_dense` with $\omega = 1$ gives $\nu, n_1$;
  $c' := e + \nu + 2$, $r_0 := \gamma + \beta3^{n_1}$ (an element $n_1 \equiv r_1$ of $M$ is used instead of the written proof's $3^{r_1}$).
  $r - \gamma = 2^et$, $w := t\beta'^{-1} \bmod 2^{j-e}$, and the finitely many $n$ with $2^j \nmid \varepsilon_n$ are avoided by $N_0$.
* `k3_thm`: `rich_thm` (`U_GOOD`) and `k3_family_rich`.
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.AutoWF2e
import CollatzProof.Buchi.R3.F28a.U_GOOD

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

namespace UK3

/-- Repeated squaring: if $G = 1 + 2^sf$ ($s \ge 2$, $f$ odd), then $G^{2^i} = 1 + 2^{s+i}f_i$ ($f_i$ odd). -/
lemma pow_two_pow_val (s : ℕ) (hs : 2 ≤ s) (G f : ℤ) (hf : Odd f) (hG : G = 1 + 2 ^ s * f) :
    ∀ i : ℕ, ∃ f' : ℤ, Odd f' ∧ G ^ (2 ^ i) = 1 + 2 ^ (s + i) * f' := by
  intro i
  induction i with
  | zero => exact ⟨f, hf, by simp [hG]⟩
  | succ i ih =>
    obtain ⟨f', hf', h⟩ := ih
    obtain ⟨p, hp⟩ : ∃ p, s + i = p + 1 := ⟨s + i - 1, by omega⟩
    have hp1 : 1 ≤ p := by omega
    refine ⟨f' + 2 ^ p * f' ^ 2, ?_, ?_⟩
    · have h2 : Even ((2 : ℤ) ^ p) := Int.even_pow.mpr ⟨even_two, by omega⟩
      exact hf'.add_even (h2.mul_right _)
    · rw [pow_succ, pow_mul, h, show s + (i + 1) = p + 2 by omega, hp]
      ring

/-- If $\omega'$ is odd, then $(3^{\omega'})^2 = 1 + 2^3f$ ($f$ odd). From $3^{\omega'} \equiv 3 \pmod 8$. -/
lemma three_pow_odd_sq (ω' : ℕ) (h : Odd ω') : ∃ f : ℤ, Odd f ∧ ((3 : ℤ) ^ ω') ^ 2 = 1 + 2 ^ 3 * f := by
  obtain ⟨b, rfl⟩ := h
  have h9 : (9 : ℤ) ^ b ≡ 1 ^ b [ZMOD 8] := Int.ModEq.pow b (by decide)
  rw [one_pow] at h9
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp h9)
  -- $9^b = 1 - 8k$, $3^{2b+1} = 3\cdot9^b = 3 - 24k$
  have e : (3 : ℤ) ^ (2 * b + 1) = 3 * 9 ^ b := by
    rw [pow_succ, pow_mul, show ((3 : ℤ) ^ 2) = 9 by norm_num, mul_comm]
  refine ⟨1 - 18 * k + 72 * k ^ 2, ⟨-9 * k + 36 * k ^ 2, by ring⟩, ?_⟩
  rw [e, show (9 : ℤ) ^ b = 1 - 8 * k by linarith]
  ring

/-- Hensel-type lifting: if $g^{2^i} = 1 + 2^{s+i}f_i$ ($f_i$ odd, $s \ge 1$), then for $J \ge s$, odd $P$, and
$w \equiv P \pmod{2^s}$, there is $t$ with $Pg^t \equiv w \pmod{2^J}$. -/
lemma hensel (g : ℤ) (s : ℕ) (hs : 1 ≤ s)
    (hg : ∀ i : ℕ, ∃ f : ℤ, Odd f ∧ g ^ (2 ^ i) = 1 + 2 ^ (s + i) * f) :
    ∀ J, s ≤ J → ∀ P w : ℤ, Odd P → w ≡ P [ZMOD 2 ^ s] → ∃ t : ℕ, P * g ^ t ≡ w [ZMOD 2 ^ J] := by
  intro J hJ
  induction J, hJ using Nat.le_induction with
  | base => intro P w _ hw; exact ⟨0, by simpa using hw.symm⟩
  | succ J hsJ ih =>
    intro P w hP hw
    obtain ⟨t, ht⟩ := ih P w hP hw
    obtain ⟨e, he⟩ := Int.modEq_iff_dvd.mp ht
    have hw2 : w ≡ P [ZMOD 2] :=
      Int.ModEq.of_dvd (by simpa using (pow_dvd_pow (2 : ℤ) hs)) hw
    have hwodd : Odd w := by
      rw [Int.odd_iff]; rw [Int.odd_iff] at hP; unfold Int.ModEq at hw2; omega
    rcases Int.even_or_odd e with ⟨e', he'⟩ | heo
    · refine ⟨t, Int.modEq_iff_dvd.mpr ⟨e', ?_⟩⟩
      rw [he, he', pow_succ]; ring
    · obtain ⟨f, hf, hgf⟩ := hg (J - s)
      rw [show s + (J - s) = J by omega] at hgf
      have hJ1 : 1 ≤ J := le_trans hs hsJ
      have hev : Even (e - w * f + 2 ^ J * e * f) := by
        have h1 : Even (e - w * f) := heo.sub_odd (hwodd.mul hf)
        have h2 : Even ((2 : ℤ) ^ J) := Int.even_pow.mpr ⟨even_two, by omega⟩
        have h3 : Even ((2 : ℤ) ^ J * e * f) := by
          rw [mul_assoc]; exact h2.mul_right _
        exact h1.add h3
      obtain ⟨k, hk⟩ := hev
      refine ⟨t + 2 ^ (J - s), Int.modEq_iff_dvd.mpr ⟨k, ?_⟩⟩
      have hPg : P * g ^ t = w - 2 ^ J * e := by linarith
      rw [pow_add g t (2 ^ (J - s)), hgf, ← mul_assoc, hPg, pow_succ]
      linear_combination (2 ^ J : ℤ) * hk

/-- $3^{2^J} \equiv 1 \pmod{2^J}$ ($J \ge 1$). From repeated squaring of $9 = 1 + 2^3$. -/
lemma three_pow_two_pow (J : ℕ) (hJ : 1 ≤ J) : (3 : ℤ) ^ (2 ^ J) ≡ 1 [ZMOD 2 ^ J] := by
  obtain ⟨f, _, h⟩ := pow_two_pow_val 3 (by norm_num) 9 1 odd_one (by norm_num) (J - 1)
  have e : (3 : ℤ) ^ (2 ^ J) = 9 ^ (2 ^ (J - 1)) := by
    rw [show 2 ^ J = 2 * 2 ^ (J - 1) by rw [← pow_succ']; congr 1; omega, pow_mul]
    norm_num
  rw [e, h]
  refine Int.modEq_iff_dvd.mpr ⟨-(2 ^ 2 * f), ?_⟩
  rw [show 3 + (J - 1) = J + 2 by omega, pow_add]
  ring

/-- $3^{\omega(n + 2^Jk)} \equiv 3^{\omega n} \pmod{2^J}$ ($J \ge 1$). -/
lemma pow3_shift (ω n k J : ℕ) (hJ : 1 ≤ J) :
    (3 : ℤ) ^ (ω * (n + 2 ^ J * k)) ≡ 3 ^ (ω * n) [ZMOD 2 ^ J] := by
  have h := (three_pow_two_pow J hJ).pow (ω * k)
  rw [one_pow] at h
  have e : (3 : ℤ) ^ (ω * (n + 2 ^ J * k)) = 3 ^ (ω * n) * ((3 : ℤ) ^ (2 ^ J)) ^ (ω * k) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [e]
  have h2 := h.mul_left ((3 : ℤ) ^ (ω * n))
  rwa [mul_one] at h2

/-- $3^{\omega n} \bmod 2^J$ is determined by $n \bmod 2^J$ ($J \ge 1$). -/
lemma pow3_congr (ω J : ℕ) (hJ : 1 ≤ J) (n n' : ℕ) (h : (n : ℤ) ≡ n' [ZMOD 2 ^ J]) :
    (3 : ℤ) ^ (ω * n) ≡ 3 ^ (ω * n') [ZMOD 2 ^ J] := by
  have key : ∀ a b : ℕ, (a : ℤ) ≡ b [ZMOD 2 ^ J] → b ≤ a →
      (3 : ℤ) ^ (ω * a) ≡ 3 ^ (ω * b) [ZMOD 2 ^ J] := by
    intro a b hab hle
    have hd : ((2 ^ J : ℕ) : ℤ) ∣ ((a - b : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hle]
      exact hab.symm.dvd
    obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mp hd
    have ha : a = b + 2 ^ J * k := by rw [← hk]; omega
    rw [ha]
    exact pow3_shift ω b k J hJ
  rcases le_total n' n with hle | hle
  · exact key n n' h hle
  · exact (key n' n h.symm hle).symm

/-- An integer $\beta \ne 0$ is $2^e\beta'$ ($\beta'$ odd). -/
lemma int_two_pow_mul_odd (β : ℤ) (hβ : β ≠ 0) : ∃ (e : ℕ) (β' : ℤ), Odd β' ∧ β = 2 ^ e * β' := by
  obtain ⟨e, m, hm, hmeq⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hβ)
  have hm' : Odd (m : ℤ) := (Int.odd_coe_nat m).mpr hm
  rcases Int.natAbs_eq β with h | h
  · exact ⟨e, m, hm', by rw [h, hmeq]; push_cast; ring⟩
  · exact ⟨e, -m, hm'.neg, by rw [h, hmeq]; push_cast; ring⟩

/-- An odd number has an inverse modulo $2^L$. -/
lemma odd_inv (β' : ℤ) (h : Odd β') (L : ℕ) : ∃ u : ℤ, β' * u ≡ 1 [ZMOD 2 ^ L] := by
  obtain ⟨b, hb⟩ := h
  have hc : IsCoprime β' 2 := ⟨1, -b, by rw [hb]; ring⟩
  obtain ⟨u, v, huv⟩ := hc.pow_right (n := L)
  exact ⟨u, Int.modEq_iff_dvd.mpr ⟨v, by linarith⟩⟩

end UK3

/-- The "auxiliary part (images of powers of 3)" of 2-adic richness in the written proof: if $M$ is 2-adically dense in a class and $\omega \ge 1$, there are $\nu \ge 1$ and $n_1 \in M$ such that,
for every $j' \ge \nu + 2$ and $w \equiv 3^{\omega n_1} \pmod{2^{\nu+2}}$, there are arbitrarily large $n \in M$ with $3^{\omega n} \equiv w \pmod{2^{j'}}$. -/
theorem pow3_dense {M : ℕ → Prop} (hM : ClassDense2 M) (ω : ℕ) (hω : 1 ≤ ω) :
    ∃ ν n1 : ℕ, 1 ≤ ν ∧ M n1 ∧ ∀ j', ν + 2 ≤ j' → ∀ w : ℤ, w ≡ 3 ^ (ω * n1) [ZMOD 2 ^ (ν + 2)] →
      ∀ N0 : ℕ, ∃ n, M n ∧ N0 ≤ n ∧ (3 : ℤ) ^ (ω * n) ≡ w [ZMOD 2 ^ j'] := by
  obtain ⟨c, r1, hc⟩ := hM
  obtain ⟨a, ω', hω'odd, hωeq⟩ := Nat.exists_eq_two_pow_mul_odd (show ω ≠ 0 by omega)
  obtain ⟨n1, hn1M, hn1⟩ := hc (c + 1) (by omega) r1 (Int.ModEq.refl _)
  refine ⟨a + (c + 1), n1, by omega, hn1M, ?_⟩
  intro j' hj' w hw N0
  -- $g := 3^{\omega2^{c+1}}$ and $g^{2^i} = 1 + 2^{\nu+2+i}f_i$
  have hg : ∀ i : ℕ, ∃ f : ℤ, Odd f ∧
      ((3 : ℤ) ^ (ω * 2 ^ (c + 1))) ^ (2 ^ i) = 1 + 2 ^ (a + (c + 1) + 2 + i) * f := by
    obtain ⟨f0, hf0, h0⟩ := UK3.three_pow_odd_sq ω' hω'odd
    intro i
    obtain ⟨f, hf, h⟩ := UK3.pow_two_pow_val 3 (by norm_num) _ f0 hf0 h0 (a + c + i)
    refine ⟨f, hf, ?_⟩
    have e2 : (2 : ℕ) * 2 ^ (a + c + i) = 2 ^ a * 2 ^ (c + 1) * 2 ^ i := by
      rw [← pow_add, ← pow_add, ← pow_succ']; congr 1; omega
    have e1 : ω * 2 ^ (c + 1) * 2 ^ i = ω' * (2 * 2 ^ (a + c + i)) := by
      rw [hωeq, e2]; ring
    rw [← pow_mul, e1, pow_mul, pow_mul, h, show 3 + (a + c + i) = a + (c + 1) + 2 + i by omega]
  have hP : Odd ((3 : ℤ) ^ (ω * n1)) := Odd.pow (Int.odd_iff.mpr (by norm_num))
  obtain ⟨t, ht⟩ := UK3.hensel _ (a + (c + 1) + 2) (by omega) hg j' hj' _ w hP hw
  -- with $n' := n_1 + 2^{c+1}t$, $3^{\omega n'} = 3^{\omega n_1}g^t \equiv w$
  set n' : ℕ := n1 + 2 ^ (c + 1) * t with hn'
  have hn'w : (3 : ℤ) ^ (ω * n') ≡ w [ZMOD 2 ^ j'] := by
    have e : (3 : ℤ) ^ (ω * n') = 3 ^ (ω * n1) * ((3 : ℤ) ^ (ω * 2 ^ (c + 1))) ^ t := by
      rw [← pow_mul, ← pow_add, hn']; congr 1; ring
    rw [e]; exact ht
  -- $n' \equiv r_1 \pmod{2^c}$
  have hn'r1 : (n' : ℤ) ≡ r1 [ZMOD 2 ^ c] := by
    have h1 : (n' : ℤ) ≡ n1 [ZMOD 2 ^ (c + 1)] := by
      rw [hn']
      refine Int.modEq_iff_dvd.mpr ⟨-(t : ℤ), ?_⟩
      push_cast; ring
    exact Int.ModEq.of_dvd (pow_dvd_pow 2 (by omega)) (h1.trans hn1)
  -- $M' := \{n \in M \mid n \equiv n' \pmod{2^{j'}}\}$ is dense in a class
  have hM' : ClassDense2 (fun n => M n ∧ (n : ℤ) ≡ n' [ZMOD 2 ^ j']) := by
    unfold ClassDense2
    refine ⟨j', n', fun j hj r' hr' => ?_⟩
    have hr'r1 : r' ≡ r1 [ZMOD 2 ^ c] :=
      (Int.ModEq.of_dvd (pow_dvd_pow 2 (by omega)) hr').trans hn'r1
    obtain ⟨n, hnM, hnr⟩ := hc j (by omega) r' hr'r1
    exact ⟨n, ⟨hnM, (Int.ModEq.of_dvd (pow_dvd_pow 2 hj) hnr).trans hr'⟩, hnr⟩
  obtain ⟨n, ⟨hnM, hnn'⟩, hN0⟩ := classDense_infinite hM' N0
  refine ⟨n, hnM, hN0, ?_⟩
  exact (UK3.pow3_congr ω j' (by omega) n n' hnn').trans hn'w

/-- The main part of the proof of the lemma of module `U_K3`: the family $\{z_n\}$ is 2-adically rich. -/
theorem k3_family_rich {γ β : ℤ} (hβ : β ≠ 0) {M : ℕ → Prop} (hM : ClassDense2 M) {ε : ℕ → ℤ}
    (hε : ∀ j : ℕ, Set.Finite {n : ℕ | M n ∧ ¬ (2 : ℤ) ^ j ∣ ε n}) {z : ℕ → ℕ}
    (hz : ∀ n, M n → (z n : ℤ) = γ + β * 3 ^ n + ε n) :
    Rich2 (fun w => ∃ n, M n ∧ w = z n) := by
  obtain ⟨e, β', hβ'odd, hβeq⟩ := UK3.int_two_pow_mul_odd β hβ
  obtain ⟨ν, n1, _, hn1M, H⟩ := pow3_dense hM 1 le_rfl
  unfold Rich2
  refine ⟨e + ν + 2, γ + β * 3 ^ n1, ?_⟩
  intro j hj r hr
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hr
  obtain ⟨u, hu⟩ := UK3.odd_inv β' hβ'odd (j - e)
  -- $r - \gamma = 2^et$, $t := \beta'3^{n_1} - 2^{\nu+2}k$
  set t : ℤ := β' * 3 ^ n1 - 2 ^ (ν + 2) * k with ht
  have hrt : r = γ + 2 ^ e * t := by
    have e1 : (2 : ℤ) ^ (e + ν + 2) = 2 ^ e * 2 ^ (ν + 2) := by
      rw [← pow_add, Nat.add_assoc]
    rw [e1, hβeq] at hk
    rw [ht]
    linear_combination -hk
  -- $w := tu$ satisfies $w \equiv 3^{n_1} \pmod{2^{\nu+2}}$
  have hdvdL : (2 : ℤ) ^ (ν + 2) ∣ 2 ^ (j - e) := pow_dvd_pow 2 (by omega)
  have hw : t * u ≡ 3 ^ (1 * n1) [ZMOD 2 ^ (ν + 2)] := by
    rw [one_mul]
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hu
    obtain ⟨d, hd⟩ := hdvdL
    refine Int.modEq_iff_dvd.mpr ⟨3 ^ n1 * d * m + k * u, ?_⟩
    rw [ht]
    linear_combination (3 : ℤ) ^ n1 * hm + (3 : ℤ) ^ n1 * m * hd
  -- avoid the finite set of exceptions
  obtain ⟨B, hB⟩ := (hε j).bddAbove
  obtain ⟨n, hnM, hBn, hn3⟩ := H (j - e) (by omega) (t * u) hw (B + 1)
  have hdiv : (2 : ℤ) ^ j ∣ ε n := by
    by_contra hcon
    have hmem : n ∈ {n : ℕ | M n ∧ ¬ (2 : ℤ) ^ j ∣ ε n} := ⟨hnM, hcon⟩
    have := hB hmem
    omega
  refine ⟨z n, ⟨n, hnM, rfl⟩, ?_⟩
  rw [hz n hnM, hrt, hβeq]
  -- $\beta'3^n \equiv t \pmod{2^{j-e}}$
  rw [one_mul] at hn3
  obtain ⟨m1, hm1⟩ := Int.modEq_iff_dvd.mp hn3
  obtain ⟨m2, hm2⟩ := Int.modEq_iff_dvd.mp hu
  obtain ⟨m3, hm3⟩ := hdiv
  have ej : (2 : ℤ) ^ j = 2 ^ e * 2 ^ (j - e) := by rw [← pow_add]; congr 1; omega
  refine Int.modEq_iff_dvd.mpr ⟨β' * m1 + t * m2 - m3, ?_⟩
  rw [hm3, ej]
  linear_combination (2 : ℤ) ^ e * β' * hm1 + (2 : ℤ) ^ e * t * hm2

/-- The lemma of module `U_K3` (from `F28a.rich_stmt` and `k3_family_rich`). -/
theorem k3_thm : k3_stmt := by
  intro R C x γ β hβ M hM ε hε z hz hR
  exact rich_thm R C x (fun w => ∃ n, M n ∧ w = z n)
    (by rintro w ⟨n, hn, rfl⟩; exact hR n hn) (k3_family_rich hβ hM hε hz)

end Collatz.Buchi.R3.F28a
