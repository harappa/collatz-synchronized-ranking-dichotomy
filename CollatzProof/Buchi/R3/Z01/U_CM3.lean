/-
Implementation of the module `U_CM3` (no markers of gaps in the proofs).
Steps 2, 3, 4 and 6 of the proposition `Z01.countMon` in the written proof (with the corrected order of limits: fix $J$ and let
$\mu \to \infty$, then take the infimum over $J$).

Route (auxiliary lemmas in the namespace `…Z01.UCM3`):
* Step 2 (backward): $x_1 \in \{\rho, 2\rho\}$ of `choose_x1`, $\xi_\mu := g^\mu(x_1)$. By `dens_T_le` of the module `U_CM1` and
  `TQ_two_mul`, `TQ_gQ`, $d(\rho) \le d(\xi_\mu)$. The denominator is $3^{\mu+v}b_0$ (`gQ_iter_den`).
* Step 3 (bottom class): $S$ is the set of states visited infinitely often by the run of $\xi_\mu$. Apply `count_good` of the module `U_Trap` to
  the transducer `toL A` all of whose outputs are equal ($\Gamma := $ `Unit`) ("good" = "stays in $S$").
  Every word of length $h\lvert P\rvert$ occurs at late positions (`window_all` of the module `U_Win` and the periodicity of the digits), so there are no transitions
  leaving $S$. Strong connectivity and reachability are paths along the run.
* Step 4 (frequency of windows): the same sequence of values $c_p \in (0, D)$ as in the module `U_Win` ($2c_{p+1} = c_p + (c_p \bmod 2)D$). Let $n$ be
  the least positive number with $2^n \equiv 1 \pmod D$; then $k \mapsto c_{p_2+k}$ ($k < n$) is injective, and its image $H$ satisfies
  "if $y' < D$, $y' \equiv y \pmod E$, and $y \in H$, then $y' \in H$" (a copy of the covering of Win, through `two_pow_cover`).
  Hence $H = \{r + Et : r \in H_E,\ t < N\}$ ($N := D/E = 3^{\mu' - \beta - 1}$), $\lvert H\rvert = \lvert H_E\rvert N$.
  The word of $J$ digits from position $p$ is determined by $c_p$ alone (`wv`), and if the words agree, the $c_p$ are congruent modulo $2^J$ ($2^Jc_{p+J} =
  c_p + D\,v_{p,J}$). Since $E$ is odd, for each $r$ and word $v$, $\#\{t < N : \text{word}(r + Et) = v\} \le N/2^J + 1$.
  The written proof counts the elements of $H$ in the interval $I_v$; here the same fact is counted by classes modulo $2^J$ (in the form frequency $\le 2^{-J} + E/D$).
  Each transition is covered by exactly $J$ windows (edge error $J^2 w_{\max}$), so comparing the sum over $m$ periods with `dens_spec`,
  as $m \to \infty$, $JN\,d(\xi) \le N\cdot\mathrm{avgMax}(S, J) + 2^JJw_{\max}$.
* Step 6: $S_\mu$ takes only finitely many values, so the same $S$ occurs for infinitely many $\mu$. Fixing $J$ and letting $\mu \to \infty$,
  $J\,d(\rho) \le \mathrm{avgMax}(S, J)$; taking the infimum over all $J \ge 1$ gives $d(\rho) \le g_B(S)$.
  `gB` is an infimum by definition, so the ergodic estimate (the limit) of the module `U_CM2` is not used.
-/
import CollatzProof.Buchi.R3.Z01.Defs
import CollatzProof.Buchi.R3.Z01.U_CM1
import CollatzProof.Buchi.R3.Z01.U_CM2
import CollatzProof.Buchi.R3.Z01.U_Win
import CollatzProof.Buchi.R3.Z01.U_PrimRoot
import CollatzProof.Buchi.R3.Z01.U_Trap

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UCM3

/-! ### Representations and parities (a copy of auxiliary lemmas of the module `U_Win`) -/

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

/-! ### Numerators of iterates of $\sigma$ (a copy from the module `U_Win`) -/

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

theorem Nseq_stay {b a : ℤ} (hb : b % 2 = 1) {p0 : ℕ} (h0 : -b < Nseq b a p0 ∧ Nseq b a p0 < 0) :
    ∀ p, p0 ≤ p → -b < Nseq b a p ∧ Nseq b a p < 0 := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base => exact h0
  | succ p _ ih =>
    have e := Nseq_succ hb a p
    split_ifs at e <;> omega

/-- The sequence of values $c_p := -N_p \in (0, D)$ ($p \ge \pi_0$) of the written proof. -/
theorem cseq_exists {ξ : ℚ} (hD : ξ.den % 2 = 1) (hD3 : 3 ≤ ξ.den) :
    ∃ (p0 : ℕ) (c : ℕ → ℕ), (∀ p, p0 ≤ p → 0 < c p ∧ c p < ξ.den) ∧
      (∀ p, p0 ≤ p → (dig ξ p = true ↔ c p % 2 = 1)) ∧
      (∀ p, p0 ≤ p → 2 * c (p + 1) = c p + (c p % 2) * ξ.den) ∧
      (∀ p, p0 ≤ p → Nat.Coprime (c p) ξ.den) := by
  set D := ξ.den with hDdef
  set b : ℤ := (D : ℤ) with hbdef
  have hbodd : b % 2 = 1 := by omega
  have hb3 : 3 ≤ b := by omega
  have hz : ξ = (ξ.num : ℚ) / (b : ℚ) := by
    rw [hbdef, Int.cast_natCast, Rat.num_div_den]
  have hcop : IsCoprime ξ.num b := isCoprime_num_den ξ
  obtain ⟨p0, h0⟩ := Nseq_reach hbodd hb3 hcop
  have hstay := Nseq_stay hbodd h0
  set c : ℕ → ℕ := fun p => (-(Nseq b ξ.num p)).toNat with hcdef
  have hcz : ∀ p, p0 ≤ p → (c p : ℤ) = -Nseq b ξ.num p := by
    intro p hp
    have := hstay p hp
    simp only [hcdef]
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨p0, c, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have h1 := hcz p hp
    have h2 := hstay p hp
    omega
  · intro p hp
    rw [dig_eq hbodd hz p, decide_eq_true_iff]
    have := hcz p hp
    omega
  · intro p hp
    have e := Nseq_succ hbodd ξ.num p
    have h1 := hcz p hp
    have h2 := hcz (p + 1) (by omega)
    rcases Nat.mod_two_eq_zero_or_one (c p) with hm | hm <;> rw [hm] <;>
      split_ifs at e <;> omega
  · intro p hp
    have h1 := (IsCoprime.neg_left_iff _ _).mpr (Nseq_coprime hbodd hcop p)
    rw [← hcz p hp] at h1
    exact Nat.isCoprime_iff_coprime.mp h1

/-! ### Congruences of the sequence of values (a copy from the module `U_Win`, with period and injectivity) -/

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

/-- Period $n$ ($2^n \equiv 1$). -/
theorem c_period (hrec : ∀ p, p0 ≤ p → 2 * c (p + 1) ≡ c p [MOD D]) (hlt : ∀ p, p0 ≤ p → c p < D)
    {n : ℕ} (hn : 2 ^ n ≡ 1 [MOD D]) : ∀ m p, p0 ≤ p → c (p + m * n) = c p := by
  intro m
  induction m with
  | zero => intro p _; simp
  | succ m ih =>
    intro p hp
    have hq : p0 ≤ p + m * n := by omega
    have h1 := pow_mul_c hrec hq n
    have h2 : 2 ^ n * c (p + m * n + n) ≡ 1 * c (p + m * n + n) [MOD D] := hn.mul_right _
    rw [one_mul] at h2
    have h3 := eq_of_modEq_lt (h2.symm.trans h1) (hlt _ (by omega)) (hlt _ hq)
    rw [show p + (m + 1) * n = p + m * n + n by ring, h3, ih p hp]

/-- The values within one period are pairwise distinct ($n$ is the least positive number with $2^n \equiv 1$). -/
theorem c_injOn (hrec : ∀ p, p0 ≤ p → 2 * c (p + 1) ≡ c p [MOD D])
    (hcop : ∀ p, p0 ≤ p → Nat.Coprime (c p) D) {n : ℕ}
    (hmin : ∀ k, 0 < k → k < n → ¬ 2 ^ k ≡ 1 [MOD D]) {p1 : ℕ} (hp1 : p0 ≤ p1) :
    Set.InjOn (fun k => c (p1 + k)) ↑(Finset.range n) := by
  have key : ∀ k k', k < k' → k' < n → c (p1 + k) = c (p1 + k') → False := by
    intro k k' hkk hk' he
    have h1 := pow_mul_c hrec (show p0 ≤ p1 + k by omega) (k' - k)
    rw [show p1 + k + (k' - k) = p1 + k' by omega, he] at h1
    have h2 : 2 ^ (k' - k) * c (p1 + k') ≡ 1 * c (p1 + k') [MOD D] := by rw [one_mul]; exact h1
    have hg : Nat.gcd D (c (p1 + k')) = 1 := (hcop _ (by omega)).symm
    exact hmin (k' - k) (by omega) (by omega) (Nat.ModEq.cancel_right_of_coprime hg h2)
  intro k hk k' hk' he
  simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
  simp only at he
  rcases lt_trichotomy k k' with h | h | h
  · exact (key k k' h hk' he).elim
  · exact h
  · exact (key k' k h hk he.symm).elim

end Seq

/-! ### From congruences modulo $E$ to coprimality modulo $D$ and the exponent of the covering (a copy from the module `U_Win`) -/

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

/-! ### The word of a window is determined by the value alone -/

/-- One step of the value, $y \mapsto (y + (y \bmod 2)D)/2$. -/
def cstep (D y : ℕ) : ℕ := (y + (y % 2) * D) / 2

theorem two_mul_cstep {D : ℕ} (hD : D % 2 = 1) (y : ℕ) : 2 * cstep D y = y + (y % 2) * D := by
  unfold cstep
  rcases Nat.mod_two_eq_zero_or_one y with h | h <;> rw [h] <;> omega

/-- The word of $J$ digits read from the value $y$. -/
def wv (D J y : ℕ) : Fin J → Bool := fun i => decide ((cstep D)^[i] y % 2 = 1)

/-- The value of a window $\sum_{i<J} (\text{parity}_i)\,2^i$. -/
def wval (D J y : ℕ) : ℕ := ∑ i ∈ Finset.range J, ((cstep D)^[i] y % 2) * 2 ^ i

theorem pow_mul_iter {D : ℕ} (hD : D % 2 = 1) (y : ℕ) :
    ∀ J, 2 ^ J * (cstep D)^[J] y = y + D * wval D J y
  | 0 => by simp [wval]
  | J + 1 => by
    have ih := pow_mul_iter hD y J
    have hw : wval D (J + 1) y = wval D J y + ((cstep D)^[J] y % 2) * 2 ^ J :=
      Finset.sum_range_succ _ _
    rw [Function.iterate_succ_apply', pow_succ, hw]
    calc 2 ^ J * 2 * cstep D ((cstep D)^[J] y) = 2 ^ J * (2 * cstep D ((cstep D)^[J] y)) := by ring
      _ = 2 ^ J * ((cstep D)^[J] y + ((cstep D)^[J] y % 2) * D) := by rw [two_mul_cstep hD]
      _ = 2 ^ J * (cstep D)^[J] y + D * (((cstep D)^[J] y % 2) * 2 ^ J) := by ring
      _ = y + D * (wval D J y + ((cstep D)^[J] y % 2) * 2 ^ J) := by rw [ih]; ring

/-- If the words agree, the values are congruent modulo $2^J$. -/
theorem modEq_of_wv_eq {D J : ℕ} (hD : D % 2 = 1) {y y' : ℕ} (h : wv D J y = wv D J y') :
    y ≡ y' [MOD 2 ^ J] := by
  have hval : wval D J y = wval D J y' := by
    unfold wval
    apply Finset.sum_congr rfl
    intro i hi
    have hh := congrFun h ⟨i, Finset.mem_range.mp hi⟩
    simp only [wv, decide_eq_decide] at hh
    have hx : (cstep D)^[i] y % 2 = (cstep D)^[i] y' % 2 := by
      rcases Nat.mod_two_eq_zero_or_one ((cstep D)^[i] y) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one ((cstep D)^[i] y') with h2 | h2
      · rw [h1, h2]
      · exact absurd (hh.mpr h2) (by omega)
      · exact absurd (hh.mp h1) (by omega)
      · rw [h1, h2]
    rw [hx]
  have e1 := pow_mul_iter hD y J
  have e2 := pow_mul_iter hD y' J
  rw [hval] at e1
  have m1 : y + D * wval D J y' ≡ 0 [MOD 2 ^ J] := by
    rw [← e1]; exact (Nat.modEq_zero_iff_dvd).mpr (Dvd.intro _ rfl)
  have m2 : y' + D * wval D J y' ≡ 0 [MOD 2 ^ J] := by
    rw [← e2]; exact (Nat.modEq_zero_iff_dvd).mpr (Dvd.intro _ rfl)
  exact Nat.ModEq.add_right_cancel' _ (m1.trans m2.symm)

/-- For each $r$ and word $v$, $\#\{t < N : \text{word}(r + Et) = v\} \le N/2^J + 1$ ($E$ odd). -/
theorem fiber_card {D E J N r : ℕ} (hD : D % 2 = 1) (hE : E % 2 = 1) (v : Fin J → Bool) :
    ((Finset.range N).filter (fun t => wv D J (r + E * t) = v)).card ≤ N / 2 ^ J + 1 := by
  have key : ∀ t ∈ (Finset.range N).filter (fun t => wv D J (r + E * t) = v),
      ∀ t' ∈ (Finset.range N).filter (fun t => wv D J (r + E * t) = v), t ≡ t' [MOD 2 ^ J] := by
    intro t ht t' ht'
    rw [Finset.mem_filter] at ht ht'
    have h1 := modEq_of_wv_eq hD (ht.2.trans ht'.2.symm)
    have h2 : E * t ≡ E * t' [MOD 2 ^ J] := Nat.ModEq.add_left_cancel' r h1
    have hc2 : Nat.Coprime 2 E := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hE)
    have hcop : Nat.gcd (2 ^ J) E = 1 := Nat.Coprime.pow_left J hc2
    exact Nat.ModEq.cancel_left_of_coprime hcop h2
  calc _ ≤ (Finset.range (N / 2 ^ J + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun t => t / 2 ^ J)
        · intro t ht
          have ht' := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
          rw [Finset.mem_range] at ht'
          rw [Finset.coe_range, Set.mem_Iio]
          have : t / 2 ^ J ≤ N / 2 ^ J := Nat.div_le_div_right ht'.le
          show t / 2 ^ J < N / 2 ^ J + 1
          omega
        · intro t ht t' ht' he
          have hm := key t (Finset.mem_coe.mp ht) t' (Finset.mem_coe.mp ht')
          unfold Nat.ModEq at hm
          simp only at he
          calc t = 2 ^ J * (t / 2 ^ J) + t % 2 ^ J := (Nat.div_add_mod t _).symm
            _ = 2 ^ J * (t' / 2 ^ J) + t' % 2 ^ J := by rw [he, hm]
            _ = t' := Nat.div_add_mod t' _
    _ = N / 2 ^ J + 1 := Finset.card_range _

/-- Bound by the sum over words. -/
theorem sum_fiber_le {D E J N r : ℕ} (hD : D % 2 = 1) (hE : E % 2 = 1) (G : (Fin J → Bool) → ℕ) :
    ∑ t ∈ Finset.range N, G (wv D J (r + E * t)) ≤ (∑ v, G v) * (N / 2 ^ J + 1) := by
  rw [← Finset.sum_fiberwise (Finset.range N) (fun t => wv D J (r + E * t)), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro v _
  calc ∑ t ∈ (Finset.range N).filter (fun t => wv D J (r + E * t) = v), G (wv D J (r + E * t))
      = ∑ t ∈ (Finset.range N).filter (fun t => wv D J (r + E * t) = v), G v := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
    _ = ((Finset.range N).filter (fun t => wv D J (r + E * t) = v)).card * G v := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (N / 2 ^ J + 1) * G v := Nat.mul_le_mul_right _ (fiber_card hD hE v)
    _ = G v * (N / 2 ^ J + 1) := by ring

/-- If $H$ is a complete union of classes modulo $E$, then $H = \{r + Et : r \in H_E,\ t < N\}$. -/
theorem sum_decomp {E N : ℕ} (hE : 0 < E) (H : Finset ℕ) (hlt : ∀ y ∈ H, y < E * N)
    (hcl : ∀ y ∈ H, ∀ y', y' < E * N → y' ≡ y [MOD E] → y' ∈ H) (G : ℕ → ℕ) :
    ∑ y ∈ H, G y = ∑ r ∈ H.filter (· < E), ∑ t ∈ Finset.range N, G (r + E * t) ∧
      H.card = (H.filter (· < E)).card * N := by
  set f : ℕ × ℕ → ℕ := fun x => x.1 + E * x.2 with hf
  have hinj : Set.InjOn f ↑(H.filter (· < E) ×ˢ Finset.range N) := by
    intro x hx x' hx' he
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx hx'
    simp only [hf] at he
    have h1 : x.1 = x'.1 := by
      have := congrArg (· % E) he
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.2, Nat.mod_eq_of_lt hx'.1.2] at this
      exact this
    have h2 : x.2 = x'.2 := by
      rw [h1] at he
      exact Nat.eq_of_mul_eq_mul_left hE (Nat.add_left_cancel he)
    exact Prod.ext h1 h2
  have himg : (H.filter (· < E) ×ˢ Finset.range N).image f = H := by
    ext y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨r, t⟩, hrt, rfl⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hrt
      obtain ⟨⟨hr, hrE⟩, ht⟩ := hrt
      apply hcl r hr
      · have h := Nat.mul_le_mul_left E (show t + 1 ≤ N from ht)
        simp only [hf]
        nlinarith
      · simp only [hf]
        show (r + E * t) % E = r % E
        exact Nat.add_mul_mod_self_left r E t
    · intro hy
      have hyN := hlt y hy
      have hN : 0 < N := by
        rcases Nat.eq_zero_or_pos N with h | h
        · rw [h, mul_zero] at hyN; omega
        · exact h
      refine ⟨⟨y % E, y / E⟩, ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨hcl y hy (y % E) ?_ (Nat.mod_modEq y E), Nat.mod_lt _ hE⟩, ?_⟩
        · have := Nat.mod_lt y hE
          nlinarith
        · exact (Nat.div_lt_iff_lt_mul hE).mpr (by rw [mul_comm]; exact hyN)
      · simp only [hf]
        exact Nat.mod_add_div y E
  constructor
  · calc ∑ y ∈ H, G y = ∑ y ∈ (H.filter (· < E) ×ˢ Finset.range N).image f, G y := by rw [himg]
      _ = ∑ x ∈ H.filter (· < E) ×ˢ Finset.range N, G (f x) := Finset.sum_image hinj
      _ = _ := Finset.sum_product _ _ _
  · calc H.card = ((H.filter (· < E) ×ˢ Finset.range N).image f).card := by rw [himg]
      _ = _ := by rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]


/-! ### Runs of transducers (a copy of auxiliary lemmas of the module `U_Trap`) -/

section Gen
variable {Q : Type u} {Γ : Type v} (M : LTrans Q Γ)

theorem runFrom_append : ∀ (q : Q) (a b : List Bool), M.runFrom q (a ++ b) = M.runFrom (M.runFrom q a) b
  | _, [], _ => rfl
  | q, x :: a, b => runFrom_append (M.step q x) a b

theorem goodRun_append (S : Set Q) (γ : Γ) : ∀ (q : Q) (a b : List Bool),
    GoodRun M S γ q (a ++ b) ↔ GoodRun M S γ q a ∧ GoodRun M S γ (M.runFrom q a) b
  | q, [], b => by simp [GoodRun, LTrans.runFrom]
  | q, x :: a, b => by
    simp only [List.cons_append, GoodRun, LTrans.runFrom]
    rw [goodRun_append S γ (M.step q x) a b]
    tauto

theorem runFrom_range (s : ℕ → Bool) (i : ℕ) : ∀ L,
    M.runFrom (stState M s i) ((List.range L).map (fun k => s (i + k))) = stState M s (i + L)
  | 0 => rfl
  | L + 1 => by
    rw [List.range_succ, List.map_append, runFrom_append, runFrom_range s i L]
    rfl

theorem exists_short [Fintype Q] (q p : Q) (w : List Bool) (hw : M.runFrom q w = p) :
    ∃ w', M.runFrom q w' = p ∧ w'.length < Fintype.card Q := by
  induction hL : w.length using Nat.strong_induction_on generalizing w with
  | _ L ih =>
    by_cases hlt : L < Fintype.card Q
    · exact ⟨w, hw, hL ▸ hlt⟩
    · have hcard : Fintype.card Q < Fintype.card (Fin (L + 1)) := by simp; omega
      obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin (L + 1) => M.runFrom q (w.take k)) hcard
      have hcut : ∀ i j : ℕ, i < j → j ≤ L → M.runFrom q (w.take i) = M.runFrom q (w.take j) →
          ∃ w', M.runFrom q w' = p ∧ w'.length < Fintype.card Q := by
        intro i j hij hjL he
        have h1 : M.runFrom q (w.take i ++ w.drop j) = p := by
          rw [runFrom_append, he, ← runFrom_append, List.take_append_drop]; exact hw
        have h2 : (w.take i ++ w.drop j).length < L := by
          simp only [List.length_append, List.length_take, List.length_drop]; omega
        exact ih _ h2 _ h1 rfl
      have hxy' : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hxy' with h | h
      · exact hcut x y h (by omega) hf
      · exact hcut y x h (by omega) hf.symm

theorem good_of_tail (s : ℕ → Bool) (S : Set Q) (γ : Γ) {e e2 : ℕ}
    (hS : ∀ i, e2 ≤ i → stState M s i ∈ S) (hγ : ∀ i, e ≤ i → stOut M s i = some γ) :
    ∀ L p, e ≤ p → e2 ≤ p → GoodRun M S γ (stState M s p) (List.ofFn (fun i : Fin L => s (p + i)))
  | 0, _, _, _ => by simp [GoodRun]
  | L + 1, p, h1, h2 => by
    rw [List.ofFn_succ]
    have ih := good_of_tail s S γ hS hγ L (p + 1) (by omega) (by omega)
    have e1 : (fun i : Fin L => s (p + ((Fin.succ i : Fin (L + 1)) : ℕ))) =
        (fun i : Fin L => s (p + 1 + i)) := by
      funext i; congr 1; simp only [Fin.val_succ]; omega
    simp only [Fin.val_zero, add_zero]
    rw [e1]
    exact ⟨hS (p + 1) (by omega), hγ p h1, ih⟩

end Gen

theorem bern (a : ℕ) : ∀ h, a ^ h * (a + h) ≤ a * (a + 1) ^ h
  | 0 => by simp
  | h + 1 => by
    have ih := bern a h
    have h1 : a * (a + (h + 1)) ≤ (a + 1) * (a + h) := by nlinarith
    calc a ^ (h + 1) * (a + (h + 1)) = a ^ h * (a * (a + (h + 1))) := by ring
      _ ≤ a ^ h * ((a + 1) * (a + h)) := Nat.mul_le_mul_left _ h1
      _ = (a + 1) * (a ^ h * (a + h)) := by ring
      _ ≤ (a + 1) * (a * (a + 1) ^ h) := Nat.mul_le_mul_left _ ih
      _ = a * (a + 1) ^ (h + 1) := by ring

theorem count_lt {n : ℕ} (hn : 1 ≤ n) :
    n * (2 ^ n - 1) ^ (n * (2 ^ n - 1) + 1) < 2 ^ ((n * (2 ^ n - 1) + 1) * n) := by
  set a := 2 ^ n - 1 with ha
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have ha1 : 1 ≤ a := by omega
  have hpow : 2 ^ ((n * a + 1) * n) = (a + 1) ^ (n * a + 1) := by
    rw [mul_comm, pow_mul, ha, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ n)]
  rw [hpow]
  have hb := bern a (n * a + 1)
  have hapos : 0 < a ^ (n * a + 1) := Nat.pos_of_ne_zero (by positivity)
  have h3 : a * (n * a ^ (n * a + 1)) < a ^ (n * a + 1) * (a + (n * a + 1)) := by nlinarith
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h3 hb)

/-! ### Runs of weighted automata -/

section Run
variable {P : Type u} (A : WAut P)

/-- View a weighted automaton as a transducer all of whose outputs are equal ($\Gamma :=$ `Unit`). -/
def toL : LTrans P Unit := ⟨A.start, A.step, fun _ _ => some ()⟩

theorem runFrom_toL : ∀ (q : P) (w : List Bool), (toL A).runFrom q w = A.runFrom q w
  | _, [] => rfl
  | q, b :: w => runFrom_toL (A.step q b) w

theorem wsum_st (s : ℕ → Bool) : ∀ (K p : ℕ),
    A.wsum (stState (toL A) s p) (List.ofFn (fun i : Fin K => s (p + i))) =
      ∑ i ∈ Finset.range K, A.wt (stState (toL A) s (p + i)) (s (p + i))
  | 0, p => by simp [WAut.wsum]
  | K + 1, p => by
    rw [List.ofFn_succ, Finset.sum_range_succ']
    have ih := wsum_st s K (p + 1)
    have e : (fun i : Fin K => s (p + ((Fin.succ i : Fin (K + 1)) : ℕ))) =
        (fun i : Fin K => s (p + 1 + i)) := by
      funext i; congr 1; simp only [Fin.val_succ]; omega
    simp only [Fin.val_zero, add_zero, WAut.wsum]
    rw [e, show A.step (stState (toL A) s p) (s p) = stState (toL A) s (p + 1) from rfl, ih, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show p + 1 + i = p + (i + 1) by omega]

theorem wPref_st (s : ℕ → Bool) (K : ℕ) :
    A.wPref s K = ∑ i ∈ Finset.range K, A.wt (stState (toL A) s i) (s i) := by
  have h := wsum_st A s K 0
  simp only [zero_add] at h
  exact h

variable [Fintype P]

/-- The maximum weight. -/
def wmax : ℕ := Finset.univ.sup (fun x : P × Bool => A.wt x.1 x.2)

theorem wt_le (q : P) (b : Bool) : A.wt q b ≤ wmax A :=
  Finset.le_sup (f := fun x : P × Bool => A.wt x.1 x.2) (Finset.mem_univ (q, b))

theorem wsum_le : ∀ (q : P) (w : List Bool), A.wsum q w ≤ w.length * wmax A
  | _, [] => by simp [WAut.wsum]
  | q, b :: w => by
    simp only [WAut.wsum, List.length_cons]
    have h1 := wt_le A q b
    have h2 := wsum_le (A.step q b) w
    nlinarith

/-- Step 3 of the written proof: the set of states visited infinitely often is a reachable bottom class, if every long word occurs at late positions. -/
theorem bottom_of_tail {s : ℕ → Bool} (S : Finset P) (p1 : ℕ)
    (hS : ∀ q, q ∈ S ↔ ∀ N, ∃ i, N ≤ i ∧ stState (toL A) s i = q)
    (hp1 : ∀ i, p1 ≤ i → stState (toL A) s i ∈ S) (h : ℕ)
    (hcount : Fintype.card P * (2 ^ Fintype.card P - 1) ^ h < 2 ^ (h * Fintype.card P))
    (hwin : ∀ w : Fin (h * Fintype.card P) → Bool,
      ∃ p, p1 ≤ p ∧ ∀ i : Fin (h * Fintype.card P), s (p + i) = w i) :
    A.Bottom S := by
  refine ⟨⟨stState (toL A) s p1, hp1 p1 le_rfl⟩, ⟨(List.range p1).map (fun k => s (0 + k)), ?_⟩, ?_, ?_⟩
  · have := runFrom_range (toL A) s 0 p1
    rw [runFrom_toL, zero_add] at this
    rw [show A.start = stState (toL A) s 0 from rfl, this]
    exact hp1 p1 le_rfl
  · by_contra hbad
    simp only [not_forall] at hbad
    obtain ⟨p, hp, b, hpb⟩ := hbad
    have hkill : ∀ q ∈ (↑S : Set P), ∃ w : List Bool, w.length ≤ Fintype.card P ∧
        ¬ GoodRun (toL A) (↑S) () q w := by
      intro q hq
      obtain ⟨i, hi, hqi⟩ := (hS q).mp (Finset.mem_coe.mp hq) p1
      obtain ⟨j, hj, hpj⟩ := (hS p).mp hp i
      have hpath := runFrom_range (toL A) s i (j - i)
      rw [show i + (j - i) = j by omega, hqi, hpj] at hpath
      obtain ⟨w', hw', hlen⟩ := exists_short (toL A) q p _ hpath
      refine ⟨w' ++ [b], by simp; omega, ?_⟩
      rw [goodRun_append, hw']
      rintro ⟨_, hg⟩
      exact hpb (Finset.mem_coe.mp hg.1)
    have hall : ∀ w : Fin (h * Fintype.card P) → Bool,
        ∃ q ∈ (↑S : Set P), GoodRun (toL A) (↑S) () q (List.ofFn w) := by
      intro w
      obtain ⟨q, hq, hqw⟩ := hwin w
      refine ⟨stState (toL A) s q, Finset.mem_coe.mpr (hp1 q hq), ?_⟩
      have hg := good_of_tail (toL A) s (↑S) () (e := 0) (e2 := p1)
        (fun i hi => Finset.mem_coe.mpr (hp1 i hi)) (fun i _ => rfl) (h * Fintype.card P) q
        (Nat.zero_le _) hq
      have heq : (fun i : Fin (h * Fintype.card P) => s (q + i)) = w := funext hqw
      rw [heq] at hg
      exact hg
    have hcg := count_good (toL A) (↑S) () hkill h
    have hcardall : Nat.card {v : Fin (h * Fintype.card P) → Bool //
        ∃ q ∈ (↑S : Set P), GoodRun (toL A) (↑S) () q (List.ofFn v)} = 2 ^ (h * Fintype.card P) := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    rw [hcardall] at hcg
    exact (not_le.mpr hcount) hcg
  · intro q hq t ht
    obtain ⟨i, hi, hqi⟩ := (hS q).mp hq p1
    obtain ⟨j, hj, htj⟩ := (hS t).mp ht i
    have hpath := runFrom_range (toL A) s i (j - i)
    rw [show i + (j - i) = j by omega, hqi, htj, runFrom_toL] at hpath
    exact ⟨_, hpath⟩

end Run

/-! ### Covering by windows, and limits -/

/-- Each position is covered by exactly $J$ windows (edge error $J^2W$). -/
theorem window_cover (f : ℕ → ℕ) (W : ℕ) (hf : ∀ i, f i ≤ W) (a L J : ℕ) :
    J * ∑ p ∈ Finset.range L, f (a + p) ≤
      ∑ p ∈ Finset.range L, ∑ i ∈ Finset.range J, f (a + p + i) + J * (J * W) := by
  have hshift : ∀ i, ∑ p ∈ Finset.range L, f (a + p) ≤
      ∑ p ∈ Finset.range L, f (a + p + i) + i * W := by
    intro i
    have e1 : ∑ p ∈ Finset.range (i + L), f (a + p) =
        ∑ p ∈ Finset.range i, f (a + p) + ∑ p ∈ Finset.range L, f (a + (i + p)) :=
      Finset.sum_range_add _ _ _
    have e2 : ∑ p ∈ Finset.range (L + i), f (a + p) =
        ∑ p ∈ Finset.range L, f (a + p) + ∑ p ∈ Finset.range i, f (a + (L + p)) :=
      Finset.sum_range_add _ _ _
    have e3 : ∑ p ∈ Finset.range i, f (a + p) ≤ i * W := by
      calc _ ≤ ∑ p ∈ Finset.range i, W := Finset.sum_le_sum (fun p _ => hf _)
        _ = i * W := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have e4 : ∑ p ∈ Finset.range L, f (a + (i + p)) = ∑ p ∈ Finset.range L, f (a + p + i) :=
      Finset.sum_congr rfl (fun p _ => by rw [show a + (i + p) = a + p + i by ring])
    rw [add_comm i L] at e1
    generalize i * W = iw at e3 ⊢
    omega
  rw [Finset.sum_comm]
  calc J * ∑ p ∈ Finset.range L, f (a + p)
      = ∑ i ∈ Finset.range J, ∑ p ∈ Finset.range L, f (a + p) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range J, (∑ p ∈ Finset.range L, f (a + p + i) + J * W) :=
        Finset.sum_le_sum (fun i hi => le_trans (hshift i)
          (Nat.add_le_add_left (Nat.mul_le_mul_right W (Finset.mem_range.mp hi).le) _))
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- If $m a \le m b + c$ for every $m$, then $a \le b$. -/
theorem le_of_forall_mul {a b c : ℝ} (h : ∀ m : ℕ, (m : ℝ) * a ≤ m * b + c) : a ≤ b := by
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < a - b := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (c / (a - b))
  have h1 := h m
  have h2 : c < m * (a - b) := by rwa [div_lt_iff₀ hpos] at hm
  nlinarith


/-! ### Step 4 of the written proof: frequency of windows -/

/-- Step 4 of the written proof: if the run of a point $\xi$ with denominator $D = 3^{\mu'}b_0$ stays in `S` from position $p_1$ on, then
$JN\,d(\xi) \le N\cdot\mathrm{avgMax}(S, J) + 2^JJw_{\max}$ ($N = D/E = 3^{\mu' - \beta - 1}$). -/
theorem freq_core {P : Type u} [Fintype P] (A : WAut P) {ξ : ℚ} {b0 μ' : ℕ} (hb : b0 % 2 = 1)
    (h3 : ¬ 3 ∣ b0) (hμ : padicValNat 3 (orderOf (2 : ZMod b0)) + 1 ≤ μ')
    (hD : ξ.den = 3 ^ μ' * b0) (hξ : OddDen ξ) (S : Finset P) (p1 : ℕ)
    (hp1 : ∀ i, p1 ≤ i → stState (toL A) (dig ξ) i ∈ S) (J : ℕ) :
    (J : ℝ) * ((3 ^ (μ' - (padicValNat 3 (orderOf (2 : ZMod b0)) + 1)) : ℕ) : ℝ) * A.dens ξ ≤
      ((3 ^ (μ' - (padicValNat 3 (orderOf (2 : ZMod b0)) + 1)) : ℕ) : ℝ) * A.avgMax S J +
        2 ^ J * J * wmax A := by
  set β := padicValNat 3 (orderOf (2 : ZMod b0)) with hβ
  set D := ξ.den with hDdef
  set E := 3 ^ (β + 1) * b0 with hEdef
  set N := 3 ^ (μ' - (β + 1)) with hNdef
  have hb0 : 0 < b0 := by omega
  have hDEN : D = E * N := by
    rw [hD, hEdef, hNdef, mul_comm (3 ^ (β + 1)) b0, mul_assoc, ← pow_add,
      show β + 1 + (μ' - (β + 1)) = μ' by omega, mul_comm]
  have hE0 : 0 < E := by positivity
  have hN0 : 0 < N := by positivity
  have hEodd : E % 2 = 1 := by rw [hEdef, Nat.mul_mod, Nat.pow_mod]; simp [hb]
  have hDodd : D % 2 = 1 := by rw [hD, Nat.mul_mod, Nat.pow_mod]; simp [hb]
  have hD3 : 3 ≤ D := by
    rw [hD]
    have : 3 ≤ 3 ^ μ' := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ μ' := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  obtain ⟨p0, c, hrange, hdig, hrecE, hcopc⟩ := cseq_exists hDodd hD3
  have hlt : ∀ p, p0 ≤ p → c p < D := fun p hp => (hrange p hp).2
  have hrec : ∀ p, p0 ≤ p → 2 * c (p + 1) ≡ c p [MOD D] := by
    intro p hp
    unfold Nat.ModEq
    rw [hrecE p hp]
    exact Nat.add_mul_mod_self_right _ _ _
  set p2 := max p0 p1 with hp2
  have hp20 : p0 ≤ p2 := le_max_left _ _
  have hp21 : p1 ≤ p2 := le_max_right _ _
  -- the least period $n$
  have hex : ∃ k, 0 < k ∧ 2 ^ k ≡ 1 [MOD D] :=
    ⟨Nat.totient D, Nat.totient_pos.mpr (by omega), Nat.ModEq.pow_totient (coprime_two hDodd)⟩
  set n := Nat.find hex with hndef
  have hn : 0 < n ∧ 2 ^ n ≡ 1 [MOD D] := Nat.find_spec hex
  have hmin : ∀ k, 0 < k → k < n → ¬ 2 ^ k ≡ 1 [MOD D] :=
    fun k hk hkn h => Nat.find_min hex hkn ⟨hk, h⟩
  -- the set of values $H$
  set H : Finset ℕ := (Finset.range n).image (fun k => c (p2 + k)) with hHdef
  have hinj := c_injOn hrec hcopc hmin hp20
  have hHcard : H.card = n := by rw [hHdef, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hHlt : ∀ y ∈ H, y < E * N := by
    intro y hy
    obtain ⟨k, _, hky⟩ := Finset.mem_image.mp hy
    rw [← hky, ← hDEN]
    exact hlt _ (by omega)
  have hcl : ∀ y ∈ H, ∀ y', y' < E * N → y' ≡ y [MOD E] → y' ∈ H := by
    intro y hy y' hy' hyy
    obtain ⟨k, hk, hky⟩ := Finset.mem_image.mp hy
    rw [← hky] at hyy
    rw [← hDEN] at hy'
    have hc0 : Nat.Coprime (c (p2 + k)) (3 ^ μ' * b0) := by rw [← hD]; exact hcopc _ (by omega)
    obtain ⟨f, hf⟩ := exists_two_pow_mul hb h3 hμ hc0 hyy
    rw [← hD] at hf
    obtain ⟨p, hp, _, hcp⟩ := cover_half (p0 := p2 + k) hDodd
      (fun q hq => hrec q (by omega)) (fun q hq => hlt q (by omega)) hy' hf p2
    rw [Finset.mem_image]
    refine ⟨(p - p2) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn.1), ?_⟩
    have e1 := c_period hrec hlt hn.2 ((p - p2) / n) (p2 + (p - p2) % n) (by omega)
    have e2 : p2 + (p - p2) % n + (p - p2) / n * n = p := by
      rw [add_assoc, Nat.mod_add_div' (p - p2) n]; omega
    rw [e2] at e1
    show c (p2 + (p - p2) % n) = y'
    rw [← e1, hcp]
  -- decomposition into classes modulo $E$
  set Gv : (Fin J → Bool) → ℕ := fun w => S.sup (fun s => A.wsum s (List.ofFn w)) with hGv
  set G : ℕ → ℕ := fun y => Gv (wv D J y) with hG
  obtain ⟨hsum, hcard⟩ := sum_decomp hE0 H hHlt hcl G
  set HE := H.filter (· < E) with hHE
  set X := (∑ w, Gv w) * (N / 2 ^ J + 1) with hX
  have hHX : ∑ y ∈ H, G y ≤ HE.card * X := by
    rw [hsum]
    calc ∑ r ∈ HE, ∑ t ∈ Finset.range N, G (r + E * t) ≤ ∑ r ∈ HE, X :=
          Finset.sum_le_sum (fun r _ => sum_fiber_le hDodd hEodd Gv)
      _ = HE.card * X := by rw [Finset.sum_const, smul_eq_mul]
  -- the word of a window is determined by the value
  have hciter : ∀ p, p0 ≤ p → ∀ i, c (p + i) = (cstep D)^[i] (c p) := by
    intro p hp i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← ih, show p + (i + 1) = p + i + 1 by omega]
      have e1 := hrecE (p + i) (by omega)
      have e2 := two_mul_cstep hDodd (c (p + i))
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (e1.trans e2.symm)
  have hwv : ∀ p, p0 ≤ p → (fun i : Fin J => dig ξ (p + i)) = wv D J (c p) := by
    intro p hp
    funext i
    unfold wv
    rw [← hciter p hp i, Bool.eq_iff_iff, decide_eq_true_iff]
    exact hdig _ (by omega)
  set ω : ℕ → ℕ := fun q => A.wt (stState (toL A) (dig ξ) q) (dig ξ q) with hω
  have hwin_le : ∀ p, p2 ≤ p → ∑ i ∈ Finset.range J, ω (p + i) ≤ G (c p) := by
    intro p hp
    have e := wsum_st A (dig ξ) J p
    rw [hwv p (by omega)] at e
    rw [← e]
    exact Finset.le_sup (f := fun s => A.wsum s (List.ofFn (wv D J (c p)))) (hp1 p (by omega))
  -- the sum over $m$ periods
  have hHsum : ∑ k ∈ Finset.range n, G (c (p2 + k)) = ∑ y ∈ H, G y := (Finset.sum_image hinj).symm
  have hrep : ∀ m, ∑ p ∈ Finset.range (m * n), G (c (p2 + p)) = m * ∑ y ∈ H, G y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (m + 1) * n = m * n + n by ring, Finset.sum_range_add, ih, ← hHsum, add_mul, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [show p2 + (m * n + k) = p2 + k + m * n by ring, c_period hrec hlt hn.2 m (p2 + k) (by omega)]
  have hmain : ∀ m : ℕ, J * ∑ p ∈ Finset.range (m * n), ω (p2 + p) ≤
      m * (HE.card * X) + J * (J * wmax A) := by
    intro m
    have h1 := window_cover ω (wmax A) (fun q => wt_le A _ _) p2 (m * n) J
    have h2 : ∑ p ∈ Finset.range (m * n), ∑ i ∈ Finset.range J, ω (p2 + p + i) ≤
        ∑ p ∈ Finset.range (m * n), G (c (p2 + p)) :=
      Finset.sum_le_sum (fun p _ => hwin_le (p2 + p) (by omega))
    rw [hrep m] at h2
    have h3 : m * ∑ y ∈ H, G y ≤ m * (HE.card * X) := Nat.mul_le_mul_left m hHX
    calc J * ∑ p ∈ Finset.range (m * n), ω (p2 + p)
        ≤ ∑ p ∈ Finset.range (m * n), ∑ i ∈ Finset.range J, ω (p2 + p + i) + J * (J * wmax A) := h1
      _ ≤ m * ∑ y ∈ H, G y + J * (J * wmax A) := Nat.add_le_add_right h2 _
      _ ≤ m * (HE.card * X) + J * (J * wmax A) := Nat.add_le_add_right h3 _
  -- in the reals: compare with `dens_spec`, $m \to \infty$
  obtain ⟨C1, hC1⟩ := A.dens_spec hξ
  set d := A.dens ξ with hd
  have hpos : 0 < HE.card := by
    have hy0 : c p2 ∈ H := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn.1, by simp⟩
    have hEN : E ≤ E * N := Nat.le_mul_of_pos_right E hN0
    have hy1 : c p2 % E ∈ H :=
      hcl _ hy0 _ (lt_of_lt_of_le (Nat.mod_lt _ hE0) hEN) (Nat.mod_modEq _ _)
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hy1, Nat.mod_lt _ hE0⟩⟩
  have hnR : (n : ℝ) = HE.card * N := by
    rw [← hHcard, hcard]; push_cast; ring
  have hreal : ∀ m : ℕ, (m : ℝ) * ((J : ℝ) * HE.card * N * d) ≤
      m * ((HE.card : ℝ) * X) + (2 * J * C1 + J * (J * wmax A)) := by
    intro m
    have hsplit : A.wPref (dig ξ) (p2 + m * n) =
        A.wPref (dig ξ) p2 + ∑ p ∈ Finset.range (m * n), ω (p2 + p) := by
      rw [wPref_st, wPref_st, Finset.sum_range_add]
    have h1 := hC1 (p2 + m * n)
    have h2 := hC1 p2
    rw [abs_le] at h1 h2
    set T : ℕ := ∑ p ∈ Finset.range (m * n), ω (p2 + p) with hT
    have h3 : ((J * T : ℕ) : ℝ) ≤ ((m * (HE.card * X) + J * (J * wmax A) : ℕ) : ℝ) := by
      exact_mod_cast hmain m
    have hsplitR : (A.wPref (dig ξ) (p2 + m * n) : ℝ) = A.wPref (dig ξ) p2 + (T : ℝ) := by
      exact_mod_cast hsplit
    push_cast at h1 h3
    have hTlow : (m : ℝ) * n * d - 2 * C1 ≤ T := by
      rw [hsplitR] at h1
      nlinarith [h1.1, h2.2]
    rw [hnR] at hTlow
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h4 := mul_le_mul_of_nonneg_left hTlow hJ0
    nlinarith [h3, h4]
  have hJN : (J : ℝ) * N * d ≤ X := by
    have h1 := le_of_forall_mul hreal
    have hc : (0 : ℝ) < HE.card := by exact_mod_cast hpos
    have h2 : (HE.card : ℝ) * ((J : ℝ) * N * d) ≤ HE.card * X := by linarith
    exact le_of_mul_le_mul_left h2 hc
  -- $X \le N\cdot\mathrm{avgMax} + 2^JJw_{\max}$
  have hGsum : ∑ w, Gv w ≤ 2 ^ J * (J * wmax A) := by
    have hb1 : ∀ w ∈ (Finset.univ : Finset (Fin J → Bool)), Gv w ≤ J * wmax A := by
      intro w _
      apply Finset.sup_le
      intro s _
      have := wsum_le A s (List.ofFn w)
      rwa [List.length_ofFn] at this
    have := Finset.sum_le_card_nsmul _ _ _ hb1
    rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      smul_eq_mul] at this
  have havg : A.avgMax S J = ((∑ w, Gv w : ℕ) : ℝ) / 2 ^ J := by
    unfold WAut.avgMax
    push_cast
    rfl
  have hdiv : ((N / 2 ^ J : ℕ) : ℝ) ≤ (N : ℝ) / 2 ^ J := by
    have := Nat.cast_div_le (α := ℝ) (m := N) (n := 2 ^ J)
    push_cast at this
    exact this
  have hXR : (X : ℝ) ≤ N * A.avgMax S J + 2 ^ J * J * wmax A := by
    have hS0 : (0 : ℝ) ≤ ((∑ w, Gv w : ℕ) : ℝ) := Nat.cast_nonneg _
    have hGR : ((∑ w, Gv w : ℕ) : ℝ) ≤ 2 ^ J * (J * wmax A) := by exact_mod_cast hGsum
    have h2J : (0 : ℝ) < 2 ^ J := by positivity
    have e1 : (X : ℝ) = ((∑ w, Gv w : ℕ) : ℝ) * (((N / 2 ^ J : ℕ) : ℝ) + 1) := by
      rw [hX]; push_cast; ring
    have e2 : (N : ℝ) * A.avgMax S J = ((∑ w, Gv w : ℕ) : ℝ) * ((N : ℝ) / 2 ^ J) := by
      rw [havg]; field_simp
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left hdiv hS0
    nlinarith
  linarith

end UCM3

namespace WAut
variable {P : Type u} [Fintype P] (A : WAut P)

open UCM3 in
/-- Module `U_CM3`: steps 3, 4 and 6 of the written proof (with the corrected order of limits). -/
theorem dens_le_gB {X0 C : ℕ} (hM : A.MonC X0 C) {z : ℚ} (hz : OddDen z) :
    ∃ S, A.Bottom S ∧ A.dens z ≤ A.gB S := by
  classical
  -- step 2 of the written proof: $x_1 \in \{\rho, 2\rho\}$ and the backward chain
  obtain ⟨x1, hx1, h3x, hdx⟩ : ∃ x1 : ℚ, OddDen x1 ∧ ¬ (3 : ℤ) ∣ x1.num + x1.den ∧
      A.dens z ≤ A.dens x1 := by
    rcases choose_x1 hz with h | h
    · exact ⟨z, hz, h, le_rfl⟩
    · refine ⟨2 * z, oddDen_two_mul hz, h, ?_⟩
      have := A.dens_T_le hM (oddDen_two_mul hz)
      rwa [TQ_two_mul hz] at this
  have hodd : ∀ μ, OddDen (gQ^[μ] x1) := by
    intro μ
    induction μ with
    | zero => exact hx1
    | succ μ ih => rw [Function.iterate_succ_apply']; exact oddDen_gQ ih
  have hchain : ∀ μ, A.dens z ≤ A.dens (gQ^[μ] x1) := by
    intro μ
    induction μ with
    | zero => exact hdx
    | succ μ ih =>
      have h1 := A.dens_T_le hM (hodd (μ + 1))
      rw [Function.iterate_succ_apply', TQ_gQ (hodd μ)] at h1
      rw [Function.iterate_succ_apply']
      exact ih.trans h1
  obtain ⟨v, b0, hb03, hbfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd x1.den_nz 3 (by norm_num)
  have hb0odd : b0 % 2 = 1 := by
    have h := hx1
    unfold OddDen at h
    rw [hbfac] at h
    rcases Nat.mod_two_eq_zero_or_one b0 with h0 | h0
    · rw [Nat.mul_mod, h0, mul_zero] at h; simp at h
    · exact h0
  have hb0pos : 0 < b0 := by omega
  set β := padicValNat 3 (orderOf (2 : ZMod b0)) with hβ
  set E := 3 ^ (β + 1) * b0 with hEdef
  set np := Fintype.card P with hnp
  have hn1 : 1 ≤ np := Fintype.card_pos_iff.mpr ⟨A.start⟩
  set h := np * (2 ^ np - 1) + 1 with hhdef
  set ℓ := h * np with hℓdef
  have hcount : np * (2 ^ np - 1) ^ h < 2 ^ ℓ := count_lt hn1
  set μ0 := 2 ^ ℓ * (E + 1) + β + 1 with hμ0
  -- steps 3 and 4 of the written proof: a bottom class and the frequency of windows for each $\mu$
  have hper : ∀ μ : ℕ, ∃ S : Finset P, A.Bottom S ∧ ∀ J : ℕ,
      (J : ℝ) * ((3 ^ (μ + μ0 + v - (β + 1)) : ℕ) : ℝ) * A.dens (gQ^[μ + μ0] x1) ≤
        ((3 ^ (μ + μ0 + v - (β + 1)) : ℕ) : ℝ) * A.avgMax S J + 2 ^ J * J * wmax A := by
    intro μ
    set μ'' := μ + μ0 with hμ''
    set ξ := gQ^[μ''] x1 with hξdef
    have hξden : ξ.den = 3 ^ (μ'' + v) * b0 := by
      rw [hξdef, gQ_iter_den hx1 h3x μ'', hbfac, ← mul_assoc, ← pow_add]
    have hJ : 2 ^ ℓ * (E + 1) < 3 ^ (μ'' + v) * b0 := by
      have h1 : μ'' < 3 ^ μ'' := Nat.lt_pow_self (by norm_num)
      have h2 : 3 ^ μ'' ≤ 3 ^ (μ'' + v) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 3 ^ (μ'' + v) ≤ 3 ^ (μ'' + v) * b0 := Nat.le_mul_of_pos_right _ hb0pos
      omega
    obtain ⟨π0, Pd, hPd, hperd, hwin0⟩ := window_all hb0odd hb03 (by omega) hξden hJ
    have hperk : ∀ k i, π0 ≤ i → dig ξ (i + k * Pd) = dig ξ i := by
      intro k
      induction k with
      | zero => intro i _; simp
      | succ k ih =>
        intro i hi
        rw [show i + (k + 1) * Pd = (i + k * Pd) + Pd by ring, hperd _ (by nlinarith), ih i hi]
    set st : ℕ → P := stState (toL A) (dig ξ) with hstdef
    set S : Finset P := Finset.univ.filter (fun q => ∀ N, ∃ i, N ≤ i ∧ st i = q) with hSdef
    have hS : ∀ q, q ∈ S ↔ ∀ N, ∃ i, N ≤ i ∧ st i = q := by
      intro q; simp [hSdef]
    have hfin : ∃ e2, ∀ i, e2 ≤ i → st i ∈ S := by
      have hq : ∀ q : P, ∃ N, ∀ i, N ≤ i → st i = q → q ∈ S := by
        intro q
        by_cases hqS : q ∈ S
        · exact ⟨0, fun _ _ _ => hqS⟩
        · have hqS' : ¬ ∀ N, ∃ i, N ≤ i ∧ st i = q := fun hh => hqS ((hS q).mpr hh)
          obtain ⟨N, hN⟩ := not_forall.mp hqS'
          exact ⟨N, fun i hi hst => absurd ⟨i, hi, hst⟩ hN⟩
      choose N hN using hq
      exact ⟨Finset.univ.sup N, fun i hi =>
        hN (st i) i (le_trans (Finset.le_sup (Finset.mem_univ _)) hi) rfl⟩
    obtain ⟨p1, hp1⟩ := hfin
    have hwin : ∀ w : Fin (h * np) → Bool, ∃ p, p1 ≤ p ∧ ∀ i : Fin (h * np), dig ξ (p + i) = w i := by
      intro w
      obtain ⟨q, hq0, hq⟩ := hwin0 (List.ofFn w) (by simp [hℓdef])
      refine ⟨q + p1 * Pd, by nlinarith, fun i => ?_⟩
      rw [show q + p1 * Pd + (i : ℕ) = (q + i) + p1 * Pd by ring, hperk _ _ (by omega), hq i i.isLt]
      simp
    refine ⟨S, bottom_of_tail A S p1 hS hp1 h hcount hwin, fun J => ?_⟩
    exact freq_core A hb0odd hb03 (show β + 1 ≤ μ'' + v by omega) hξden (hodd μ'') S p1 hp1 J
  -- step 6 of the written proof: finitely many values, so the same `S` for infinitely many $\mu$
  choose Sf hSf using hper
  obtain ⟨S, hSinf⟩ := Finite.exists_infinite_fiber Sf
  have hSinf' : (Sf ⁻¹' {S}).Infinite := Set.infinite_coe_iff.mp hSinf
  obtain ⟨μa, hμa⟩ := hSinf'.nonempty
  have hSa : Sf μa = S := hμa
  refine ⟨S, hSa ▸ (hSf μa).1, ?_⟩
  apply le_ciInf
  intro j
  rw [le_div_iff₀ (by positivity)]
  by_contra hlt
  rw [not_le] at hlt
  set K : ℝ := 2 ^ (j + 1) * ((j + 1 : ℕ) : ℝ) * wmax A with hK
  set δ : ℝ := A.dens z * ((j : ℝ) + 1) - A.avgMax S (j + 1) with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (K / δ)
  obtain ⟨μ, hμS, hμm⟩ := hSinf'.exists_gt m
  have hSμ : Sf μ = S := hμS
  have h1 := (hSf μ).2 (j + 1)
  rw [hSμ] at h1
  set Nμ : ℝ := ((3 ^ (μ + μ0 + v - (β + 1)) : ℕ) : ℝ) with hNμ
  have hNμ' : (μ : ℝ) < Nμ := by
    have e1 : μ < 3 ^ μ := Nat.lt_pow_self (by norm_num)
    have e2 : 3 ^ μ ≤ 3 ^ (μ + μ0 + v - (β + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : μ < 3 ^ (μ + μ0 + v - (β + 1)) := lt_of_lt_of_le e1 e2
    rw [hNμ]
    exact_mod_cast this
  have h2 := hchain (μ + μ0)
  have hN0 : (0 : ℝ) ≤ Nμ := by positivity
  have h3 : ((j + 1 : ℕ) : ℝ) * Nμ * A.dens z ≤ Nμ * A.avgMax S (j + 1) + K := by
    have : ((j + 1 : ℕ) : ℝ) * Nμ * A.dens z ≤ ((j + 1 : ℕ) : ℝ) * Nμ * A.dens (gQ^[μ + μ0] x1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hmμ : (m : ℝ) < μ := by exact_mod_cast hμm
  have h4 : K < Nμ * δ := by
    have := (div_lt_iff₀ hδ0).mp (lt_trans hm (lt_trans hmμ hNμ'))
    linarith
  push_cast at h3
  rw [hδ] at h4
  nlinarith

end WAut

end Collatz.Buchi.R3.Z01
