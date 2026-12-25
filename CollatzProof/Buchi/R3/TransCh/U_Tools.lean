/-
Implementation of module `U_Tools`, shared by the base theorem `TransCh.transCh` and the mirror lemmas (`ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P`).
Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.TransCh.UTools`.


Written proof: the LTE in the setting of the mirror lemmas ($\nu_2(3^s-1)$ is 1 if $s$ is odd and $2+\nu_2(s)$ if $s$ is
even; $\nu_3(2^d-1)$ is 0 if $d$ is odd and $1+\nu_3(d)$ if $d$ is even), the final counting in `ChainDio.chainDioInhP` (if every
element except the largest is less than $g'$, then $\#\mathcal K \le 1 + \max(0, g')$), and the counting of intervals
in `ChainDio.chain3TP` and Step 4 of `ChainDio.chain23P` (at most one in each interval $[(i-1)\Delta+1, i\Delta]$ of length $\Delta$). The LTE
uses Mathlib's `padicValNat.pow_two_sub_one` ($p = 2$) and `padicValNat.pow_sub_pow` (the odd prime $p = 3$, $4^m - 1^m$).
-/
import CollatzProof.Buchi.R3.TransCh.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.TransCh.UTools

/-- Odd powers: $3^{2k+1} \equiv 3 \pmod 4$. -/
theorem three_pow_odd_mod_four (k : ℕ) : 3 ^ (2 * k + 1) % 4 = 3 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- Odd powers: $2^{2k+1} \equiv 2 \pmod 3$. -/
theorem two_pow_odd_mod_three (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- The integer form of the LTE ($p = 2$): if $s \ge 1$, then $\nu_2(3^s - 1) \le 2 + \nu_2(s)$. -/
theorem padicValNat_two_three_pow_sub_one_le {s : ℕ} (hs : 1 ≤ s) :
    padicValNat 2 (3 ^ s - 1) ≤ 2 + padicValNat 2 s := by
  rcases Nat.even_or_odd s with hev | ⟨k, hk⟩
  · have hs0 : s ≠ 0 := by omega
    have hlte := padicValNat.pow_two_sub_one (x := 3) (n := s) (by norm_num) (by norm_num) hs0 hev
    have h4 : padicValNat 2 (3 + 1) = 2 := by
      rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
    have h2 : padicValNat 2 (3 - 1) = 1 := by simp
    rw [h4, h2] at hlte
    omega
  · -- Odd $s$: $3^s - 1 \equiv 2 \pmod 4$, so $\nu_2 \le 1$.
    have hmod : 3 ^ s % 4 = 3 := by subst hk; exact three_pow_odd_mod_four k
    have hpos : 1 ≤ 3 ^ s := Nat.one_le_pow _ _ (by norm_num)
    have hne : 3 ^ s - 1 ≠ 0 := by
      generalize 3 ^ s = M at hmod hpos ⊢
      omega
    have hle : padicValNat 2 (3 ^ s - 1) ≤ 1 := by
      by_contra hA
      have hA' : 1 < padicValNat 2 (3 ^ s - 1) := not_le.mp hA
      have h4 : 2 ^ 2 ∣ 3 ^ s - 1 := (padicValNat_dvd_iff_le hne).mpr (by omega)
      have h4' : 4 ∣ 3 ^ s - 1 := by simpa using h4
      generalize 3 ^ s = M at hmod hpos h4'
      omega
    omega

/-- The integer form of the LTE ($p = 3$): if $d \ge 1$, then $\nu_3(2^d - 1) \le 1 + \nu_3(d)$ ($\nu_3 = 0$ if $d$ is odd). -/
theorem padicValNat_three_two_pow_sub_one_le {d : ℕ} (hd : 1 ≤ d) :
    padicValNat 3 (2 ^ d - 1) ≤ 1 + padicValNat 3 d := by
  rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- $d = 2m$: $2^d - 1 = 4^m - 1^m$; by the LTE $\nu_3 = \nu_3(3) + \nu_3(m)$, and $\nu_3(m) \le \nu_3(d)$.
    have hm0 : m ≠ 0 := by omega
    have h4 : 2 ^ d = 4 ^ m := by
      rw [hm, ← two_mul, pow_mul]
      norm_num
    have hlte := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1) (by decide) (by norm_num)
      (by norm_num) (by norm_num) hm0
    have h3 : padicValNat 3 (4 - 1) = 1 := by simp
    rw [h3, one_pow] at hlte
    have hmd : padicValNat 3 m ≤ padicValNat 3 d := by
      have hd' : d = 2 * m := by omega
      rw [hd', padicValNat.mul (by norm_num) hm0]
      omega
    rw [h4, hlte]
    omega
  · -- Odd $d$: $2^d \equiv 2 \pmod 3$, so $3 \nmid 2^d - 1$.
    have hmod : 2 ^ d % 3 = 2 := by subst hm; exact two_pow_odd_mod_three m
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have hnd : ¬ 3 ∣ 2 ^ d - 1 := by
      generalize 2 ^ d = M at hmod hpos ⊢
      omega
    rw [padicValNat.eq_zero_of_not_dvd hnd]
    omega

/-- The form $2^{\nu_p(n)} \le n$: if $n \ge 1$, then $p^{\nu_p(n)} \le n$. -/
theorem pow_padicValNat_le (p : ℕ) {n : ℕ} (hn : 1 ≤ n) : p ^ padicValNat p n ≤ n :=
  Nat.le_of_dvd (by omega) pow_padicValNat_dvd

end Collatz.Buchi.R3.TransCh.UTools

namespace Collatz.Buchi.R3.TransCh

open Collatz.Buchi

/-- "If every element except the largest is less than $g$, then $\#\mathcal K \le 1 + \max(0, g)$". -/
theorem card_le_of_lt_except_max (Ks : Finset ℕ) (g : ℝ) (hpos : ∀ k ∈ Ks, 1 ≤ k)
    (h : ∀ k ∈ Ks, ∀ k' ∈ Ks, k < k' → (k : ℝ) < g) : (Ks.card : ℝ) ≤ 1 + max 0 g := by
  classical
  rcases Ks.eq_empty_or_nonempty with hemp | hne
  · subst hemp
    simp only [Finset.card_empty, Nat.cast_zero]
    have := le_max_left (0 : ℝ) g
    linarith
  · set m := Ks.max' hne with hm
    have hmK : m ∈ Ks := Ks.max'_mem hne
    -- With the largest element removed, the rest are natural numbers in $[1, \lceil g\rceil)$.
    have hsub : Ks.erase m ⊆ Finset.Ico 1 ⌈g⌉₊ := by
      intro k hk
      rw [Finset.mem_erase] at hk
      have hkm : k < m := lt_of_le_of_ne (Ks.le_max' k hk.2) hk.1
      have hkg := h k hk.2 m hmK hkm
      rw [Finset.mem_Ico]
      exact ⟨hpos k hk.2, Nat.lt_ceil.mpr hkg⟩
    have hcard : (Ks.erase m).card + 1 = Ks.card := Finset.card_erase_add_one hmK
    have h2 : (Ks.erase m).card ≤ ⌈g⌉₊ - 1 := by
      have := Finset.card_le_card hsub
      simpa only [Nat.card_Ico] using this
    have h3 : ((⌈g⌉₊ - 1 : ℕ) : ℝ) ≤ max 0 g := by
      rcases le_or_gt g 0 with hg | hg
      · have h0 : ⌈g⌉₊ = 0 := Nat.ceil_eq_zero.mpr hg
        simp only [h0, Nat.zero_sub, Nat.cast_zero]
        exact le_max_left 0 g
      · have h1 : 1 ≤ ⌈g⌉₊ := Nat.ceil_pos.mpr hg
        have hc := Nat.ceil_lt_add_one hg.le
        rw [Nat.cast_sub h1, Nat.cast_one]
        have := le_max_right (0 : ℝ) g
        linarith
    have h2' : ((Ks.erase m).card : ℝ) ≤ ((⌈g⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    have hcard' : (Ks.card : ℝ) = ((Ks.erase m).card : ℝ) + 1 := by
      rw [← hcard]
      push_cast
      ring
    rw [hcard']
    linarith

theorem two_pow_dvd_three_pow_sub_one {A s : ℕ} (hs : 1 ≤ s) (h : 2 ^ A ∣ 3 ^ s - 1) :
    2 ^ A ≤ 4 * s := by
  have hpos : 1 < 3 ^ s := Nat.one_lt_pow (by omega) (by norm_num)
  have hne : 3 ^ s - 1 ≠ 0 := by
    generalize 3 ^ s = M at hpos ⊢
    omega
  have hA : A ≤ padicValNat 2 (3 ^ s - 1) := (padicValNat_dvd_iff_le hne).mp h
  have hv := UTools.padicValNat_two_three_pow_sub_one_le hs
  have hs2 := UTools.pow_padicValNat_le 2 hs
  calc 2 ^ A ≤ 2 ^ (2 + padicValNat 2 s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 4 * 2 ^ padicValNat 2 s := by rw [pow_add]; norm_num
    _ ≤ 4 * s := by omega

theorem three_pow_dvd_two_pow_sub_one {u d : ℕ} (hd : 1 ≤ d) (h : 3 ^ u ∣ 2 ^ d - 1) :
    3 ^ u ≤ 3 * d := by
  have hpos : 1 < 2 ^ d := Nat.one_lt_pow (by omega) (by norm_num)
  have hne : 2 ^ d - 1 ≠ 0 := by
    generalize 2 ^ d = M at hpos ⊢
    omega
  have hu : u ≤ padicValNat 3 (2 ^ d - 1) := (padicValNat_dvd_iff_le hne).mp h
  have hv := UTools.padicValNat_three_two_pow_sub_one_le hd
  have hd3 := UTools.pow_padicValNat_le 3 hd
  calc 3 ^ u ≤ 3 ^ (1 + padicValNat 3 d) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 3 * 3 ^ padicValNat 3 d := by rw [pow_add]; norm_num
    _ ≤ 3 * d := by omega

/-- `ChainDio.chain3TP` and Step 4 of `ChainDio.chain23P`: indices in $[1, t]$ pairwise at distance at least $\Delta$ number at most $\lceil t/\Delta\rceil$. -/
theorem block_count (t Δ : ℕ) (hΔ : 1 ≤ Δ) (P : Finset ℕ) (hP : P ⊆ Finset.Icc 1 t)
    (h : ∀ k ∈ P, ∀ k' ∈ P, k < k' → Δ ≤ k' - k) : P.card ≤ ⌈(t : ℝ) / (Δ : ℝ)⌉₊ := by
  rcases Nat.eq_zero_or_pos t with ht0 | ht
  · -- $t = 0$: $[1, 0]$ is empty.
    subst ht0
    have hemp : P = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro k hk
      have := Finset.mem_Icc.mp (hP hk)
      omega
    simp [hemp]
  · -- Send the index $k$ to the interval index $(k-1)/\Delta$ ($i - 1$ for the interval $[(i-1)\Delta+1, i\Delta]$). It is injective, with values in $[0, (t-1)/\Delta]$.
    have hΔ0 : 0 < Δ := hΔ
    have hmaps : Set.MapsTo (fun k => (k - 1) / Δ) (P : Set ℕ)
        (Finset.range ((t - 1) / Δ + 1) : Set ℕ) := by
      intro k hk
      have hk' := Finset.mem_Icc.mp (hP hk)
      have hdiv : (k - 1) / Δ ≤ (t - 1) / Δ := Nat.div_le_div_right (by omega)
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le hdiv
    have key : ∀ a b, a ∈ P → b ∈ P → a < b → (a - 1) / Δ = (b - 1) / Δ → False := by
      intro a b ha hb hab hq
      have hd := h a ha b hb hab
      have ha1 := (Finset.mem_Icc.mp (hP ha)).1
      have e1 := Nat.div_add_mod (a - 1) Δ
      have e2 := Nat.div_add_mod (b - 1) Δ
      have r1 := Nat.mod_lt (a - 1) hΔ0
      have r2 := Nat.mod_lt (b - 1) hΔ0
      rw [hq] at e1
      generalize Δ * ((b - 1) / Δ) = M at e1 e2
      generalize (a - 1) % Δ = r at e1 r1
      generalize (b - 1) % Δ = r' at e2 r2
      omega
    have hinj : Set.InjOn (fun k => (k - 1) / Δ) (P : Set ℕ) := by
      intro k hk k' hk' heq
      simp only at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact key k k' hk hk' hlt heq
      · exact key k' k hk' hk hlt heq.symm
    have hc := Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Finset.card_range] at hc
    have hlt : (t - 1) / Δ < ⌈(t : ℝ) / (Δ : ℝ)⌉₊ := by
      rw [Nat.lt_ceil]
      have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
      rw [lt_div_iff₀ hΔpos]
      have h1 : (t - 1) / Δ * Δ ≤ t - 1 := Nat.div_mul_le_self _ _
      have h2 : (t - 1) / Δ * Δ < t := by
        generalize (t - 1) / Δ * Δ = M at h1 ⊢
        omega
      exact_mod_cast h2
    exact hc.trans (Nat.succ_le_of_lt hlt)

end Collatz.Buchi.R3.TransCh
