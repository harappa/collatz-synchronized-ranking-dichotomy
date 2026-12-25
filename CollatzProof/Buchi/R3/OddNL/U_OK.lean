/-
Implementation of module `U_OK`. The declarations are proved without placeholder markers.
It uses only the proved components of `R3/H5` (`U5a.base_le`, `U5a.step_pow`, `U5a.growth`, `U5a.sum_bound`, `U5a.rho_nonneg`,
`U5a.pow_le_two_pow`) and no other module. The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.OddNL.OK`.
Source: stage 6 ($t_0$, $L$, the width and sum of windows) and stage 7 (choice of $R$, width, rate) of the proof of `OddNL.oddNL`. The written proof's formulas with $\ln$ are redone in the form of existence of natural numbers.

Choices (`constants_odd`, $K := k^\lambda$, $\ell := \lfloor\log_2N\rfloor + 1$):
$c := 2K$ ($2^cK \le 3^c$), $X_0 := 24k^{B_q}cK$, $j_0 := KX_0$, $K_1 := 4k^{B' + \lambda j_0}2^v$, $i_0 := 2K_1$,
$t_0 := v + i_0$ (up to here independent of $N$). $m_L := 6 + kB_q + 2\ell$ ($48k^{B_q}(R+1)^2 \le 2^{m_L}$), $j_L := Km_L$,
$L := 3 + \lambda j_L$, $M := \lfloor(N - a - L - B')/\ell_b\rfloor$, $K_0 := 2(C_U + 1)\ell_b$, $R := \lfloor N/(K_0\ell)\rfloor$,
$W(t) := \lambda\min(j_L, j_0 + \lfloor(t - t_0)/c\rfloor)$, $K_r := K_0(t_0 + 1)$.
"$N$ is large" means $2^{4C_1} + 2^{4C_2} \le N$ ($C_1 := 2(a + A_L + B' + 2\ell_b) + 2B_L$, $C_2 := (t_0 + v + B + 3)K_0$,
$L = A_L + B_L\ell$), and `U5a.growth` gives $C_i\ell \le N$.
-/
import CollatzProof.Buchi.R3.OddNL.Defs
import CollatzProof.Buchi.R3.H5.U_U5a

set_option autoImplicit false

namespace Collatz.Buchi.R3.OddNL

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

/-! ## Module `U_OK` (constants, stages 6 and 7 of the proof of `OddNL.oddNL`) -/

/-- The width of the windows in stage 6 (the case of `H5.U5a.window_A` with only intervals of odd steps). -/
lemma window_odd {k lam Bp v t0 i0 j0 c K K1 jL s t : ℕ}
    (hk1 : 1 ≤ k) (hK : K = k ^ lam) (ht0 : t0 = v + i0)
    (hK1 : K1 = 4 * k ^ (Bp + lam * j0) * 2 ^ v) (hbase : 2 ^ i0 * K1 ≤ 3 ^ i0)
    (hcstep : 2 ^ c * K ≤ 3 ^ c) (ht : t0 ≤ t) (hσ : t - v ≤ s) :
    4 * k ^ (Bp + lam * min jL (j0 + (t - t0) / c)) * 2 ^ t ≤ 3 ^ s := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) hσ)
  obtain ⟨u, hu⟩ : ∃ u, u = t - t0 := ⟨_, rfl⟩
  have ht' : t = v + i0 + u := by omega
  have hi : t - v = i0 + u := by omega
  rw [hi, ← hu]
  have hW : k ^ (Bp + lam * min jL (j0 + u / c)) ≤ k ^ (Bp + lam * j0) * K ^ (u / c) := by
    rw [hK, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right hk1
    have := Nat.mul_le_mul_left lam (min_le_right jL (j0 + u / c))
    rw [mul_add] at this; omega
  have hstep := U5a.step_pow hcstep u
  calc 4 * k ^ (Bp + lam * min jL (j0 + u / c)) * 2 ^ t
      ≤ 4 * (k ^ (Bp + lam * j0) * K ^ (u / c)) * 2 ^ t := by gcongr
    _ = (2 ^ i0 * K1) * (K ^ (u / c) * 2 ^ u) := by rw [ht', hK1, pow_add, pow_add]; ring
    _ ≤ 3 ^ i0 * 3 ^ u := Nat.mul_le_mul hbase hstep
    _ = 3 ^ (i0 + u) := by rw [pow_add]

/-- **Existence of the constants** (stages 6 and 7 of the proof of `OddNL.oddNL`, in place of the written proof's formulas with $\ln$). `lam` is $\lambda$, `Bp` is $B'$,
`Bq` plays the role of $k^{B_q} \ge \lvert\mathcal T\rvert2^v$, `a` is $\lvert lu\rvert$, `lb` is $\ell_b$, `CU` is the constant of the corollary of `OddNL.coverL`, and
`B` is the cutoff. $t_0$, $N_0$, $K_r$ do not depend on $N$. $p = a + M\ell_b$. -/
lemma constants_odd {k : ℕ} (hk : 3 ≤ k) (lam Bp Bq v a lb CU B : ℕ) (hlam : 1 ≤ lam) (hlb : 1 ≤ lb) :
    ∃ t0 N0 Kr : ℕ, 1 ≤ t0 ∧ v ≤ t0 ∧ 1 ≤ Kr ∧ ∀ N, N0 ≤ N →
      ∃ (R L M : ℕ) (W : ℕ → ℕ),
        t0 ≤ R ∧ v + 2 ≤ R ∧ R ≤ M + L ∧
        CU * (R - v) * (Nat.log 2 (R - v) + 1) ≤ M ∧
        a + M * lb + L + Bp ≤ N ∧ N < a + (M + 1) * lb + L + Bp ∧
        2 ^ v * (B + 1) + 2 ^ R ≤ k ^ (a + M * lb + L) ∧
        N ≤ Kr * (Nat.log 2 N + 1) * (R - t0 + 1) ∧
        (∀ t, t0 ≤ t → t ≤ R → 1 ≤ W t ∧ W t + 3 ≤ L ∧ 4 * k ^ (Bp + W t) * 2 ^ t ≤ 3 ^ (t - v)) ∧
        6 * (k : ℚ) ^ Bq * (∑ t ∈ Finset.Icc t0 R, rhoQ k lam ^ (W t / lam)) < 1 := by
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hkpos : 0 < k := by omega
  -- constants (independent of $N$)
  obtain ⟨K, hK⟩ : ∃ K, K = k ^ lam := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by rw [hK]; exact hk2.trans (Nat.le_self_pow (by omega) k)
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * K := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by omega
  have hcstep : 2 ^ c * K ≤ 3 ^ c := hc ▸ U5a.base_le K
  obtain ⟨X0, hX0⟩ : ∃ X0, X0 = 24 * k ^ Bq * c * K := ⟨_, rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 = K * X0 := ⟨_, rfl⟩
  have hX01 : 1 ≤ X0 := by
    rw [hX0]; have := Nat.one_le_pow Bq k hkpos
    have h24 : 24 ≤ 24 * k ^ Bq := by omega
    calc 1 ≤ 24 * 1 * 1 := by norm_num
      _ ≤ 24 * k ^ Bq * c * K := Nat.mul_le_mul (Nat.mul_le_mul h24 hc1) (by omega)
  have hj01 : 1 ≤ j0 := by rw [hj0]; exact Nat.mul_le_mul (by omega : 1 ≤ K) hX01
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = 4 * k ^ (Bp + lam * j0) * 2 ^ v := ⟨_, rfl⟩
  have hK1pos : 4 ≤ K1 := by
    rw [hK1]; have := Nat.one_le_pow (Bp + lam * j0) k hkpos
    have := Nat.one_le_two_pow (n := v)
    calc 4 = 4 * 1 * 1 := by norm_num
      _ ≤ 4 * k ^ (Bp + lam * j0) * 2 ^ v := Nat.mul_le_mul (Nat.mul_le_mul le_rfl ‹_›) this
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 = 2 * K1 := ⟨_, rfl⟩
  have hbase : 2 ^ i0 * K1 ≤ 3 ^ i0 := hi0 ▸ U5a.base_le K1
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = v + i0 := ⟨_, rfl⟩
  obtain ⟨cL, hcL⟩ : ∃ cL, cL = 6 + k * Bq := ⟨_, rfl⟩
  -- $L = A_L + B_L\ell$
  obtain ⟨AL, hAL⟩ : ∃ AL, AL = 3 + lam * K * cL := ⟨_, rfl⟩
  obtain ⟨BL, hBL⟩ : ∃ BL, BL = 2 * lam * K := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = 2 * (CU + 1) * lb := ⟨_, rfl⟩
  have hK01 : 1 ≤ K0 := by rw [hK0]; exact Nat.mul_le_mul (by omega : 1 ≤ 2 * (CU + 1)) hlb
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = 2 * (a + AL + Bp + 2 * lb) + 2 * BL := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = (t0 + v + B + 3) * K0 := ⟨_, rfl⟩
  refine ⟨t0, 2 ^ (4 * C1) + 2 ^ (4 * C2), K0 * (t0 + 1), by omega, by omega,
    Nat.mul_le_mul hK01 (by omega : 1 ≤ t0 + 1), fun N hN => ?_⟩
  obtain ⟨hNa, hNb⟩ : 2 ^ (4 * C1) ≤ N ∧ 2 ^ (4 * C2) ≤ N := by
    generalize 2 ^ (4 * C1) = p1 at hN ⊢
    generalize 2 ^ (4 * C2) = p2 at hN ⊢
    omega
  clear hN
  have hNpos : N ≠ 0 := by have := Nat.one_le_two_pow (n := 4 * C1); omega
  -- quantities depending on $N$
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Nat.log 2 N + 1 := ⟨_, rfl⟩
  obtain ⟨mL, hmL⟩ : ∃ mL, mL = cL + 2 * ℓ := ⟨_, rfl⟩
  obtain ⟨jL, hjL⟩ : ∃ jL, jL = K * mL := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 3 + lam * jL := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (N - a - L - Bp) / lb := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = N / (K0 * ℓ) := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ → ℕ, W = fun t => lam * min jL (j0 + (t - t0) / c) := ⟨_, rfl⟩
  refine ⟨R, L, M, W, ?_⟩
  have hℓ1 : 1 ≤ ℓ := by omega
  have hgrow1 : C1 * ℓ ≤ N := by rw [hℓ]; exact U5a.growth C1 N hNa
  have hgrow2 : C2 * ℓ ≤ N := by rw [hℓ]; exact U5a.growth C2 N hNb
  have hNlt : N < 2 ^ ℓ := by rw [hℓ]; exact Nat.lt_pow_succ_log_self (by norm_num) N
  have hjL1 : 1 ≤ jL := by rw [hjL]; exact Nat.mul_le_mul (by omega : 1 ≤ K) (by omega : 1 ≤ mL)
  have hlamjL : 1 ≤ lam * jL := Nat.mul_le_mul hlam hjL1
  have hLeq : L = AL + BL * ℓ := by rw [hL, hjL, hmL, hAL, hBL]; ring
  -- $2(a + L + B' + 2\ell_b) \le N$
  have hbig : 2 * (a + L + Bp + 2 * lb) ≤ N := by
    have h1 : 2 * (a + AL + Bp + 2 * lb) ≤ 2 * (a + AL + Bp + 2 * lb) * ℓ :=
      Nat.le_mul_of_pos_right _ hℓ1
    have h2 : C1 * ℓ = 2 * (a + AL + Bp + 2 * lb) * ℓ + 2 * BL * ℓ := by rw [hC1]; ring
    have h3 : 2 * (a + L + Bp + 2 * lb) = 2 * (a + AL + Bp + 2 * lb) + 2 * BL * ℓ := by
      rw [hLeq]; ring
    omega
  -- $M$: $a + M\ell_b + L + B' \le N < a + (M+1)\ell_b + L + B'$, $N \le 2M\ell_b$
  have hQ := Nat.div_add_mod (N - a - L - Bp) lb
  have hQm := Nat.mod_lt (N - a - L - Bp) (show 0 < lb by omega)
  rw [← hM, mul_comm lb M] at hQ
  generalize (N - a - L - Bp) % lb = rm at hQ hQm
  have hMlo : a + M * lb + L + Bp ≤ N := by omega
  have hMhi : N < a + (M + 1) * lb + L + Bp := by rw [add_one_mul]; omega
  have hM2 : N ≤ 2 * (M * lb) := by omega
  -- $R$: $R K_0\ell \le N < (R+1)K_0\ell$, $R \ge t_0 + v + B + 3$, $R \le M$
  have hK0ℓ : 0 < K0 * ℓ := Nat.mul_pos (by omega) (by omega)
  have hRle : R * (K0 * ℓ) ≤ N := by rw [hR]; exact Nat.div_mul_le_self N (K0 * ℓ)
  have hRlt : N < (R + 1) * (K0 * ℓ) := by
    rw [hR, mul_comm]; exact Nat.lt_mul_div_succ N hK0ℓ
  have hR3 : t0 + v + B + 3 ≤ R := by
    rw [hR, Nat.le_div_iff_mul_le hK0ℓ]
    calc (t0 + v + B + 3) * (K0 * ℓ) = C2 * ℓ := by rw [hC2]; ring
      _ ≤ N := hgrow2
  have hRN : R ≤ N := by rw [hR]; exact Nat.div_le_self N _
  have h2lb : 2 * lb ≤ K0 * ℓ := by
    calc 2 * lb ≤ 2 * (CU + 1) * lb := Nat.mul_le_mul_right lb (by omega)
      _ = K0 := hK0.symm
      _ ≤ K0 * ℓ := Nat.le_mul_of_pos_right _ hℓ1
  have hRM : R ≤ M := by
    have h2 : R * (2 * lb) ≤ M * (2 * lb) := by
      calc R * (2 * lb) ≤ R * (K0 * ℓ) := Nat.mul_le_mul_left _ h2lb
        _ ≤ N := hRle
        _ ≤ 2 * (M * lb) := hM2
        _ = M * (2 * lb) := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  have hL3 : 3 ≤ L := by omega
  refine ⟨by omega, by omega, by omega, ?_, hMlo, hMhi, ?_, ?_, ?_, ?_⟩
  · -- length of the covering: $C_U(R - v)(\lfloor\log_2(R - v)\rfloor + 1) \le C_UR\ell \le M$
    have hlog : Nat.log 2 (R - v) + 1 ≤ ℓ := by
      rw [hℓ]; have := Nat.log_mono_right (b := 2) (show R - v ≤ N by omega); omega
    calc CU * (R - v) * (Nat.log 2 (R - v) + 1) ≤ CU * R * ℓ :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le R v)) hlog
      _ ≤ M := by
          have h3 : CU * R * ℓ * (2 * lb) ≤ M * (2 * lb) := by
            calc CU * R * ℓ * (2 * lb) ≤ (CU + 1) * R * ℓ * (2 * lb) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                    (Nat.mul_le_mul_right _ (Nat.le_succ CU)))
              _ = R * (K0 * ℓ) := by rw [hK0]; ring
              _ ≤ N := hRle
              _ ≤ 2 * (M * lb) := hM2
              _ = M * (2 * lb) := by ring
          exact Nat.le_of_mul_le_mul_right h3 (by omega)
  · -- values: $2^v(B+1) + 2^R \le 2^{R+1} \le 2^{M+L} \le k^{a+M\ell_b+L}$
    have h1 : 2 ^ v * (B + 1) ≤ 2 ^ R := by
      calc 2 ^ v * (B + 1) ≤ 2 ^ v * 2 ^ B :=
            Nat.mul_le_mul_left _ (Nat.lt_two_pow_self : B < 2 ^ B)
        _ = 2 ^ (v + B) := by rw [pow_add]
        _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hMlb : M ≤ M * lb := Nat.le_mul_of_pos_right M hlb
    calc 2 ^ v * (B + 1) + 2 ^ R ≤ 2 ^ R + 2 ^ R := by omega
      _ = 2 ^ (R + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (M + L) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ k ^ (M + L) := Nat.pow_le_pow_left hk2 _
      _ ≤ k ^ (a + M * lb + L) := Nat.pow_le_pow_right hkpos (by omega)
  · -- rate: $N < (R+1)K_0\ell \le K_0(t_0+1)\ell(R - t_0 + 1)$
    obtain ⟨d, hd⟩ : ∃ d, R = t0 + d := ⟨R - t0, by omega⟩
    have hR1 : R + 1 ≤ (t0 + 1) * (R - t0 + 1) := by
      rw [hd, Nat.add_sub_cancel_left]
      calc t0 + d + 1 ≤ t0 + d + 1 + t0 * d := Nat.le_add_right _ _
        _ = (t0 + 1) * (d + 1) := by ring
    calc N ≤ (R + 1) * (K0 * ℓ) := hRlt.le
      _ ≤ ((t0 + 1) * (R - t0 + 1)) * (K0 * ℓ) := Nat.mul_le_mul_right _ hR1
      _ = K0 * (t0 + 1) * (Nat.log 2 N + 1) * (R - t0 + 1) := by rw [hℓ]; ring
  · -- width of the windows
    intro t ht0' _
    rw [hWdef]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · exact Nat.mul_le_mul hlam (le_min hjL1 (le_trans hj01 (Nat.le_add_right _ _)))
    · have := Nat.mul_le_mul_left lam (min_le_left jL (j0 + (t - t0) / c))
      generalize lam * min jL (j0 + (t - t0) / c) = w at this ⊢
      omega
    · exact window_odd hk1 hK ht0 hK1 hbase hcstep ht0' le_rfl
  · -- sum of the windows (`U5a.sum_bound`, $t_1 := R$, $B_q$ for `Bp`, the predicate is true)
    have hρ : rhoQ k lam = 1 - 1 / (K : ℚ) := by rw [rhoQ, hK]; push_cast; rfl
    have hρ0 : 0 ≤ rhoQ k lam := U5a.rho_nonneg (by omega : 1 ≤ K) hρ
    have hXL : 48 * k ^ Bq * (R + 1) ^ 2 ≤ 2 ^ mL := by
      have hR1 : R + 1 ≤ 2 ^ ℓ := by omega
      calc 48 * k ^ Bq * (R + 1) ^ 2 ≤ 2 ^ 6 * 2 ^ (k * Bq) * (2 ^ ℓ) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (U5a.pow_le_two_pow k Bq))
              (Nat.pow_le_pow_left hR1 2)
        _ = 2 ^ mL := by
            rw [hmL, hcL, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    have hsb := U5a.sum_bound (t0 := t0) (t1 := R) hk2 hK (by omega) hc1 hX0 hj0 hXL hjL
      (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at hsb
    have hWdiv : ∀ t, W t / lam = min jL (j0 + (t - t0) / c) := by
      intro t; rw [hWdef]; exact Nat.mul_div_cancel_left _ (by omega)
    simp only [hWdiv]
    have hB0 : 0 ≤ 6 * (k : ℚ) ^ Bq * ((R + 1 : ℕ) : ℚ) ^ 2 * rhoQ k lam ^ jL :=
      mul_nonneg (by positivity) (pow_nonneg hρ0 _)
    linarith

/-- Converting the rate in stage 7: if $N \le K(\lfloor\log_2N\rfloor + 1)r$ and $N \ge 2$, then $\frac{\ln 2}{2K}\cdot N/\ln N \le r$. -/
lemma rate_real {N K r : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (h : N ≤ K * (Nat.log 2 N + 1) * r) :
    Real.log 2 / (2 * K) * N / Real.log N ≤ r := by
  have hl1 : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; exact hN)
  have h2 : N ≤ 2 * K * Nat.log 2 N * r := by
    calc N ≤ K * (Nat.log 2 N + 1) * r := h
      _ ≤ K * (2 * Nat.log 2 N) * r :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 2 * K * Nat.log 2 N * r := by ring
  have hlog : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by
      exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at this
  have hNpos : (0 : ℝ) < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have h2R : (N : ℝ) ≤ 2 * K * Nat.log 2 N * r := by exact_mod_cast h2
  have hr0 : (0 : ℝ) ≤ r := by positivity
  rw [div_le_iff₀ hNpos, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc Real.log 2 * N ≤ Real.log 2 * (2 * K * Nat.log 2 N * r) :=
        mul_le_mul_of_nonneg_left h2R hl2.le
    _ = 2 * K * r * ((Nat.log 2 N : ℝ) * Real.log 2) := by ring
    _ ≤ 2 * K * r * Real.log N := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = r * Real.log N * (2 * K) := by ring

end Collatz.Buchi.R3.OddNL
