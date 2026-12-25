/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_L4`.
Written proof: the lemma of module `U_L4`.

Differences from the written proof: instead of $a_0 := \max(\mathrm{len}(x), \pi_0, m)$, the sum $a_0 := \mathrm{len}(x) + \pi_0 + m$
($A_0 = \pi_0 + m + (N+1)\pi$ as in the docstring of the declaration). The machine and digit part (steps 3 to 5 in the written proof) is
`aligned_pump` of the module `U_PUMP`, and `U_L3` is applied with the same closed walk. The insertion identity is written in the form $t = s + 1$,
$z_{s+1} - \xi = 2^{s\Delta}(z - \xi)$.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK
import CollatzProof.Buchi.R3.LevL.U_CONG
import CollatzProof.Buchi.R3.LevL.U_AFF
import CollatzProof.Buchi.R3.LevL.U_T5
import CollatzProof.Buchi.R3.LevL.U_L12
import CollatzProof.Buchi.R3.LevL.U_L3
import CollatzProof.Buchi.R3.LevL.U_PUMP

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UL4

/-- A restatement of the definition of the shift: $\xi = \mathrm{res}_a(\xi) + 2^a S^a(\xi)$. -/
lemma eq_res2_add_sh2 (a : ℕ) (ξ : ℚ) : ξ = (res2 a ξ : ℚ) + 2 ^ a * sh2 a ξ := by
  unfold sh2
  field_simp
  ring

/-- Shifts by multiples of the period: if $a \ge \pi_0$, then $S^{a + k\pi}(\xi) = S^a(\xi)$. -/
lemma sh2_add_mul {ξ : ℚ} {π₀ π : ℕ} (hper : ∀ a, π₀ ≤ a → sh2 (a + π) ξ = sh2 a ξ) :
    ∀ k a, π₀ ≤ a → sh2 (a + k * π) ξ = sh2 a ξ := by
  intro k
  induction k with
  | zero => intro a _; simp
  | succ k ih =>
    intro a ha
    have : a + (k + 1) * π = (a + k * π) + π := by ring
    rw [this, hper (a + k * π) (by omega), ih a ha]

/-- The residue of a natural number agrees with `res2`: if $z \equiv \xi \pmod{2^n}$, then $z \bmod 2^n = \mathrm{res}_n(\xi)$. -/
lemma mod_eq_res2 {n : ℕ} {z : ℕ} {ξ : ℚ} (hξ : Odd ξ.den) (h : Cong2 n (z : ℚ) ξ) :
    z % 2 ^ n = res2 n ξ := by
  have h1 : Cong2 n (z : ℚ) ((z % 2 ^ n : ℕ) : ℚ) :=
    (cong2_nat_iff n z (z % 2 ^ n)).mpr (Nat.mod_modEq z (2 ^ n)).symm
  have h2 : Cong2 n (z : ℚ) (res2 n ξ : ℚ) := cong2_trans h (cong2_res2 n hξ)
  exact cong2_residue_unique (Nat.mod_lt _ (by positivity)) (res2_lt n ξ) h1 h2

/-- Step 2 of `U_L4` in the written proof: if $\tau(z) \ge a + \pi$, $a \ge \pi_0$ and $z \ne \xi$, then $z \ge 2^a$. -/
lemma pow_le_of_cong {ξ : ℚ} (hξ : Odd ξ.den) {π₀ π : ℕ} (hπ : 1 ≤ π)
    (hper : ∀ a, π₀ ≤ a → sh2 (a + π) ξ = sh2 a ξ) {a z : ℕ} (ha : π₀ ≤ a)
    (hne : (z : ℚ) ≠ ξ) (hc : Cong2 (a + π) (z : ℚ) ξ) : 2 ^ a ≤ z := by
  have hz := mod_eq_res2 hξ hc
  by_cases hr : 2 ^ a ≤ res2 (a + π) ξ
  · exact le_trans hr (hz ▸ Nat.mod_le z _)
  · push Not at hr
    -- All digits in one interval of the period are 0: $\xi$ is an integer in $[0, 2^a)$
    have hadd := res2_add a π hξ
    have hres0 : res2 π (sh2 a ξ) = 0 := by
      by_contra h0
      have h1 : 1 ≤ res2 π (sh2 a ξ) := Nat.one_le_iff_ne_zero.mpr h0
      have : 2 ^ a ≤ 2 ^ a * res2 π (sh2 a ξ) := Nat.le_mul_of_pos_right _ h1
      omega
    have hT : sh2 a ξ = 0 := by
      have e1 : sh2 π (sh2 a ξ) = sh2 a ξ := by rw [← sh2_add a π hξ, hper a ha]
      have e2 := eq_res2_add_sh2 π (sh2 a ξ)
      rw [hres0, e1] at e2
      have h2 : (2 : ℚ) ≤ 2 ^ π := by
        calc (2 : ℚ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ π := pow_le_pow_right₀ (by norm_num) hπ
      have : sh2 a ξ * (2 ^ π - 1) = 0 := by push_cast at e2; linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · linarith
    have hξn : ξ = (res2 a ξ : ℚ) := by
      have := eq_res2_add_sh2 a ξ
      rw [hT, mul_zero, add_zero] at this
      exact this
    have hlt : res2 a ξ < 2 ^ (a + π) :=
      lt_of_lt_of_le (res2_lt a ξ) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hmod : z ≡ res2 a ξ [MOD 2 ^ (a + π)] := by
      rw [hξn] at hc
      exact (cong2_nat_iff _ _ _).mp hc
    have hzne : z ≠ res2 a ξ := by
      intro h; apply hne; rw [hξn, h]
    by_contra hlt2
    push Not at hlt2
    have hz2 : z < 2 ^ (a + π) :=
      lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have := hmod
    unfold Nat.ModEq at this
    rw [Nat.mod_eq_of_lt hz2, Nat.mod_eq_of_lt hlt] at this
    exact hzne this

/-- The insertion identity (step 6 of `U_L4` in the written proof): $z_{s+1} - \xi = 2^{s\Delta}(z - \xi)$. -/
lemma insert_identity {ξ : ℚ} (hξ : Odd ξ.den) {π₀ π : ℕ}
    (hper : ∀ a, π₀ ≤ a → sh2 (a + π) ξ = sh2 a ξ) {a Δ z : ℕ} (ha : π₀ ≤ a) (hπΔ : π ∣ Δ)
    (hc : Cong2 (a + Δ) (z : ℚ) ξ) (zt : ℕ → ℕ) (hzt1 : zt 1 = z)
    (hval : ∀ t, zt t = z % 2 ^ a + 2 ^ a * ((z / 2 ^ a) % 2 ^ Δ) * (∑ l ∈ Finset.range t, 2 ^ (l * Δ)) +
          2 ^ (a + t * Δ) * (z / 2 ^ (a + Δ))) :
    ∀ s, (zt (s + 1) : ℚ) - ξ = 2 ^ (s * Δ) * ((z : ℚ) - ξ) := by
  set T := sh2 a ξ with hTdef
  set Λ := z % 2 ^ a with hΛ
  set β := (z / 2 ^ a) % 2 ^ Δ with hβ
  set H := z / 2 ^ (a + Δ) with hH
  -- $\Lambda = \mathrm{res}_a(\xi)$
  have hcA : Cong2 a (z : ℚ) ξ := cong2_mono (by omega) hc
  have e1 : Λ = res2 a ξ := mod_eq_res2 hξ hcA
  -- $\beta = \mathrm{res}_\Delta(T)$
  have e2 : z % 2 ^ (a + Δ) = res2 (a + Δ) ξ := mod_eq_res2 hξ hc
  have e3 : z % 2 ^ (a + Δ) = Λ + 2 ^ a * β := by
    rw [pow_add, Nat.mod_mul]
  have e4 := res2_add a Δ hξ
  rw [← hTdef] at e4
  have e5 : β = res2 Δ T := by
    have : 2 ^ a * res2 Δ T = 2 ^ a * β := by
      have := e2.symm.trans e3
      rw [e4, ← e1] at this
      exact Nat.add_left_cancel this
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) this).symm
  -- $T = \beta + 2^\Delta T$
  obtain ⟨k, hk⟩ := hπΔ
  have e6 : sh2 Δ T = T := by
    rw [hTdef, ← sh2_add a Δ hξ, hk, Nat.mul_comm π k, sh2_add_mul hper k a ha]
  have e7 : T = (β : ℚ) + 2 ^ Δ * T := by
    have := eq_res2_add_sh2 Δ T
    rw [e6, ← e5] at this
    exact this
  -- $\xi = \Lambda + 2^a T$
  have e8 : ξ = (Λ : ℚ) + 2 ^ a * T := by
    rw [e1]; exact eq_res2_add_sh2 a ξ
  -- $z_t - \xi = 2^{a + t\Delta}(H - T)$
  have hgeom : ∀ t, ((∑ l ∈ Finset.range t, (2 : ℚ) ^ (l * Δ)) * ((2 : ℚ) ^ Δ - 1)) =
      ((2 : ℚ) ^ Δ) ^ t - 1 := by
    intro t
    have h := geom_sum_mul ((2 : ℚ) ^ Δ) t
    have hs : (∑ l ∈ Finset.range t, (2 : ℚ) ^ (l * Δ)) = ∑ l ∈ Finset.range t, ((2 : ℚ) ^ Δ) ^ l :=
      Finset.sum_congr rfl (fun l _ => pow_mul' _ _ _)
    rw [hs]; exact h
  have hdiff : ∀ t, (zt t : ℚ) - ξ = 2 ^ (a + t * Δ) * ((H : ℚ) - T) := by
    intro t
    have hv := hval t
    have hvq : (zt t : ℚ) = (Λ : ℚ) + 2 ^ a * (β : ℚ) * (∑ l ∈ Finset.range t, (2 : ℚ) ^ (l * Δ)) +
        2 ^ (a + t * Δ) * (H : ℚ) := by
      rw [hv]; push_cast; ring
    have hβT : (β : ℚ) = T * (1 - 2 ^ Δ) := by linarith
    have hg := hgeom t
    rw [hvq, e8, hβT, pow_add, pow_mul']
    have : T * (1 - 2 ^ Δ) * (∑ l ∈ Finset.range t, (2 : ℚ) ^ (l * Δ)) =
        T * (1 - ((2 : ℚ) ^ Δ) ^ t) := by
      rw [mul_assoc, mul_comm (1 - (2 : ℚ) ^ Δ), ← neg_sub, mul_neg, hg]; ring
    have h2 : (2 : ℚ) ^ a * (T * (1 - 2 ^ Δ)) * (∑ l ∈ Finset.range t, (2 : ℚ) ^ (l * Δ)) =
        2 ^ a * (T * (1 - ((2 : ℚ) ^ Δ) ^ t)) := by
      rw [← this]; ring
    rw [h2]; ring
  intro s
  have h1 := hdiff (s + 1)
  have h0 := hdiff 1
  rw [hzt1] at h0
  rw [h1, h0]
  have : a + (s + 1) * Δ = s * Δ + (a + 1 * Δ) := by ring
  rw [this, pow_add]
  ring

end UL4

open UL4 in
/-- The lemma of module `U_L4`: if $z \prec x$, $z \ne \xi_2$ and $\tau_2(z) \ge \mathrm{len}(x) + A_0$, then $\mathrm{rk}(x) \ge \omega\cdot 2$
($A_0 = \pi_0 + m + (N+1)\pi$ does not depend on $x, z$). -/
theorem L4 {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (R : ℕ → ℕ → Prop) (hR : DescOrd g R)
    (hwf : WellFounded R) {L : ℕ} {p : ℕ → Fin (2 ^ m)} (hp : ExpandingWalk g L p) :
    ∃ A₀ : ℕ, ∀ x z : ℕ, R z x → (z : ℚ) ≠ perPt g L p →
      Cong2 (R3.H2.bitLen x + A₀) (z : ℚ) (perPt g L p) → Ordinal.omega0 * 2 ≤ rk R hwf x := by
  have hξ : Odd (perPt g L p).den := perPt_oddDen g hd hp
  obtain ⟨π₀, π, hπ, hper⟩ := exists_period hξ
  obtain ⟨D, W₀, hL3⟩ := L3 g hd R hR hwf hp
  obtain ⟨σ, hσ, 𝒜, h𝒜⟩ := hR.1
  refine ⟨π₀ + m + (Fintype.card σ + 1) * π, ?_⟩
  intro x z hzx hzne hcong
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = R3.H2.bitLen x + π₀ + m := ⟨_, rfl⟩
  have hidx : R3.H2.bitLen x + (π₀ + m + (Fintype.card σ + 1) * π) =
      (a₀ + Fintype.card σ * π) + π := by rw [ha₀]; ring
  rw [hidx] at hcong
  -- Step 2 in the written proof: $\mathrm{len}(z) > a_N$
  have hzbig : 2 ^ (a₀ + Fintype.card σ * π) ≤ z :=
    pow_le_of_cong hξ hπ hper (by omega) hzne hcong
  have hzlen : a₀ + Fintype.card σ * π < R3.H2.bitLen z :=
    (Nat.lt_digits_length_iff (by norm_num) z).mpr hzbig
  -- Steps 3 to 6 in the written proof: the aligned pumping
  obtain ⟨a, Δ, ha, hΔ, hπΔ, haΔ, zt, hzt1, hacc, hval⟩ :=
    aligned_pump 𝒜 x z a₀ π hπ ((h𝒜 z x).mpr hzx) (by omega) hzlen
  have hcAD : Cong2 (a + Δ) (z : ℚ) (perPt g L p) := cong2_mono (by omega) hcong
  have hins := insert_identity hξ hper (by omega) hπΔ hcAD zt hzt1 hval
  -- $H \ge 1$: $z_t \ge 2^{a + t\Delta}$
  have hH : 1 ≤ z / 2 ^ (a + Δ) := by
    rw [Nat.le_div_iff_mul_le (by positivity), one_mul]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) haΔ) hzbig
  have hztbig : ∀ t, t < zt t := by
    intro t
    have h1 : 2 ^ (a + t * Δ) ≤ zt t := by
      rw [hval t]
      have : 2 ^ (a + t * Δ) ≤ 2 ^ (a + t * Δ) * (z / 2 ^ (a + Δ)) := Nat.le_mul_of_pos_right _ hH
      omega
    have h2 : t ≤ a + t * Δ := by nlinarith
    calc t < 2 ^ t := Nat.lt_two_pow_self
      _ ≤ 2 ^ (a + t * Δ) := Nat.pow_le_pow_right (by norm_num) h2
      _ ≤ zt t := h1
  -- Step 8 in the written proof: `U_L3` applied to $z_t$
  have hω : Ordinal.omega0 + Ordinal.omega0 ≤ rk R hwf x := by
    refine add_omega_le_rk R hwf x Ordinal.omega0 (fun k => ?_)
    set s := W₀ + m + D + k with hs
    refine ⟨zt (s + 1), (h𝒜 _ _).mp (hacc (s + 1)), ?_⟩
    have hdiff := hins s
    have hne : (zt (s + 1) : ℚ) ≠ perPt g L p := by
      intro h
      rw [h, sub_self] at hdiff
      have h2 : (2 : ℚ) ^ (s * Δ) ≠ 0 := by positivity
      have : (z : ℚ) - perPt g L p = 0 := by
        rcases mul_eq_zero.mp hdiff.symm with h3 | h3
        · exact absurd h3 h2
        · exact h3
      exact hzne (by linarith)
    have hcs : Cong2 (R3.H2.bitLen x + (π₀ + m + (Fintype.card σ + 1) * π) + s * Δ)
        (zt (s + 1) : ℚ) (perPt g L p) := by
      rw [hidx]
      unfold Cong2 at hcong ⊢
      have : ((zt (s + 1) : ℚ) - perPt g L p) / 2 ^ (a₀ + Fintype.card σ * π + π + s * Δ) =
          ((z : ℚ) - perPt g L p) / 2 ^ (a₀ + Fintype.card σ * π + π) := by
        rw [hdiff, pow_add]
        field_simp
      rw [this]; exact hcong
    have hsΔ : s ≤ s * Δ := Nat.le_mul_of_pos_right _ hΔ
    have hck : Cong2 (m + D + k) (zt (s + 1) : ℚ) (perPt g L p) := cong2_mono (by omega) hcs
    have hW : W₀ ≤ zt (s + 1) := by have := hztbig (s + 1); omega
    exact hL3 (zt (s + 1)) k hW hne hck
  rw [Ordinal.mul_two]
  exact hω

end Collatz.Buchi.R3.LevL
