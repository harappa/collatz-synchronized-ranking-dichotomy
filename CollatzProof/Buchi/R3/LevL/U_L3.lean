/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_L3`.
Written proof: the lemma of module `U_L3`.

Difference from the written proof: instead of the written proof's $\xi_{\max}$ and $r_k \ge 2^{-(L-1)}$, we use the formula splitting the closed walk into $j$ rounds and
$r < L$ steps, $\Phi_{jL+r}(y) - \Phi_r(\xi) = (\Pi_r/2^r)(\Pi/2^L)^j(y - \xi)$ (`UL3.loop_formula`), and estimate with the sum $\Xi$ of
$\lvert\Phi_r(\xi)\rvert$ ($r < L$) and $\lvert\xi\rvert$. L2 is used only at the single point $k = i$ (all $k \le i$, as in step 6 in the written proof, are not needed).
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK
import CollatzProof.Buchi.R3.LevL.U_CONG
import CollatzProof.Buchi.R3.LevL.U_AFF
import CollatzProof.Buchi.R3.LevL.U_L12

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UL3

/-- A periodically extended walk is unchanged by a shift of $jL$. -/
lemma loopExt_shift {M : ℕ} (L : ℕ) (p : ℕ → Fin M) (j : ℕ) :
    (fun i => loopExt L p (j * L + i)) = loopExt L p := by
  funext i
  simp only [loopExt, Nat.mul_add_mod']

/-- $j$ rounds and $r$ steps: $\Phi_{jL+r}(y) - \Phi_r(\xi) = (\Pi_r/2^r)(\Pi/2^L)^j(y - \xi)$. -/
lemma loop_formula {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {L : ℕ} {p : ℕ → Fin (2 ^ m)}
    (hp : ExpandingWalk g L p) (j r : ℕ) (y : ℚ) :
    walkQ g (loopExt L p) (j * L + r) y - walkQ g (loopExt L p) r (perPt g L p) =
      (g.prodA r (loopExt L p) : ℚ) / 2 ^ r * ((g.prodA L p : ℚ) / 2 ^ L) ^ j *
        (y - perPt g L p) := by
  have h := walkQ_loop_sub g hd hp j y
  rw [walkQ_add, loopExt_shift, walkQ_affine g _ r (walkQ g (loopExt L p) (j * L) y),
    walkQ_affine g _ r (perPt g L p)]
  have h' : walkQ g (loopExt L p) (j * L) y =
      perPt g L p + ((g.prodA L p : ℚ) / 2 ^ L) ^ j * (y - perPt g L p) := by linarith
  rw [h']
  ring

/-- Growth of the number of digits: if $x \ge 1$ and $y \ge 2^{N+1}x$, then $\mathrm{len}(y) \ge \mathrm{len}(x) + N + 1$. -/
lemma bitLen_add_le {x y N : ℕ} (hx : 1 ≤ x) (hy : 2 ^ (N + 1) * x ≤ y) :
    R3.H2.bitLen x + N + 1 ≤ R3.H2.bitLen y := by
  have h1 : 2 ^ R3.H2.bitLen x ≤ 2 * x :=
    Nat.base_pow_length_digits_le 2 x (by norm_num) (by omega)
  have h2 : 2 ^ (R3.H2.bitLen x + N) ≤ y := by
    calc 2 ^ (R3.H2.bitLen x + N) = 2 ^ R3.H2.bitLen x * 2 ^ N := pow_add _ _ _
      _ ≤ 2 * x * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (N + 1) * x := by ring
      _ ≤ y := hy
  have h3 : R3.H2.bitLen x + N < R3.H2.bitLen y :=
    (Nat.lt_digits_length_iff (by norm_num) y).mpr h2
  omega

end UL3

open UL3 in
/-- The lemma of module `U_L3` (the form for the class of the vertex $p_0$): if $w \ge W_0$, $w \ne \xi$ and $\tau(w) \ge m + D + i$, then $\mathrm{rk}(w) \ge \omega + i$. -/
theorem L3 {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (R : ℕ → ℕ → Prop) (hR : DescOrd g R)
    (hwf : WellFounded R) {L : ℕ} {p : ℕ → Fin (2 ^ m)} (hp : ExpandingWalk g L p) :
    ∃ D W₀ : ℕ, ∀ w i : ℕ, W₀ ≤ w → (w : ℚ) ≠ perPt g L p → Cong2 (m + D + i) (w : ℚ) (perPt g L p) →
      Ordinal.omega0 + (i : Ordinal.{0}) ≤ rk R hwf w := by
  obtain ⟨B, hB⟩ := desc_iter g R hR
  obtain ⟨N, hN⟩ := L2 g hd R hR hwf
  have hL : 1 ≤ L := hp.1.1
  set q : ℕ → Fin (2 ^ m) := loopExt L p with hq
  set ξ : ℚ := perPt g L p with hξ
  set ρ : ℚ := (g.prodA L p : ℚ) / 2 ^ L with hρ
  -- $\rho > 1$
  have hρ1 : 1 < ρ := by
    have h := prodA_gt g hd hp
    have h' : ((2 : ℚ) ^ L) < (g.prodA L p : ℚ) := by exact_mod_cast h
    rw [hρ, one_lt_div (by positivity)]
    exact h'
  -- The number of rounds $d$: $\rho^d > 2^{N+2}$
  obtain ⟨d, hdρ⟩ := pow_unbounded_of_one_lt ((2 : ℚ) ^ (N + 2)) hρ1
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      have : (1 : ℚ) < 2 ^ (N + 2) := one_lt_pow₀ (by norm_num) (by omega)
      simp at hdρ
      linarith
    · exact h
  -- $\Xi$: the sum of $\lvert\xi\rvert$ and $\lvert\Phi_r(\xi)\rvert$ ($r < L$)
  set Ξ : ℚ := |ξ| + ∑ r ∈ Finset.range L, |walkQ g q r ξ| with hΞ
  have hΞ0 : 0 ≤ Ξ := by positivity
  have hξΞ : ξ ≤ Ξ := by
    have : 0 ≤ ∑ r ∈ Finset.range L, |walkQ g q r ξ| := by positivity
    have := le_abs_self ξ
    linarith
  have hFΞ : ∀ r, r < L → |walkQ g q r ξ| ≤ Ξ := by
    intro r hr
    have h1 : |walkQ g q r ξ| ≤ ∑ r ∈ Finset.range L, |walkQ g q r ξ| :=
      Finset.single_le_sum (f := fun r => |walkQ g q r ξ|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr hr)
    have := abs_nonneg ξ
    linarith
  -- $\Pi_r/2^r \ge 1/2^L$ ($r < L$)
  have hcr : ∀ r, r < L → (1 : ℚ) / 2 ^ L ≤ (g.prodA r q : ℚ) / 2 ^ r := by
    intro r hr
    have hodd := prodA_odd g hd r q
    have h1 : (1 : ℚ) ≤ (g.prodA r q : ℚ) := by
      have : 1 ≤ g.prodA r q := hodd.pos
      exact_mod_cast this
    have h2 : (2 : ℚ) ^ r ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hr.le
    calc (1 : ℚ) / 2 ^ L ≤ 1 / 2 ^ r := one_div_le_one_div_of_le (by positivity) h2
      _ ≤ (g.prodA r q : ℚ) / 2 ^ r := div_le_div_of_nonneg_right h1 (by positivity)
  obtain ⟨W, hW⟩ := exists_nat_gt (Ξ + 2 ^ L * (Ξ + B + 1))
  refine ⟨d * L, W, ?_⟩
  intro w i hw _ hc
  have hwQ : (W : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
  have hw1 : 1 ≤ w := by
    have : (1 : ℚ) ≤ 2 ^ L * (Ξ + B + 1) := by
      have h2L : (1 : ℚ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
      have : (1 : ℚ) ≤ Ξ + B + 1 := by have : (0 : ℚ) ≤ B := Nat.cast_nonneg B; linarith
      nlinarith
    have : (1 : ℚ) ≤ (w : ℚ) := by linarith
    exact_mod_cast this
  -- The orbit follows the closed walk for $D + i$ steps, and its values are given by the linear formula
  have hfol : FollowsQ g q (d * L + i) ξ := perPt_follows g hd hp (d * L + i)
  have hc' : Cong2 (d * L + i + m) (w : ℚ) ξ := by
    have : d * L + i + m = m + d * L + i := by ring
    rw [this]; exact hc
  have hnat := nat_follows g hd w hw1 q (d * L + i) hfol hc'
  -- $\delta_k := (\Pi_r/2^r)\rho^j(w - \xi)$ is at least $\Xi + B + 1$
  have hwξ : (2 : ℚ) ^ L * (Ξ + B + 1) < (w : ℚ) - ξ := by linarith
  have hδ : ∀ j r, r < L →
      Ξ + B + 1 ≤ (g.prodA r q : ℚ) / 2 ^ r * ρ ^ j * ((w : ℚ) - ξ) := by
    intro j r hr
    have hc1 := hcr r hr
    have hρj : 1 ≤ ρ ^ j := one_le_pow₀ hρ1.le
    have hpos : 0 ≤ (g.prodA r q : ℚ) / 2 ^ r := by positivity
    have hwξ0 : 0 ≤ (w : ℚ) - ξ := by
      have : 0 ≤ (2 : ℚ) ^ L * (Ξ + B + 1) := by
        have : (0 : ℚ) ≤ B := Nat.cast_nonneg B
        positivity
      linarith
    have e1 : (g.prodA r q : ℚ) / 2 ^ r * ((w : ℚ) - ξ) ≤
        (g.prodA r q : ℚ) / 2 ^ r * ρ ^ j * ((w : ℚ) - ξ) := by
      have := mul_le_mul_of_nonneg_left hρj (mul_nonneg hpos hwξ0)
      nlinarith
    have e2 : (1 : ℚ) / 2 ^ L * ((w : ℚ) - ξ) ≤ (g.prodA r q : ℚ) / 2 ^ r * ((w : ℚ) - ξ) :=
      mul_le_mul_of_nonneg_right hc1 hwξ0
    have e3 : Ξ + B + 1 ≤ (1 : ℚ) / 2 ^ L * ((w : ℚ) - ξ) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith
    linarith
  -- Decomposition of the values
  have hval : ∀ k, k ≤ d * L + i →
      ((g.step^[k] w : ℕ) : ℚ) = walkQ g q (k % L) ξ +
        (g.prodA (k % L) q : ℚ) / 2 ^ (k % L) * ρ ^ (k / L) * ((w : ℚ) - ξ) := by
    intro k hk
    rw [(hnat k hk).2]
    have h := loop_formula g hd hp (k / L) (k % L) (w : ℚ)
    rw [Nat.div_add_mod' k L] at h
    rw [← hq, ← hξ, ← hρ] at h
    linarith
  -- $g^k(w) > B$ for all $k \le D + i$
  have hbig : ∀ k, k ≤ d * L + i → B < g.step^[k] w := by
    intro k hk
    have hr : k % L < L := Nat.mod_lt _ (by omega)
    have h1 := hval k hk
    have h2 := hδ (k / L) (k % L) hr
    have h3 := hFΞ (k % L) hr
    have h4 := neg_abs_le (walkQ g q (k % L) ξ)
    have : (B : ℚ) < ((g.step^[k] w : ℕ) : ℚ) := by linarith
    exact_mod_cast this
  -- Growth: $g^{D+i}(w) \ge 2^{N+1} g^i(w)$
  have hgrow : 2 ^ (N + 1) * g.step^[i] w ≤ g.step^[d * L + i] w := by
    have hr : i % L < L := Nat.mod_lt _ (by omega)
    have e1 := hval i (by omega)
    have e2 := hval (d * L + i) le_rfl
    have hmod : (d * L + i) % L = i % L := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    have hdiv : (d * L + i) / L = i / L + d := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega)]
    rw [hmod, hdiv, pow_add] at e2
    set F := walkQ g q (i % L) ξ with hF
    set δ := (g.prodA (i % L) q : ℚ) / 2 ^ (i % L) * ρ ^ (i / L) * ((w : ℚ) - ξ) with hδdef
    have he2 : ((g.step^[d * L + i] w : ℕ) : ℚ) = F + ρ ^ d * δ := by
      rw [e2, hδdef]; ring
    have hδΞ : Ξ ≤ δ := by
      have := hδ (i / L) (i % L) hr
      have : (0 : ℚ) ≤ B := Nat.cast_nonneg B
      linarith
    have hFle : F ≤ Ξ := le_trans (le_abs_self F) (hFΞ (i % L) hr)
    set P : ℚ := (2 : ℚ) ^ (N + 1) with hP
    have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
    have hρd : 2 * P ≤ ρ ^ d := by
      have : (2 : ℚ) ^ (N + 2) = 2 * P := by rw [hP]; ring
      linarith
    have hδ0 : 0 ≤ δ := le_trans hΞ0 hδΞ
    have k1 : 0 ≤ (ρ ^ d - 2 * P) * δ := mul_nonneg (by linarith) hδ0
    have k2 : 0 ≤ P * (δ - Ξ) := mul_nonneg (by linarith) (by linarith)
    have k3 : 0 ≤ (P - 1) * (Ξ - F) := mul_nonneg (by linarith) (by linarith)
    have : P * ((g.step^[i] w : ℕ) : ℚ) ≤ ((g.step^[d * L + i] w : ℕ) : ℚ) := by
      rw [he2, e1]
      nlinarith [k1, k2, k3, hΞ0]
    rw [hP] at this
    exact_mod_cast this
  -- $g^{D+i}(w) \prec g^i(w)$ and L2
  have hdesc : R (g.step^[d * L + i] w) (g.step^[i] w) := by
    have h := hB (g.step^[i] w) (d * L) (Nat.mul_pos hd1 hL)
      (fun j hj => by
        rw [← Function.iterate_add_apply]
        exact hbig (j + i) (by omega))
    rwa [← Function.iterate_add_apply] at h
  have hωi : Ordinal.omega0 ≤ rk R hwf (g.step^[i] w) := by
    refine hN (g.step^[i] w) (g.step^[d * L + i] w) hdesc ?_
    have hpos : 1 ≤ g.step^[i] w := by have := hbig i (by omega); omega
    exact bitLen_add_le hpos hgrow
  -- The chain $g^i(w) \prec \cdots \prec w$
  have hchain := rk_chain R hwf (fun k => g.step^[k] w) i (fun k hk => by
    have h := hB (g.step^[k] w) 1 le_rfl (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      exact hbig k (by omega))
    simpa [← Function.iterate_succ_apply'] using h)
  calc Ordinal.omega0 + (i : Ordinal.{0}) ≤ rk R hwf (g.step^[i] w) + (i : Ordinal.{0}) := by
        gcongr
    _ ≤ rk R hwf w := hchain

end Collatz.Buchi.R3.LevL
