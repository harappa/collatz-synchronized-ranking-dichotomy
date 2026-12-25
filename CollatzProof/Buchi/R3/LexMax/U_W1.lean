/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_W1` (edgewise limits; the limit step of `LexMax.window_lb` in the written proof).

The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UW1`.

Route: instead of taking limits, only the downward estimate is used. For $x \ge 1$, $\log Tx \ge \log x + w(x)$ (equality for even $x$;
for odd $x$, $Tx = (3x+1)/2 \ge 3x/2$). For points of the class $u$, $Tx \bmod 2^m = Tu \bmod 2^m$ (`F34.l4_T_mod`), $x \bmod 2^m = u \bmod 2^m$ and
$w(x) = w(u)$. Hence at a point $x$ that does not fail, $w(u) + \psi(Tu) - \psi(u) \le \eta(x) - \eta(Tx)$. Taking $x$ large
($Tx \ge \lfloor x/2\rfloor$), the right-hand side is arbitrarily small. No lemmas of the upstream modules are used (`F34.l4_T_mod` is already proved).
-/
import CollatzProof.Buchi.R3.LexMax.U_B1a

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax.UW1

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-- If $x \ge 1$, then $\log x + w(x) \le \log Tx$ (equality for even $x$; $Tx \ge 3x/2$ for odd $x$). -/
lemma log_add_wt_le (x : ℕ) (hx : 1 ≤ x) :
    Real.log x + wt x ≤ Real.log (Collatz.Buchi.T x) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · -- Even: $T x = x/2$, equality
    have hT : Collatz.Buchi.T x = x / 2 := by unfold Collatz.Buchi.T; simp [h]
    have hw : wt x = -Real.log 2 := by unfold wt; simp [h]
    have hd : (2 : ℕ) ∣ x := Nat.dvd_of_mod_eq_zero h
    have hc : ((x / 2 : ℕ) : ℝ) = (x : ℝ) / 2 := by
      rw [Nat.cast_div hd (by norm_num)]; norm_num
    rw [hT, hw, hc, Real.log_div hx0.ne' (by norm_num)]
    linarith
  · -- Odd: $T x = (3x+1)/2 \ge 3x/2$
    have hT : Collatz.Buchi.T x = (3 * x + 1) / 2 := by unfold Collatz.Buchi.T; simp [h]
    have hw : wt x = Real.log (3 / 2) := by unfold wt; simp [h]
    have h3 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
    have hc : (2 : ℝ) * (((3 * x + 1) / 2 : ℕ) : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast h3
    have hge : (3 / 2 : ℝ) * x ≤ (((3 * x + 1) / 2 : ℕ) : ℝ) := by linarith
    have hpos : (0 : ℝ) < (3 / 2 : ℝ) * x := by positivity
    have hl := Real.log_le_log hpos hge
    rw [Real.log_mul (by norm_num) hx0.ne'] at hl
    rw [hT, hw]
    linarith

/-- $\lfloor x/2 \rfloor \le Tx$. -/
lemma half_le_T (x : ℕ) : x / 2 ≤ Collatz.Buchi.T x := by
  unfold Collatz.Buchi.T
  split_ifs <;> omega

end Collatz.Buchi.R3.LexMax.UW1

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-- `U_W1`: if a class contains infinitely many points that do not fail, the edge inequality $w(e) + \psi(\text{target}) - \psi(\text{source}) \le 0$ holds. -/
theorem edge_limit (m : ℕ) (ψ η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) (R : ℕ → ℕ → Prop)
    (hR : PotMono m ψ η R) (u : ℕ) (hu : u < 2 ^ (m + 1))
    (hinf : {x | x % 2 ^ (m + 1) = u ∧ 2 < x ∧ R (Collatz.Buchi.T x) x}.Infinite) :
    wt u + ψ (Collatz.Buchi.T u % 2 ^ m) - ψ (u % 2 ^ m) ≤ 0 := by
  by_contra hcon0
  have hcon := not_le.1 hcon0
  set c := wt u + ψ (Collatz.Buchi.T u % 2 ^ m) - ψ (u % 2 ^ m) with hc
  obtain ⟨Y, hY⟩ := Metric.tendsto_atTop.1 hη (c / 2) (by linarith)
  obtain ⟨x, hxS, hxgt⟩ := hinf.exists_gt (2 * Y + 2)
  obtain ⟨hxu, hx2, hRx⟩ := hxS
  have hTY : Y ≤ Collatz.Buchi.T x := le_trans (by omega) (UW1.half_le_T x)
  have hT1 : 1 ≤ Collatz.Buchi.T x := le_trans (by omega) (UW1.half_le_T x)
  have hmono := hR (Collatz.Buchi.T x) x hT1 (by omega) hRx
  -- Quantities on the class: `T x mod 2^m`, `x mod 2^m` and the parity are the same as for `u`
  have hTm : Collatz.Buchi.T x % 2 ^ m = Collatz.Buchi.T u % 2 ^ m := by
    rw [Collatz.Buchi.R3.F34.l4_T_mod m x, hxu]
  have hxm : x % 2 ^ m = u % 2 ^ m := by
    rw [← hxu, Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (Nat.le_succ m))]
  have hx2u : x % 2 = u % 2 := by
    rw [← hxu, Nat.mod_mod_of_dvd x (dvd_pow_self 2 (Nat.succ_ne_zero m))]
  have hwt : wt x = wt u := by unfold wt; rw [hx2u]
  rw [hTm, hxm] at hmono
  have hlog := UW1.log_add_wt_le x (by omega)
  rw [hwt] at hlog
  have h1 := hY (Collatz.Buchi.T x) hTY
  have h2 := hY x (by omega)
  rw [Real.dist_eq, sub_zero] at h1 h2
  have h1' := (abs_lt.1 h1).1
  have h2' := (abs_lt.1 h2).2
  linarith

end Collatz.Buchi.R3.LexMax
