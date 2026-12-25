/-
Implementation of the module `U_CM1` (no markers of gaps in the proofs).
Step 1 (the shadow) of the proposition `Z01.countMon` in the written proof, and properties of the density $d(\rho)$ at rational points.

Route (auxiliary lemmas in the namespace `…Z01.UCM1`):
* The state of the run `ast` and the weight at each position `awt`. `wPref` is the sum of `awt` (`wPref_eq`).
* `dens_spec`: the digits are eventually periodic (`sig_eventually_periodic` of the module `U_Q2`). By the pigeonhole principle on the states at the positions $a + jP$ ($j \le \lvert P\rvert$),
  take a position $e$ at which states and digits have a common period $L$. $F(K) := \mathrm{wPref}(K)$ satisfies $F(K + L) = F(K) + c_w$ for $K \ge e$,
  so $G(K) := F(K) - K c_w/L$ is eventually periodic and bounded. Hence $F(K)/K \to c_w/L$,
  the upper limit `dens` equals $c_w/L$, and $\lvert F(K) - K\,d\rvert \le C$. "The average weight per step of the cycle" of the written proof is
  extracted from the definition of the upper limit.
* `dens_T_le`: the point $n_K := (\rho \bmod 2^K) + 2^K$ of the written proof. $W(n_K) \le \mathrm{wPref}_\rho(K) + w_{\max}$;
  the first $K - 1$ letters of the word of $T(n_K)$ are the digits of $T\rho$ (`trunc_T` and `bits_take_of_mod` of the module `U_Q2`), and the weights are nonnegative, so
  $W(Tn_K) \ge \mathrm{wPref}_{T\rho}(K - 1)$. By (MON$_C$) ($J = 1$) and `dens_spec`, the constant $C$ disappears after dividing by $K$.

-/
import CollatzProof.Buchi.R3.Z01.Defs
import CollatzProof.Buchi.R3.Z01.U_Q2

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UCM1

section Gen
variable {P : Type u} (A : WAut P)

/-- The state of the automaton on an infinite input (before reading position `i`). -/
def ast (s : ℕ → Bool) : ℕ → P
  | 0 => A.start
  | i + 1 => A.step (ast s i) (s i)

/-- The weight at position `i`. -/
def awt (s : ℕ → Bool) (i : ℕ) : ℕ := A.wt (ast A s i) (s i)

theorem wsum_ofFn (s : ℕ → Bool) : ∀ (K p : ℕ),
    A.wsum (ast A s p) (List.ofFn (fun i : Fin K => s (p + i))) =
      ∑ i ∈ Finset.range K, awt A s (p + i)
  | 0, p => by simp [WAut.wsum]
  | K + 1, p => by
    rw [List.ofFn_succ, Finset.sum_range_succ']
    have ih := wsum_ofFn s K (p + 1)
    have e : (fun i : Fin K => s (p + ((Fin.succ i : Fin (K + 1)) : ℕ))) =
        (fun i : Fin K => s (p + 1 + i)) := by
      funext i; congr 1; simp only [Fin.val_succ]; omega
    simp only [Fin.val_zero, add_zero, WAut.wsum]
    rw [e, show A.step (ast A s p) (s p) = ast A s (p + 1) from rfl, ih, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show p + 1 + i = p + (i + 1) by omega]

theorem wPref_eq (s : ℕ → Bool) (K : ℕ) : A.wPref s K = ∑ i ∈ Finset.range K, awt A s i := by
  have h := wsum_ofFn A s K 0
  simp only [zero_add] at h
  exact h

theorem wsum_append : ∀ (q : P) (a b : List Bool),
    A.wsum q (a ++ b) = A.wsum q a + A.wsum (A.runFrom q a) b
  | _, [], _ => by simp [WAut.wsum, WAut.runFrom]
  | q, x :: a, b => by
    simp only [List.cons_append, WAut.wsum, WAut.runFrom]
    rw [wsum_append (A.step q x) a b]
    ring

theorem wsum_take_le (q : P) (l : List Bool) (k : ℕ) : A.wsum q (l.take k) ≤ A.wsum q l := by
  conv_rhs => rw [← List.take_append_drop k l]
  rw [wsum_append]
  exact Nat.le_add_right _ _

end Gen

section FinP
variable {P : Type u} [Fintype P] (A : WAut P)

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

end FinP

/-! ### Periodic sums -/

/-- For an eventually periodic sequence, the sum over a window of length `L` is constant. -/
theorem window_sum_const {f : ℕ → ℕ} {e L : ℕ} (hper : ∀ i, e ≤ i → f (i + L) = f i) :
    ∀ K, e ≤ K → ∑ i ∈ Finset.range L, f (K + i) = ∑ i ∈ Finset.range L, f (e + i) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih =>
    rw [← ih]
    have h1 : ∑ i ∈ Finset.range (L + 1), f (K + i) =
        f K + ∑ i ∈ Finset.range L, f (K + 1 + i) := by
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show K + (i + 1) = K + 1 + i by omega]
    have h2 : ∑ i ∈ Finset.range (L + 1), f (K + i) = ∑ i ∈ Finset.range L, f (K + i) + f K := by
      rw [Finset.sum_range_succ, hper K hK]
    omega

/-- Partial sums of an eventually periodic sequence: $F(K + L) = F(K) + c_w$ ($K \ge e$). -/
theorem psum_add_period {f : ℕ → ℕ} {e L : ℕ} (hper : ∀ i, e ≤ i → f (i + L) = f i) {K : ℕ}
    (hK : e ≤ K) :
    ∑ i ∈ Finset.range (K + L), f i =
      ∑ i ∈ Finset.range K, f i + ∑ i ∈ Finset.range L, f (e + i) := by
  rw [Finset.sum_range_add, window_sum_const hper K hK]

/-- An eventually periodic sequence of reals is bounded. -/
theorem bdd_of_eventually_periodic {g : ℕ → ℝ} {e L : ℕ} (hL : 0 < L)
    (hper : ∀ K, e ≤ K → g (K + L) = g K) :
    ∀ K, |g K| ≤ ∑ i ∈ Finset.range (e + L), |g i| := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    by_cases hK : K < e + L
    · exact Finset.single_le_sum (f := fun i => |g i|) (fun i _ => abs_nonneg (g i))
        (Finset.mem_range.mpr hK)
    · have e1 : K = (K - L) + L := by omega
      rw [e1, hper (K - L) (by omega)]
      exact ih (K - L) (by omega)

/-! ### Periodicity of runs at rational points -/

section Per
variable {P : Type u} [Fintype P] (A : WAut P)

theorem dig_periodic {z : ℚ} (hz : OddDen z) :
    ∃ a Pd, 0 < Pd ∧ ∀ i, a ≤ i → dig z (i + Pd) = dig z i := by
  obtain ⟨a, Pd, hP, h⟩ := sig_eventually_periodic hz
  refine ⟨a, Pd, hP, fun i hi => ?_⟩
  have e1 : sig^[i + Pd] z = sig^[i] z := by
    rw [show i + Pd = (i - a) + (a + Pd) by omega, Function.iterate_add_apply, h,
      ← Function.iterate_add_apply, show i - a + a = i by omega]
  unfold dig
  rw [e1]

/-- A position and a period at which states and digits are simultaneously periodic. -/
theorem run_periodic {z : ℚ} (hz : OddDen z) :
    ∃ e L, 0 < L ∧ (∀ i, e ≤ i → dig z (i + L) = dig z i) ∧
      ∀ i, e ≤ i → ast A (dig z) (i + L) = ast A (dig z) i := by
  obtain ⟨a, Pd, hP, hdig⟩ := dig_periodic hz
  have hdigk : ∀ k i, a ≤ i → dig z (i + k * Pd) = dig z i := by
    intro k
    induction k with
    | zero => intro i _; simp
    | succ k ih =>
      intro i hi
      rw [show i + (k + 1) * Pd = (i + k * Pd) + Pd by ring, hdig _ (by nlinarith), ih i hi]
  have hcard : Fintype.card P < Fintype.card (_root_.Fin (Fintype.card P + 1)) := by simp
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : _root_.Fin (Fintype.card P + 1) => ast A (dig z) (a + (j : ℕ) * Pd)) hcard
  have key : ∀ j1 j2 : ℕ, j1 < j2 → ast A (dig z) (a + j1 * Pd) = ast A (dig z) (a + j2 * Pd) →
      ∃ e L, 0 < L ∧ (∀ i, e ≤ i → dig z (i + L) = dig z i) ∧
        ∀ i, e ≤ i → ast A (dig z) (i + L) = ast A (dig z) i := by
    intro j1 j2 hj he
    refine ⟨a + j1 * Pd, (j2 - j1) * Pd, Nat.mul_pos (by omega) hP, ?_, ?_⟩
    · intro i hi
      exact hdigk (j2 - j1) i (by nlinarith)
    · intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        rw [show a + j1 * Pd + (j2 - j1) * Pd = a + j2 * Pd by
          rw [add_assoc, ← add_mul, show j1 + (j2 - j1) = j2 by omega]]
        exact he.symm
      | succ i hi ih =>
        rw [show i + 1 + (j2 - j1) * Pd = (i + (j2 - j1) * Pd) + 1 by ring]
        show A.step (ast A (dig z) (i + (j2 - j1) * Pd)) (dig z (i + (j2 - j1) * Pd)) =
          A.step (ast A (dig z) i) (dig z i)
        rw [ih, hdigk (j2 - j1) i (by nlinarith)]
  have hxy' : (x : ℕ) ≠ y := fun h => hxy (_root_.Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hxy' with h | h
  · exact key x y h hf
  · exact key y x h hf.symm

/-- At rational points, $F(K)/K$ converges and $\lvert F(K) - K c\rvert$ is bounded. -/
theorem lin_bound {z : ℚ} (hz : OddDen z) :
    ∃ c C : ℝ, ∀ K : ℕ, |(A.wPref (dig z) K : ℝ) - K * c| ≤ C := by
  obtain ⟨e, L, hL, hdig, hst⟩ := run_periodic A hz
  have hper : ∀ i, e ≤ i → awt A (dig z) (i + L) = awt A (dig z) i := by
    intro i hi
    unfold awt
    rw [hst i hi, hdig i hi]
  set cw : ℕ := ∑ i ∈ Finset.range L, awt A (dig z) (e + i) with hcw
  set c : ℝ := (cw : ℝ) / L with hc
  set g : ℕ → ℝ := fun K => (A.wPref (dig z) K : ℝ) - K * c with hg
  have hgper : ∀ K, e ≤ K → g (K + L) = g K := by
    intro K hK
    simp only [hg, wPref_eq]
    rw [psum_add_period hper hK]
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    simp only [hc, hcw]
    push_cast
    field_simp
    ring
  exact ⟨c, _, bdd_of_eventually_periodic hL hgper⟩

end Per

/-- If $\lvert F(K) - Kc\rvert \le C$, then $F(K)/K \to c$. -/
theorem tendsto_of_lin_bound {F : ℕ → ℝ} {c C : ℝ} (h : ∀ K : ℕ, |F K - K * c| ≤ C) :
    Filter.Tendsto (fun K : ℕ => F K / K) Filter.atTop (nhds c) := by
  have h0 : Filter.Tendsto (fun K : ℕ => (F K - K * c) / K) Filter.atTop (nhds 0) := by
    have hC : Filter.Tendsto (fun K : ℕ => C / (K : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C
    refine squeeze_zero_norm' ?_ hC
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hK']
    exact div_le_div_of_nonneg_right (h K) hK'.le
  have h1 : Filter.Tendsto (fun K : ℕ => (F K - K * c) / K + c) Filter.atTop (nhds (0 + c)) :=
    h0.add_const c
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  field_simp
  ring

end UCM1

namespace WAut
variable {P : Type u} [Fintype P] (A : WAut P)

open UCM1 in
/-- Module `U_CM1`: $W(\cdot)$ is $K d(\rho) + O(1)$ at rational points. -/
theorem dens_spec {z : ℚ} (hz : OddDen z) :
    ∃ C : ℝ, ∀ K : ℕ, |(A.wPref (dig z) K : ℝ) - K * A.dens z| ≤ C := by
  obtain ⟨c, C, h⟩ := lin_bound A hz
  have hd : A.dens z = c := (tendsto_of_lin_bound h).limsup_eq
  exact ⟨C, by rw [hd]; exact h⟩

open UCM1 in
/-- Module `U_CM1`: step 1 (the shadow) of the written proof. -/
theorem dens_T_le {X0 C : ℕ} (hM : A.MonC X0 C) {z : ℚ} (hz : OddDen z) :
    A.dens (TQ z) ≤ A.dens z := by
  have hz' := oddDen_TQ hz
  obtain ⟨C1, h1⟩ := A.dens_spec hz
  obtain ⟨C2, h2⟩ := A.dens_spec hz'
  set d := A.dens z
  set d' := A.dens (TQ z)
  -- the inequality of step 1 of the written proof: for $K \ge X_0$, $\mathrm{wPref}_{T\rho}(K) \le \mathrm{wPref}_\rho(K+1) + w_{\max} + C$
  have hstep : ∀ k : ℕ, X0 ≤ k →
      A.wPref (dig (TQ z)) k ≤ A.wPref (dig z) (k + 1) + wmax A + C := by
    intro k hk
    set K := k + 1 with hKdef
    set n := trunc z K + 2 ^ K with hndef
    have htr := trunc_lt z K
    have hnmod : n % 2 ^ K = trunc z K := by
      rw [hndef, Nat.add_mod_right, Nat.mod_eq_of_lt htr]
    have hKpow : K < 2 ^ K := Nat.lt_two_pow_self
    have hX : X0 < n := by omega
    have hW := hM n 1 hX le_rfl (fun i hi => by
      rw [show i = 0 by omega]; exact hX)
    simp only [Function.iterate_one] at hW
    -- $W(n_K)$
    have hWn : A.W n ≤ A.wPref (dig z) K + wmax A := by
      unfold WAut.W WAut.wPref
      rw [hndef, bits_trunc_add, wsum_append]
      unfold digWord
      have := wsum_le A (A.runFrom A.start (List.ofFn (fun i : Fin K => dig z i))) [true]
      simp only [List.length_singleton, one_mul] at this
      omega
    -- $W(Tn_K)$
    have hTmod := trunc_T hz (show 1 ≤ K by omega) hnmod
    simp only [hKdef, Nat.add_sub_cancel] at hTmod
    have hTge : 2 ^ k ≤ T n := by
      have e1 : 2 ^ K = 2 * 2 ^ k := by rw [hKdef, pow_succ]; ring
      have : 2 * 2 ^ k ≤ n := by omega
      unfold T
      split_ifs <;> omega
    have htake := bits_take_of_mod (TQ z) hTge hTmod
    have hWT : A.wPref (dig (TQ z)) k ≤ A.W (T n) := by
      unfold WAut.W
      have := wsum_take_le A A.start (Nat.bits (T n)) k
      rw [htake] at this
      unfold WAut.wPref
      exact this
    omega
  -- in the reals: $k(d' - d) \le$ constant
  by_contra hlt
  rw [not_le] at hlt
  set B : ℝ := C1 + C2 + wmax A + C + d with hB
  obtain ⟨m, hm⟩ := exists_nat_gt (B / (d' - d))
  set k := max m X0 with hkdef
  have hk1 : X0 ≤ k := le_max_right _ _
  have hk2 : (m : ℝ) ≤ k := by exact_mod_cast le_max_left m X0
  have hs := hstep k hk1
  have hs' : (A.wPref (dig (TQ z)) k : ℝ) ≤ A.wPref (dig z) (k + 1) + wmax A + C := by
    exact_mod_cast hs
  have ha := h1 (k + 1)
  have hb := h2 k
  rw [abs_le] at ha hb
  have hpos : 0 < d' - d := by linarith
  have hk3 : B < k * (d' - d) := by
    have := (div_lt_iff₀ hpos).mp (lt_of_lt_of_le hm hk2)
    linarith
  push_cast at ha
  nlinarith

end WAut

end Collatz.Buchi.R3.Z01
