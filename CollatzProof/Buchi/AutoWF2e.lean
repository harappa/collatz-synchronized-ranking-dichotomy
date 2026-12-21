/-
Lean proof that, in a base `k = 2^e`, no automatic transitive well-founded relation represents the descent of `T`.
Written with AI assistance and checked by the Lean kernel (the imports were reduced to the output of `#min_imports`).

For `k = 2^e` (`e ≥ 1`), there is no transitive well-founded relation `R` that is automatic in base `k` (its pair words are recognized
by a finite automaton in the sense of `RelRecognizedBy`) such that `R (T n) n` for all `n > 2`.

The first part is a copy of an earlier formalization of the drift theorem (only the namespace was changed, to `Collatz.Buchi.Drift2`; the proofs are unchanged),
followed by additional lemmas on the numerator map (shadow formula, parity agreement, bridge to `T`, bounds on the sum `S`).
The second part is the main proof (`Collatz.Buchi.AutoWF2e`):
1. Pumping in the top digits (`pump_top_val`): if `y ≺ x` and `y` has at least `|x| + |τ| + 1` digits, pump a loop inside the last `|τ| + 1` digits
   to obtain a family `b f t = a + 2^(g + h t) β₀` (`b = k^p - 1` odd, `h = e p`, `g = e l`, `l ≥ |y| - |τ| - 1`).
2. Family lemma (`family_bound`): if every point on the orbits of the points of the family has excursion at most `C`, then `a / b` has at most `Q` odd steps in total, and `3^Q ≤ b`.
   By the drift theorem (`no_bounded_upward_drift`) the orbit of `a / b` is eventually periodic. If the period contains an odd step, the family with even indices covers a 2-adic ball
   (`cover`), which yields a point with a long climb, a contradiction. If there is no odd step, the numerator reaches 0, and comparing `v₃` gives `3^Q ∣ b`.
3. The key lemma (`key`), the bound on the orbits of long elements (`long_orbit`), the uniform excursion bound (`exc_step`), and a contradiction from well-founded induction and
   the climb of `2^a - 1` (`autoWF_pow2`).
-/
import CollatzProof.Buchi.AutoWFOdd
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.Int.Star
import Mathlib.Data.Rat.Star
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.LinearCombination.Lemmas
import Mathlib.Tactic.NormNum.IsCoprime


/-!
# No rational orbit has bounded upward block drift

The orbit under the shortcut map `T` of a rational point `a / b` with odd denominator `b` is represented by the orbit `num a b t` of the numerator map
`step b x = x / 2` (even), `(3x + b) / 2` (odd) (since `b` is odd, the parity of `a_t / b` is the parity of `a_t`). Let `q t` be the number of odd steps among the first `t` steps.

**Theorem** (`no_bounded_upward_drift`): it cannot happen both that `3^(q t - q i) ≤ K * 2^(t - i)` for all `i ≤ t` (the upward block drift is
at most `log₂ K`) and that all numerators are distinct (the orbit is infinite).

**Proof**: (1) Equal windows of length `L` give congruence modulo `2^L` (`window_congr`). (2) From the identity `2^t num t = 3^(q t) a + b S t` and
`S t ≤ t K 2^t` we get `|num t| ≤ K (|a| + b t)` (linear growth). (3) For `M` with `3^M > K 2^M`, there is no run of `M` consecutive odd steps.
(4) A window of length `M k` contains an even step in each block of length `M`, so there are at most `(2^M - 1)^k` such windows. (5) The windows at positions `0..N-1`
are pairwise distinct (by (1), (2) and the distinctness of the numerators), a contradiction for `N = (2^M - 1)^k + 1` and large `k`.

Steps (1) and (5) are the collision principle of Lemma 2 of Pham (2026), as stated in Section 5 of the paper; no novelty is claimed for this counting argument.
-/

namespace Collatz.Buchi.Drift2

/-- The numerator map. -/
def step (b x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + b) / 2

/-- The orbit of the numerator. -/
def num (a b : ℤ) (t : ℕ) : ℤ := (step b)^[t] a

/-- Whether the step at time `t` is odd. -/
def odd (a b : ℤ) (t : ℕ) : Prop := num a b t % 2 = 1

instance (a b : ℤ) (t : ℕ) : Decidable (odd a b t) := by unfold odd; infer_instance

/-- The number of odd steps among the first `t` steps. -/
def q (a b : ℤ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => q a b t + if odd a b t then 1 else 0

lemma num_succ (a b : ℤ) (t : ℕ) : num a b (t + 1) = step b (num a b t) := by
  unfold num; rw [Function.iterate_succ_apply']

lemma q_mono (a b : ℤ) {i t : ℕ} (h : i ≤ t) : q a b i ≤ q a b t := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => simp only [q]; split_ifs <;> omega

/-- (1) If the windows of length `L` agree, the numerators are congruent modulo `2^L`. -/
lemma window_congr (a b : ℤ) (hb : b % 2 = 1) :
    ∀ (L s t : ℕ), (∀ i < L, (odd a b (s + i) ↔ odd a b (t + i))) →
      num a b s ≡ num a b t [ZMOD 2 ^ L] := by
  intro L
  induction L with
  | zero => intro s t _; simp [Int.ModEq]
  | succ L ih =>
    intro s t h
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero, odd] at h0
    have ih' := ih (s + 1) (t + 1) (fun i hi => by
      have := h (i + 1) (by omega); rwa [show s + (i + 1) = s + 1 + i by ring,
        show t + (i + 1) = t + 1 + i by ring] at this)
    rw [num_succ, num_succ] at ih'
    set x := num a b s
    set y := num a b t
    obtain ⟨c, hc⟩ := (Int.ModEq.dvd ih')
    unfold step at hc
    rw [pow_succ]
    by_cases hx : x % 2 = 1
    · have hy : y % 2 = 1 := h0.1 hx
      rw [if_neg (by omega), if_neg (by omega)] at hc
      have e1 : 2 * ((3 * x + b) / 2) = 3 * x + b := by omega
      have e2 : 2 * ((3 * y + b) / 2) = 3 * y + b := by omega
      -- 3 (y - x) = 2^(L+1) c
      have h3 : (2 : ℤ) ^ L * 2 ∣ 3 * (y - x) := ⟨c, by linarith⟩
      have hcop : IsCoprime ((2 : ℤ) ^ L * 2) 3 := by
        rw [← pow_succ]
        exact IsCoprime.pow_left (by norm_num [Int.isCoprime_iff_gcd_eq_one])
      exact (Int.modEq_iff_dvd.2 (hcop.dvd_of_dvd_mul_left h3))
    · have hy : ¬ y % 2 = 1 := fun h' => hx (h0.2 h')
      rw [if_pos (by omega), if_pos (by omega)] at hc
      have e1 : 2 * (x / 2) = x := by omega
      have e2 : 2 * (y / 2) = y := by omega
      exact Int.modEq_iff_dvd.2 ⟨c, by linarith⟩

/-- The sum `S t = Σ_{i < t, step i odd} 3^(q t - q (i+1)) 2^i`. -/
def S (a b : ℤ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, if odd a b i then 3 ^ (q a b t - q a b (i + 1)) * 2 ^ i else 0

/-- The identity `2^t num t = 3^(q t) a + b S t`. -/
lemma identity (a b : ℤ) (hb : b % 2 = 1) :
    ∀ t, (2 : ℤ) ^ t * num a b t = 3 ^ q a b t * a + b * S a b t := by
  intro t
  induction t with
  | zero => simp [num, q, S]
  | succ t ih =>
    rw [num_succ]
    have hS : (S a b (t + 1) : ℤ) =
        (if odd a b t then 3 * (S a b t : ℤ) + 2 ^ t else (S a b t : ℤ)) := by
      unfold S
      rw [Finset.sum_range_succ]
      by_cases ho : odd a b t
      · have hq : q a b (t + 1) = q a b t + 1 := by simp [q, ho]
        rw [if_pos ho, if_pos ho, hq, Nat.sub_self, pow_zero, one_mul]
        push_cast
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : q a b (i + 1) ≤ q a b t := q_mono a b (Finset.mem_range.1 hi)
        split_ifs
        · rw [show q a b t + 1 - q a b (i + 1) = (q a b t - q a b (i + 1)) + 1 by omega, pow_succ]
          ring
        · simp
      · have hq : q a b (t + 1) = q a b t := by simp [q, ho]
        rw [if_neg ho, if_neg ho, hq]; simp
    rw [hS]
    unfold step
    by_cases ho : odd a b t
    · have hq : q a b (t + 1) = q a b t + 1 := by simp [q, ho]
      rw [if_pos ho, hq]
      have hx : num a b t % 2 = 1 := ho
      rw [if_neg (by omega)]
      have e : 2 * ((3 * num a b t + b) / 2) = 3 * num a b t + b := by omega
      rw [pow_succ, mul_assoc, e, pow_succ]
      linear_combination 3 * ih
    · have hq : q a b (t + 1) = q a b t := by simp [q, ho]
      rw [if_neg ho, hq]
      have hx : ¬ num a b t % 2 = 1 := ho
      rw [if_pos (by omega)]
      have e : 2 * (num a b t / 2) = num a b t := by omega
      rw [pow_succ, mul_assoc, e]
      exact ih

/-- (2) Linear growth: if the upward drift of every block ending at time `t` is bounded, then `|num t| ≤ K (|a| + b t)`. -/
lemma linear_growth (a b : ℤ) (hb : b % 2 = 1) (hbpos : 0 < b) (K : ℕ) (t : ℕ)
    (hK : ∀ i, i ≤ t → 3 ^ (q a b t - q a b i) ≤ K * 2 ^ (t - i)) :
    |num a b t| ≤ K * (|a| + b * t) := by
  have hS : S a b t ≤ t * (K * 2 ^ t) := by
    unfold S
    calc ∑ i ∈ Finset.range t, (if odd a b i then 3 ^ (q a b t - q a b (i + 1)) * 2 ^ i else 0)
        ≤ ∑ _i ∈ Finset.range t, K * 2 ^ t := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          split_ifs
          · calc 3 ^ (q a b t - q a b (i + 1)) * 2 ^ i ≤ K * 2 ^ (t - (i + 1)) * 2 ^ i :=
                  Nat.mul_le_mul_right _ (hK (i + 1) (by omega))
              _ ≤ K * 2 ^ t := by
                  rw [mul_assoc, ← pow_add]
                  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          · exact Nat.zero_le _
      _ = t * (K * 2 ^ t) := by simp
  have hq : 3 ^ q a b t ≤ K * 2 ^ t := by simpa [q] using hK 0 (Nat.zero_le t)
  have hid := identity a b hb t
  have h2 : (0 : ℤ) < 2 ^ t := by positivity
  have key : (2 : ℤ) ^ t * |num a b t| ≤ 2 ^ t * (K * (|a| + b * t)) := by
    rw [← abs_of_pos h2, ← abs_mul, hid, abs_of_pos h2]
    have e1 : |(3 : ℤ) ^ q a b t * a| = 3 ^ q a b t * |a| := by
      rw [abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 3) _)]
    have e2 : |b * (S a b t : ℤ)| = b * S a b t := by
      rw [abs_mul, abs_of_pos hbpos, abs_of_nonneg (Nat.cast_nonneg _)]
    calc |(3 : ℤ) ^ q a b t * a + b * S a b t| ≤ 3 ^ q a b t * |a| + b * S a b t := by
          calc _ ≤ |(3 : ℤ) ^ q a b t * a| + |b * (S a b t : ℤ)| := abs_add_le _ _
            _ = _ := by rw [e1, e2]
      _ ≤ (K * 2 ^ t : ℕ) * |a| + b * (t * (K * 2 ^ t) : ℕ) :=
          add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (abs_nonneg a))
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hS) hbpos.le)
      _ = 2 ^ t * (K * (|a| + b * t)) := by push_cast; ring
  exact le_of_mul_le_mul_left key h2

/-- (3) If `3^M > K 2^M`, there is no run of `M` consecutive odd steps. -/
lemma no_long_odd_run (a b : ℤ) (K M : ℕ) (hM : K * 2 ^ M < 3 ^ M)
    (hK : ∀ i t, i ≤ t → 3 ^ (q a b t - q a b i) ≤ K * 2 ^ (t - i)) (s : ℕ) :
    ¬ ∀ i < M, odd a b (s + i) := by
  intro hall
  have hcount : ∀ j ≤ M, q a b (s + j) = q a b s + j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show s + (j + 1) = s + j + 1 by ring]
      simp only [q, if_pos (hall j (by omega))]
      rw [ih (by omega)]; ring
  have := hK s (s + M) (by omega)
  rw [hcount M le_rfl, show q a b s + M - q a b s = M by omega, show s + M - s = M by omega] at this
  omega

/-- The window (length `L`, position `s`). -/
def window (a b : ℤ) (L s : ℕ) : Fin L → Bool := fun i => decide (odd a b (s + i))

/-- (4) The number of words of length `M k` that contain `false` in each block of length `M` is at most `(2^M - 1)^k`. -/
lemma card_block_avoid (M k : ℕ) :
    ((Finset.univ : Finset (Fin (M * k) → Bool)).filter
      (fun w => ∀ j < k, ∃ i < M, ∃ h : j * M + i < M * k, w ⟨j * M + i, h⟩ = false)).card
      ≤ (2 ^ M - 1) ^ k := by
  -- view a word as a sequence of blocks of length `M` and bound the count by the product over the blocks that are not all `true`
  classical
  let e : (Fin (M * k) → Bool) → (Fin k → Fin M → Bool) :=
    fun w j i => w ⟨j * M + i, by
      have := j.2; have := i.2; nlinarith⟩
  have hinj : Function.Injective e := by
    intro w w' h
    funext x
    have hx := x.2
    have hM : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0; simp at hx
      · exact h0
    have hj : x.1 / M < k := by
      rw [Nat.div_lt_iff_lt_mul hM]; nlinarith
    have := congrFun (congrFun h ⟨x.1 / M, hj⟩) ⟨x.1 % M, Nat.mod_lt _ hM⟩
    have hx' : (⟨x.1 / M * M + x.1 % M, by rw [Nat.div_add_mod']; exact x.2⟩ : Fin (M * k)) = x :=
      Fin.ext (Nat.div_add_mod' _ _)
    calc w x = w ⟨x.1 / M * M + x.1 % M, _⟩ := (congrArg w hx').symm
      _ = w' ⟨x.1 / M * M + x.1 % M, _⟩ := this
      _ = w' x := congrArg w' hx'
  have hgood : (Finset.univ.filter (fun u : Fin M → Bool => ∃ i, u i = false)).card = 2 ^ M - 1 := by
    have : (Finset.univ.filter (fun u : Fin M → Bool => ∃ i, u i = false)) =
        Finset.univ \ {fun _ => true} := by
      ext u; simp [funext_iff]
    rw [this, Finset.card_univ_diff]
    simp
  calc _ ≤ (Fintype.piFinset fun _ : Fin k =>
        Finset.univ.filter (fun u : Fin M → Bool => ∃ i, u i = false)).card := by
        refine Finset.card_le_card_of_injOn e (fun w hw => ?_) hinj.injOn
        rw [Finset.mem_coe, Finset.mem_filter] at hw
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro j
        obtain ⟨i, hi, h, hw'⟩ := hw.2 j.1 j.2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i, hi⟩, hw'⟩
    _ = (2 ^ M - 1) ^ k := by rw [Fintype.card_piFinset]; simp [hgood]

/-- `(c + 1)^k c ≥ c^(k+1) + k c^k`. -/
lemma pow_succ_ge (c : ℕ) : ∀ k, c ^ (k + 1) + k * c ^ k ≤ (c + 1) ^ k * c
  | 0 => by simp
  | k + 1 => by
    have ih := pow_succ_ge c k
    calc c ^ (k + 2) + (k + 1) * c ^ (k + 1) ≤ (c + 1) * (c ^ (k + 1) + k * c ^ k) := by
          rw [pow_succ c (k + 1), pow_succ c k]; nlinarith [Nat.zero_le c, Nat.zero_le (c ^ k)]
      _ ≤ (c + 1) * ((c + 1) ^ k * c) := Nat.mul_le_mul_left _ ih
      _ = (c + 1) ^ (k + 1) * c := by ring

/-- **Drift theorem** (Theorem 5.4): it cannot happen both that the upward block drift is bounded and that all numerators are distinct (the orbit is infinite). -/
theorem no_bounded_upward_drift (a b : ℤ) (hb : b % 2 = 1) (hbpos : 0 < b) (K : ℕ)
    (hK : ∀ i t, i ≤ t → 3 ^ (q a b t - q a b i) ≤ K * 2 ^ (t - i))
    (hinj : ∀ s t, s < t → num a b s ≠ num a b t) : False := by
  -- `M`: `K 2^M < 3^M`
  obtain ⟨M, hM⟩ : ∃ M, K * 2 ^ M < 3 ^ M := by
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (K : ℚ) (show (1 : ℚ) < 3 / 2 by norm_num)
    refine ⟨M, ?_⟩
    have : (K : ℚ) * 2 ^ M < 3 ^ M := by
      rw [div_pow] at hM; rwa [lt_div_iff₀ (by positivity)] at hM
    exact_mod_cast this
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0
      have h1 := hK 0 0 le_rfl
      simp at h1 hM
      omega
    · exact h0
  set c := 2 ^ M - 1
  have hc1 : c + 1 = 2 ^ M := by have : 1 ≤ 2 ^ M := Nat.one_le_two_pow; omega
  -- choose `k` large: `2 K (|a| + b (c^k + 1)) < 2^(M k)`
  set A : ℕ := (|a| + b).toNat
  obtain ⟨k, hk⟩ : ∃ k, 2 * K * A * (c ^ k + 1) < (c + 1) ^ k := by
    refine ⟨2 * K * A * (c + 1) + 2 * K * A + 1 + 1, ?_⟩
    set k := 2 * K * A * (c + 1) + 2 * K * A + 1 + 1
    have hge := pow_succ_ge c k
    have hcpos : 1 ≤ c := by
      have : 2 ≤ 2 ^ M := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hMpos
      omega
    have hck : 1 ≤ c ^ k := Nat.one_le_pow _ _ hcpos
    -- (c+1)^k c ≥ c^(k+1) + k c^k > 2KA(c^k + 1) c
    by_contra hcon
    push Not at hcon
    have h1 : (c + 1) ^ k * c ≤ 2 * K * A * (c ^ k + 1) * c := Nat.mul_le_mul_right c hcon
    have h2 : c ^ (k + 1) + k * c ^ k ≤ 2 * K * A * (c ^ k + 1) * c := hge.trans h1
    rw [pow_succ] at h2
    have hcck : c ≤ c ^ k := Nat.le_self_pow (by omega) c
    have hkP : (2 * K * A * (c + 1) + 2) * c ^ k ≤ k * c ^ k := Nat.mul_le_mul_right _ (by omega)
    have h2KA : 2 * K * A * c ≤ 2 * K * A * c ^ k := Nat.mul_le_mul_left _ hcck
    nlinarith [hkP, h2KA, hck]
  set L := M * k
  set N := c ^ k + 1
  -- (5) the windows at positions `0..N-1` are pairwise distinct
  have hbound : ∀ s < N, |num a b s| ≤ K * (|a| + b * N) := by
    intro s hs
    calc |num a b s| ≤ K * (|a| + b * s) := linear_growth a b hb hbpos K s (fun i hi => hK i s hi)
      _ ≤ K * (|a| + b * N) := by gcongr
  have hdist : Set.InjOn (window a b L) (Finset.range N : Set ℕ) := by
    intro s hs t ht hst
    by_contra hne
    simp only [Finset.coe_range, Set.mem_Iio] at hs ht
    have hcong : num a b s ≡ num a b t [ZMOD 2 ^ L] := window_congr a b hb L s t fun i hi => by
      have := congrFun hst ⟨i, hi⟩
      simpa [window] using this
    obtain ⟨d, hd⟩ := Int.ModEq.dvd hcong
    have hs' := hbound s hs
    have ht' := hbound t ht
    -- |num t - num s| ≤ 2 K (|a| + b N) < 2^L
    have hsmall : 2 * (K * (|a| + b * N)) < (2 : ℤ) ^ L := by
      have hA : (|a| + b : ℤ) = A := by
        simp only [A]; rw [Int.toNat_of_nonneg (add_nonneg (abs_nonneg a) hbpos.le)]
      have : (2 * K * A * (c ^ k + 1) : ℤ) < ((c + 1) ^ k : ℕ) := by exact_mod_cast hk
      rw [hc1, ← pow_mul] at this
      have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast Nat.le_add_left 1 (c ^ k)
      calc 2 * (K * (|a| + b * N)) ≤ 2 * K * ((|a| + b) * N) := by
            have : |a| + b * (N : ℤ) ≤ (|a| + b) * N := by nlinarith [abs_nonneg a]
            nlinarith [show (0 : ℤ) ≤ K by positivity]
        _ = 2 * K * A * (c ^ k + 1) := by rw [hA]; simp only [N]; push_cast; ring
        _ < (2 : ℤ) ^ L := by simpa [L] using this
    have hd0 : d = 0 := by
      by_contra hd0
      have : (2 : ℤ) ^ L ≤ |num a b t - num a b s| := by
        rw [hd, abs_mul, abs_of_pos (by positivity)]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hd0)
      have := abs_sub_le (num a b t) 0 (num a b s)
      simp at this
      have h3 : |num a b t - num a b s| ≤ |num a b t| + |num a b s| := abs_sub _ _
      linarith
    rw [hd0, mul_zero, sub_eq_zero] at hd
    rcases lt_or_gt_of_ne hne with h | h
    · exact hinj s t h hd.symm
    · exact hinj t s h hd
  -- (4) each window is a word with an even step in every block
  have hsub : (Finset.range N).image (window a b L) ⊆
      (Finset.univ : Finset (Fin (M * k) → Bool)).filter
        (fun w => ∀ j < k, ∃ i < M, ∃ h : j * M + i < M * k, w ⟨j * M + i, h⟩ = false) := by
    intro w hw
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    have := no_long_odd_run a b K M hM hK (s + j * M)
    push Not at this
    obtain ⟨i, hi, hodd⟩ := this
    refine ⟨i, hi, by nlinarith, ?_⟩
    simp only [window, decide_eq_false_iff_not]
    rwa [← Nat.add_assoc]
  have hcard := (Finset.card_image_of_injOn hdist).symm.trans_le
    ((Finset.card_le_card hsub).trans (card_block_avoid M k))
  simp only [Finset.card_range, N] at hcard
  rw [show (2 ^ M - 1) ^ k = c ^ k from rfl] at hcard
  omega

/-! ### Additional lemmas (added in this file; not part of the copy) -/

lemma num_add (a b : ℤ) (i m : ℕ) : num a b (i + m) = num (num a b i) b m := by
  unfold num
  rw [Nat.add_comm i m, Function.iterate_add_apply]

lemma odd_add (a b : ℤ) (i m : ℕ) : odd a b (i + m) ↔ odd (num a b i) b m := by
  unfold odd; rw [num_add]

lemma q_add (a b : ℤ) (i : ℕ) : ∀ m, q a b (i + m) = q a b i + q (num a b i) b m := by
  intro m
  induction m with
  | zero => simp [q]
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [q]
    rw [ih]
    have h := odd_add a b i m
    by_cases h1 : odd a b (i + m)
    · rw [if_pos h1, if_pos (h.mp h1)]; ring
    · rw [if_neg h1, if_neg (fun h' => h1 (h.mpr h'))]; ring

lemma q_congr {a b a' b' : ℤ} : ∀ m, (∀ i < m, (odd a b i ↔ odd a' b' i)) → q a b m = q a' b' m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    simp only [q]
    rw [ih (fun i hi => h i (by omega))]
    have := h m (by omega)
    by_cases h1 : odd a b m
    · rw [if_pos h1, if_pos (this.mp h1)]
    · rw [if_neg h1, if_neg (fun h' => h1 (this.mpr h'))]

lemma odd_zero_iff (a b : ℤ) : odd a b 0 ↔ a % 2 = 1 := Iff.rfl

lemma q_one (a b : ℤ) : q a b 1 = if a % 2 = 1 then 1 else 0 := by
  simp only [q, zero_add]
  by_cases h : a % 2 = 1
  · rw [if_pos ((odd_zero_iff a b).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((odd_zero_iff a b).mp h')), if_neg h]

lemma step_add_two_mul (b : ℤ) (hb : b % 2 = 1) (A E : ℤ) :
    step b (A + 2 * E) = step b A + (if A % 2 = 1 then 3 * E else E) := by
  unfold step
  by_cases h : A % 2 = 0
  · have h' : (A + 2 * E) % 2 = 0 := by omega
    rw [if_pos h', if_pos h, if_neg (by omega)]
    omega
  · have h' : ¬ (A + 2 * E) % 2 = 0 := by omega
    rw [if_neg h', if_neg h, if_pos (by omega)]
    omega

/-- Shadow formula: a difference divisible by `2^J` is multiplied by `3^(q_J)` after `J` steps. -/
lemma shadow (b : ℤ) (hb : b % 2 = 1) :
    ∀ J (A D : ℤ), num (A + 2 ^ J * D) b J = num A b J + 3 ^ (q A b J) * D := by
  intro J
  induction J with
  | zero => intro A D; simp [num, q]
  | succ J ih =>
    intro A D
    have e1 : ∀ X, num X b (J + 1) = num (step b X) b J := by
      intro X; rw [show J + 1 = 1 + J from Nat.add_comm J 1, num_add]; rfl
    have e3 : q A b (J + 1) = q A b 1 + q (step b A) b J := by
      rw [show J + 1 = 1 + J from Nat.add_comm J 1, q_add]; rfl
    rw [e1, e1, e3, q_one, pow_succ, show (2:ℤ) ^ J * 2 * D = 2 * (2 ^ J * D) by ring,
      step_add_two_mul b hb]
    by_cases h : A % 2 = 1
    · rw [if_pos h, if_pos h, show 3 * (2 ^ J * D) = 2 ^ J * (3 * D) by ring, ih]; ring
    · rw [if_neg h, if_neg h, ih]; ring

/-- Parity agreement: a difference divisible by `2^E` does not change the parities of the first `E` steps. -/
lemma odd_agree (b : ℤ) (hb : b % 2 = 1) (A D : ℤ) (E m : ℕ) (hm : m < E) :
    odd (A + 2 ^ E * D) b m ↔ odd A b m := by
  have hE : (2:ℤ) ^ E * D = 2 ^ m * (2 * (2 ^ (E - m - 1) * D)) := by
    have : E = m + 1 + (E - m - 1) := by omega
    conv_lhs => rw [this]
    ring
  unfold odd
  rw [hE, shadow b hb, show (3:ℤ) ^ q A b m * (2 * (2 ^ (E - m - 1) * D)) =
    2 * (3 ^ q A b m * (2 ^ (E - m - 1) * D)) by ring, Int.add_mul_emod_self_left]

lemma q_agree (b : ℤ) (hb : b % 2 = 1) (A D : ℤ) (E m : ℕ) (hm : m ≤ E) :
    q (A + 2 ^ E * D) b m = q A b m :=
  q_congr m (fun i hi => odd_agree b hb A D E i (by omega))

/-- Bridge to `T`: if `b` is odd, then `step b (b y) = b T(y)`. -/
lemma step_mul (b : ℤ) (hb : b % 2 = 1) (y : ℕ) : step b (b * y) = b * (T y : ℤ) := by
  have hpar : (b * (y : ℤ)) % 2 = (y : ℤ) % 2 := by
    rw [Int.mul_emod, hb, one_mul, Int.emod_emod_of_dvd _ (by norm_num)]
  unfold step
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · have hT : 2 * T y = y := by unfold T; rw [if_pos h]; omega
    have hT' : (2 : ℤ) * (T y : ℤ) = y := by exact_mod_cast hT
    rw [if_pos (by rw [hpar]; omega)]
    rw [show b * (y : ℤ) = 2 * (b * T y) by linear_combination (-b) * hT',
      Int.mul_ediv_cancel_left _ (by norm_num)]
  · have hT : 2 * T y = 3 * y + 1 := by unfold T; rw [if_neg (by omega)]; omega
    have hT' : (2 : ℤ) * (T y : ℤ) = 3 * y + 1 := by exact_mod_cast hT
    rw [if_neg (by rw [hpar]; omega)]
    rw [show 3 * (b * (y : ℤ)) + b = 2 * (b * T y) by linear_combination (-b) * hT',
      Int.mul_ediv_cancel_left _ (by norm_num)]

lemma num_mul (b : ℤ) (hb : b % 2 = 1) (y : ℕ) : ∀ m, num (b * y) b m = b * (T^[m] y : ℤ) := by
  intro m
  induction m with
  | zero => simp [num]
  | succ m ih => rw [num_succ, ih, step_mul b hb, Function.iterate_succ_apply']

lemma num_nat (y : ℕ) (m : ℕ) : num (y : ℤ) 1 m = (T^[m] y : ℤ) := by
  have := num_mul 1 (by norm_num) y m
  simpa using this

lemma odd_mul (b : ℤ) (hb : b % 2 = 1) (y : ℕ) (m : ℕ) : odd (b * y) b m ↔ odd (y : ℤ) 1 m := by
  unfold odd
  rw [num_mul b hb, num_nat, Int.mul_emod, hb, one_mul, Int.emod_emod_of_dvd _ (by norm_num)]

lemma q_mul (b : ℤ) (hb : b % 2 = 1) (y : ℕ) (m : ℕ) : q (b * y) b m = q (y : ℤ) 1 m :=
  q_congr m (fun i _ => odd_mul b hb y i)

lemma S_succ (a b : ℤ) (t : ℕ) :
    S a b (t + 1) = if odd a b t then 3 * S a b t + 2 ^ t else S a b t := by
  unfold S
  rw [Finset.sum_range_succ]
  by_cases ho : odd a b t
  · have hq : q a b (t + 1) = q a b t + 1 := by simp [q, ho]
    rw [if_pos ho, if_pos ho, hq, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : q a b (i + 1) ≤ q a b t := q_mono a b (Finset.mem_range.1 hi)
    split_ifs
    · rw [show q a b t + 1 - q a b (i + 1) = (q a b t - q a b (i + 1)) + 1 by omega, pow_succ]
      ring
    · simp
  · have hq : q a b (t + 1) = q a b t := by simp [q, ho]
    rw [if_neg ho, if_neg ho, hq]; simp

lemma S_le (a b : ℤ) : ∀ t, S a b t ≤ 3 ^ q a b t * 2 ^ t := by
  intro t
  induction t with
  | zero => simp [S]
  | succ t ih =>
    rw [S_succ]
    by_cases ho : odd a b t
    · have hq : q a b (t + 1) = q a b t + 1 := by simp [q, ho]
      rw [if_pos ho, hq, pow_succ, pow_succ]
      have h1 : 1 ≤ 3 ^ q a b t := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ t ≤ 3 ^ q a b t * 2 ^ t := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
    · have hq : q a b (t + 1) = q a b t := by simp [q, ho]
      rw [if_neg ho, hq, pow_succ]
      nlinarith

lemma S_eq_zero (a b : ℤ) : ∀ t, q a b t = 0 → S a b t = 0 := by
  intro t
  induction t with
  | zero => intro _; simp [S]
  | succ t ih =>
    intro hq
    rw [S_succ]
    by_cases ho : odd a b t
    · simp [q, ho] at hq
    · rw [if_neg ho]; apply ih; simpa [q, ho] using hq

lemma S_mod_three (a b : ℤ) : ∀ t, 1 ≤ q a b t → ¬ 3 ∣ S a b t := by
  intro t
  induction t with
  | zero => intro h; simp [q] at h
  | succ t ih =>
    intro hq
    rw [S_succ]
    by_cases ho : odd a b t
    · rw [if_pos ho]
      intro h3
      have h4 : 3 ∣ 2 ^ t := (Nat.dvd_add_right (dvd_mul_right 3 _)).mp h3
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h4
      omega
    · rw [if_neg ho]; apply ih; simpa [q, ho] using hq

lemma num_zero_left (b : ℤ) : ∀ i, num 0 b i = 0 := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [num_succ, ih]; simp [step]

lemma q_zero_left (b : ℤ) : ∀ i, q 0 b i = 0 := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [q, ih]
    have : ¬ odd 0 b i := by unfold odd; rw [num_zero_left]; decide
    rw [if_neg this]

end Collatz.Buchi.Drift2

namespace Collatz.Buchi
namespace AutoWF2e

open AutoWF

/-! ### Pumping in the top digits -/

/-- A version of `pump_region` (`LemmaB.lean`) that also records the length of the pumped segment. -/
lemma pump_region_len {α σ : Type*} [Fintype σ] (M : DFA α σ) {u v : List α}
    (hacc : u ++ v ∈ M.accepts) (hlen : Fintype.card σ < v.length) :
    ∃ a b c r, v = a ++ b ++ c ++ r ∧ b ≠ [] ∧ r ≠ [] ∧
      (a ++ b ++ c).length = Fintype.card σ ∧
      ∀ t : ℕ, u ++ (a ++ List.flatten (List.replicate t b) ++ c ++ r) ∈ M.accepts := by
  set s := M.evalFrom M.start u with hs
  have hx : (v.take (Fintype.card σ)).length = Fintype.card σ := by
    simp; omega
  obtain ⟨q, a, b, c, hsplit, -, hbne, ha, hb, hc⟩ :=
    M.evalFrom_split (s := s) (x := v.take (Fintype.card σ)) (by omega) rfl
  refine ⟨a, b, c, v.drop (Fintype.card σ), ?_, hbne, ?_, ?_, ?_⟩
  · rw [← hsplit, List.take_append_drop]
  · intro h
    have := congrArg List.length h
    simp at this; omega
  · rw [← hsplit, hx]
  · intro t
    rw [DFA.mem_accepts] at hacc ⊢
    unfold DFA.eval at hacc ⊢
    rw [DFA.evalFrom_of_append] at hacc ⊢
    rw [← hs] at hacc ⊢
    have hv : v = v.take (Fintype.card σ) ++ v.drop (Fintype.card σ) :=
      (List.take_append_drop _ _).symm
    rw [hv, DFA.evalFrom_of_append] at hacc
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, DFA.evalFrom_of_append, ha,
      evalFrom_flatten_replicate M hb, hc]
    exact hacc

/-- Value of a repeated digit sequence: `(k^p - 1) V_t + B = B k^(p t)`. -/
lemma ofDigits_rep (k : ℕ) (hk : 1 ≤ k) (BL : List ℕ) : ∀ t,
    (k ^ BL.length - 1) * Nat.ofDigits k (List.flatten (List.replicate t BL)) + Nat.ofDigits k BL =
      Nat.ofDigits k BL * k ^ (BL.length * t) := by
  intro t
  obtain ⟨d, hd⟩ : ∃ d, k ^ BL.length = d + 1 :=
    ⟨k ^ BL.length - 1, by have := Nat.one_le_pow BL.length k hk; omega⟩
  rw [hd, Nat.add_sub_cancel]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append, hd,
      show BL.length * (t + 1) = BL.length * t + BL.length by ring, pow_add, hd]
    calc d * (Nat.ofDigits k BL + (d + 1) * Nat.ofDigits k (List.flatten (List.replicate t BL))) +
          Nat.ofDigits k BL
        = (d + 1) * (d * Nat.ofDigits k (List.flatten (List.replicate t BL)) + Nat.ofDigits k BL) := by
          ring
      _ = (d + 1) * (Nat.ofDigits k BL * k ^ (BL.length * t)) := by rw [ih]
      _ = Nat.ofDigits k BL * (k ^ (BL.length * t) * (d + 1)) := by ring

/-- Pumping in the top digits: when only the `X` side is long (`|Y| + |σ| + 1 ≤ |X|`) and the `Y` side is 0 there, pump a loop inside the last `|σ| + 1`
digits. With `b = k^p - 1`: `b f t + k^l B = b P + k^(l + p t) (B + b C)`, `f 1 = X`, `l ≥ |X| - |σ| - 1`. -/
lemma pump_top_val {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (M : DFA (ℕ × ℕ) σ) {X Y : ℕ}
    (hacc : encPair k X Y ∈ M.accepts)
    (hlen : (Nat.digits k Y).length + Fintype.card σ + 1 ≤ (Nat.digits k X).length) :
    ∃ f : ℕ → ℕ, ∃ l p P Bv Cv : ℕ, 1 ≤ p ∧ p ≤ Fintype.card σ ∧
      (Nat.digits k X).length ≤ l + Fintype.card σ + 1 ∧ 0 < Cv ∧
      (∀ t, encPair k (f t) Y ∈ M.accepts) ∧ f 1 = X ∧
      (∀ t, (k ^ p - 1) * f t + k ^ l * Bv =
        (k ^ p - 1) * P + k ^ (l + p * t) * (Bv + (k ^ p - 1) * Cv)) ∧
      (∀ t, k ^ (l + p * t) ≤ f t) := by
  set w := encPair k X Y with hw
  set lamY := (Nat.digits k Y).length with hlamY
  set lX := (Nat.digits k X).length with hlX
  set cs := Fintype.card σ with hcs
  have hmax : max lX lamY = lX := by omega
  have hfst : w.map Prod.fst = Nat.digits k X := by
    rw [hw, map_fst_encPair]; simp [← hlX, ← hlamY, hmax]
  have hsnd : w.map Prod.snd = Nat.digits k Y ++ List.replicate (lX - lamY) 0 := by
    rw [hw, map_snd_encPair]; simp [← hlX, ← hlamY, hmax]
  have hwlen : w.length = lX := by
    have := congrArg List.length hfst; simpa using this
  set n0 := lX - (cs + 1) with hn0
  set u := w.take n0 with hu
  set v := w.drop n0 with hv
  have huv : u ++ v = w := List.take_append_drop _ _
  have hvlen : v.length = cs + 1 := by simp [hv, hwlen]; omega
  have hulen : u.length = n0 := by simp [hu, hwlen]; omega
  obtain ⟨a, b, c, r, hvsplit, hbne, hrne, habc, hpump⟩ :=
    pump_region_len M (u := u) (v := v) (by rw [huv]; exact hacc) (by omega)
  have hsndv : ∀ e ∈ v, e.2 = 0 := by
    intro e he
    have h1 : v.map Prod.snd = List.replicate (lX - lamY - (n0 - lamY)) 0 := by
      rw [hv, List.map_drop, hsnd, List.drop_append, List.drop_eq_nil_of_le (by omega),
        List.nil_append, List.drop_replicate]
    have : e.2 ∈ v.map Prod.snd := List.mem_map_of_mem he
    rw [h1] at this
    exact List.eq_of_mem_replicate this
  have hsndu : u.map Prod.snd = Nat.digits k Y ++ List.replicate (n0 - lamY) 0 := by
    rw [hu, List.map_take, hsnd, List.take_append, List.take_of_length_le (by omega),
      List.take_replicate]
    congr 2; omega
  have hfstw : ∀ e ∈ w, e.1 < k := by
    intro e he
    have : e.1 ∈ w.map Prod.fst := List.mem_map_of_mem he
    rw [hfst] at this
    exact Nat.digits_lt_base (by omega) this
  obtain ⟨r', e, hre⟩ : ∃ r' e, r = r' ++ [e] := by
    rcases List.eq_nil_or_concat r with h | ⟨r', e, h⟩
    · exact absurd h hrne
    · exact ⟨r', e, by simpa using h⟩
  have hXne : X ≠ 0 := by
    intro h0; simp [h0] at hlX; omega
  have hlastX : e.1 ≠ 0 := by
    have hw' : w = (u ++ a ++ b ++ c ++ r') ++ [e] := by
      rw [← huv, hvsplit, hre]; simp
    have hl : (Nat.digits k X).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hXne) = e.1 := by
      have : Nat.digits k X = (u ++ a ++ b ++ c ++ r').map Prod.fst ++ [e.1] := by
        rw [← hfst, hw']; simp
      simp [this]
    rw [← hl]
    exact Nat.getLast_digit_ne_zero k hXne
  have he_mem : e ∈ w := by rw [← huv, hvsplit, hre]; simp
  let wt : ℕ → List (ℕ × ℕ) := fun t =>
    u ++ (a ++ List.flatten (List.replicate t b) ++ c ++ r)
  have hmem : ∀ t, ∀ x ∈ wt t, x ∈ w := by
    intro t x hx
    simp only [wt, List.mem_append, List.mem_flatten, List.mem_replicate] at hx
    rw [← huv, hvsplit]
    rcases hx with hx | ((hx | ⟨l, ⟨-, rfl⟩, hx⟩) | hx) | hx
    · simp [hx]
    · simp [hx]
    · simp [hx]
    · simp [hx]
    · simp [hx]
  have hmemv : ∀ t, ∀ x ∈ a ++ List.flatten (List.replicate t b) ++ c ++ r, x ∈ v := by
    intro t x hx
    simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at hx
    rw [hvsplit]
    rcases hx with ((hx | ⟨l, ⟨-, rfl⟩, hx⟩) | hx) | hx
    · simp [hx]
    · simp [hx]
    · simp [hx]
    · simp [hx]
  have hwt_split : ∀ t, wt t = (u ++ a ++ List.flatten (List.replicate t b) ++ c ++ r') ++ [e] := by
    intro t; simp [wt, hre]
  let D : ℕ → List ℕ := fun t =>
    (u ++ a ++ List.flatten (List.replicate t b) ++ c ++ r').map Prod.fst
  have hfst_t : ∀ t, (wt t).map Prod.fst = D t ++ [e.1] := by
    intro t; rw [hwt_split t]; simp [D]
  have hD_lt : ∀ t, ∀ x ∈ D t, x < k := by
    intro t x hx
    simp only [D, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    apply hfstw
    apply hmem t
    rw [hwt_split t]; exact List.mem_append_left _ hy
  -- values
  set PL := (u ++ a).map Prod.fst with hPL
  set BL := b.map Prod.fst with hBL
  set CL := (c ++ r).map Prod.fst with hCL
  have hval : ∀ t, (wt t).map Prod.fst = PL ++ (List.flatten (List.replicate t BL) ++ CL) := by
    intro t
    simp [wt, hPL, hBL, hCL, List.map_flatten, List.map_replicate]
  have hCpos : 0 < Nat.ofDigits k CL := by
    have : CL = (c ++ r').map Prod.fst ++ [e.1] := by
      rw [hCL, hre]; simp
    rw [this]
    exact ofDigits_pos_of_last k (by omega) _ _ hlastX
  have hpl : 1 ≤ BL.length := by
    rw [hBL, List.length_map]; exact List.length_pos_iff.mpr hbne
  have hlenrep : ∀ t, (List.flatten (List.replicate t BL)).length = BL.length * t := by
    intro t; simp [List.length_flatten, List.map_replicate, mul_comm]
  have hfval : ∀ t, Nat.ofDigits k ((wt t).map Prod.fst) =
      Nat.ofDigits k PL + k ^ PL.length *
        (Nat.ofDigits k (List.flatten (List.replicate t BL)) + k ^ (BL.length * t) * Nat.ofDigits k CL) := by
    intro t
    rw [hval, Nat.ofDigits_append, Nat.ofDigits_append, hlenrep]
  refine ⟨fun t => Nat.ofDigits k ((wt t).map Prod.fst), PL.length, BL.length,
    Nat.ofDigits k PL, Nat.ofDigits k BL, Nat.ofDigits k CL, hpl, ?_, ?_, hCpos, ?_, ?_, ?_, ?_⟩
  · -- p ≤ |σ|
    have : (a ++ b ++ c).length = a.length + b.length + c.length := by simp; ring
    rw [hBL, List.length_map]; omega
  · -- |X| ≤ l + |σ| + 1
    rw [hPL, List.length_map, List.length_append, hulen]; omega
  · intro t
    have hdig := digits_ofDigits_of_last hk (D t) e.1 (hD_lt t) (hfstw e he_mem) hlastX
    have hft : Nat.ofDigits k ((wt t).map Prod.fst) = Nat.ofDigits k (D t ++ [e.1]) := by
      rw [hfst_t]
    show encPair k (Nat.ofDigits k ((wt t).map Prod.fst)) Y ∈ M.accepts
    rw [hft]
    have h1 : (wt t).map Prod.fst =
        Nat.digits k (Nat.ofDigits k (D t ++ [e.1])) ++ List.replicate 0 0 := by
      rw [hdig, hfst_t]; simp
    have h2 : (wt t).map Prod.snd =
        Nat.digits k Y ++ List.replicate ((wt t).length - lamY) 0 := by
      simp only [wt, List.map_append]
      rw [hsndu, List.append_assoc]
      congr 1
      rw [List.eq_replicate_iff]
      constructor
      · simp [hulen]; omega
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact List.eq_of_mem_replicate hy
        · simp only [← List.map_append, List.mem_map] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact hsndv x (hmemv t x (by simpa using hx))
    have := eq_encPair_of_tracks h1 h2 (Or.inl rfl)
    rw [← this]
    exact hpump t
  · -- f 1 = X
    show Nat.ofDigits k ((wt 1).map Prod.fst) = X
    have : wt 1 = w := by
      simp only [wt]
      rw [← huv, hvsplit]; simp
    rw [this, hfst, Nat.ofDigits_digits]
  · intro t
    show (k ^ BL.length - 1) * Nat.ofDigits k ((wt t).map Prod.fst) + k ^ PL.length * Nat.ofDigits k BL =
      (k ^ BL.length - 1) * Nat.ofDigits k PL +
        k ^ (PL.length + BL.length * t) * (Nat.ofDigits k BL + (k ^ BL.length - 1) * Nat.ofDigits k CL)
    rw [hfval t, pow_add]
    have hrep := ofDigits_rep k (by omega) BL t
    set dd := k ^ BL.length - 1
    set Xt := Nat.ofDigits k (List.flatten (List.replicate t BL))
    calc dd * (Nat.ofDigits k PL + k ^ PL.length * (Xt + k ^ (BL.length * t) * Nat.ofDigits k CL)) +
          k ^ PL.length * Nat.ofDigits k BL
        = dd * Nat.ofDigits k PL + k ^ PL.length * (dd * Xt + Nat.ofDigits k BL) +
            k ^ PL.length * k ^ (BL.length * t) * (dd * Nat.ofDigits k CL) := by ring
      _ = dd * Nat.ofDigits k PL + k ^ PL.length * (Nat.ofDigits k BL * k ^ (BL.length * t)) +
            k ^ PL.length * k ^ (BL.length * t) * (dd * Nat.ofDigits k CL) := by rw [hrep]
      _ = _ := by ring
  · intro t
    show k ^ (PL.length + BL.length * t) ≤ Nat.ofDigits k ((wt t).map Prod.fst)
    rw [hfval t, pow_add]
    have h1 : k ^ PL.length * k ^ (BL.length * t) ≤
        k ^ PL.length * (k ^ (BL.length * t) * Nat.ofDigits k CL) := by
      apply Nat.mul_le_mul_left
      exact Nat.le_mul_of_pos_right _ hCpos
    have h2 : k ^ PL.length * (k ^ (BL.length * t) * Nat.ofDigits k CL) ≤
        k ^ PL.length * (Nat.ofDigits k (List.flatten (List.replicate t BL)) +
          k ^ (BL.length * t) * Nat.ofDigits k CL) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    omega

/-! ### Family lemma -/

/-- `(v1 + 1)^r = 1 + v1 gs (v1 + 1) r`. -/
lemma pow_eq_one_add_gs (v1 : ℕ) : ∀ r, (v1 + 1) ^ r = 1 + v1 * gs (v1 + 1) r := by
  intro r
  induction r with
  | zero => simp [gs]
  | succ r ih => rw [gs, pow_succ, ih]; ring

/-- `{0, 1, 2}` is closed under `T`. -/
lemma iter_small (z : ℕ) (hz : z ≤ 2) : ∀ i, T^[i] z ≤ 2 := by
  intro i
  induction i generalizing z with
  | zero => simpa using hz
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    interval_cases z <;> decide

/-- **Family lemma** (Lemma 5.7): let `b` be odd, and let `b f t = a + 2^(g + h t) β₀` (`h ≥ 1`, `β₀ > 0`) with `f t ≥ 2^(g + h t)` be a family.
If the points `T^J (f t)` reached while the orbit stays above 2 have excursion at most `C`, then `a / b` has at most `Q` odd steps in total, and `3^Q ≤ b`. -/
theorem family_bound (C b : ℕ) (hbodd : b % 2 = 1) (a : ℤ) (β₀ : ℕ) (hβ : 0 < β₀)
    (g h : ℕ) (hh : 1 ≤ h) (f : ℕ → ℕ)
    (hfam : ∀ t, (b : ℤ) * (f t : ℤ) = a + 2 ^ (g + h * t) * (β₀ : ℤ))
    (hlow : ∀ t, 2 ^ (g + h * t) ≤ f t)
    (hB : ∀ t J, (∀ m < J, 2 < T^[m] (f t)) →
      ∀ i, T^[i] (T^[J] (f t)) ≤ C * (T^[J] (f t) + 1)) :
    ∃ Q, 3 ^ Q ≤ b ∧ ∀ t, Drift2.q a b t ≤ Q := by
  have hbz : (b : ℤ) % 2 = 1 := by omega
  have hbpos : (0 : ℤ) < b := by omega
  -- lower bound on the orbit
  have horb : ∀ t m, m ≤ g + h * t → 2 ^ (g + h * t - m) ≤ T^[m] (f t) := by
    intro t m hm
    have h1 := le_two_pow_T_iter m (f t)
    have h2 := hlow t
    have h3 : 2 ^ (g + h * t) = 2 ^ m * 2 ^ (g + h * t - m) := by
      rw [← pow_add]; congr 1; omega
    rw [h3] at h2
    exact Nat.le_of_mul_le_mul_left (le_trans h2 h1) (by positivity)
  -- parity agreement
  have hqa : ∀ t m, m ≤ g + h * t → Drift2.q (f t : ℤ) 1 m = Drift2.q a b m := by
    intro t m hm
    rw [← Drift2.q_mul (b : ℤ) hbz (f t) m, hfam t]
    exact Drift2.q_agree (b : ℤ) hbz a β₀ (g + h * t) m hm
  -- the climb is bounded on every window
  have hdrift : ∀ i j, i ≤ j → 3 ^ (Drift2.q a b j - Drift2.q a b i) ≤ (2 * C) * 2 ^ (j - i) := by
    intro i j hij
    have hEt : j + 2 ≤ g + h * (j + 2) := by nlinarith
    have hgt : ∀ m < i, 2 < T^[m] (f (j + 2)) := by
      intro m hm
      have h1 := horb (j + 2) m (by omega)
      have h4 : 2 ^ 2 ≤ 2 ^ (g + h * (j + 2) - m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hz4 : 4 ≤ T^[i] (f (j + 2)) := by
      have h1 := horb (j + 2) i (by omega)
      have h4 : 2 ^ 2 ≤ 2 ^ (g + h * (j + 2) - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hbd := hB (j + 2) i hgt (j - i)
    have hqz : Drift2.q ((T^[i] (f (j + 2)) : ℕ) : ℤ) 1 (j - i) = Drift2.q a b j - Drift2.q a b i := by
      have h1 := Drift2.q_add (f (j + 2) : ℤ) 1 i (j - i)
      rw [Drift2.num_nat, show i + (j - i) = j by omega, hqa (j + 2) j (by omega),
        hqa (j + 2) i (by omega)] at h1
      omega
    obtain ⟨z, hz⟩ : ∃ z, T^[i] (f (j + 2)) = z := ⟨_, rfl⟩
    rw [hz] at hqz hbd hz4
    have hid := Drift2.identity (z : ℤ) 1 (by norm_num) (j - i)
    rw [Drift2.num_nat, hqz] at hid
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Drift2.q a b j - Drift2.q a b i = Δ := ⟨_, rfl⟩
    rw [hΔ] at hid ⊢
    have hge : 3 ^ Δ * z ≤ 2 ^ (j - i) * T^[j - i] z := by
      have h0 : (0:ℤ) ≤ 1 * (Drift2.S (z:ℤ) 1 (j - i) : ℤ) := by positivity
      have : ((3 ^ Δ * z : ℕ) : ℤ) ≤ ((2 ^ (j - i) * T^[j - i] z : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have h1 : 3 ^ Δ * z ≤ 2 ^ (j - i) * (C * (z + 1)) := le_trans hge (Nat.mul_le_mul_left _ hbd)
    have h2 : 2 ^ (j - i) * (C * (z + 1)) ≤ (2 * C) * 2 ^ (j - i) * z := by
      calc 2 ^ (j - i) * (C * (z + 1)) ≤ 2 ^ (j - i) * (C * (2 * z)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = (2 * C) * 2 ^ (j - i) * z := by ring
    exact Nat.le_of_mul_le_mul_right (le_trans h1 h2) (by omega)
  -- drift theorem: eventually periodic
  obtain ⟨s, t', hst, heq⟩ : ∃ s t', s < t' ∧ Drift2.num a b s = Drift2.num a b t' := by
    by_contra hcon
    exact Drift2.no_bounded_upward_drift a b hbz hbpos (2 * C) (fun i t hit => hdrift i t hit)
      (fun s t hst heq => hcon ⟨s, t, hst, heq⟩)
  obtain ⟨d, rfl⟩ : ∃ d, t' = s + d := ⟨t' - s, by omega⟩
  have hd : 1 ≤ d := by omega
  obtain ⟨γ, hγ⟩ : ∃ γ, Drift2.num a b s = γ := ⟨_, rfl⟩
  have hγd : Drift2.num γ b d = γ := by rw [← hγ, ← Drift2.num_add]; exact heq.symm
  have hper : ∀ m, Drift2.num a b (s + d * m) = γ ∧
      Drift2.q a b (s + d * m) = Drift2.q a b s + m * Drift2.q γ b d := by
    intro m
    induction m with
    | zero => simpa using hγ
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rw [show s + d * (m + 1) = (s + d * m) + d by ring, Drift2.num_add, ih1, hγd,
        Drift2.q_add, ih2, ih1]
      exact ⟨rfl, by ring⟩
  -- the period has no odd step
  have hδ0 : Drift2.q γ b d = 0 := by
    by_contra hne
    have hδ1 : 1 ≤ Drift2.q γ b d := Nat.one_le_iff_ne_zero.mpr hne
    obtain ⟨δ, hδ⟩ : ∃ δ, Drift2.q γ b d = δ := ⟨_, rfl⟩
    rw [hδ] at hper hδ1
    have hhs : s + 1 ≤ h * (s + 1) := by nlinarith
    obtain ⟨L0, hL0⟩ : ∃ L0, g + h * (s + 1) - s = L0 := ⟨_, rfl⟩
    have hL01 : 1 ≤ L0 := by omega
    have hEJ : ∀ r, g + h * (s + 1 + d * r) = (s + d * (h * r)) + L0 := by
      intro r
      have : h * (s + 1 + d * r) = h * (s + 1) + d * (h * r) := by ring
      omega
    obtain ⟨z, hzdef⟩ : ∃ z : ℕ → ℕ, ∀ r, z r = T^[s + d * (h * r)] (f (s + 1 + d * r)) :=
      ⟨_, fun r => rfl⟩
    have hzB : ∀ r i, T^[i] (z r) ≤ C * (z r + 1) := by
      intro r
      rw [hzdef]
      apply hB
      intro m hm
      have h1 := horb (s + 1 + d * r) m (by rw [hEJ]; omega)
      have h4 : 2 ^ 2 ≤ 2 ^ (g + h * (s + 1 + d * r) - m) :=
        Nat.pow_le_pow_right (by norm_num) (by rw [hEJ]; omega)
      omega
    obtain ⟨u, hu⟩ : ∃ u, 3 ^ (h * δ) = u := ⟨_, rfl⟩
    obtain ⟨β₁, hβ₁⟩ : ∃ β₁, 3 ^ Drift2.q a b s * 2 ^ L0 * β₀ = β₁ := ⟨_, rfl⟩
    have hzval : ∀ r, (b : ℤ) * (z r : ℤ) = γ + (β₁ : ℤ) * (u : ℤ) ^ r := by
      intro r
      have h1 := Drift2.num_mul (b : ℤ) hbz (f (s + 1 + d * r)) (s + d * (h * r))
      rw [hfam, hEJ r, pow_add, mul_assoc, Drift2.shadow (b : ℤ) hbz] at h1
      obtain ⟨hp1, hp2⟩ := hper (h * r)
      rw [hp1, hp2] at h1
      rw [hzdef, ← h1, ← hβ₁, ← hu]
      push_cast
      ring
    have hu3 : 3 ≤ u := by
      have : 1 ≤ h * δ := Nat.mul_pos hh hδ1
      rw [← hu]
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (h * δ) := Nat.pow_le_pow_right (by norm_num) this
    have huodd : u % 2 = 1 := by rw [← hu, Nat.pow_mod]; norm_num
    obtain ⟨v1, hv1⟩ : ∃ v1, u ^ 2 = v1 + 1 :=
      ⟨u ^ 2 - 1, by have : 1 ≤ u ^ 2 := Nat.one_le_pow _ _ (by omega); omega⟩
    have hv4 : (v1 + 1) % 4 = 1 := by
      obtain ⟨j, hj⟩ : ∃ j, u = 2 * j + 1 := ⟨u / 2, by omega⟩
      have : (2 * j + 1) ^ 2 = 4 * (j * j + j) + 1 := by ring
      rw [← hv1, hj, this]; omega
    have hv1pos : 8 ≤ v1 := by nlinarith
    have hzeven : ∀ r', b * z (2 * r') = b * z 0 + (β₁ * v1) * gs (v1 + 1) r' := by
      intro r'
      have h1 := hzval (2 * r')
      have h0 := hzval 0
      have hg := pow_eq_one_add_gs v1 r'
      have hv1z : ((u : ℤ) ^ 2) = (v1 : ℤ) + 1 := by exact_mod_cast hv1
      have hgz : ((v1 : ℤ) + 1) ^ r' = 1 + (v1 : ℤ) * (gs (v1 + 1) r' : ℤ) := by exact_mod_cast hg
      have : ((b * z (2 * r') : ℕ) : ℤ) = ((b * z 0 + (β₁ * v1) * gs (v1 + 1) r' : ℕ) : ℤ) := by
        push_cast
        rw [h1, h0, pow_mul, hv1z, hgz]
        ring
      exact_mod_cast this
    have hβ₁pos : 0 < β₁ := by rw [← hβ₁]; positivity
    have hW0 : β₁ * v1 ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    obtain ⟨ρ, W', hW'odd, hWeq⟩ := Nat.exists_eq_two_pow_mul_odd hW0
    have hW'1 : W' % 2 = 1 := Nat.odd_iff.mp hW'odd
    obtain ⟨e', he'⟩ := T_iter_add ρ (z 0)
    obtain ⟨K, -, hKbig⟩ := exists_three_pow_gt (C * 2 ^ ρ)
    have ha : (3 ^ e' * W') % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hW'1]; simp
    obtain ⟨r', -, Q', hQ'⟩ := cover (v1 + 1) hv4 (3 ^ e' * W') (b * (T^[ρ] (z 0) + 1)) ha K 0
    have hzzB := hzB (2 * r')
    have hev := hzeven r'
    rw [hWeq] at hev
    obtain ⟨G, hG⟩ : ∃ G, gs (v1 + 1) r' = G := ⟨_, rfl⟩
    rw [hG] at hev hQ'
    obtain ⟨zz, hzz⟩ : ∃ zz, z (2 * r') = zz := ⟨_, rfl⟩
    rw [hzz] at hev hzzB
    have hge : z 0 ≤ zz := by
      by_contra hlt
      push Not at hlt
      have : b * zz < b * z 0 := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      omega
    have hcop2 : ∀ n, Nat.Coprime (2 ^ n) b := fun n =>
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
    have hsub : b * (zz - z 0) = 2 ^ ρ * (W' * G) := by
      have h1 : b * (zz - z 0) + b * z 0 = b * zz := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hge]
      rw [show 2 ^ ρ * (W' * G) = 2 ^ ρ * W' * G by ring]
      omega
    obtain ⟨M, hM⟩ : 2 ^ ρ ∣ zz - z 0 :=
      (hcop2 ρ).dvd_of_dvd_mul_left ⟨W' * G, hsub⟩
    have hzzeq : zz = z 0 + 2 ^ ρ * M := by omega
    have hbM : b * M = W' * G := by
      rw [hM] at hsub
      have : 2 ^ ρ * (b * M) = 2 ^ ρ * (W' * G) := by rw [← hsub]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    have hTρ : T^[ρ] zz = T^[ρ] (z 0) + 3 ^ e' * M := by rw [hzzeq, he']
    have hdvd2 : 2 ^ K ∣ b * (T^[ρ] zz + 1) := by
      refine ⟨Q', ?_⟩
      rw [hTρ, ← hQ']
      calc b * (T^[ρ] (z 0) + 3 ^ e' * M + 1) = 3 ^ e' * (b * M) + b * (T^[ρ] (z 0) + 1) := by ring
        _ = 3 ^ e' * W' * G + b * (T^[ρ] (z 0) + 1) := by rw [hbM]; ring
    obtain ⟨Q, hQ⟩ := (hcop2 K).dvd_of_dvd_mul_left hdvd2
    have hQ1 : 1 ≤ Q := by
      rcases Nat.eq_zero_or_pos Q with h0 | h0
      · rw [h0] at hQ; simp at hQ
      · exact h0
    have hTρ' : T^[ρ] zz = 2 ^ K * Q - 1 := by omega
    have hTK : T^[K + ρ] zz = 3 ^ K * Q - 1 := by
      rw [Function.iterate_add_apply, hTρ', T_iter_mersenne_mul K Q hQ1 K le_rfl]
      simp
    have hzle := le_two_pow_T_iter ρ zz
    have hz1 : zz + 1 ≤ 2 ^ ρ * (2 ^ K * Q) := by
      have h1 : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
      calc zz + 1 ≤ 2 ^ ρ * T^[ρ] zz + 2 ^ ρ := by omega
        _ = 2 ^ ρ * (T^[ρ] zz + 1) := by ring
        _ = 2 ^ ρ * (2 ^ K * Q) := by rw [hQ]
    have hbd := hzzB (K + ρ)
    rw [hTK] at hbd
    have hb1 : C * (zz + 1) ≤ C * 2 ^ ρ * 2 ^ K * Q := by
      calc C * (zz + 1) ≤ C * (2 ^ ρ * (2 ^ K * Q)) := Nat.mul_le_mul_left _ hz1
        _ = C * 2 ^ ρ * 2 ^ K * Q := by ring
    have hb2 : C * 2 ^ ρ * 2 ^ K * Q < (3 ^ K - 1) * Q :=
      Nat.mul_lt_mul_of_pos_right hKbig (by omega)
    have hb3 : (3 ^ K - 1) * Q = 3 ^ K * Q - Q := by rw [Nat.sub_mul, one_mul]
    omega
  -- the numerator reaches 0
  have hS0 : Drift2.S γ b d = 0 := Drift2.S_eq_zero γ b d hδ0
  have hid := Drift2.identity γ b hbz d
  rw [hγd, hδ0, hS0] at hid
  have hγ0 : γ = 0 := by
    have h2 : (2:ℤ) ≤ 2 ^ d := by
      calc (2:ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero] at hid
    have : ((2:ℤ) ^ d - 1) * γ = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact h0
  have hqle : ∀ t, Drift2.q a b t ≤ Drift2.q a b s := by
    intro t
    by_cases hts : t ≤ s
    · exact Drift2.q_mono a b hts
    · obtain ⟨i, rfl⟩ : ∃ i, t = s + i := ⟨t - s, by omega⟩
      rw [Drift2.q_add, hγ, hγ0, Drift2.q_zero_left]
      omega
  refine ⟨Drift2.q a b s, ?_, hqle⟩
  -- 3^Q ∣ b
  have hid2 := Drift2.identity a b hbz s
  rw [hγ, hγ0, mul_zero] at hid2
  by_cases hq0 : Drift2.q a b s = 0
  · rw [hq0, pow_zero]; omega
  · have h3 := Drift2.S_mod_three a b s (by omega)
    have hcop : Nat.Coprime (3 ^ Drift2.q a b s) (Drift2.S a b s) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3)
    have hdvd : ((3 ^ Drift2.q a b s : ℕ) : ℤ) ∣ (b : ℤ) * (Drift2.S a b s : ℤ) :=
      ⟨-a, by push_cast; linarith⟩
    have h4 := (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right hdvd
    have h5 := Int.le_of_dvd hbpos h4
    exact_mod_cast h5

/-! ### Key lemma (KEY) -/

/-- **Key lemma** (Lemma 5.8): if every element of the down-set of `x` has excursion at most `C`, then for `y ≺ x` with `|y| ≥ |x| + |τ| + 1`, the number `o`
of odd steps among the first `e (|y| - |τ| - 1)` steps of `y` satisfies `3^o < k^|τ|` (`k = 2^e`). -/
theorem key {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    3 ^ Drift2.q (y : ℤ) 1 (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1))) <
      (2 ^ e) ^ Fintype.card τ := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  obtain ⟨f, l, p, P, Bv, Cv, hp1, hpc, hl, hCv, hacc, hf1, hval, hlow⟩ :=
    pump_top_val hk N ((hN y x).mpr hy) hlen
  have hfR : ∀ t, R (f t) x := fun t => (hN (f t) x).mp (hacc t)
  have hpow : ∀ n, (2 ^ e) ^ n = 2 ^ (e * n) := fun n => by rw [← pow_mul]
  have hep : 1 ≤ e * p := Nat.mul_pos he hp1
  have hkp : 2 ≤ (2 ^ e) ^ p := by
    rw [hpow]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (e * p) := Nat.pow_le_pow_right (by norm_num) hep
  obtain ⟨bN, hbN⟩ : ∃ bN, (2 ^ e) ^ p - 1 = bN := ⟨_, rfl⟩
  rw [hbN] at hval
  have hbN1 : bN + 1 = (2 ^ e) ^ p := by omega
  have hbodd : bN % 2 = 1 := by
    have : (2 ^ e) ^ p % 2 = 0 := by
      rw [hpow]
      obtain ⟨j, hj⟩ : ∃ j, e * p = j + 1 := ⟨e * p - 1, by omega⟩
      rw [hj, pow_succ]; simp
    omega
  have hbz : (bN : ℤ) % 2 = 1 := by omega
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, Bv + bN * Cv = β₀ := ⟨_, rfl⟩
  rw [hβ₀] at hval
  have hβ : 0 < β₀ := by
    rw [← hβ₀]
    have : 1 ≤ bN := by omega
    have : 1 ≤ bN * Cv := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  set a : ℤ := (bN : ℤ) * P - 2 ^ (e * l) * Bv with ha
  have hfam : ∀ t, (bN : ℤ) * (f t : ℤ) = a + 2 ^ (e * l + e * p * t) * (β₀ : ℤ) := by
    intro t
    have h1 := hval t
    rw [hpow, hpow] at h1
    have h2 : ((bN * f t + 2 ^ (e * l) * Bv : ℕ) : ℤ) =
        ((bN * P + 2 ^ (e * (l + p * t)) * β₀ : ℕ) : ℤ) := by rw [h1]
    push_cast at h2
    rw [ha, show e * l + e * p * t = e * (l + p * t) by ring]
    linarith
  have hlow' : ∀ t, 2 ^ (e * l + e * p * t) ≤ f t := by
    intro t
    have := hlow t
    rwa [hpow, show e * (l + p * t) = e * l + e * p * t by ring] at this
  have hB : ∀ t J, (∀ m < J, 2 < T^[m] (f t)) →
      ∀ i, T^[i] (T^[J] (f t)) ≤ C * (T^[J] (f t) + 1) := by
    intro t J hJ
    apply hx
    rcases Nat.eq_zero_or_pos J with h0 | hpos
    · subst h0; exact hfR t
    · exact htrans _ _ _ (rel_iter_chain htrans hdesc (f t) J hJ J hpos le_rfl) (hfR t)
  obtain ⟨Q, hQ3, hQle⟩ := family_bound C bN hbodd a β₀ hβ (e * l) (e * p) hep f hfam hlow' hB
  have hqy : ∀ m, m ≤ e * l + e * p * 1 → Drift2.q (f 1 : ℤ) 1 m = Drift2.q a bN m := by
    intro m hm
    rw [← Drift2.q_mul (bN : ℤ) hbz (f 1) m, hfam 1]
    exact Drift2.q_agree _ hbz _ _ _ _ hm
  rw [hf1] at hqy
  have hm : e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)) ≤ e * l + e * p * 1 := by
    have h1 : (Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1) ≤ l := by omega
    have h2 := Nat.mul_le_mul_left e h1
    omega
  rw [hqy _ hm]
  calc 3 ^ Drift2.q a bN (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)))
      ≤ 3 ^ Q := Nat.pow_le_pow_right (by norm_num) (hQle _)
    _ ≤ bN := hQ3
    _ < (2 ^ e) ^ p := by omega
    _ ≤ (2 ^ e) ^ Fintype.card τ := Nat.pow_le_pow_right (by omega) hpc

/-- Bound on the orbits of long elements: by the conclusion of KEY, the orbit of `y` is bounded by `k^|τ| (y + 1) + K_M`, where `K_M` is the maximum over the orbits of the numbers up to `M_N`. -/
theorem long_orbit {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    ∀ m, T^[m] y ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) + KM := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hkey := key he hN htrans hdesc C x hx y hy hlen
  obtain ⟨L0, hL0⟩ : ∃ L0, e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)) = L0 :=
    ⟨_, rfl⟩
  rw [hL0] at hkey
  obtain ⟨Q, hQ⟩ : ∃ Q, Drift2.q (y : ℤ) 1 L0 = Q := ⟨_, rfl⟩
  rw [hQ] at hkey
  have hm_le : ∀ m, m ≤ L0 → 2 ^ m * T^[m] y ≤ 3 ^ Q * (y + 2 ^ m) := by
    intro m hm
    have hid := Drift2.identity (y : ℤ) 1 (by norm_num) m
    rw [Drift2.num_nat] at hid
    have hS := Drift2.S_le (y : ℤ) 1 m
    have h3 : 3 ^ Drift2.q (y : ℤ) 1 m ≤ 3 ^ Q := by
      rw [← hQ]; exact Nat.pow_le_pow_right (by norm_num) (Drift2.q_mono _ _ hm)
    have heq : 2 ^ m * T^[m] y = 3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m := by
      have : ((2 ^ m * T^[m] y : ℕ) : ℤ) =
          ((3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    rw [heq]
    calc 3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m
        ≤ 3 ^ Drift2.q (y : ℤ) 1 m * y + 3 ^ Drift2.q (y : ℤ) 1 m * 2 ^ m := by omega
      _ = 3 ^ Drift2.q (y : ℤ) 1 m * (y + 2 ^ m) := by ring
      _ ≤ 3 ^ Q * (y + 2 ^ m) := Nat.mul_le_mul_right _ h3
  intro m
  by_cases hm : m ≤ L0
  · have h1 := hm_le m hm
    have h2 : y + 2 ^ m ≤ 2 ^ m * (y + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      nlinarith
    have h3 : 2 ^ m * T^[m] y ≤ 2 ^ m * (3 ^ Q * (y + 1)) := by
      calc 2 ^ m * T^[m] y ≤ 3 ^ Q * (y + 2 ^ m) := h1
        _ ≤ 3 ^ Q * (2 ^ m * (y + 1)) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ m * (3 ^ Q * (y + 1)) := by ring
    have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
    have h5 : 3 ^ Q * (y + 1) ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) :=
      Nat.mul_le_mul_right _ hkey.le
    omega
  · have h1 := hm_le L0 le_rfl
    have hy_lt : y < 2 ^ L0 * (2 ^ e) ^ (Fintype.card τ + 1) := by
      have h := Nat.lt_base_pow_length_digits (b := 2 ^ e) (m := y) (by omega)
      have : (2 ^ e) ^ (Nat.digits (2 ^ e) y).length = 2 ^ L0 * (2 ^ e) ^ (Fintype.card τ + 1) := by
        rw [← hL0, pow_mul, ← pow_add]; congr 1; omega
      omega
    have h2 : 3 ^ Q * (y + 2 ^ L0) < 2 ^ L0 * (3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) := by
      have : y + 2 ^ L0 < 2 ^ L0 * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) := by
        rw [mul_add, mul_one]; omega
      calc 3 ^ Q * (y + 2 ^ L0) < 3 ^ Q * (2 ^ L0 * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) :=
            Nat.mul_lt_mul_of_pos_left this (by positivity)
        _ = 2 ^ L0 * (3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) := by ring
    have h3 : T^[L0] y < 3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
    have h4 : 3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) ≤
        (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) :=
      Nat.mul_le_mul_right _ hkey.le
    have := hKM (T^[L0] y) (by omega) (m - L0)
    rw [← Function.iterate_add_apply, show m - L0 + L0 = m by omega] at this
    omega

/-! ### Boundedness of orbits (from well-foundedness) -/

lemma orbit_hits {R : ℕ → ℕ → Prop} (hwf : WellFounded R) (hdesc : ∀ n, 2 < n → R (T n) n) :
    ∀ z, ∃ j, T^[j] z ≤ 2 := by
  intro z
  refine WellFounded.induction hwf (C := fun z => ∃ j, T^[j] z ≤ 2) z ?_
  intro z ih
  by_cases hz : z ≤ 2
  · exact ⟨0, hz⟩
  · obtain ⟨j, hj⟩ := ih (T z) (hdesc z (by omega))
    exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

lemma orbit_bdd {R : ℕ → ℕ → Prop} (hwf : WellFounded R) (hdesc : ∀ n, 2 < n → R (T n) n) :
    ∀ z, ∃ B, ∀ m, T^[m] z ≤ B := by
  intro z
  obtain ⟨j, hj⟩ := orbit_hits hwf hdesc z
  refine ⟨(Finset.range (j + 1)).sup (fun i => T^[i] z) + 2, fun m => ?_⟩
  by_cases hm : m ≤ j
  · have : T^[m] z ≤ (Finset.range (j + 1)).sup (fun i => T^[i] z) :=
      Finset.le_sup (f := fun i => T^[i] z) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    omega
  · have := iter_small _ hj (m - j)
    rw [← Function.iterate_add_apply, show m - j + j = m by omega] at this
    omega

lemma orbit_bdd_upto {R : ℕ → ℕ → Prop} (hwf : WellFounded R)
    (hdesc : ∀ n, 2 < n → R (T n) n) : ∀ M, ∃ K, ∀ z, z ≤ M → ∀ m, T^[m] z ≤ K := by
  intro M
  induction M with
  | zero =>
    obtain ⟨B, hB⟩ := orbit_bdd hwf hdesc 0
    exact ⟨B, fun z hz m => by obtain rfl : z = 0 := by omega
                               exact hB m⟩
  | succ M ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨B, hB⟩ := orbit_bdd hwf hdesc (M + 1)
    refine ⟨max K B, fun z hz m => ?_⟩
    rcases Nat.lt_or_ge z (M + 1) with h | h
    · exact le_trans (hK z (by omega) m) (le_max_left _ _)
    · obtain rfl : z = M + 1 := by omega
      exact le_trans (hB m) (le_max_right _ _)

/-! ### Uniform excursion bound (EXC) -/

/-- **EXC** (Lemma 5.11): if every element of the down-set of `x` has excursion at most `C* = 2 k^(2|τ|+2) + K_M`, then so does `x`. -/
theorem exc_step {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (x : ℕ)
    (hx : ∀ z, R z x → ∀ i,
      T^[i] z ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (z + 1)) :
    ∀ i, T^[i] x ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1) := by
  classical
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hc : 1 ≤ Fintype.card τ := Fintype.card_pos_iff.mpr ⟨N.start⟩
  have hshort : ∀ j, (Nat.digits (2 ^ e) (T^[j] x)).length ≤
      (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 →
      T^[j] x < (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) := by
    intro j hj
    exact lt_of_len_le hk (by omega)
  have hkx : 2 ^ e * x + 1 ≤ 2 ^ e * (x + 1) := by nlinarith
  have hkpow : (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) ≤
      (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by
    have h2 : (2 ^ e) ^ (Fintype.card τ + 1) * 2 ^ e ≤ (2 ^ e) ^ (2 * Fintype.card τ + 2) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1)
        ≤ (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * (x + 1)) := Nat.mul_le_mul_left _ hkx
      _ = ((2 ^ e) ^ (Fintype.card τ + 1) * 2 ^ e) * (x + 1) := by ring
      _ ≤ (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := Nat.mul_le_mul_right _ h2
  have hKMx : KM ≤ KM * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
  intro i
  by_cases hex : ∃ j, j ≤ i ∧
      (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 < (Nat.digits (2 ^ e) (T^[j] x)).length
  · obtain ⟨hj0i, hj0long⟩ := Nat.find_spec hex
    obtain ⟨j0, hj0⟩ : ∃ j0, Nat.find hex = j0 := ⟨_, rfl⟩
    rw [hj0] at hj0i hj0long
    have hmin : ∀ j < j0, (Nat.digits (2 ^ e) (T^[j] x)).length ≤
        (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 := by
      intro j hj
      have := Nat.find_min hex (hj0 ▸ hj)
      push Not at this
      exact this (by omega)
    have hj0pos : 1 ≤ j0 := by
      by_contra h
      have h0 : j0 = 0 := by omega
      rw [h0, Function.iterate_zero_apply] at hj0long
      omega
    have hlong3 : 3 ≤ (Nat.digits (2 ^ e) (T^[j0] x)).length := by omega
    have hgt : ∀ j < j0, 2 < T^[j] x := by
      intro j hj
      by_contra hle
      push Not at hle
      have hsm := iter_small (T^[j] x) hle (j0 - j)
      rw [← Function.iterate_add_apply, show j0 - j + j = j0 by omega] at hsm
      have hne : T^[j0] x ≠ 0 := by
        intro h0; rw [h0] at hlong3; simp at hlong3
      have h1 := Nat.base_pow_length_digits_le (2 ^ e) (T^[j0] x) (by omega) hne
      have h2 : (2 ^ e) ^ 3 ≤ (2 ^ e) ^ (Nat.digits (2 ^ e) (T^[j0] x)).length :=
        Nat.pow_le_pow_right (by omega) hlong3
      have h3 : (2 ^ e) ^ 3 = 2 ^ e * (2 ^ e * 2 ^ e) := by ring
      have h4 : 4 ≤ 2 ^ e * 2 ^ e := by nlinarith
      have h5 : 2 ^ e * (2 ^ e * 2 ^ e) ≤ 2 ^ e * T^[j0] x := by omega
      have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
      omega
    have hrel : R (T^[j0] x) x := rel_iter_chain htrans hdesc x j0 hgt j0 hj0pos le_rfl
    have hprev := hshort (j0 - 1) (hmin (j0 - 1) (by omega))
    have hstep : T^[j0] x ≤ 2 * T^[j0 - 1] x := by
      have : T^[j0] x = T (T^[j0 - 1] x) := by
        rw [← Function.iterate_succ_apply' T (j0 - 1) x]; congr 1; omega
      rw [this]; unfold T; split_ifs <;> omega
    have hlo := long_orbit he hN htrans hdesc _ x hx KM hKM (T^[j0] x) hrel (by omega) (i - j0)
    rw [← Function.iterate_add_apply, show i - j0 + j0 = i by omega] at hlo
    have hy1 : T^[j0] x + 1 ≤ 2 * ((2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1)) := by omega
    have hfin : (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1) ≤
        2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by
      calc (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1)
          ≤ (2 ^ e) ^ Fintype.card τ * (2 * ((2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1))) :=
            Nat.mul_le_mul_left _ hy1
        _ = 2 * ((2 ^ e) ^ (2 * Fintype.card τ + 1) * (2 ^ e * x + 1)) := by ring
        _ ≤ 2 * ((2 ^ e) ^ (2 * Fintype.card τ + 1) * (2 ^ e * (x + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkx)
        _ = 2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by ring
    calc T^[i] x ≤ (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1) + KM := hlo
      _ ≤ 2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) + KM * (x + 1) := by omega
      _ = (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1) := by ring
  · push Not at hex
    have h1 := hshort i (by have := hex i le_rfl; omega)
    have h2 : (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) ≤
        (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

end AutoWF2e
end Collatz.Buchi

open Collatz.Buchi in
/-- **Theorem 5.1 (base `k = 2^e`)**: for `k = 2^e` (`e ≥ 1`), there is no transitive well-founded relation `R`, automatic in base `k`,
such that `R (T n) n` for all `n > 2`. -/
theorem autoWF_pow2 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n := by
  intro hdesc
  obtain ⟨KM, hKM⟩ := AutoWF2e.orbit_bdd_upto hwf hdesc
    ((2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1))
  have hall : ∀ x, ∀ i,
      T^[i] x ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1) := by
    intro x
    refine WellFounded.induction hwf
      (C := fun x => ∀ i, T^[i] x ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1)) x ?_
    intro x ih
    exact AutoWF2e.exc_step he hN htrans hdesc KM hKM x ih
  generalize hCs : 2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM = Cs at hall
  obtain ⟨a, -, hbig⟩ := exists_three_pow_gt Cs
  have h := hall (2 ^ a - 1) a
  rw [T_iter_mersenne a a le_rfl] at h
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  rw [Nat.sub_self, pow_zero, mul_one, Nat.sub_add_cancel h1] at h
  omega

open Collatz.Buchi in
/-- Corollary: if `k` is an odd number at least 3, or `k = 2^e` (`e ≥ 1`), there is no transitive well-founded relation `R`, automatic in base `k`,
such that `R (T n) n` for all `n > 2` (the combination of `autoWF_odd` and `autoWF_pow2`). -/
theorem autoWF_odd_or_pow2 {τ : Type*} [Fintype τ] {k : ℕ}
    (hk : (3 ≤ k ∧ k % 2 = 1) ∨ ∃ e, 1 ≤ e ∧ k = 2 ^ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n := by
  rcases hk with ⟨h3, hodd⟩ | ⟨e, he, rfl⟩
  · exact autoWF_odd h3 hodd hN htrans hwf
  · exact autoWF_pow2 he hN htrans hwf

#print axioms autoWF_pow2
#print axioms autoWF_odd_or_pow2
