/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_A1c`: `LexMax.aff_lb1` (the first part of `LexMax.aff_lb*` in the written proof, Myhill–Nerode).
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UA1c`.

Proof outline (classes `r` (side of `y`) and `s` (side of `x`), $\theta = \alpha_s/\alpha_r$, prefixes $(r, s + 2^m j)$ of length $L = m + t$, $j < 2^t$):
* When the remainder is $(y, x)$, the relation is $y - \theta x < \vartheta_j$ (equality decided by $\tau$), with
  $\vartheta_j = (\alpha_s(s + 2^m j) - \alpha_r r + \beta_s - \beta_r)/(\alpha_r 2^L)$ (`affRel_lift`).
  $\vartheta_{j'} - \vartheta_j = \theta(j' - j)/2^t$ (`thr_sub`).
* If $\vartheta_j < y - \theta x < \vartheta_{j'}$ ($y, x \ge 1$), the two prefixes are separated (`dist_between`; on positive pairs `R` is `AffRel`).
  The number of pairwise separated prefixes is at most the number of states (`count_le`, `distinguish_card` of `U_A1a`).
* Irrational: by `dense_lin`, $2^{N+1}$ prefixes are pairwise separated. Contradiction (`irr_absurd`).
* Rational $\theta = q$: $y - \theta x$ takes every integer value (`hit_rat`, `rat_hit` of `U_A1b`). If $\theta > N + 2$, then with $t = 2(N+1)$,
  $d = \lfloor 2^t/\theta\rfloor + 1$, the $\vartheta$ of the $N + 1$ prefixes $j = kd$ ($k \le N$) are more than 1 apart, so an integer lies between any two of
  them. This contradicts $N$ states (`rat_bound`). Hence $\theta \le N + 2$.
-/
import CollatzProof.Buchi.R3.LexMax.U_A1a
import CollatzProof.Buchi.R3.LexMax.U_A1b
import CollatzProof.Buchi.R3.LexMax.AffPos

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

namespace UA1c

/-- The threshold $\vartheta_j$ of the prefix `(r, s + 2^m j)` (of length `L`). -/
noncomputable def thr (α β : ℕ → ℝ) (r s m L j : ℕ) : ℝ :=
  (α s * ((s : ℝ) + 2 ^ m * (j : ℝ)) - α r * r + β s - β r) / (α r * 2 ^ L)

/-- Transferring comparisons: if `u - v = (a - b)/A` and `A > 0`, then `a < b ↔ u < v` and `a = b ↔ u = v`. -/
theorem cmp_of_div {a b u v A : ℝ} (hA : 0 < A) (h : u - v = (a - b) / A) :
    (a < b ↔ u < v) ∧ (a = b ↔ u = v) := by
  have h' : a - b = (u - v) * A := by rw [h]; field_simp
  refine ⟨⟨fun hab => ?_, fun huv => ?_⟩, ⟨fun hab => ?_, fun huv => ?_⟩⟩
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) hA.le]
  · nlinarith [mul_pos (sub_pos.2 huv) hA]
  · have h0 : (u - v) * A = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h0 | h0
    · linarith
    · linarith
  · rw [huv, sub_self, zero_mul] at h'
    linarith

/-- The relation on lifted pairs is the comparison of the remaining $y - \theta x$ with a threshold. -/
theorem affRel_lift (m t : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ) (r s : ℕ) (hr : r < 2 ^ m) (hs : s < 2 ^ m)
    (hαr : 0 < α r) (j y x : ℕ) :
    AffRel m α β τ (r + 2 ^ (m + t) * y) (s + 2 ^ m * j + 2 ^ (m + t) * x) ↔
      ((y : ℝ) - α s / α r * x < thr α β r s m (m + t) j ∨
        ((y : ℝ) - α s / α r * x = thr α β r s m (m + t) j ∧ τ r < τ s)) := by
  have hmod1 : (r + 2 ^ (m + t) * y) % 2 ^ m = r := by
    rw [show r + 2 ^ (m + t) * y = r + 2 ^ m * (2 ^ t * y) by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hmod2 : (s + 2 ^ m * j + 2 ^ (m + t) * x) % 2 ^ m = s := by
    rw [show s + 2 ^ m * j + 2 ^ (m + t) * x = s + 2 ^ m * (j + 2 ^ t * x) by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  unfold AffRel
  rw [hmod1, hmod2]
  have hA : 0 < α r * 2 ^ (m + t) := by positivity
  have key : ((y : ℝ) - α s / α r * x) - thr α β r s m (m + t) j =
      ((α r * ((r + 2 ^ (m + t) * y : ℕ) : ℝ) + β r) -
        (α s * ((s + 2 ^ m * j + 2 ^ (m + t) * x : ℕ) : ℝ) + β s)) / (α r * 2 ^ (m + t)) := by
    unfold thr
    push_cast
    field_simp
    ring
  obtain ⟨hlt, heq⟩ := cmp_of_div hA key
  rw [hlt, heq]

/-- $\vartheta_{j'} - \vartheta_j = \theta(j' - j)/2^t$. -/
theorem thr_sub (α β : ℕ → ℝ) (r s m t : ℕ) (hαr : 0 < α r) (j1 j2 : ℕ) :
    thr α β r s m (m + t) j2 - thr α β r s m (m + t) j1 =
      α s / α r * ((j2 : ℝ) - j1) / 2 ^ t := by
  unfold thr
  rw [pow_add]
  have : α r ≠ 0 := hαr.ne'
  field_simp
  ring

/-- If a value between the thresholds of two prefixes is attained by a positive remainder $(y, x)$, the two prefixes are separated. -/
theorem dist_between (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ) (R : ℕ → ℕ → Prop)
    (hR : ∀ y x, 1 ≤ y → 1 ≤ x → (R y x ↔ AffRel m α β τ y x)) (r s : ℕ) (hr : r < 2 ^ m)
    (hs : s < 2 ^ m) (hαr : 0 < α r) (t j1 j2 y x : ℕ) (hy : 1 ≤ y) (hx : 1 ≤ x)
    (h1 : thr α β r s m (m + t) j1 < (y : ℝ) - α s / α r * x)
    (h2 : (y : ℝ) - α s / α r * x < thr α β r s m (m + t) j2) :
    ¬ (R (r + 2 ^ (m + t) * y) (s + 2 ^ m * j1 + 2 ^ (m + t) * x) ↔
        R (r + 2 ^ (m + t) * y) (s + 2 ^ m * j2 + 2 ^ (m + t) * x)) := by
  have hp : 0 < 2 ^ (m + t) := Nat.two_pow_pos _
  have hY : 1 ≤ r + 2 ^ (m + t) * y := by
    have := Nat.mul_pos hp hy
    omega
  have hX1 : 1 ≤ s + 2 ^ m * j1 + 2 ^ (m + t) * x := by
    have := Nat.mul_pos hp hx
    omega
  have hX2 : 1 ≤ s + 2 ^ m * j2 + 2 ^ (m + t) * x := by
    have := Nat.mul_pos hp hx
    omega
  rw [hR _ _ hY hX1, hR _ _ hY hX2, affRel_lift m t α β τ r s hr hs hαr,
    affRel_lift m t α β τ r s hr hs hαr]
  intro hiff
  rcases hiff.2 (Or.inl h2) with h | ⟨h, _⟩
  · linarith
  · linarith

/-- For a family of prefixes `j = f k` (`k < n`, strictly increasing, `f k < 2^t`), if for every pair `k₁ < k₂`, adjacent or not,
a value between the thresholds is attained by a positive remainder, then `n` is at most the number of states. -/
theorem count_le {σ : Type*} [Fintype σ] (M : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop)
    (hM : RelRecognizedBy 2 R M) (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ)
    (hR : ∀ y x, 1 ≤ y → 1 ≤ x → (R y x ↔ AffRel m α β τ y x)) (r s : ℕ) (hr : r < 2 ^ m)
    (hs : s < 2 ^ m) (hαr : 0 < α r) (t n : ℕ) (f : ℕ → ℕ) (hf : ∀ k, k < n → f k < 2 ^ t)
    (hmono : ∀ k1 k2, k1 < k2 → k2 < n → f k1 < f k2)
    (hsep : ∀ k1 k2, k1 < k2 → k2 < n → ∃ y x : ℕ, 1 ≤ y ∧ 1 ≤ x ∧
      thr α β r s m (m + t) (f k1) < (y : ℝ) - α s / α r * x ∧
        (y : ℝ) - α s / α r * x < thr α β r s m (m + t) (f k2)) :
    n ≤ Fintype.card σ := by
  classical
  set P : Finset (ℕ × ℕ) := (Finset.range n).image (fun k => (r, s + 2 ^ m * f k)) with hPdef
  have hinj : Set.InjOn (fun k => (r, s + 2 ^ m * f k)) (Finset.range n : Set ℕ) := by
    intro k1 hk1 k2 hk2 heq
    simp only [Finset.coe_range, Set.mem_Iio] at hk1 hk2
    simp only [Prod.mk.injEq, true_and] at heq
    have hpow : 0 < 2 ^ m := Nat.two_pow_pos m
    have hfeq : f k1 = f k2 := by
      have := Nat.eq_of_mul_eq_mul_left hpow (Nat.add_left_cancel heq)
      exact this
    rcases lt_trichotomy k1 k2 with h | h | h
    · exact absurd hfeq (ne_of_lt (hmono k1 k2 h hk2))
    · exact h
    · exact absurd hfeq.symm (ne_of_lt (hmono k2 k1 h hk1))
  have hcard : P.card = n := by
    rw [hPdef, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← hcard]
  apply distinguish_card M R hM (m + t) P
  · intro p hp
    rw [hPdef, Finset.mem_image] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    rw [Finset.mem_range] at hk
    have hfk := hf k hk
    have hm : 2 ^ m ≤ 2 ^ (m + t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ m * (f k + 1) ≤ 2 ^ m * 2 ^ t := Nat.mul_le_mul_left _ hfk
    rw [← pow_add] at h2
    constructor
    · exact lt_of_lt_of_le hr hm
    · show s + 2 ^ m * f k < 2 ^ (m + t)
      nlinarith
  · intro p hp q hq hpq
    rw [hPdef, Finset.mem_image] at hp hq
    obtain ⟨k1, hk1, rfl⟩ := hp
    obtain ⟨k2, hk2, rfl⟩ := hq
    rw [Finset.mem_range] at hk1 hk2
    have hne : k1 ≠ k2 := by
      rintro rfl
      exact hpq rfl
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨y, x, hy, hx, h1, h2⟩ := hsep k1 k2 h hk2
      exact ⟨y, x, Or.inl (by omega),
        dist_between m α β τ R hR r s hr hs hαr t (f k1) (f k2) y x hy hx h1 h2⟩
    · obtain ⟨y, x, hy, hx, h1, h2⟩ := hsep k2 k1 h hk1
      exact ⟨y, x, Or.inl (by omega), fun hiff =>
        dist_between m α β τ R hR r s hr hs hαr t (f k2) (f k1) y x hy hx h1 h2 hiff.symm⟩

/-- For an irrational ratio, a contradiction ($2^{N+1}$ prefixes are pairwise separated). -/
theorem irr_absurd {σ : Type*} [Fintype σ] (M : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop)
    (hM : RelRecognizedBy 2 R M) (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ)
    (hR : ∀ y x, 1 ≤ y → 1 ≤ x → (R y x ↔ AffRel m α β τ y x)) (r s : ℕ) (hr : r < 2 ^ m)
    (hs : s < 2 ^ m) (hαr : 0 < α r) (hαs : 0 < α s) (hirr : Irrational (α s / α r)) : False := by
  have hθ : 0 < α s / α r := div_pos hαs hαr
  set N := Fintype.card σ
  have hle := count_le M R hM m α β τ hR r s hr hs hαr (N + 1) (2 ^ (N + 1)) (fun k => k)
    (fun k hk => hk) (fun k1 k2 h _ => h) (by
      intro k1 k2 h _
      have hlt : thr α β r s m (m + (N + 1)) k1 < thr α β r s m (m + (N + 1)) k2 := by
        have hd := thr_sub α β r s m (N + 1) hαr k1 k2
        have hk : (0 : ℝ) < (k2 : ℝ) - k1 := by
          have : (k1 : ℝ) < k2 := by exact_mod_cast h
          linarith
        have : 0 < α s / α r * ((k2 : ℝ) - k1) / 2 ^ (N + 1) := by positivity
        linarith
      obtain ⟨y, x, ⟨hy, hx⟩, h1, h2⟩ := dense_lin (α s / α r) hθ hirr _ _ hlt
      exact ⟨y, x, hy, hx, h1, h2⟩)
  have : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
  omega

/-- For a rational ratio, $y - \theta x$ ($y, x \ge 1$) takes every integer value (`rat_hit` of `U_A1b`). -/
theorem hit_rat (θ : ℝ) (q : ℚ) (hq : θ = (q : ℝ)) (hθ : 0 < θ) (z : ℤ) :
    ∃ y x : ℕ, 1 ≤ y ∧ 1 ≤ x ∧ (y : ℝ) - θ * x = z := by
  have hqpos : (0 : ℚ) < q := by
    have : (0 : ℝ) < (q : ℝ) := hq ▸ hθ
    exact_mod_cast this
  have hnum : 0 < q.num := Rat.num_pos.2 hqpos
  have hden : 0 < q.den := q.den_pos
  have hP : 1 ≤ q.num.natAbs := Int.natAbs_pos.2 hnum.ne'
  obtain ⟨y, x, ⟨hy, hx⟩, he⟩ :=
    rat_hit q.num.natAbs q.den hP (by omega) q.reduced ((q.den : ℤ) * z)
  refine ⟨y, x, hy, hx, ?_⟩
  have hPZ : ((q.num.natAbs : ℕ) : ℤ) = q.num := Int.natAbs_of_nonneg hnum.le
  rw [hPZ] at he
  have he' : (q.den : ℝ) * y - (q.num : ℝ) * x = (q.den : ℝ) * z := by exact_mod_cast he
  have hd : (q.den : ℝ) ≠ 0 := by positivity
  have e : (y : ℝ) - (q.num : ℝ) / (q.den : ℝ) * x = ((q.den : ℝ) * y - (q.num : ℝ) * x) / q.den := by
    field_simp
  rw [hq, Rat.cast_def, e, he']
  field_simp

/-- For a rational ratio, $\theta \le N + 2$. -/
theorem rat_bound {σ : Type*} [Fintype σ] (M : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop)
    (hM : RelRecognizedBy 2 R M) (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ)
    (hR : ∀ y x, 1 ≤ y → 1 ≤ x → (R y x ↔ AffRel m α β τ y x)) (r s : ℕ) (hr : r < 2 ^ m)
    (hs : s < 2 ^ m) (hαr : 0 < α r) (hαs : 0 < α s) (q : ℚ) (hq : α s / α r = (q : ℝ)) :
    α s / α r ≤ (Fintype.card σ : ℝ) + 2 := by
  set θ := α s / α r with hθdef
  have hθ : 0 < θ := div_pos hαs hαr
  set N := Fintype.card σ
  by_contra hcon
  push Not at hcon
  -- Window length `t = 2(N+1)`, step `d = ⌊2^t/θ⌋ + 1`
  set t := 2 * (N + 1) with ht
  set K : ℝ := (2 : ℝ) ^ t with hK
  have hKpos : 0 < K := by positivity
  have hKbig : ((N : ℝ) + 1) ^ 2 ≤ K := by
    have h1 : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
    have h2 : ((N : ℝ) + 1) ≤ (2 : ℝ) ^ (N + 1) := by exact_mod_cast h1.le
    have h3 : K = ((2 : ℝ) ^ (N + 1)) ^ 2 := by rw [hK, ht, ← pow_mul]; ring_nf
    rw [h3]
    have : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    nlinarith
  set d : ℕ := ⌊K / θ⌋₊ + 1 with hd
  have hd_gt : K / θ < (d : ℝ) := by
    rw [hd]; push_cast; exact Nat.lt_floor_add_one _
  have hd_le : (d : ℝ) ≤ K / θ + 1 := by
    rw [hd]; push_cast
    have := Nat.floor_le (div_pos hKpos hθ).le
    linarith
  have hd_pos : 1 ≤ d := by rw [hd]; omega
  have hθd : K < θ * d := by
    have := (div_lt_iff₀ hθ).1 hd_gt
    linarith
  have hNd : (N : ℝ) * d < K := by
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have h1 : (N : ℝ) * d ≤ N * (K / θ + 1) := mul_le_mul_of_nonneg_left hd_le hN0
    have h2 : (N : ℝ) * (K / θ + 1) < K := by
      have e : (N : ℝ) * (K / θ + 1) = (N * K + N * θ) / θ := by field_simp
      rw [e, div_lt_iff₀ hθ]
      have hKN : (N : ℝ) < K := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right hcon (sub_pos.2 hKN)]
    linarith
  have hNd' : N * d < 2 ^ t := by
    have : ((N * d : ℕ) : ℝ) < ((2 ^ t : ℕ) : ℝ) := by push_cast; rw [← hK]; exact hNd
    exact_mod_cast this
  have hle := count_le M R hM m α β τ hR r s hr hs hαr t (N + 1) (fun k => k * d)
    (fun k hk => lt_of_le_of_lt (Nat.mul_le_mul_right d (by omega)) hNd')
    (fun k1 k2 h _ => Nat.mul_lt_mul_of_pos_right h (by omega)) (by
      intro k1 k2 h _
      have hgap : 1 < thr α β r s m (m + t) (k2 * d) - thr α β r s m (m + t) (k1 * d) := by
        rw [thr_sub α β r s m t hαr]
        push_cast
        have hk : (1 : ℝ) ≤ (k2 : ℝ) - k1 := by
          have : ((k1 + 1 : ℕ) : ℝ) ≤ k2 := by exact_mod_cast h
          push_cast at this
          linarith
        have hdnn : (0 : ℝ) ≤ θ * d := by positivity
        rw [show α s / α r * ((k2 : ℝ) * d - k1 * d) / 2 ^ t = θ * d * ((k2 : ℝ) - k1) / K by
          rw [hθdef, hK]; ring]
        rw [lt_div_iff₀ hKpos]
        nlinarith [mul_le_mul_of_nonneg_left hk hdnn]
      set a := thr α β r s m (m + t) (k1 * d)
      obtain ⟨y, x, hy, hx, hyx⟩ := hit_rat θ q hq hθ (⌊a⌋ + 1)
      refine ⟨y, x, hy, hx, ?_, ?_⟩
      · rw [hyx]; push_cast; exact Int.lt_floor_add_one a
      · rw [hyx]; push_cast
        have := Int.floor_le a
        linarith)
  omega

end UA1c

open UA1c in
theorem aff_lb1_pos : aff_lb1_pos_stmt.{0} := by
  intro m α β τ hα σ _ M R hM hR r s hr hs
  have hαr := hα r hr
  have hαs := hα s hs
  have hθ : 0 < α s / α r := div_pos hαs hαr
  have hrat : ∃ q : ℚ, α s / α r = (q : ℝ) := by
    by_contra hq
    push Not at hq
    have hirr : Irrational (α s / α r) := by
      rintro ⟨q, hq'⟩
      exact hq q hq'.symm
    exact irr_absurd M R hM m α β τ hR r s hr hs hαr hαs hirr
  refine ⟨hrat, ?_⟩
  obtain ⟨q, hq⟩ := hrat
  have hle := rat_bound M R hM m α β τ hR r s hr hs hαr hαs q hq
  rw [← Real.log_div hαs.ne' hαr.ne']
  exact Real.log_le_log hθ hle

theorem aff_lb1 : aff_lb1_stmt.{0} := aff_lb1_of_pos aff_lb1_pos

end Collatz.Buchi.R3.LexMax
