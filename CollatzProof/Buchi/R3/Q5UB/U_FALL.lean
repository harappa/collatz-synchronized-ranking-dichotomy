import CollatzProof.Buchi.R3.Q5UB.U_TERRAS
import CollatzProof.Buchi.R3.Q5UB.U_AFF

/-!
# Implementation of the module `U_FALL` of `R3/Q5UB`

Declarations:

* `fall_lev` (first step, $\prec_{\mathrm{lev}}$): for a falling seed $z$, for every $t \le n$ the class of $g^t(z)$ is in the same component as the class of $z$,
  and $g^t(z) \ge z$ for $1 \le t \le n$. "Equal number and same component" is shown by induction on $t$ (the number does not increase along an edge; if it
  decreases, then $g^t(z) \prec_{\mathrm{lev}} z$, a contradiction; if it is equal, then the same component by the second part of `LevAdm`).
* `fall_lt` (first step, the usual order): from the definition.
* `fall_rlow` (second step, the form without $\varepsilon$): let $t^* \in [1, n]$ be a time at which $r_t$ is minimal;
  then $r_{t^*}\beta_{t^*} = \sum_{j<t^*}(b_{s_j}/2)(r_{t^*}/r_{j+1}) \le b_{\max}t^*/2$, so
  $z \le g^{t^*}(z) \le r_{t^*}z + b_{\max}n/2$. For $n \ge n_1 := 2b_{\max} + 4$, $b_{\max}n \le 2^{n-1} \le z$, so
  $r_n \ge r_{t^*} \ge 1/2$. Only the equality part of lemma 2 is used (not the bound part).

The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.Q5UB.UFALL`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open scoped ENNReal Topology

namespace UFALL

variable {M : ℕ} (g : FMap M)

/-- $r_t > 0$ ($A \ge 1$). -/
lemma rW_pos (x t : ℕ) : 0 < rW g x t := by
  unfold rW
  refine Finset.prod_pos (fun j _ => ?_)
  have h1 : (1 : ℚ) ≤ (g.coefA (g.cls (g.step^[j] x)) : ℚ) := by exact_mod_cast g.one_le_coefA _
  positivity

/-- $r_{j+1} = \prod_{i \le j}A_{s_i} / 2^{j+1}$. -/
lemma rW_succ (x j : ℕ) :
    rW g x (j + 1) =
      (∏ i ∈ Finset.range (j + 1), (g.coefA (g.cls (g.step^[i] x)) : ℚ)) / 2 ^ (j + 1) := by
  unfold rW
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]

/-- The terms of $\beta_t$: $b_{s_j}2^j/\prod_{i\le j}A_{s_i} = b_{s_j}/(2r_{j+1})$. -/
lemma betaW_term (x j : ℕ) :
    (g.coefB (g.cls (g.step^[j] x)) : ℚ) * 2 ^ j /
        ∏ i ∈ Finset.range (j + 1), (g.coefA (g.cls (g.step^[i] x)) : ℚ) =
      (g.coefB (g.cls (g.step^[j] x)) : ℚ) / (2 * rW g x (j + 1)) := by
  have hP : (0 : ℚ) < ∏ i ∈ Finset.range (j + 1), (g.coefA (g.cls (g.step^[i] x)) : ℚ) := by
    refine Finset.prod_pos (fun i _ => ?_)
    have h1 : (1 : ℚ) ≤ (g.coefA (g.cls (g.step^[i] x)) : ℚ) := by exact_mod_cast g.one_le_coefA _
    linarith
  rw [rW_succ]
  field_simp
  ring

/-- $r_t\beta_t = \sum_{j<t} b_{s_j}\cdot r_t/(2r_{j+1})$ (from the definition of `betaW`). -/
lemma rW_mul_betaW (x t : ℕ) :
    rW g x t * betaW g x t =
      ∑ j ∈ Finset.range t, (g.coefB (g.cls (g.step^[j] x)) : ℚ) * (rW g x t / (2 * rW g x (j + 1))) := by
  unfold betaW
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [betaW_term]
  ring

/-- $\lvert b_s\rvert \le b_{\max}$. -/
lemma abs_coefB_le (s : Fin M) : |(g.coefB s : ℚ)| ≤ (bmax g : ℚ) := by
  have h1 : (g.coefB s).natAbs ≤ bmax g :=
    Finset.le_sup (f := fun s : Fin M => (g.coefB s).natAbs) (Finset.mem_univ s)
  have h2 : (((g.coefB s).natAbs : ℕ) : ℚ) = |(g.coefB s : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← h2]
  exact_mod_cast h1

/-- The bound at the minimal time: if $r_t \le r_j$ ($1 \le j \le t$), then $r_t\beta_t \le b_{\max}t/2$. -/
lemma rW_mul_betaW_le (x t : ℕ) (hmin : ∀ j, 1 ≤ j → j ≤ t → rW g x t ≤ rW g x j) :
    rW g x t * betaW g x t ≤ (bmax g : ℚ) * t / 2 := by
  rw [rW_mul_betaW]
  have hterm : ∀ j ∈ Finset.range t,
      (g.coefB (g.cls (g.step^[j] x)) : ℚ) * (rW g x t / (2 * rW g x (j + 1))) ≤ (bmax g : ℚ) / 2 := by
    intro j hj
    have hjt : j + 1 ≤ t := Finset.mem_range.mp hj
    have hr1 := rW_pos g x (j + 1)
    have hrt := rW_pos g x t
    have hle : rW g x t ≤ rW g x (j + 1) := hmin (j + 1) (by omega) hjt
    have hq0 : 0 ≤ rW g x t / (2 * rW g x (j + 1)) := by positivity
    have hq1 : rW g x t / (2 * rW g x (j + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hb := abs_coefB_le g (g.cls (g.step^[j] x))
    have hb0 : (0 : ℚ) ≤ (bmax g : ℚ) := by positivity
    calc (g.coefB (g.cls (g.step^[j] x)) : ℚ) * (rW g x t / (2 * rW g x (j + 1)))
        ≤ |(g.coefB (g.cls (g.step^[j] x)) : ℚ)| * (rW g x t / (2 * rW g x (j + 1))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hq0
      _ ≤ (bmax g : ℚ) * (1 / 2) := mul_le_mul hb hq1 hq0 hb0
      _ = (bmax g : ℚ) / 2 := by ring
  calc ∑ j ∈ Finset.range t, (g.coefB (g.cls (g.step^[j] x)) : ℚ) * (rW g x t / (2 * rW g x (j + 1)))
      ≤ ∑ _j ∈ Finset.range t, (bmax g : ℚ) / 2 := Finset.sum_le_sum hterm
    _ = (bmax g : ℚ) * t / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- $n^2 \le 2^n$ ($n \ge 4$). -/
lemma sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

/-- If $n \ge 2b + 4$, then $2bn \le 2^n$. -/
lemma two_mul_le_two_pow (b n : ℕ) (hn : 2 * b + 4 ≤ n) : 2 * b * n ≤ 2 ^ n := by
  have h1 := sq_le_two_pow n (by omega)
  have h2 : 2 * b * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  nlinarith

/-- A number of width $n \ge 1$ is nonzero and at least $2^{n-1}$. -/
lemma bitLen_lower (z n : ℕ) (h : R3.H2.bitLen z = n) (hn : 1 ≤ n) : z ≠ 0 ∧ 2 ^ (n - 1) ≤ z := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp [R3.H2.bitLen] at h
    omega
  refine ⟨hz, ?_⟩
  have hl : (Nat.digits 2 z).length = Nat.log 2 z + 1 := Nat.length_digits 2 z (by norm_num) hz
  have hn' : n - 1 = Nat.log 2 z := by
    have : R3.H2.bitLen z = Nat.log 2 z + 1 := hl
    omega
  rw [hn']
  exact Nat.pow_log_le_self 2 hz

end UFALL

open UFALL

/-- First step ($\prec_{\mathrm{lev}}$): the orbit of a falling seed stays in the component of $z$, and $g^t(z) \ge z$. -/
theorem fall_lev (m : ℕ) (g : FMap (2 ^ m)) (hd : AllD2 g) (lev : Fin (2 ^ m) → ℕ)
    (hlev : LevAdm g lev) (B n z : ℕ) (hz : z ∈ FallSet g (levRel g lev) B n) :
    (∀ t ≤ n, SameComp g (g.cls (g.step^[t] z)) (g.cls z)) ∧
      ∀ t, 1 ≤ t → t ≤ n → z ≤ g.step^[t] z := by
  obtain ⟨hBz, -, hfall⟩ := hz
  have hz1 : 1 ≤ z := by omega
  have hw := orb_walk m g hd n z hz1
  have key : ∀ t ≤ n, lev (g.cls (g.step^[t] z)) = lev (g.cls z) ∧
      SameComp g (g.cls (g.step^[t] z)) (g.cls z) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨rfl, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | succ t ih =>
      intro ht
      obtain ⟨hl, hc⟩ := ih (by omega)
      have he : g.Edge (g.cls (g.step^[t] z)) (g.cls (g.step^[t + 1] z)) := hw t (by omega)
      have hle := hlev.1 _ _ he
      have hnot := (hfall (t + 1) (by omega) ht).2
      have hge : lev (g.cls z) ≤ lev (g.cls (g.step^[t + 1] z)) :=
        not_lt.mp (fun hlt => hnot (Or.inl hlt))
      have heq : lev (g.cls (g.step^[t + 1] z)) = lev (g.cls z) := by omega
      have hsc := hlev.2 _ _ he (by omega)
      exact ⟨heq, sameComp_trans g (sameComp_symm g hsc) hc⟩
  refine ⟨fun t ht => (key t ht).2, fun t ht1 ht2 => ?_⟩
  have hnot := (hfall t ht1 ht2).2
  have hl := (key t ht2).1
  exact not_lt.mp (fun hlt => hnot (Or.inr ⟨hl, hlt⟩))

/-- First step (the usual order). -/
theorem fall_lt (m : ℕ) (g : FMap (2 ^ m)) (B n z : ℕ)
    (hz : z ∈ FallSet g (fun y x => y < x) B n) : ∀ t, 1 ≤ t → t ≤ n → z ≤ g.step^[t] z :=
  fun t h1 h2 => not_lt.mp (hz.2.2 t h1 h2).2

/-- Second step (the form without $\varepsilon$): if $n$ is large, then for an $n$-digit $z$ with $g^t(z) \ge z$ ($1 \le t \le n$),
$r_n \ge 1/2$. $n_1$ depends only on $g$ (on $b_{\max}$). -/
theorem fall_rlow (m : ℕ) (g : FMap (2 ^ m)) (hd : AllD2 g) :
    ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → ∀ z, R3.H2.bitLen z = n →
      (∀ t, 1 ≤ t → t ≤ n → z ≤ g.step^[t] z) → (1 : ℚ) / 2 ≤ rW g z n := by
  refine ⟨2 * bmax g + 4, ?_⟩
  intro n hn z hz hge
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hz0, hpow⟩ := bitLen_lower z n hz hn1
  have hz1 : 1 ≤ z := Nat.one_le_iff_ne_zero.mpr hz0
  -- A time $t^* \in [1, n]$ at which $r_t$ is minimal
  obtain ⟨ts, hts, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 n) (fun t => rW g z t)
    ⟨n, Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩⟩
  obtain ⟨hts1, hts2⟩ := Finset.mem_Icc.mp hts
  have heq := (lemma2 m g hd z hz1 ts).1
  have hge' : (z : ℚ) ≤ ((g.step^[ts] z : ℕ) : ℚ) := by exact_mod_cast hge ts hts1 hts2
  have hbd := rW_mul_betaW_le g z ts (fun j hj1 hj2 => hmin j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩))
  have hrn : rW g z ts ≤ rW g z n := hmin n (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)
  -- $b_{\max}n \le 2^{n-1} \le z$
  have hbn : bmax g * n ≤ z := by
    have h1 := two_mul_le_two_pow (bmax g) n hn
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h2] at h1
    have h3 : bmax g * n ≤ 2 ^ (n - 1) := by
      have : 2 * (bmax g * n) ≤ 2 * 2 ^ (n - 1) := by
        calc 2 * (bmax g * n) = 2 * bmax g * n := by ring
          _ ≤ 2 * 2 ^ (n - 1) := h1
      omega
    omega
  have hbnQ : (bmax g : ℚ) * n ≤ (z : ℚ) := by exact_mod_cast hbn
  have hzQ : (0 : ℚ) < (z : ℚ) := by exact_mod_cast hz1
  have htsQ : (ts : ℚ) ≤ (n : ℚ) := by exact_mod_cast hts2
  have hb0 : (0 : ℚ) ≤ (bmax g : ℚ) := by positivity
  -- $z \le r z + r\beta \le r z + b_{\max}n/2 \le r z + z/2$
  have hhalf : (1 / 2 : ℚ) * z ≤ rW g z ts * z := by
    have h1 : (z : ℚ) ≤ rW g z ts * z + rW g z ts * betaW g z ts := by
      rw [heq] at hge'
      linarith
    have h2 : (bmax g : ℚ) * ts ≤ (bmax g : ℚ) * n := mul_le_mul_of_nonneg_left htsQ hb0
    linarith
  have hts_half : (1 / 2 : ℚ) ≤ rW g z ts := le_of_mul_le_mul_right hhalf hzQ
  linarith

end Collatz.Buchi.R3.Q5UB
