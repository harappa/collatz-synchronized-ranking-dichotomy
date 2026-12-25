import CollatzProof.Buchi.R3.H3.Defs
import CollatzProof.Buchi.R3.H3.U_L1

/-!
# Module `U_C5` of `R3/H3`: implementation of the lemma of module `U_C5` (i).

The lemmas are proved without `sorry`. It uses `pseq_antitone` of module `U_L1`.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H3.UC5`.

Route of the proof (the alternating-sum argument of the paper, split into single steps):
* Take the alternating sum $S(l) = \sum_i (-1)^i b_i$ (`altS`) and the signed count of the top 1s of runs, $\sigma(l) = \sum_{\text{top } t \text{ of a run}} (-1)^t$
  (`sRun`; the same case split as `runCount`).
* In one stage, $S(l) = S(l') + \sigma(l)$ (`altS_step`; subtract the contribution of the 1s of the removed pairs; the upper digits shift by 2, preserving parity).
* If the number of runs does not decrease in one stage, then $\sigma(l') = -\sigma(l)$ (`rc_sRun`; the top of each run shifts down by one).
* All parts are even ⟺ $p_{2t-1} = p_{2t}$ (`conjP_ge`). Then $S$ is preserved over two stages, and induction on the number of 1s gives $S = 0$.
* $y \equiv S(\mathrm{bitsL}\,y) \pmod 3$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3

open Collatz.Buchi

namespace UC5

/-! ## One stage of 10-elimination and unfolding the number of runs -/

theorem E_nil : elimStep [] = ([], 0) := by simp [elimStep]
theorem E_t : elimStep [true] = ([], 1) := by simp [elimStep]
theorem E_false (t : List Bool) :
    elimStep (false :: t) = (false :: (elimStep t).1, (elimStep t).2) := by simp [elimStep]
theorem E_tt (t : List Bool) :
    elimStep (true :: true :: t) = (true :: (elimStep (true :: t)).1, (elimStep (true :: t)).2) := by
  simp [elimStep]
theorem E_tf (t : List Bool) :
    elimStep (true :: false :: t) = ((elimStep t).1, (elimStep t).2 + 1) := by simp [elimStep]

theorem rc_false (t : List Bool) : runCount (false :: t) = runCount t := by simp [runCount]
theorem rc_tt (t : List Bool) : runCount (true :: true :: t) = runCount (true :: t) := by
  simp [runCount]
theorem rc_tf (t : List Bool) : runCount (true :: false :: t) = runCount t + 1 := by
  simp [runCount]

theorem stages_mem (l : List Bool) (h : true ∈ l) :
    stages l = (elimStep l).2 :: stages (elimStep l).1 := by
  rw [stages.eq_1]; simp [h]

theorem stages_not (l : List Bool) (h : true ∉ l) : stages l = [] := by
  rw [stages.eq_1]; simp [h]

/-! ## The alternating sum and the signed count of the tops of runs -/

/-- The alternating sum $S(l) = \sum_i (-1)^i b_i$ (from the least significant digit). -/
def altS : List Bool → ℤ
  | [] => 0
  | b :: t => (if b then 1 else 0) - altS t

/-- $\sum (-1)^t$ over the positions $t$ of the top 1s of runs (the same case split as `runCount`). -/
def sRun : List Bool → ℤ
  | [] => 0
  | [true] => 1
  | true :: false :: t => 1 + sRun t
  | _ :: t => - sRun t

theorem sRun_false (t : List Bool) : sRun (false :: t) = - sRun t := by simp [sRun]
theorem sRun_tt (t : List Bool) : sRun (true :: true :: t) = - sRun (true :: t) := by simp [sRun]
theorem sRun_tf (t : List Bool) : sRun (true :: false :: t) = 1 + sRun t := by simp [sRun]

theorem altS_cons (b : Bool) (t : List Bool) : altS (b :: t) = (if b then 1 else 0) - altS t := rfl

/-- One stage: $S(l) = S(l') + \sigma(l)$. -/
theorem altS_step : ∀ l : List Bool, altS l = altS (elimStep l).1 + sRun l
  | [] => by simp [altS, sRun, E_nil]
  | [true] => by simp [altS, sRun, E_t]
  | false :: t => by
      have ih := altS_step t
      rw [E_false, sRun_false, altS_cons, altS_cons, ih]
      norm_num
      ring
  | true :: false :: t => by
      have ih := altS_step t
      rw [E_tf, sRun_tf, altS_cons, altS_cons, ih]; simp; ring
  | true :: true :: t => by
      have ih := altS_step (true :: t)
      rw [E_tt, sRun_tt]
      dsimp only
      rw [altS_cons true (true :: t), ih, altS_cons true (elimStep (true :: t)).1]
      norm_num
      ring
termination_by l => l.length

/-- In one stage the number of runs does not increase, and if it does not decrease, the sign of $\sigma$ changes. -/
theorem rc_sRun : ∀ l : List Bool, runCount (elimStep l).1 ≤ runCount l ∧
    (runCount (elimStep l).1 = runCount l → sRun (elimStep l).1 = - sRun l)
  | [] => by simp [elimStep, runCount, sRun]
  | [true] => by simp [elimStep, runCount, sRun]
  | false :: t => by
      have ih := rc_sRun t
      rw [E_false, rc_false, rc_false, sRun_false, sRun_false]
      exact ⟨ih.1, fun h => by rw [ih.2 h]⟩
  | true :: false :: t => by
      have ih := rc_sRun t
      rw [E_tf, rc_tf]
      simp only
      exact ⟨by omega, fun h => by omega⟩
  | [true, true] => by simp [elimStep, runCount, sRun]
  | true :: true :: false :: y => by
      have ih := rc_sRun y
      simp only [E_tt, E_tf, rc_tt, rc_tf, sRun_tt, sRun_tf]
      generalize (elimStep y).1 = X at ih ⊢
      match X with
      | [] =>
        simp only [runCount, sRun] at ih ⊢
        refine ⟨by omega, fun h => ?_⟩
        have := ih.2 (by omega)
        linarith
      | false :: z =>
        simp only [rc_false, rc_tf, sRun_false, sRun_tf] at ih ⊢
        refine ⟨by omega, fun h => ?_⟩
        have := ih.2 (by omega)
        linarith
      | true :: z =>
        simp only [rc_tt] at ih ⊢
        refine ⟨by omega, fun h => ?_⟩
        omega
  | true :: true :: true :: z => by
      have ih := rc_sRun (true :: true :: z)
      simp only [E_tt, rc_tt, sRun_tt] at ih ⊢
      exact ⟨ih.1, fun h => by rw [ih.2 h]⟩
termination_by l => l.length

theorem altS_of_not (l : List Bool) (h : true ∉ l) : altS l = 0 := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have hb : b = false := by
      cases b with
      | false => rfl
      | true => simp at h
    subst hb
    rw [altS_cons, ih (fun h' => h (List.mem_cons_of_mem _ h'))]; simp

/-- If the stage sequence satisfies $p_{2t-1} = p_{2t}$ (with indices from 0, terms $2i$ and $2i+1$ are equal), the alternating sum is 0. -/
theorem altS_zero (l : List Bool)
    (hQ : ∀ i, (stages l).getD (2 * i) 0 = (stages l).getD (2 * i + 1) 0) : altS l = 0 := by
  by_cases h : true ∈ l
  · have hc1 := elimStep_count l
    have hp1 := elimStep_pos l h
    rw [stages_mem l h] at hQ
    have h0 := hQ 0
    simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ] at h0
    have h1 : true ∈ (elimStep l).1 := by
      by_contra h1
      rw [stages_not _ h1] at h0
      simp at h0; omega
    have hc2 := elimStep_count (elimStep l).1
    rw [stages_mem _ h1] at hQ h0
    simp only [List.getD_cons_zero] at h0
    have hrc : runCount (elimStep l).1 = runCount l := by
      rw [runCount_eq_elimStep, runCount_eq_elimStep]; exact h0.symm
    have hs := (rc_sRun l).2 hrc
    have hQ' : ∀ i, (stages (elimStep (elimStep l).1).1).getD (2 * i) 0 =
        (stages (elimStep (elimStep l).1).1).getD (2 * i + 1) 0 := by
      intro i
      have := hQ (i + 1)
      rwa [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, show 2 * i + 1 + 1 + 1 = (2 * i + 1) + 1 + 1 by ring,
        List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ] at this
    have ih := altS_zero (elimStep (elimStep l).1).1 hQ'
    rw [altS_step l, altS_step (elimStep l).1, ih, hs]
    ring
  · exact altS_of_not l h
termination_by l.count true
decreasing_by omega

theorem bitsL_odd (m : ℕ) : bitsL (2 * m + 1) = true :: bitsL m := by
  unfold bitsL
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]; simp

theorem bitsL_even (m : ℕ) (hm : 0 < m) : bitsL (2 * m) = false :: bitsL m := by
  unfold bitsL
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  rw [h1, h2]; simp

/-- $y \equiv S(\mathrm{bitsL}\,y) \pmod 3$. -/
theorem mod_three (y : ℕ) : (3 : ℤ) ∣ (y : ℤ) - altS (bitsL y) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [bitsL, altS]
    rcases Nat.even_or_odd' y with ⟨k, rfl | rfl⟩
    · have hk : 0 < k := by omega
      have := ih k (by omega)
      have e : altS (false :: bitsL k) = - altS (bitsL k) := by simp [altS]
      rw [bitsL_even k hk, e]
      push_cast
      omega
    · have := ih k (by omega)
      have e : altS (true :: bitsL k) = 1 - altS (bitsL k) := by simp [altS]
      rw [bitsL_odd k, e]
      push_cast
      omega

/-! ## The conjugate `conjP` (copies of auxiliary lemmas of module `U_L1`) -/

theorem getD_le_head (a : ℕ) (p : List ℕ) (h : ∀ c ∈ p, c ≤ a) (r : ℕ) : p.getD r 0 ≤ a := by
  induction p generalizing r with
  | nil => simp
  | cons b p ih =>
    cases r with
    | zero => simpa using h b List.mem_cons_self
    | succ r =>
      rw [List.getD_cons_succ]
      exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) r

theorem getD_le_foldr (p : List ℕ) (r : ℕ) : p.getD r 0 ≤ p.foldr max 0 := by
  induction p generalizing r with
  | nil => simp
  | cons a p ih =>
    cases r with
    | zero => simp
    | succ r => rw [List.getD_cons_succ, List.foldr_cons]; have := ih r; omega

/-- For a monotone list: there are at least `r + 1` terms that are at least `i + 1` exactly when term `r` is at least `i + 1`. -/
theorem filter_len_iff (p : List ℕ) (hp : p.Pairwise (· ≥ ·)) (i r : ℕ) :
    r + 1 ≤ (p.filter (fun c => decide (i + 1 ≤ c))).length ↔ i + 1 ≤ p.getD r 0 := by
  induction p generalizing r with
  | nil => simp
  | cons a p ih =>
    have h1 := (List.pairwise_cons.mp hp).1
    have h2 := (List.pairwise_cons.mp hp).2
    by_cases ha : i + 1 ≤ a
    · rw [List.filter_cons_of_pos (by simpa using ha), List.length_cons]
      cases r with
      | zero => simp [ha]
      | succ r =>
        rw [List.getD_cons_succ, ← ih h2 r]; omega
    · rw [List.filter_cons_of_neg (by simpa using ha)]
      have hnil : p.filter (fun c => decide (i + 1 ≤ c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc; have := h1 c hc; simp; omega
      rw [hnil]
      have : (a :: p).getD r 0 ≤ a := by
        cases r with
        | zero => simp
        | succ r => rw [List.getD_cons_succ]; exact getD_le_head a p h1 r
      simp only [List.length_nil]
      omega

theorem len_filter_range (m c : ℕ) :
    ((List.range m).filter (fun i => decide (i + 1 ≤ c))).length = min c m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : m + 1 ≤ c
    · rw [List.filter_cons_of_pos (by simpa using h)]; simp; omega
    · rw [List.filter_cons_of_neg (by simpa using h)]; simp; omega

/-- **The key to `conjP`**: for monotone `p`, the number of parts that are at least `r + 1` is term `r` of `p` (indices from 0). -/
theorem conjP_ge (p : List ℕ) (hp : p.Pairwise (· ≥ ·)) (r : ℕ) :
    Multiset.card ((conjP p).filter (fun a => r + 1 ≤ a)) = p.getD r 0 := by
  unfold conjP
  rw [Multiset.filter_coe, Multiset.coe_card, List.filter_map, List.length_map]
  have hle : p.getD r 0 ≤ p.foldr max 0 := getD_le_foldr p r
  have hfun : ((fun b => decide (r + 1 ≤ b)) ∘
      (fun i => (p.filter (fun c => decide (i + 1 ≤ c))).length)) =
      (fun i => decide (i + 1 ≤ p.getD r 0)) := by
    funext i
    simp only [Function.comp]
    exact Bool.decide_congr (filter_len_iff p hp i r)
  rw [hfun, len_filter_range]
  omega


end UC5

open UC5

/-- C5-1: **The lemma of module `U_C5` (i)**. If all parts of $\lambda(y)$ are even, then $3 \mid y$. -/
theorem c5i (y : ℕ) (h : ∀ a ∈ lam y, Even a) : y % 3 = 0 := by
  have hp := pseq_antitone y
  have hQ : ∀ i, (stages (bitsL y)).getD (2 * i) 0 = (stages (bitsL y)).getD (2 * i + 1) 0 := by
    intro i
    have e1 := conjP_ge (pseq y) hp (2 * i)
    have e2 := conjP_ge (pseq y) hp (2 * i + 1)
    have hf : (conjP (pseq y)).filter (fun a => 2 * i + 1 ≤ a) =
        (conjP (pseq y)).filter (fun a => 2 * i + 1 + 1 ≤ a) := by
      apply Multiset.filter_congr
      intro x hx
      obtain ⟨k, hk⟩ := h x hx
      omega
    unfold pseq at e1 e2
    rw [← e1, ← e2]
    unfold pseq at hf
    rw [hf]
  have hS := altS_zero (bitsL y) hQ
  have h3 := mod_three y
  rw [hS] at h3
  omega

end Collatz.Buchi.R3.H3
