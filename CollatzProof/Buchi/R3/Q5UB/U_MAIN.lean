import CollatzProof.Buchi.R3.Q5UB.U_SPECb
import CollatzProof.Buchi.R3.Q5UB.U_GRAPH
import CollatzProof.Buchi.R3.Q5UB.U_FALL
import CollatzProof.Buchi.R3.Q5UB.U_COUNTa
import CollatzProof.Buchi.R3.Q5UB.U_COUNTb

/-!
# The module `U_MAIN` of `R3/Q5UB`

The fifth step and the assembly: `Q5UB.q5ub`, `Q5UB.q5usual` (the walk-sum versions and the written proof's versions), and "that is, 0".

The theorems are proved without holes. The auxiliary lemmas are in the namespace
`Collatz.Buchi.R3.Q5UB.UMAIN`.

Route of the proof:
* `hInv_eq_G`, `hWalk_eq_G`: apply `spec_growth` to each `PwC g β s₀` and `Pw g β`, and rewrite inside `iSup`, `iInf`.
* `q5ub_G` (the replacement of the fifth step: $\beta$ is chosen for each component): from `hInvG g < c`, a real $c'$ in between. For each representative
  $s_0$ of a component containing a cycle, $\beta_{s_0} \ge 0$ and $K_{s_0}$ (`growth_lt_bound`) with $Z_n(P_{\beta_{s_0}}\vert_{C(s_0)}) \le
  K_{s_0}2^{c'n}$. The word of a falling seed has all its vertices in some component $C(s_0)$ containing a cycle, and $r_n \ge 1/2$ (`fall_lev`,
  `fall_rlow`, `cyc_of_edge_comp`). By `fcount_le_walks`, `chernoff_comp`,
  $F(n) \le (\sum_{s_0}2^{\beta_{s_0}}K_{s_0})\,2^{c'n}$, and the constant is absorbed by $2^{(c-c')n}$.
* `q5usual_G`: the same (without restriction to components; `fall_lt`, `chernoff_all`).
* `q5ub`, `q5usual`: rewriting. `q5ub_zero`: with $c := -1$, $F(n) \le 2^{-n} < 1$ ($n \ge 1$).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open scoped ENNReal Topology

namespace UMAIN

/-- A constant can be absorbed by the difference of exponents: if $c' < c$, then $C_0 2^{c'n} \le 2^{cn}$ for large $n$. -/
theorem eventually_absorb (C₀ c' c : ℝ) (hcc : c' < c) :
    ∃ n₂ : ℕ, ∀ n : ℕ, n₂ ≤ n → C₀ * (2 : ℝ) ^ (c' * n) ≤ (2 : ℝ) ^ (c * n) := by
  set a : ℝ := (2 : ℝ) ^ (c - c') with ha
  have ha1 : 1 < a := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨n₂, hn₂⟩ := pow_unbounded_of_one_lt C₀ ha1
  refine ⟨n₂, fun n hn => ?_⟩
  have hpow : a ^ n = (2 : ℝ) ^ ((c - c') * n) := by
    rw [ha, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hsplit : (2 : ℝ) ^ (c * n) = (2 : ℝ) ^ ((c - c') * n) * (2 : ℝ) ^ (c' * n) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hpos : 0 < (2 : ℝ) ^ (c' * n) := Real.rpow_pos_of_pos (by norm_num) _
  have hC : C₀ ≤ a ^ n := le_trans hn₂.le (pow_le_pow_right₀ ha1.le hn)
  rw [hsplit, ← hpow]
  exact mul_le_mul_of_nonneg_right hC hpos.le

/-- The rational inequality $1/2 \le r$, moved to the reals. -/
theorem half_le_cast {r : ℚ} (h : (1 : ℚ) / 2 ≤ r) : (1 : ℝ) / 2 ≤ (r : ℝ) := by
  have h' : (((1 : ℚ) / 2 : ℚ) : ℝ) ≤ (r : ℝ) := Rat.cast_le.mpr h
  have e : (((1 : ℚ) / 2 : ℚ) : ℝ) = (1 : ℝ) / 2 := by push_cast; ring
  rw [e] at h'
  exact h'

/-- If a value of `EReal` is less than a real $c$, there is a real $c'$ in between. -/
theorem exists_real_btwn {a : EReal} {c : ℝ} (h : a < (c : EReal)) :
    ∃ c' : ℝ, a < (c' : EReal) ∧ c' < c := by
  obtain ⟨x, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp h
  exact ⟨x, h1, EReal.coe_lt_coe_iff.mp h2⟩

end UMAIN

open UMAIN

theorem hInv_eq_G {M : ℕ} (g : FMap M) : hInv g = hInvG g := by
  unfold hInv hInvG
  refine iSup_congr fun s₀ => iSup_congr fun _ => ?_
  unfold hC hCG
  refine iInf_congr fun β => iInf_congr fun _ => ?_
  exact spec_growth (Comp g s₀) (PwC g β s₀) (PwC_nonneg g β s₀)

theorem hWalk_eq_G {M : ℕ} (g : FMap M) : hWalk g = hWalkG g := by
  unfold hWalk hWalkG
  refine iInf_congr fun β => iInf_congr fun _ => ?_
  exact spec_growth (Fin M) (Pw g β) (Pw_nonneg g β)

theorem q5ub_G : q5ub_G_stmt := by
  intro m g hd lev hlev c hc B
  classical
  obtain ⟨c', hc', hcc⟩ := exists_real_btwn hc
  -- β and K for each component (the replacement of the fifth step: chosen for each component)
  have hdat : ∀ s₀ : Fin (2 ^ m), ∃ β K : ℝ, 0 ≤ β ∧ 0 ≤ K ∧
      (CycComp g s₀ → ∀ n : ℕ, Zsum (PwC g β s₀) n ≤ K * (2 : ℝ) ^ (c' * n)) := by
    intro s₀
    by_cases hs : CycComp g s₀
    · have h1 : hCG g s₀ < (c' : EReal) :=
        lt_of_le_of_lt (le_iSup₂ (f := fun s (_ : CycComp g s) => hCG g s) s₀ hs) hc'
      obtain ⟨β, hβ⟩ := iInf_lt_iff.mp h1
      obtain ⟨hβ0, hβ'⟩ := iInf_lt_iff.mp hβ
      obtain ⟨K, hK0, hK⟩ := growth_lt_bound (PwC g β s₀) (PwC_nonneg g β s₀) c' hβ'
      exact ⟨β, K, hβ0, hK0, fun _ => hK⟩
    · exact ⟨0, 0, le_rfl, le_rfl, fun h => absurd h hs⟩
  choose β K hβ0 hK0 hZ using hdat
  obtain ⟨n₁, hn₁⟩ := fall_rlow m g hd
  set S : Finset (Fin (2 ^ m)) := Finset.univ.filter (fun s₀ => CycComp g s₀) with hS
  set C₀ : ℝ := ∑ s₀ ∈ S, (2 : ℝ) ^ β s₀ * K s₀ with hC₀
  obtain ⟨n₂, hn₂⟩ := eventually_absorb C₀ c' c hcc
  refine ⟨max (max n₁ 1) n₂, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnn₁ : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnn₂ : n₂ ≤ n := le_trans (le_max_right _ _) hn
  -- The property of the words of falling seeds
  let Q : (Fin (n + 1) → Fin (2 ^ m)) → Prop := fun w =>
    ∃ s₀, CycComp g s₀ ∧ (∀ j, SameComp g (w j) s₀) ∧ (1 : ℝ) / 2 ≤ rWr g n w
  have hQ : ∀ z ∈ FallSet g (levRel g lev) B n, Q (orbW g n z) := by
    intro z hz
    obtain ⟨hcomp, hge⟩ := fall_lev m g hd lev hlev B n z hz
    obtain ⟨hBz, hbit, -⟩ := hz
    have hzpos : 1 ≤ z := by omega
    have hwalk := isWalkF_orbW m g hd n z hzpos
    have hedge : g.Edge (g.cls z) (g.cls (g.step z)) := by
      have h0 := hwalk ⟨0, hn1⟩
      simpa [orbW] using h0
    have hsame1 : SameComp g (g.cls (g.step z)) (g.cls z) := by
      simpa using hcomp 1 hn1
    refine ⟨g.cls z, cyc_of_edge_comp g hedge ⟨hsame1.2, hsame1.1⟩, fun j => ?_, ?_⟩
    · exact hcomp (j : ℕ) (Nat.lt_succ_iff.mp j.isLt)
    · have hr : (1 : ℚ) / 2 ≤ rW g z n := hn₁ n hnn₁ z hbit hge
      rw [← rW_cast]
      exact half_le_cast hr
  obtain ⟨N, hN, hNle₀⟩ := fcount_le_walks m g hd (levRel g lev) B n Q hQ
  refine ⟨N, hN, ?_⟩
  -- Make the instance used by the `filter` of `fcount_le_walks` the same as the one synthesized here
  have hNle : N ≤ (Finset.univ.filter (fun w : Fin (n + 1) → Fin (2 ^ m) =>
      IsWalkF g n w ∧ Q w)).card := by
    convert hNle₀ using 3
  -- Split into a sum
  have hcard : N ≤ ∑ s₀ ∈ S, (Finset.univ.filter (fun w : Fin (n + 1) → Fin (2 ^ m) =>
        IsWalkF g n w ∧ (∀ j, SameComp g (w j) s₀) ∧ (1 : ℝ) / 2 ≤ rWr g n w)).card := by
    refine le_trans hNle (le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le)
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨-, hwk, s₀, hs₀, hj, hr⟩ := hw
    rw [Finset.mem_biUnion]
    refine ⟨s₀, ?_, ?_⟩
    · rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hs₀⟩
    · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hwk, hj, hr⟩
  have hcardR : (N : ℝ) ≤ ∑ s₀ ∈ S, ((Finset.univ.filter (fun w : Fin (n + 1) → Fin (2 ^ m) =>
        IsWalkF g n w ∧ (∀ j, SameComp g (w j) s₀) ∧ (1 : ℝ) / 2 ≤ rWr g n w)).card : ℝ) := by
    exact_mod_cast hcard
  have hterm : ∀ s₀ ∈ S, ((Finset.univ.filter (fun w : Fin (n + 1) → Fin (2 ^ m) =>
        IsWalkF g n w ∧ (∀ j, SameComp g (w j) s₀) ∧ (1 : ℝ) / 2 ≤ rWr g n w)).card : ℝ) ≤
      (2 : ℝ) ^ β s₀ * K s₀ * (2 : ℝ) ^ (c' * n) := by
    intro s₀ hs₀
    have hcyc : CycComp g s₀ := by
      rw [hS, Finset.mem_filter] at hs₀; exact hs₀.2
    have h1 := chernoff_comp g (β s₀) (hβ0 s₀) s₀ n
    have h2 := hZ s₀ hcyc n
    have h2β : 0 ≤ (2 : ℝ) ^ β s₀ := Real.rpow_nonneg (by norm_num) _
    calc _ ≤ (2 : ℝ) ^ β s₀ * Zsum (PwC g (β s₀) s₀) n := by convert h1 using 3
      _ ≤ (2 : ℝ) ^ β s₀ * (K s₀ * (2 : ℝ) ^ (c' * n)) := mul_le_mul_of_nonneg_left h2 h2β
      _ = (2 : ℝ) ^ β s₀ * K s₀ * (2 : ℝ) ^ (c' * n) := by ring
  calc (N : ℝ) ≤ ∑ s₀ ∈ S, (2 : ℝ) ^ β s₀ * K s₀ * (2 : ℝ) ^ (c' * n) :=
        le_trans hcardR (Finset.sum_le_sum hterm)
    _ = C₀ * (2 : ℝ) ^ (c' * n) := by rw [hC₀, Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ (c * n) := hn₂ n hnn₂

theorem q5usual_G : q5usual_G_stmt := by
  intro m g hd c hc B
  classical
  obtain ⟨c', hc', hcc⟩ := exists_real_btwn hc
  obtain ⟨β, hβ⟩ := iInf_lt_iff.mp hc'
  obtain ⟨hβ0, hβ'⟩ := iInf_lt_iff.mp hβ
  obtain ⟨K, hK0, hK⟩ := growth_lt_bound (Pw g β) (Pw_nonneg g β) c' hβ'
  obtain ⟨n₁, hn₁⟩ := fall_rlow m g hd
  obtain ⟨n₂, hn₂⟩ := eventually_absorb ((2 : ℝ) ^ β * K) c' c hcc
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  have hnn₁ : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hnn₂ : n₂ ≤ n := le_trans (le_max_right _ _) hn
  let Q : (Fin (n + 1) → Fin (2 ^ m)) → Prop := fun w => (1 : ℝ) / 2 ≤ rWr g n w
  have hQ : ∀ z ∈ FallSet g (fun y x => y < x) B n, Q (orbW g n z) := by
    intro z hz
    have hge := fall_lt m g B n z hz
    obtain ⟨-, hbit, -⟩ := hz
    have hr : (1 : ℚ) / 2 ≤ rW g z n := hn₁ n hnn₁ z hbit hge
    show (1 : ℝ) / 2 ≤ rWr g n (orbW g n z)
    rw [← rW_cast]
    exact half_le_cast hr
  obtain ⟨N, hN, hNle₀⟩ := fcount_le_walks m g hd (fun y x => y < x) B n Q hQ
  refine ⟨N, hN, ?_⟩
  have hNle : N ≤ (Finset.univ.filter (fun w : Fin (n + 1) → Fin (2 ^ m) =>
      IsWalkF g n w ∧ Q w)).card := by
    convert hNle₀ using 3
  have hcard : N ≤ (Finset.univ.filter (fun w : Fin (n + 1) → Fin (2 ^ m) =>
        IsWalkF g n w ∧ (1 : ℝ) / 2 ≤ rWr g n w)).card := by
    refine le_trans hNle (Finset.card_le_card ?_)
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact hw
  have hcardR : (N : ℝ) ≤ ((Finset.univ.filter (fun w : Fin (n + 1) → Fin (2 ^ m) =>
        IsWalkF g n w ∧ (1 : ℝ) / 2 ≤ rWr g n w)).card : ℝ) := by
    exact_mod_cast hcard
  have h1 := chernoff_all g β hβ0 n
  have h2 := hK n
  have h2β : 0 ≤ (2 : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
  calc (N : ℝ) ≤ _ := hcardR
    _ ≤ (2 : ℝ) ^ β * Zsum (Pw g β) n := by convert h1 using 3
    _ ≤ (2 : ℝ) ^ β * (K * (2 : ℝ) ^ (c' * n)) := mul_le_mul_of_nonneg_left h2 h2β
    _ = (2 : ℝ) ^ β * K * (2 : ℝ) ^ (c' * n) := by ring
    _ ≤ (2 : ℝ) ^ (c * n) := hn₂ n hnn₂

theorem q5ub : q5ub_stmt := by
  intro m g hd lev hlev c hc B
  rw [hInv_eq_G] at hc
  exact q5ub_G m g hd lev hlev c hc B

theorem q5ub_zero : q5ub_zero_stmt := by
  intro m g hd lev hlev hbot B
  have hc : hInv g < (((-1 : ℝ)) : EReal) := by
    rw [hbot]; exact EReal.bot_lt_coe _
  obtain ⟨n₀, hn₀⟩ := q5ub m g hd lev hlev (-1) hc B
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  obtain ⟨N, hN, hle⟩ := hn₀ n (le_trans (le_max_left _ _) hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hlt : (2 : ℝ) ^ ((-1 : ℝ) * (n : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hN1 : (N : ℝ) < 1 := lt_of_le_of_lt hle hlt
  have hN0 : N = 0 := by
    have : N < 1 := by exact_mod_cast hN1
    omega
  rw [hN, hN0]
  rfl

theorem q5usual : q5usual_stmt := by
  intro m g hd c hc B
  rw [hWalk_eq_G] at hc
  exact q5usual_G m g hd c hc B

end Collatz.Buchi.R3.Q5UB
