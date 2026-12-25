import CollatzProof.Buchi.R3.Q5UB.U_EXFa

/-!
# Implementation of the module `U_EXFb` of `R3/Q5UB`

For the example $f$: $h_{\mathrm{walk}} \ge 1/3 > 0$, the difference of the two quantities, and that the whole formula is not optimal.


Route (`exF_growth_third`): for each $\beta \ge 0$ and $n \ge 1$, the walk sum of `zsum_Pw` (`U_WSUM`) is bounded below in two ways
(all terms are nonnegative).
* Walks inside the component $\{1, 5\}$ (the sequences all of whose vertices are $1$ or $5$; $2^{n+1}$ of them by `Fintype.piFinset`): all are walks, with
  weight $((1/2)^\beta)^n$. Hence $Z_n \ge 2^{n+1}((1/2)^\beta)^n$, whose $\log_2$ is $n + 1 - \beta n$.
* The constant walk $7, \dots, 7$: weight $((3/2)^\beta)^n$, whose $\log_2$ is $n\beta\log_2\tfrac32$.
If $\beta \le 2/3$ the former is $\ge n/3$; if $\beta > 2/3$, then $\log_2\tfrac32 \ge \tfrac12$ ($(3/2)^2 = 9/4 \ge 2$) and the latter is $\ge n/3$.
The rest uses `hWalk_eq_G` (`U_MAIN`), `exF_eq`, `exF_hinv` (`U_EXFa`), and `q5ord_F` and `UEXF.noINF` of `R3/Q5ORD`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open scoped ENNReal Topology

namespace UEXFb

/-- The coefficient $A$ of the example $f$ is the $A$ of the branch. -/
lemma coefA_gF (s : Fin (2 ^ 3)) : UEXF.gF.coefA s = (fBr s).A :=
  UEXF.gF.coefA_of rfl

/-- The weight of a walk is nonnegative. -/
lemma wtW_nonneg (β : ℝ) (n : ℕ) (w : Fin (n + 1) → Fin (2 ^ 3)) : 0 ≤ wtW UEXF.gF β n w :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) zero_le_two) β

/-- The set of vertices of the component $\{1, 5\}$. -/
def S15 : Finset (Fin (2 ^ 3)) := {1, 5}

lemma S15_card : S15.card = 2 := by decide

lemma S15_edge : ∀ u v : Fin (2 ^ 3), u ∈ S15 → v ∈ S15 → UEXF.E u v := by decide

lemma S15_A : ∀ u : Fin (2 ^ 3), u ∈ S15 → (fBr u).A = 1 := by decide

/-- The sequences all of whose vertices are in $\{1, 5\}$. -/
def W15 (n : ℕ) : Finset (Fin (n + 1) → Fin (2 ^ 3)) := Fintype.piFinset fun _ => S15

lemma W15_card (n : ℕ) : (W15 n).card = 2 ^ (n + 1) := by
  rw [W15, Fintype.card_piFinset, Finset.prod_const, S15_card, Finset.card_univ, Fintype.card_fin]

lemma W15_walk {n : ℕ} {w : Fin (n + 1) → Fin (2 ^ 3)} (hw : w ∈ W15 n) : IsWalkF UEXF.gF n w := by
  rw [W15, Fintype.mem_piFinset] at hw
  intro j
  exact (exF_edge_iff _ _).mpr (S15_edge _ _ (hw _) (hw _))

lemma W15_wt (β : ℝ) {n : ℕ} {w : Fin (n + 1) → Fin (2 ^ 3)} (hw : w ∈ W15 n) :
    wtW UEXF.gF β n w = (((1 : ℝ) / 2) ^ β) ^ n := by
  rw [W15, Fintype.mem_piFinset] at hw
  unfold wtW
  rw [Finset.prod_congr rfl (g := fun _ => ((1 : ℝ) / 2) ^ β), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  intro j _
  rw [coefA_gF, S15_A _ (hw _), Nat.cast_one]

/-- The edge $7 \to 7$. -/
lemma edge77 : UEXF.gF.Edge 7 7 := (exF_edge_iff 7 7).mpr (by decide)

open Classical in
/-- $Z_n(P_\beta) \ge 2^{n+1}((1/2)^\beta)^n$ (walks inside the component $\{1, 5\}$). -/
lemma zsum_low15 (β : ℝ) (n : ℕ) :
    (2 : ℝ) ^ (n + 1) * (((1 : ℝ) / 2) ^ β) ^ n ≤ Zsum (Pw UEXF.gF β) n := by
  rw [zsum_Pw]
  have key : ∀ f : (Fin (n + 1) → Fin (2 ^ 3)) → ℝ, (∀ w, 0 ≤ f w) →
      (∀ w ∈ W15 n, (((1 : ℝ) / 2) ^ β) ^ n ≤ f w) →
      (2 : ℝ) ^ (n + 1) * (((1 : ℝ) / 2) ^ β) ^ n ≤ ∑ w, f w := by
    intro f hf0 hf
    calc (2 : ℝ) ^ (n + 1) * (((1 : ℝ) / 2) ^ β) ^ n
        = (W15 n).card • (((1 : ℝ) / 2) ^ β) ^ n := by
          rw [W15_card, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ w ∈ W15 n, f w := Finset.card_nsmul_le_sum _ _ _ hf
      _ ≤ ∑ w, f w :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ => hf0 w
  refine key _ ?_ ?_
  · intro w
    split_ifs
    · exact wtW_nonneg β n w
    · exact le_rfl
  · intro w hw
    rw [ite_eq_left (W15_walk hw), W15_wt β hw]

open Classical in
/-- $Z_n(P_\beta) \ge ((3/2)^\beta)^n$ (the constant walk $7, \dots, 7$). -/
lemma zsum_low7 (β : ℝ) (n : ℕ) : (((3 : ℝ) / 2) ^ β) ^ n ≤ Zsum (Pw UEXF.gF β) n := by
  rw [zsum_Pw]
  refine le_trans ?_ (Finset.single_le_sum ?_ (Finset.mem_univ (fun _ => (7 : Fin (2 ^ 3)))))
  · have hw : IsWalkF UEXF.gF n (fun _ => (7 : Fin (2 ^ 3))) := fun _ => edge77
    rw [ite_eq_left hw]
    unfold wtW
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, coefA_gF,
      show (fBr 7).A = 3 by decide]
    norm_num
  · intro w _
    split_ifs
    · exact wtW_nonneg β n w
    · exact le_rfl

/-- $\log_2\tfrac32 \ge \tfrac12$ ($(3/2)^2 = 9/4 \ge 2$). -/
lemma logb_three_halves : (1 : ℝ) / 2 ≤ Real.logb 2 ((3 : ℝ) / 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Real.log 2 ≤ 2 * Real.log ((3 : ℝ) / 2) := by
    have := Real.log_pow ((3 : ℝ) / 2) 2
    push_cast at this
    rw [← this]
    exact Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.logb, le_div_iff₀ h2]
  linarith

end UEXFb

open UEXFb

/-- `U_EXFb`: for every $\beta \ge 0$, $\inf_n n^{-1}\log_2 Z_n(P_\beta) \ge 1/3$
($Z_n \ge \max(2^{n+1-\beta n}, (3/2)^{\beta n})$). -/
theorem exF_growth_third (β : ℝ) (hβ : 0 ≤ β) :
    (((1 : ℝ) / 3 : ℝ) : EReal) ≤ growth (Pw UEXF.gF β) := by
  unfold growth
  refine le_iInf₂ fun n hn => ?_
  have hA := zsum_low15 β n
  have hB := zsum_low7 β n
  have hApos : 0 < (2 : ℝ) ^ (n + 1) * (((1 : ℝ) / 2) ^ β) ^ n :=
    mul_pos (pow_pos two_pos _) (pow_pos (Real.rpow_pos_of_pos (by norm_num) β) n)
  have hBpos : 0 < (((3 : ℝ) / 2) ^ β) ^ n := pow_pos (Real.rpow_pos_of_pos (by norm_num) β) n
  have hZ : 0 < Zsum (Pw UEXF.gF β) n := lt_of_lt_of_le hBpos hB
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold lgRate
  rw [ite_eq_left hZ, EReal.coe_le_coe_iff, le_div_iff₀ hn']
  by_cases hβ' : β ≤ 2 / 3
  · have hlog : Real.logb 2 ((2 : ℝ) ^ (n + 1) * (((1 : ℝ) / 2) ^ β) ^ n) = (n + 1) - β * n := by
      rw [Real.logb_mul (pow_pos two_pos _).ne' (pow_pos (Real.rpow_pos_of_pos (by norm_num) β) n).ne',
        Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
        Real.logb_rpow_eq_mul_logb_of_pos (by norm_num), one_div, Real.logb_inv,
        Real.logb_self_eq_one one_lt_two]
      push_cast
      ring
    have hn0 : (0 : ℝ) ≤ n := hn'.le
    calc 1 / 3 * (n : ℝ) ≤ (n + 1) - β * n := by nlinarith
      _ = Real.logb 2 ((2 : ℝ) ^ (n + 1) * (((1 : ℝ) / 2) ^ β) ^ n) := hlog.symm
      _ ≤ Real.logb 2 (Zsum (Pw UEXF.gF β) n) := Real.logb_le_logb_of_le one_lt_two hApos hA
  · have hlog : Real.logb 2 ((((3 : ℝ) / 2) ^ β) ^ n) = n * (β * Real.logb 2 ((3 : ℝ) / 2)) := by
      rw [Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)]
    have hL := logb_three_halves
    have hβL : 1 / 3 ≤ β * Real.logb 2 ((3 : ℝ) / 2) := by nlinarith
    have hn0 : (0 : ℝ) ≤ n := hn'.le
    calc 1 / 3 * (n : ℝ) ≤ n * (β * Real.logb 2 ((3 : ℝ) / 2)) := by nlinarith
      _ = Real.logb 2 ((((3 : ℝ) / 2) ^ β) ^ n) := hlog.symm
      _ ≤ Real.logb 2 (Zsum (Pw UEXF.gF β) n) := Real.logb_le_logb_of_le one_lt_two hBpos hB

theorem exF_hwalk_third : exF_hwalk_third_stmt := by
  intro g hg
  obtain rfl := exF_eq g hg
  rw [hWalk_eq_G]
  unfold hWalkG
  exact le_iInf₂ fun β hβ => exF_growth_third β hβ

theorem exF_hwalk : exF_hwalk_stmt := by
  intro g hg
  exact lt_of_lt_of_le (EReal.coe_pos.mpr (by norm_num)) (exF_hwalk_third g hg)

theorem exF_gap : exF_gap_stmt := by
  intro g hg
  have h0 := exF_hinv g hg
  refine ⟨h0, ?_⟩
  rw [h0]
  exact exF_hwalk g hg

/-- From `exF_hwalk` and `q5ord_F` of `R3/Q5ORD` (whose hypotheses are met by `exF_eq` and `UEXF.noINF`). -/
theorem exF_notopt : exF_notopt_stmt := by
  intro g hg
  refine ⟨exF_hwalk g hg, ?_⟩
  obtain rfl := exF_eq g hg
  obtain ⟨R, hR, -, htr, -, hwf, B, -, hF⟩ :=
    q5ord_F 3 UEXF.gF (fun s => ⟨fBr s, rfl, UEXF.d2 s⟩) UEXF.noINF
  exact ⟨R, hR, htr, hwf, B, hF⟩

end Collatz.Buchi.R3.Q5UB
