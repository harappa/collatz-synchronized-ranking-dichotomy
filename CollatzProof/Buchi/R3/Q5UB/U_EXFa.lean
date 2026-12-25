import CollatzProof.Buchi.R3.Q5UB.U_MAIN
import CollatzProof.Buchi.R3.Q5UB.U_WSUM

/-!
# Implementation of the module `U_EXFa` of `R3/Q5UB`

$h_{\mathrm{inv}} = 0$ for the example $f$.

Route:
* `exF_eq`: decompose the structure and replace the branch field by the branches of `UEXF.gF` with `funext`; the remaining fields (propositions) by `rfl`, by proof irrelevance.
* `exF_edge_iff`: left to right is `UEXF.edge_E`; right to left puts `fBr u` into the definition of `Edge` (the congruence field is `E` itself).
* `exF_hCG_le`: the single term $n = 1$ suffices (if $Z_1 \le 1$ then $1^{-1}\log_2 Z_1 \le 0$; if $Z_1 = 0$ then $-\infty$).
  - $s_0 = 7$: the component is the single point $\{7\}$ (`rb_seven`); with $\beta = 0$ every entry is $\le 1$, hence $Z_1 \le 1$.
  - $s_0 \ne 7$: the start of an edge $u \to v$ inside the component has $A_u = 1$ (`rb_A3`: with $A_u = 3$, one can return from $v$ to $u$ only if $u = 7$,
    and $u = 7$ gives $s_0 = 7$). With $\beta = 6$ every entry is $\le (1/2)^6 = 1/64$, and there are at most 8 vertices, so
    $Z_1 \le 64/64 = 1$. ($\beta = 3$ also suffices, but $\beta = 6$ is used to skip a count.)
* `exF_hCG_seven`: write $Z_n$ as a sum over walks by `zsum_PwC` (`U_WSUM`), and bound it below by the single term of the constant walk $7, 7, \dots, 7$,
  $((3/2)^\beta)^n \ge 1$ (the other terms are nonnegative).
* `exF_cyc_seven`: the closed walk $7 \to 7$ of length 1.
* `exF_hinv`: pass to the walk-sum version by `hInv_eq_G` (`U_MAIN`); by the two lemmas above, the supremum is 0.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open scoped ENNReal Topology

namespace UEXFa

/-- The coefficient $A$ of the example $f$ is the $A$ of the branch. -/
lemma coefA_gF (s : Fin (2 ^ 3)) : UEXF.gF.coefA s = (fBr s).A :=
  UEXF.gF.coefA_of rfl

/-- The only vertex of the component $C(7)$ is 7. -/
lemma comp_seven {u : Fin (2 ^ 3)} (h : SameComp UEXF.gF u 7) : u = 7 :=
  Fin.ext ((UEXF.rb_seven u (UEXF.reach_RB h.1) (UEXF.reach_RB h.2)).trans (by decide))

/-- The component containing the vertex 7 is $C(7)$. -/
lemma eq_seven_of_comp {s₀ : Fin (2 ^ 3)} (h : SameComp UEXF.gF 7 s₀) : s₀ = 7 :=
  comp_seven ⟨h.2, h.1⟩

/-- The weight of a walk is nonnegative. -/
lemma wtW_nonneg (β : ℝ) (n : ℕ) (w : Fin (n + 1) → Fin (2 ^ 3)) : 0 ≤ wtW UEXF.gF β n w :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) zero_le_two) β

/-- $Z_1(P) \le \lvert\iota\rvert(\lvert\iota\rvert c)$ (if every entry is at most $c$). -/
lemma zsum_one_le {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (c : ℝ)
    (h : ∀ u v, P u v ≤ c) :
    Zsum P 1 ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * c) := by
  unfold Zsum
  rw [pow_one]
  calc ∑ u, ∑ v, P u v ≤ ∑ _u : ι, ∑ _v : ι, c :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h u v
    _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * c) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- If $z \le 1$ then $1^{-1}\log_2 z \le 0$ ($-\infty$ if $z \le 0$). -/
lemma lgRate_one_nonpos (z : ℝ) (hz : z ≤ 1) : lgRate z 1 ≤ 0 := by
  unfold lgRate
  split_ifs with h
  · rw [EReal.coe_nonpos, Nat.cast_one, div_one]
    exact Real.logb_nonpos one_lt_two h.le hz
  · exact bot_le

/-- One term suffices: if $Z_1(P_\beta\vert_C) \le 1$ then $h_C \le 0$. -/
lemma hCG_le_of (s₀ : Fin (2 ^ 3)) (β : ℝ) (hβ : 0 ≤ β)
    (h : Zsum (PwC UEXF.gF β s₀) 1 ≤ 1) : hCG UEXF.gF s₀ ≤ 0 := by
  unfold hCG
  refine (iInf₂_le β hβ).trans ?_
  unfold growth
  exact (iInf₂_le 1 le_rfl).trans (lgRate_one_nonpos _ h)

/-- $s_0 \ne 7$: the entries of the matrix inside the component $C(s_0)$ are at most $(1/2)^\beta$. -/
lemma entry_le_half (β : ℝ) {s₀ : Fin (2 ^ 3)} (hs : s₀ ≠ 7) (u v : Comp UEXF.gF s₀) :
    PwC UEXF.gF β s₀ u v ≤ ((1 : ℝ) / 2) ^ β := by
  show Pw UEXF.gF β u.1 v.1 ≤ ((1 : ℝ) / 2) ^ β
  unfold Pw
  split_ifs with he
  · have hA : (fBr u.1).A = 1 := by
      rcases UEXF.A13 u.1 with h | h
      · exact h
      · exfalso
        have hR : UEXF.RB v.1 u.1 := UEXF.reach_RB (v.2.1.trans u.2.2)
        have h7 : u.1 = 7 :=
          Fin.ext ((UEXF.rb_A3 u.1 v.1 (UEXF.edge_E he) hR h).trans (by decide))
        have hu := u.2
        rw [h7] at hu
        exact hs (eq_seven_of_comp hu)
    rw [coefA_gF, hA, Nat.cast_one]
  · exact Real.rpow_nonneg (by norm_num) β

/-- $\beta = 0$: every entry of the matrix is at most 1. -/
lemma entry_le_one_zero {s₀ : Fin (2 ^ 3)} (u v : Comp UEXF.gF s₀) :
    PwC UEXF.gF 0 s₀ u v ≤ 1 := by
  show Pw UEXF.gF 0 u.1 v.1 ≤ 1
  unfold Pw
  split_ifs
  · rw [Real.rpow_zero]
  · exact zero_le_one

/-- The component $C(7)$ has at most 1 vertex. -/
lemma card_comp_seven : Fintype.card (Comp UEXF.gF 7) ≤ 1 :=
  Fintype.card_le_one_iff.mpr fun a b =>
    Subtype.ext ((comp_seven a.2).trans (comp_seven b.2).symm)

/-- The edge $7 \to 7$. -/
lemma edge77 : UEXF.gF.Edge 7 7 := ⟨fBr 7, rfl, rfl, by decide⟩

end UEXFa

open UEXFa

/-- A map with the branches `fBr` equals `UEXF.gF` of `R3/Q5ORD` (the proof fields of the structure by proof irrelevance). -/
theorem exF_eq (g : FMap (2 ^ 3)) (hg : ∀ s, g.br s = some (fBr s)) : g = UEXF.gF := by
  obtain ⟨br, two_le, F1, F2, F3, F4⟩ := g
  have hbr : br = fun s => some (fBr s) := funext hg
  subst hbr
  rfl

theorem exF_edge_iff (u t : Fin (2 ^ 3)) : UEXF.gF.Edge u t ↔ UEXF.E u t :=
  ⟨UEXF.edge_E, fun h => ⟨fBr u, rfl, rfl, h⟩⟩

/-- `U_EXFa`: $h_C \le 0$ at every vertex $s_0$ ($\beta = 0$ if $s_0 = 7$, $\beta = 6$ otherwise; the single term $n = 1$ suffices). -/
theorem exF_hCG_le (s₀ : Fin (2 ^ 3)) : hCG UEXF.gF s₀ ≤ 0 := by
  by_cases hs : s₀ = 7
  · subst hs
    refine hCG_le_of 7 0 le_rfl ?_
    refine (zsum_one_le _ 1 entry_le_one_zero).trans ?_
    have hk : (Fintype.card (Comp UEXF.gF 7) : ℝ) ≤ 1 := by exact_mod_cast card_comp_seven
    have hk0 : (0 : ℝ) ≤ Fintype.card (Comp UEXF.gF 7) := Nat.cast_nonneg _
    nlinarith
  · refine hCG_le_of s₀ 6 (by norm_num) ?_
    refine (zsum_one_le _ _ (entry_le_half 6 hs)).trans ?_
    have hk : (Fintype.card (Comp UEXF.gF s₀) : ℝ) ≤ 8 := by
      have := Fintype.card_subtype_le (fun s : Fin (2 ^ 3) => SameComp UEXF.gF s s₀)
      have h8 : Fintype.card (Fin (2 ^ 3)) = 8 := by simp
      exact_mod_cast this.trans h8.le
    have hk0 : (0 : ℝ) ≤ Fintype.card (Comp UEXF.gF s₀) := Nat.cast_nonneg _
    have hc : ((1 : ℝ) / 2) ^ (6 : ℝ) = 1 / 64 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hc]
    nlinarith

/-- `U_EXFa`: $h_C \ge 0$ on the component $\{7\}$ ($(P^n)_{77} \ge (P_{77})^n = (3/2)^{\beta n} \ge 1$). -/
theorem exF_hCG_seven : 0 ≤ hCG UEXF.gF 7 := by
  unfold hCG
  refine le_iInf₂ fun β hβ => ?_
  unfold growth
  refine le_iInf₂ fun n hn => ?_
  have hZ : 1 ≤ Zsum (PwC UEXF.gF β 7) n := by
    rw [zsum_PwC]
    refine le_trans ?_ (Finset.single_le_sum ?_ (Finset.mem_univ (fun _ => (7 : Fin (2 ^ 3)))))
    · have hw : IsWalkF UEXF.gF n (fun _ => (7 : Fin (2 ^ 3))) ∧
          ∀ j : Fin (n + 1), SameComp UEXF.gF ((fun _ => (7 : Fin (2 ^ 3))) j) 7 :=
        ⟨fun _ => edge77, fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩⟩
      rw [ite_eq_left hw]
      unfold wtW
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, coefA_gF,
        show (fBr 7).A = 3 by decide]
      exact one_le_pow₀ (Real.one_le_rpow (by norm_num) hβ)
    · intro w _
      split_ifs
      · exact wtW_nonneg β n w
      · exact le_rfl
  unfold lgRate
  rw [ite_eq_left (by linarith), EReal.coe_nonneg]
  exact div_nonneg (Real.logb_nonneg one_lt_two hZ) (Nat.cast_nonneg n)

theorem exF_cyc_seven : CycComp UEXF.gF 7 :=
  ⟨1, fun _ => 7, ⟨le_rfl, rfl, fun _ _ => edge77⟩,
    ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩⟩

theorem exF_hinv : exF_hinv_stmt := by
  intro g hg
  obtain rfl := exF_eq g hg
  rw [hInv_eq_G]
  unfold hInvG
  exact le_antisymm (iSup₂_le fun s₀ _ => exF_hCG_le s₀)
    (le_iSup₂_of_le 7 exF_cyc_seven exF_hCG_seven)

end Collatz.Buchi.R3.Q5UB
