/-
Module `U_LPP2` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (group (ii)): part 2 of Corollary `R5N.r5Lpp_*`, and
(a) ⇔ (FG) outside $\mathcal O$.

Route (as in the written proof):
* `one_le_lam_of_dq`: by `lam_decomp` of `R5A`, $\lambda_t = p^{\iota_t}\prod A'/\prod d'$. If every $d'_s = 1$ the denominator is 1,
  $A'_s \ge 1$ (the quotient of $A_s \ge 1$ by $p^{v_p(A_s)}$), $\iota_t \ge 0$ at $l = t$ for a nonnegative loop, and $p \ge 2$, so
  $\lambda_t \ge 1$. $u \ge 1$ is not used.
* `r5Lpp_2`: in $\mathcal O$ the tree is infinite, so by `loop_of_not_treeFinite` of `R5A` there is a nonnegative
  loop; its slope is at least 1, so it is a neutral loop or an expanding loop, contradicting $\mathcal O$.
* `condA_iff_FG_of_not_InO`: outside $\mathcal O$ there are five cases. If the tree is finite, `R5A.r5A` (the last item of `r5A`). If (FG), (a) by part 4 of `R5A.r5B_*`
  (`r5B_4`). If there is a neutral loop, there is no (R) by part 1 of `R5A.r5B_*` (`r5B_1`), and a rank for (a) is itself a rank for (R), so there is no (a) either.
  If there is an expanding loop or a truncated cycle, there is no (a) by parts 2 and 3 of `R5A.r5B_*` (`r5B_2`, `r5B_3`). In the last three cases (no (FG)),
  both sides are false.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_JM

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace ULPP2

/-- $A'_s \ge 1$. -/
lemma one_le_Ap {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) : 1 ≤ G.Ap s := by
  unfold P2Map.Ap
  exact UU0.div_pow_pos (G.G1 s).1

/-- A rank for (a) is a rank for (R): (a) ⇒ (R). -/
lemma condR_of_condA {p K M' : ℕ} (G : P2Map p K M') (h : G.CondA) : G.CondR := by
  obtain ⟨k, -, Φ, -, -, F, hF⟩ := h
  exact ⟨Φ, F, hF⟩

end ULPP2

-- `hu` ($1 \le u$) is unused in the proof (only the unused-variable warning is turned off, to keep the hypothesis names).
set_option linter.unusedVariables false in
/-- If $d'_s = 1$ for every class, the real slope of a nonnegative loop is $p^{\iota_t}\prod A' \ge 1$. -/
theorem one_le_lam_of_dq {p K M' : ℕ} (G : P2Map p K M') (hd : ∀ s, G.dq s = 1) (u t : ℕ) (hu : 1 ≤ u)
    (h : G.NonnegLoopAt u t) : 1 ≤ G.lam u t := by
  have hlev : 0 ≤ G.lev u t := h.2.1 t h.1 le_rfl
  have hdq : G.dqProd u t = 1 := by
    unfold P2Map.dqProd
    exact Finset.prod_eq_one fun m _ => hd _
  have hap : 1 ≤ G.apProd u t := by
    unfold P2Map.apProd
    exact Nat.one_le_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun m _ => by have := ULPP2.one_le_Ap G (G.cls (G.step^[m] u)); omega)
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast G.prime.one_lt.le
  have hpow : (1 : ℚ) ≤ (p : ℚ) ^ (G.lev u t) := one_le_zpow₀ hp1 hlev
  have hapQ : (1 : ℚ) ≤ (G.apProd u t : ℚ) := by exact_mod_cast hap
  rw [G.lam_decomp u t, hdq, Nat.cast_one, div_one]
  exact one_le_mul_of_one_le_of_one_le hpow hapQ

/-- Corollary `R5N.r5Lpp_*`, part 2: an infinite tree has a nonnegative loop (`loop_of_not_treeFinite` of `R5A`) of slope at least 1, hence a neutral or expanding loop. -/
theorem r5Lpp_2 : r5Lpp_2_stmt := by
  intro p K M' G hd hO
  obtain ⟨u, t, hu, h⟩ := G.loop_of_not_treeFinite hO.1
  rcases (one_le_lam_of_dq G hd u t hu h).lt_or_eq with h2 | h2
  · exact hO.2.2.2.1 ⟨u, t, hu, h, h2⟩
  · exact hO.2.2.1 ⟨u, t, hu, h, h2.symm⟩

/-- Outside $\mathcal O$, (a) ⇔ (FG) (if the tree is finite, `R5A.r5A`; if (FG), part 4 of `R5A.r5B_*`; if there is a neutral loop, there is no (R) and hence no (a);
if there is an expanding loop or a truncated cycle, parts 2 and 3 of `R5A.r5B_*`. In the last three cases there is no (FG) either, by (FG) ⇒ (a)). -/
theorem condA_iff_FG_of_not_InO {p K M' : ℕ} (G : P2Map p K M') (h : ¬ G.InO) : G.CondA ↔ ∃ N, G.FG N := by
  by_cases hT : G.TreeFinite
  · exact (r5A p K M' G hT).2.2.2.2.2.2
  by_cases hFG : ∃ N, G.FG N
  · obtain ⟨N, hN⟩ := hFG
    exact ⟨fun _ => ⟨N, hN⟩, fun _ => (r5B_4 p K M' G N hN).2.1⟩
  have hnA : ¬ G.CondA := by
    intro hA
    by_cases hN : G.NeutralLoop
    · exact r5B_1 p K M' G hN (ULPP2.condR_of_condA G hA)
    by_cases hE : G.ExpLoop
    · exact (r5B_2 p K M' G hE).2.1 hA
    by_cases hR : G.ExpTrunc
    · exact (r5B_3 p K M' G hR).2.1 hA
    exact h ⟨hT, hFG, hN, hE, hR⟩
  exact ⟨fun hA => absurd hA hnA, fun hF => absurd hF hFG⟩

end Collatz.Buchi.R3.R5N
