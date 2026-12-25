import CollatzProof.Buchi.R3.QStar.Main
import CollatzProof.Buchi.R3.PB.Main
import CollatzProof.Buchi.R3.PsiEx.Main

/-!
# Theorems of the accompanying paper (fourth list)

To keep the counts of `Paper.lean`, `Paper2.lean`, `Paper3.lean` (66, 103, 375 entries) unchanged, further entries are
listed here. The statements are in the `Statements.lean` of each group.

* An upper bound (listed as an example; only an upper bound, minimality is not claimed): `R3/QStar`.
  The form `qStar` (`r3w4_F7_qStar`) can be vacuous on its own, since `sInf` of the empty set is 0.
  The content is the form `qStarLe` in `r3w4_F7_all`.
* The program $P_B$ that moves only through good states: its termination, and, for every base $k \ge 2$,
  "a program that terminates but has no $k$-automatic disjunctively well-founded transition invariant": `R3/PB`.
* The example $\prec_\Psi$ (if "upper density 0" is dropped from `H4.densSUp`, the conclusion is false): `R3/PsiEx`.

`lake env leanchecker --fresh CollatzProof.Buchi.R3.Paper4` rechecks all declarations of this closure with the kernel.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Paper4

universe u v

/-! ## The upper bound (example; `R3/QStar`) -/

theorem r3w4_F7_all : QStar.f7h_stmt ∧ QStar.f7f_stmt ∧ QStar.f7g_stmt ∧ QStar.unif_iff_stmt :=
  QStar.f7_all
theorem r3w4_F7_qStar (r : ℕ) (hr : 1 ≤ r) (N : ℕ) :
    QStar.qStar C.hMap 2 2 N r ≤ 5 ∧ QStar.qStar H2.fMap 2 2 N r ≤ 10 ∧
      QStar.qStar H2.gMap 2 2 N r ≤ 22 :=
  QStar.f7_qStar r hr N

/-! ## The program $P_B$ -/

theorem r3w4_PB_halts : PB.halts_stmt := PB.halts
theorem r3w4_PB_not_halts_zero : ¬ WellFounded (PB.stepPB 0) := PB.not_halts_zero
theorem r3w4_PB_stepPB_one_four : PB.stepPB 1 2 4 := PB.stepPB_one_four
theorem r3w4_PB_noAutoTI : PB.noAutoTI_stmt.{u} := PB.noAutoTI
theorem r3w4_PB_noAutoTI_each : PB.noAutoTI_each_stmt.{u} := PB.noAutoTI_each
theorem r3w4_PB_exists_halting_noAutoTI : PB.exists_halting_noAutoTI_stmt.{u} :=
  PB.exists_halting_noAutoTI

/-! ## The example $\prec_\Psi$ (the hypothesis of `H4.densSUp` is needed) -/

theorem r3w4_PsiEx_psi_example : PsiEx.psi_example_stmt := PsiEx.psi_example
theorem r3w4_PsiEx_psi_eprec_paper :
    ∀ n, n ∈ H4.EPrec PsiEx.psiRel ↔ 2 < n ∧ n % 2 = 0 ∧ n % 3 = 2 :=
  PsiEx.psi_eprec_paper
theorem r3w4_PsiEx_not_densSUp_le : ∀ p q : ℕ, q ≤ 6 * p → ¬ PsiEx.densSUp_le_stmt p q :=
  PsiEx.not_densSUp_le
theorem r3w4_PsiEx_not_densSUp_le_one_sixth : ¬ PsiEx.densSUp_le_stmt 1 6 :=
  PsiEx.not_densSUp_le_one_sixth
theorem r3w4_PsiEx_densSUp_le_zero_iff : PsiEx.densSUp_le_stmt 0 1 ↔ H4.densSUp_stmt.{0} :=
  PsiEx.densSUp_le_zero_iff
theorem r3w4_PsiEx_udle_zero_one_iff : ∀ S : Set ℕ, PsiEx.UDLe S 0 1 ↔ H4.UDZero S :=
  PsiEx.udle_zero_one_iff

end Collatz.Buchi.R3.Paper4
