import CollatzProof.Buchi.R3.Paper
import CollatzProof.Buchi.R3.H1.Main
import CollatzProof.Buchi.R3.H2.Main
import CollatzProof.Buchi.R3.H3.Main
import CollatzProof.Buchi.R3.H5.Main
import CollatzProof.Buchi.R3.H6.Main
import CollatzProof.Buchi.R3.H7.Main
import CollatzProof.Buchi.R3.Wide.Main
import CollatzProof.Buchi.R3.H1.T2Full
import CollatzProof.Buchi.R3.H4.Main
import CollatzProof.Buchi.R3.H8.Main
import CollatzProof.Buchi.R3.H8.EvenHD
import CollatzProof.Buchi.R3.ClassAll.Main

/-!
# Theorems of the accompanying paper (second list)

Imports the first list `Paper.lean` and lists in one place the main theorems of the groups H1 to H8 and of the wide forms (`R3/Wide`)
in the form `theorem r3w2_<group>_<name> : <statement> := <theorem>`. The statements are in the `Statements.lean` of each group
(and `H1/T2Full.lean`) and have been compared independently with the list of written claims. `R3/H4` (density) and `R3/H8` (return maps for even bases) are
also included.

**Arrangement**: the first section has the main theorem "every base $k \ge 2$, `D` a nonempty union of classes"
(`ClassAll.classHD_all`), and `thm0`, `thm2`, `thm3` (the wide forms and the statements of the second revision of the paper) are derived from it as corollaries.
The original independent proofs (`Wide.thm0`, `thm2`, `thm3`, `F56.thm0`, `thm2`, `thm3`) are also kept in the sections below and in `Paper.lean`.
The note on the level of verification (including that there is no check by a human expert) is collected at the head of `Paper3.lean`.
The main theorem with hypotheses per base (`ClassAll.classHD_base`, transitivity only for odd bases) is listed in `Paper3.lean`.

`lake env leanchecker --fresh CollatzProof.Buchi.R3.Paper2` rechecks all declarations of this closure with the kernel.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Paper2

universe u v

/-! ## Main theorem: every base $k \ge 2$, `D` a nonempty union of classes, and the corollaries `thm0`, `thm2`, `thm3`

The descent is (H$_D$) (decrease at **every later visit** to `D`), and every statement of this section assumes transitivity. The form with the hypotheses split by base
(no transitivity for even bases, transitivity for odd bases) is `Paper3.r3w3_main_classHD_base`. -/

theorem r3w2_main_classHD_all : ClassAll.classHD_all_stmt.{u} := ClassAll.classHD_all
theorem r3w2_cor_wideThm0 : Wide.thm0_stmt.{u} := ClassAll.wideThm0_of ClassAll.classHD_all
theorem r3w2_cor_wideThm2 : Wide.thm2_stmt.{u} := ClassAll.wideThm2_of ClassAll.classHD_all
theorem r3w2_cor_wideThm3 : Wide.thm3_stmt.{u} := ClassAll.wideThm3_of ClassAll.classHD_all
theorem r3w2_cor_thm0 : F56.thm0_stmt.{u} := ClassAll.f56Thm0_of ClassAll.classHD_all
theorem r3w2_cor_thm2 : F56.thm2_stmt.{u} := ClassAll.f56Thm2_of ClassAll.classHD_all
theorem r3w2_cor_thm3 : F56.thm3_stmt.{u} := ClassAll.f56Thm3_of ClassAll.classHD_all

/-! ## H1: the lemmas, theorems `H1.y5_1_*`, `H1.y5_2` and examples E1, E2, T2 (all classes active) -/

theorem r3w2_H1_lemma1 : H1.lemma1_stmt := H1.lemma1
theorem r3w2_H1_rep_indep : H1.rep_indep_stmt := H1.rep_indep
theorem r3w2_H1_sharp_answer : H1.sharp_answer_stmt := H1.sharp_answer
theorem r3w2_H1_e1 : H1.e1_stmt := H1.e1
theorem r3w2_H1_e2 : H1.e2_stmt := H1.e2
theorem r3w2_H1_pow2_rel : H1.pow2_rel_stmt := H1.pow2_rel
theorem r3w2_H1_t2 : H1.t2_stmt := H1.t2
theorem r3w2_H1_t2_norank_false : H1.t2_norank_false_stmt := H1.t2_norank_false
theorem r3w2_H1_t2_noAffineMod2 : H1.t2_noAffineMod2_stmt := H1.t2_noAffineMod2
theorem r3w2_H1_y5_1_1 : H1.y5_1_1_stmt := H1.y5_1_1
theorem r3w2_H1_lemma2 : H1.lemma2_stmt := H1.lemma2
theorem r3w2_H1_return_unique : H1.return_unique_stmt := H1.return_unique
theorem r3w2_H1_y5_1_2 : H1.y5_1_2_stmt := H1.y5_1_2
theorem r3w2_H1_y5_1_3 : H1.y5_1_3_stmt := H1.y5_1_3
theorem r3w2_H1_y5_1_4 : H1.y5_1_4_stmt := H1.y5_1_4
theorem r3w2_H1_y5_2_J : H1.y5_2_J_stmt := H1.y5_2_J
theorem r3w2_H1_y5_2 : H1.y5_2_stmt := H1.y5_2
theorem r3w2_H1_t2_full : H1.t2_full_stmt := H1.t2_full

/-! ## H2: the remaining results of the second revision of the paper -/

theorem r3w2_H2_prop71aAuto : H2.prop71aAuto_stmt := H2.prop71aAuto
theorem r3w2_H2_prop71aTrans : H2.prop71aTrans_stmt := H2.prop71aTrans
theorem r3w2_H2_prop71aWF : H2.prop71aWF_stmt := H2.prop71aWF
theorem r3w2_H2_prop71b : H2.prop71b_stmt := H2.prop71b
theorem r3w2_H2_prop71c : H2.prop71c_stmt := H2.prop71c
theorem r3w2_H2_prop71 : H2.prop71_stmt := H2.prop71
theorem r3w2_H2_text71 : H2.text71_stmt := H2.text71
theorem r3w2_H2_prop72aAuto : H2.prop72aAuto_stmt := H2.prop72aAuto
theorem r3w2_H2_prop72aTrans : H2.prop72aTrans_stmt := H2.prop72aTrans
theorem r3w2_H2_prop72aWF : H2.prop72aWF_stmt := H2.prop72aWF
theorem r3w2_H2_prop72b : H2.prop72b_stmt := H2.prop72b
theorem r3w2_H2_prop72c : H2.prop72c_stmt := H2.prop72c
theorem r3w2_H2_prop72 : H2.prop72_stmt := H2.prop72
theorem r3w2_H2_text72 : H2.text72_stmt := H2.text72
theorem r3w2_H2_prop74 : H2.prop74_stmt := H2.prop74
theorem r3w2_H2_rem45a : H2.rem45a_stmt := H2.rem45a
theorem r3w2_H2_rem45b : H2.rem45b_stmt := H2.rem45b
theorem r3w2_H2_rem45c : H2.rem45c_stmt := H2.rem45c
theorem r3w2_H2_rem46 : H2.rem46_stmt := H2.rem46
theorem r3w2_H2_rem46_plain : H2.rem46_plain_stmt.{u} := H2.rem46_plain
theorem r3w2_H2_rem46_C : H2.rem46_C_stmt.{u} := H2.rem46_C
theorem r3w2_H2_lexPre : H2.lexPre_stmt := H2.lexPre
theorem r3w2_H2_F5 : H2.F5_stmt := H2.F5
theorem r3w2_H2_remRank : H2.remRank_stmt.{u} := H2.remRank

/-! ## H3: proposition `H3.r6blk`, theorem `H3.r6g`, corollary `H3.r6bar` -/

theorem r3w2_H3_r6blk : H3.r6blk_stmt.{u, v} := H3.r6blk
theorem r3w2_H3_r6g : H3.r6g_stmt := H3.r6g
theorem r3w2_H3_r6bar_of_r6g : H3.r6bar_of_r6g_stmt.{u, v} := H3.r6bar_of_r6g
theorem r3w2_H3_r6bar : H3.r6bar_stmt.{u, v} := H3.r6bar

/-! ## H5: theorem `H5.cnt`, corollary `H5.opt*`, notes (even bases) -/

theorem r3w2_H5_cnt : H5.cnt_stmt.{u} := H5.cnt
theorem r3w2_H5_optA : H5.optA_stmt := H5.optA
theorem r3w2_H5_optB : H5.optB_stmt := H5.optB
theorem r3w2_H5_optC_lower : H5.optC_lower_stmt.{u} := H5.optC_lower
theorem r3w2_H5_optC_eq : H5.optC_eq_stmt := H5.optC_eq
theorem r3w2_H5_noteFracUpper : H5.noteFracUpper_stmt := H5.noteFracUpper
theorem r3w2_H5_noteFracLower : H5.noteFracLower_stmt.{u} := H5.noteFracLower

/-! ## H6: corollaries `H6.za`, `H6.za_msb` (Zeckendorf) -/

theorem r3w2_H6_za : H6.za_stmt.{u} := H6.za
theorem r3w2_H6_za_msb : H6.za_msb_stmt.{u} := H6.za_msb

/-! ## H7: the forms of `F12.thm2sharp` and `F12.thm3k` in every base $k \ge 2$ (the bases $2^e$ by route (i)) -/

theorem r3w2_H7_thm2sharp_all : H7.thm2sharp_all_stmt.{u} := H7.thm2sharp_all
theorem r3w2_H7_cor2sharp_all : H7.cor2sharp_all_stmt.{u} := H7.cor2sharp_all
theorem r3w2_H7_thm3k_all : H7.thm3k_all_stmt.{u} := H7.thm3k_all
theorem r3w2_H7_cor3k_all :
    H7.cor3k_disj_all_stmt.{u} ∧ H7.cor3k_auto_all_stmt.{u} ∧ H7.cor3k_each_all_stmt.{u} ∧
      H7.cor3k_Mfull_all_stmt.{u} ∧ H7.cor3k_Mfull_each_all_stmt.{u} ∧ H7.thmA_base.{u} (fun k => 2 ≤ k) :=
  H7.cor3k_all
theorem r3w2_H7_thm2sharp_pow2 : H7.thm2sharp_pow2_stmt.{u} := H7.thm2sharp_pow2
theorem r3w2_H7_cor2sharp_pow2 : H7.cor2sharp_pow2_stmt.{u} := H7.cor2sharp_pow2
theorem r3w2_H7_thm3k_pow2 : H7.thm3k_pow2_stmt.{u} := H7.thm3k_pow2
theorem r3w2_H7_cor3k_pow2 :
    H7.cor3k_disj_pow2_stmt.{u} ∧ H7.cor3k_auto_pow2_stmt.{u} ∧ H7.cor3k_each_pow2_stmt.{u} ∧
      H7.cor3k_Mfull_pow2_stmt.{u} ∧ H7.cor3k_Mfull_each_pow2_stmt.{u} ∧ H7.thmA_base.{u} H7.PowTwoBase :=
  H7.cor3k_pow2

/-! ## Wide: the wide forms with the removable hypotheses removed -/

theorem r3w2_Wide_accSeg : Wide.accSeg_stmt.{u} := Wide.accSeg
theorem r3w2_Wide_windowCh : Wide.windowCh_stmt.{u} := Wide.windowCh
theorem r3w2_Wide_windowChExists : Wide.windowChExists_stmt.{u} := Wide.windowChExists
theorem r3w2_Wide_thm0 : Wide.thm0_stmt.{u} := Wide.thm0
theorem r3w2_Wide_thm1 : Wide.thm1_stmt.{u} := Wide.thm1
theorem r3w2_Wide_thm2 : Wide.thm2_stmt.{u} := Wide.thm2
theorem r3w2_Wide_thm3 : Wide.thm3_stmt.{u} := Wide.thm3
theorem r3w2_Wide_wtop : Wide.wtop_stmt.{u} := Wide.wtop

/-! ## H4: `H4.densS`, `H4.densSUp` (qualitative, explicit quantities, the paper's quantities, bounded waits) -/

theorem r3w2_H4_udzero_iff_limsup : H4.udzero_iff_limsup_stmt := H4.udzero_iff_limsup
theorem r3w2_H4_ldge_liminf : H4.ldge_liminf_stmt := H4.ldge_liminf
theorem r3w2_H4_eprec_machine_low : H4.eprec_machine_low_stmt.{u} := H4.eprec_machine_low
theorem r3w2_H4_eprec_machine_up : H4.eprec_machine_up_stmt.{u} := H4.eprec_machine_up
theorem r3w2_H4_densS_explicit : H4.densS_explicit_stmt.{u} := H4.densS_explicit
theorem r3w2_H4_densSUp_explicit : H4.densSUp_explicit_stmt.{u} := H4.densSUp_explicit
theorem r3w2_H4_densS_quant_paper : H4.densS_quant_paper_stmt.{u} := H4.densS_quant_paper
theorem r3w2_H4_densSUp_quant_paper : H4.densSUp_quant_paper_stmt.{u} := H4.densSUp_quant_paper
theorem r3w2_H4_densS_wait : H4.densS_wait_stmt.{u} := H4.densS_wait
theorem r3w2_H4_densSUp_wait : H4.densSUp_wait_stmt.{u} := H4.densSUp_wait
theorem r3w2_H4_lemma1_cyl : H4.lemma1_cyl_stmt.{u} := H4.lemma1_cyl
theorem r3w2_H4_lemma1_density : H4.lemma1_density_stmt.{u} := H4.lemma1_density
theorem r3w2_H4_densS : H4.densS_stmt.{u} := H4.densS
theorem r3w2_H4_densS_pos : H4.densS_pos_stmt.{u} := H4.densS_pos
theorem r3w2_H4_densSUp : H4.densSUp_stmt.{u} := H4.densSUp
theorem r3w2_H4_densSUp_pos : H4.densSUp_pos_stmt.{u} := H4.densSUp_pos

/-! ## H8: return maps for even bases: the guard hit G4, the even guard G5, and their corollaries

Forms of descent: G5 (`evenGuard`) and `evenHD` are of the form (H$_D$) (`HDB`, `HD`: **every later visit**) and
do not assume transitivity. `q4evenAll`, `q4evenPow2` are `DescRet` (**the first return**) and `q4entPow2` is `DescRetB`; both
have transitivity as a hypothesis. `thm1Pow2`, `thm2Pow2`, `thm1All` are (H$_D$) with transitivity. -/

theorem r3w2_H8_guardHit : H8.guardHit_stmt.{u} := H8.guardHit
theorem r3w2_H8_evenGuard : H8.evenGuard_stmt.{u} := H8.evenGuard
theorem r3w2_H8_thm1Pow2 : H8.thm1Pow2_stmt.{u} := H8.thm1Pow2
theorem r3w2_H8_thm2Pow2 : H8.thm2Pow2_stmt.{u} := H8.thm2Pow2
theorem r3w2_H8_q4entPow2 : H8.q4entPow2_stmt.{u} := H8.q4entPow2
theorem r3w2_H8_thm1All : H8.thm1All_stmt.{u} := H8.thm1All
theorem r3w2_H8_q4evenAll : H8.q4evenAll_stmt.{u} := H8.q4evenAll
theorem r3w2_H8_q4evenPow2 : H8.q4evenPow2_stmt.{u} := H8.q4evenPow2
theorem r3w2_H8_evenHD : H8.evenHD_stmt.{u} := H8.evenHD

end Collatz.Buchi.R3.Paper2
