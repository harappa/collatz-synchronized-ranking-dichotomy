import CollatzProof.Buchi.R3.Paper2
import CollatzProof.Buchi.R3.Y2U.Main
import CollatzProof.Buchi.R3.Y6A.Main
import CollatzProof.Buchi.R3.Q5ORD.Main
import CollatzProof.Buchi.R3.Z03.Main
import CollatzProof.Buchi.R3.J9.Drop_trans
import CollatzProof.Buchi.R3.J9.Drop_F5incomp
import CollatzProof.Buchi.R3.J9.Drop_lexwf
import CollatzProof.Buchi.R3.J9.Drop_pow2
import CollatzProof.Buchi.R3.J9.Drop_r6g
import CollatzProof.Buchi.R3.J9.Opt5
import CollatzProof.Buchi.R3.J9.NegLex
import CollatzProof.Buchi.R3.J9.NegF5
import CollatzProof.Buchi.R3.J9.NegY5
import CollatzProof.Buchi.R3.OddNL.Main
import CollatzProof.Buchi.R3.H1h.Main
import CollatzProof.Buchi.R3.Z01.Main
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.H3.LexPre
import CollatzProof.Buchi.R3.H8.GuardIff
import CollatzProof.Buchi.R3.H1h.Full
import CollatzProof.Buchi.R3.TopFin.Main
import CollatzProof.Buchi.R3.R5A.Finite
import CollatzProof.Buchi.R3.ChainDio.Main
import CollatzProof.Buchi.R3.Q5UB.Main
import CollatzProof.Buchi.R3.LexMax.Main
import CollatzProof.Buchi.R3.Z50.U_MAIN
import CollatzProof.Buchi.R3.F28b.Main
import CollatzProof.Buchi.R3.F28a.Main
import CollatzProof.Buchi.R3.SRUp.Main
import CollatzProof.Buchi.R3.PM2aX1.Main
import CollatzProof.Buchi.R3.Z01b.U_MainCore
import CollatzProof.Buchi.R3.Z01b.DecFull
import CollatzProof.Buchi.R3.RatRd.Main
import CollatzProof.Buchi.R3.Z41.Main
import CollatzProof.Buchi.R3.R5E.Main
import CollatzProof.Buchi.R3.R5N.Main
import CollatzProof.Buchi.R3.LevL.Main
import CollatzProof.Buchi.R3.G1.DescRetUniv
import CollatzProof.Buchi.R3.CFPump.U_PUMP
import CollatzProof.Buchi.R3.F22a.U_TWA
import CollatzProof.Buchi.R3.F22a.U_LWA
import CollatzProof.Buchi.R3.F9ex.Main
import CollatzProof.Buchi.R3.F3.U_LLOG
import CollatzProof.Buchi.R3.F8a.U_TBAND
import CollatzProof.Buchi.R3.F48a.Main

/-!
# Theorems of the accompanying paper (third list)

Imports the second list `Paper2.lean` and lists in one place the main theorems of the groups below
in the form `theorem r3w3_<group>_<name> : <statement> := <theorem>`.
The statements are in the `Statements.lean` of each group.

`lake env leanchecker --fresh CollatzProof.Buchi.R3.Paper3` rechecks all declarations of this closure with the kernel.

**Level of verification (a note collected in one place)**: none of the theorems listed in `Paper.lean`, `Paper2.lean` and this `Paper3.lean`
**has been checked by a human expert.** The evidence is the Lean kernel (only the three standard axioms `propext`, `Classical.choice`,
`Quot.sound`; no `sorry`, no new `axiom`, no `native_decide`; rechecked by `leanchecker --fresh`), and checks of the written proofs, independent checks
of the statements and checks of small cases (numerical) by AI readers. For theorems with an external theorem as a hypothesis (such as `Z03`, with Theorem 3.4 of Maynard
as a hypothesis), the check of the transcription of that hypothesis is also by AI readers. The corresponding notes for `ClassAll`,
`Paper2`, `Z01/Main` and `R5A/Main` are collected here.


-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Paper3

universe u v

/-! ## `Y2U.y2u` and corollaries -/

theorem r3w3_J1_y2u : Y2U.y2u_stmt.{u} := Y2U.y2u
theorem r3w3_J1_corU1 : Y2U.corU1_stmt := Y2U.corU1
theorem r3w3_J1_corU2 : Y2U.corU2_stmt := Y2U.corU2
theorem r3w3_J1_corU3 : Y2U.corU3_stmt := Y2U.corU3

/-! ## `Y6A.y6a` -/

theorem r3w3_J2_y6a : Y6A.y6a_stmt.{u} := Y6A.y6a
theorem r3w3_J2_y6a_anyB : Y6A.y6a_anyB_stmt.{u} := Y6A.y6a_anyB
theorem r3w3_J2_y6a_pow2 : Y6A.y6a_pow2_stmt.{u} := Y6A.y6a_pow2
theorem r3w3_J2_y6a_nonpow2 : Y6A.y6a_nonpow2_stmt.{u} := Y6A.y6a_nonpow2
/-- Well-foundedness cannot be dropped (the form "only not well-founded"). -/
theorem r3w3_J2_wf_needed : Y6A.wf_needed_stmt := Y6A.wf_needed

/-! ## `Q5ORD.q5ord` (an existence claim) -/

theorem r3w3_J3_q5ord : Q5ORD.q5ord_stmt := Q5ORD.q5ord
theorem r3w3_J3_q5ord_F : Q5ORD.q5ord_F_stmt := Q5ORD.q5ord_F
theorem r3w3_J3_q5ord_orbit : Q5ORD.q5ord_orbit_stmt := Q5ORD.q5ord_orbit
theorem r3w3_J3_q5ord_orbit_B : Q5ORD.q5ord_orbit_B_stmt := Q5ORD.q5ord_orbit_B
theorem r3w3_J3_exF : Q5ORD.exF_stmt := Q5ORD.exF

/-! ## `R5A.r5A`, `R5A.r5B_*`, `R5A.r5C_*`, `R5A.r5D`, `R5A.r5I` (maps `P2Map` with modulus $p^KM'$, a prime power times $M'$).
The logical content is equivalent to or stronger than the paper's. The computability parts of the statements listed here are weaker than the paper's; with the equivalences of `R5A/Finite.lean` (listed below, under "`R3/R5A`: the computability parts") they are equivalent to the paper's (see the note at the head of `R5A/Statements.lean`) -/

theorem r3w3_J4_lemma1p_thm : R5A.lemma1p_stmt := R5A.lemma1p_thm
theorem r3w3_J4_lemma24 : R5A.lemma24_stmt := R5A.lemma24
theorem r3w3_J4_truncRet_exists_thm : R5A.truncRet_exists_stmt := R5A.truncRet_exists_thm
theorem r3w3_J4_truncRet_unique_thm : R5A.truncRet_unique_stmt := R5A.truncRet_unique_thm
theorem r3w3_J4_gam_tendsto_thm : R5A.gam_tendsto_stmt := R5A.gam_tendsto_thm
theorem r3w3_J4_r5B_1 : R5A.r5B_1_stmt := R5A.r5B_1
theorem r3w3_J4_r5B_4 : R5A.r5B_4_stmt := R5A.r5B_4
theorem r3w3_J4_r5C_2 : R5A.r5C_2_stmt := R5A.r5C_2
theorem r3w3_J4_r5C_3 : R5A.r5C_3_stmt := R5A.r5C_3
theorem r3w3_J4_r5C_4 : R5A.r5C_4_stmt := R5A.r5C_4
theorem r3w3_J4_r5B_2 : R5A.r5B_2_stmt := R5A.r5B_2
theorem r3w3_J4_r5B_3 : R5A.r5B_3_stmt := R5A.r5B_3
theorem r3w3_J4_r5C_1 : R5A.r5C_1_stmt := R5A.r5C_1
theorem r3w3_J4_r5D : R5A.r5D_stmt := R5A.r5D
theorem r3w3_J4_r5I : R5A.r5I_stmt := R5A.r5I
theorem r3w3_J4_r5I_O : R5A.r5I_O_stmt := R5A.r5I_O
theorem r3w3_J4_r5I_cor : R5A.r5I_cor_stmt := R5A.r5I_cor
theorem r3w3_J4_r5C_5 : R5A.r5C_5_stmt := R5A.r5C_5
theorem r3w3_J4_r5A : R5A.r5A_stmt := R5A.r5A
theorem r3w3_J4_r5A_dec : R5A.r5A_dec_stmt := R5A.r5A_dec

/-! ## The barrier for orders on multisets of the lengths of the output blocks of transducers (`Z01.z01L`, `Z01.z01M`, `Z01.countMon`, corollaries `Z01.z01i1`, `Z01.z02L`) -/

theorem r3w3_J5_z01L : Z01.Z01L_stmt := Z01.z01L
theorem r3w3_J5_z01M : Z01.Z01M_stmt := Z01.z01M
theorem r3w3_J5_countMon : Z01.countMon_stmt.{u} := Z01.countMon
theorem r3w3_J5_z01i1 : Z01.Z01I1_stmt.{u, v} := Z01.z01i1
theorem r3w3_J5_z02L : Z01.Z02L_stmt := Z01.z02L
theorem r3w3_J5_f36a : Z01.F36a_stmt := Z01.f36a

/-! ## `R3/H1h`: the results of `R3/H1` in the form that allows halting classes (lemma 1, lemma 2, the times per class, theorem `H1h.y5_1_*` with halting) -/

theorem r3w3_J6_lemma1 : H1h.lemma1_stmt := H1h.PMapH.lemma1
theorem r3w3_J6_rep_indep : H1h.rep_indep_stmt := H1h.PMapH.rep_indep
theorem r3w3_J6_lemma2 : H1h.lemma2_stmt := H1h.lemma2
theorem r3w3_J6_return_unique : H1h.return_unique_stmt := H1h.return_unique
theorem r3w3_J6_y5_1_1 : H1h.y5_1_1_stmt := H1h.y5_1_1
theorem r3w3_J6_y5_1_2 : H1h.y5_1_2_stmt := H1h.y5_1_2
theorem r3w3_J6_y5_1_3 : H1h.y5_1_3_stmt := H1h.y5_1_3
theorem r3w3_J6_y5_1_4 : H1h.y5_1_4_stmt := H1h.y5_1_4
theorem r3w3_J6_bridge : H1h.bridge_stmt := H1h.bridge
/-- A stronger form: the bridge with the hypothesis of activity at each point added (the original form is its corollary). -/
theorem r3w3_J6_bridge_full : H1h.bridge_full_stmt := H1h.bridge_full
/-- A stronger form: "independent of the representative" with the agreement of the sequence of classes and of the class of the time $H$ added (the original form is its corollary). -/
theorem r3w3_J6_rep_indep_full : H1h.rep_indep_full_stmt := H1h.rep_indep_full
theorem r3w3_J6_bridge_return : H1h.bridge_return_stmt := H1h.bridge_return

/-! ## Theorem `OddNL.oddNL` without hypotheses (including the covering lemma `OddNL.coverL`) -/

theorem r3w3_J7_oddNL : H5.oddNL_stmt.{u} := OddNL.oddNL
theorem r3w3_J7_coverL : OddNL.coverL_stmt := OddNL.coverL
theorem r3w3_J7_coverL_suff : OddNL.coverL_suff_stmt := OddNL.coverL_suff
theorem r3w3_J7_coverL_n0one_false : OddNL.coverL_n0one_false_stmt := OddNL.coverL_n0one_false
theorem r3w3_J7_hypCoverL : H5.HypCoverL := OddNL.hypCoverL

/-! ## `R3/Z03` (conditional: the form with `MaynardThm34Hyp` as a hypothesis; not a main result) -/

theorem r3w3_J8_z03pCond : Z03.z03pCond_stmt := Z03.z03pCond
theorem r3w3_J8_z03skPrimeCond : Z03.z03skPrimeCond_stmt := Z03.z03skPrimeCond
theorem r3w3_J8_z03skCorCond : Z03.z03skCorCond_stmt := Z03.z03skCorCond
theorem r3w3_J8_z03note : Z03.z03note_stmt := Z03.z03note
theorem r3w3_J8_not_noAdm : ¬ Z03.MaynardThm34NoAdm := Z03.not_noAdm

/-! ## `R3/J9`: hypotheses that cannot be dropped (the statement becomes false, or it would refute the Collatz conjecture) and coefficients -/

theorem r3w3_J9_densS_noTrans : J9.densS_noTrans_stmt.{u} → ¬ F34.CollatzConj := J9.densS_noTrans_not_conj
theorem r3w3_J9_densSUp_noTrans : J9.densSUp_noTrans_stmt.{u} → ¬ F34.CollatzConj :=
  J9.densSUp_noTrans_not_conj
theorem r3w3_J9_r6blk_noTrans : J9.r6blk_noTrans_stmt.{u, v} → ¬ F34.CollatzConj := J9.r6blk_noTrans_not_conj
theorem r3w3_J9_r6bar_noTrans : J9.r6bar_noTrans_stmt.{u, v} → ¬ F34.CollatzConj := J9.r6bar_noTrans_not_conj
theorem r3w3_J9_F5_noSW : J9.F5_noSW_stmt → ¬ F34.CollatzConj := J9.F5_noSW_not_conj
theorem r3w3_J9_not_F5_noIncomp : ¬ J9.F5_noIncomp_stmt := J9.not_F5_noIncomp
theorem r3w3_J9_lex_not_wf : ¬ WellFounded (H2.lexProd J9.LR) := J9.lex_not_wf
theorem r3w3_J9_not_y5_2_J_noPow2 : ¬ J9.y5_2_J_noPow2_stmt := J9.not_y5_2_J_noPow2
theorem r3w3_J9_sharp_answer_noPow2 : J9.sharp_answer_noPow2_stmt → ¬ F34.CollatzConj :=
  J9.sharp_answer_noPow2_not_conj
theorem r3w3_J9_not_r6g_noX0 : ¬ J9.r6g_noX0_stmt := J9.not_r6g_noX0
/-! Refutations that do not assume the conjecture (`J9/NegLex.lean`, `NegF5.lean`, `NegY5.lean`).
Neither of the two parts of the strict weak order of F5 (transitivity, and transitivity of incomparability) can be dropped unconditionally.
For `H2.lexPre`, dropping transitivity while keeping the automaticity of the components breaks the well-foundedness part of the conclusion. The existence form of corollary `H1.y5_2`
breaks for `T` itself when `IsPow2Mult` is dropped (no proportional rank for any `J`). -/
theorem r3w3_J9_not_F5_noSW : ¬ J9.F5_noSW_stmt := J9.NegLex.not_F5_noSW
theorem r3w3_J9_not_F5_noTrans : ¬ J9.F5_noTrans_stmt := J9.NegF5.not_F5_noTrans
theorem r3w3_J9_not_lexPreWF_noTrans : ¬ J9.NegLex.lexPreWF_noTrans_stmt := J9.NegLex.not_lexPreWF_noTrans
theorem r3w3_J9_not_exists_condProp : ¬ ∃ J, H1.CondPropAt J9.gTP J := J9.NegY5.not_exists_condProp

theorem r3w3_J9_opt2_five : ∀ B n : ℕ, H5.FCount 2 B (· < ·) n ≤ 5 * n.choose (H5.kn n) := J9.opt2_five
theorem r3w3_J9_opt2_nine_half : ∀ B n : ℕ, 2 * H5.FCount 2 B (· < ·) n ≤ 9 * n.choose (H5.kn n) :=
  J9.opt2_nine_half

/-! ## Proposition `H3.lexpre` (the preorder form)

The statement `H3.lexpre_stmt` is proved directly (`R3/H3/LexPre.lean`);
it does not follow from `H2.lexPre` (the form with a strict weak order). -/

theorem r3w3_H3_lexpre : H3.lexpre_stmt.{u} := H3.lexpre

/-! ## The main theorem with hypotheses per base

The main theorem in the form with hypotheses per base (the descent is (H$_D$) in every base: decrease at **every later visit** to `D`; no transitivity for even bases,
transitivity for odd bases; not the form `DescRet` with only the first return). The main theorem of `Paper2.lean`,
`ClassAll.classHD_all` (`Paper2.r3w2_main_classHD_all`), is its corollary. For G5, the main form drops the class representative `d0 < 2^c`, and
the original form `H8.evenGuard` is its corollary (`H8.evenGuard_of_wide`). -/

theorem r3w3_main_classHD_base : ClassAll.classHD_base_stmt.{u} := ClassAll.classHD_base
theorem r3w3_main_classHD_all_of_base :
    ClassAll.classHD_base_stmt.{u} → ClassAll.classHD_all_stmt.{u} := ClassAll.classHD_all_of_base
theorem r3w3_H8_evenGuardWide : H8.evenGuardWide_stmt.{u} := H8.evenGuardWide
theorem r3w3_H8_evenGuard_of_wide : H8.evenGuardWide_stmt.{u} → H8.evenGuard_stmt.{u} :=
  H8.evenGuard_of_wide

/-! ## G4 as the theorem, G5 as its corollary

For each base, G4 (the guard hit) and G5 (the barrier for `D` containing a class, wide form) are equivalent (`H8.guard_iff`; parity is not used).
In this list G4 (`H8.guardHit`) is the theorem, and the wide form of G5, `evenHD` and the even-base part of the main theorem are its corollaries.
The open question for odd bases without transitivity is the same as "does G4 hold in odd bases?" (`H8.j10_iff_guardHitAt`). -/

theorem r3w3_H8_guardHit : H8.guardHit_stmt.{u} := H8.guardHit
theorem r3w3_H8_guard_iff (k : ℕ) : H8.guardHitAt_stmt.{u} k ↔ H8.classGuardAt_stmt.{u} k := H8.guard_iff k
theorem r3w3_H8_evenGuardWide_of_guardHit : H8.guardHit_stmt.{u} → H8.evenGuardWide_stmt.{u} :=
  H8.evenGuardWide_of_guardHit
theorem r3w3_H8_j10_iff {k : ℕ} (hodd : k % 2 = 1) :
    H8.classGuardAt_stmt.{u} k ↔ H8.guardHitAt_stmt.{u} k := H8.j10_iff_guardHitAt hodd

/-! ## `R3/TopFin`: leading-digit alignment when all lower sets are finite (lemmas of the second revision of the paper)

A part separate from the Lean route to the proposition for leading-digit alignment (`TopShort.prop_top`, which assumes well-foundedness). Finiteness of the lower sets is assumed instead of well-foundedness,
and irreflexivity is not assumed either. Every base $k \ge 2$. -/

theorem r3w3_IV40_topPump : TopFin.topPump_stmt.{u} := TopFin.topPump
theorem r3w3_IV40_topLen : TopFin.topLen_stmt.{u} := TopFin.topLen
theorem r3w3_IV40_topFin : TopFin.topFin_stmt.{u} := TopFin.topFin

/-! ## `R3/R5A`: the computability parts in forms equivalent to the paper's

Each stage is equivalent to a finite check (Lean's `Computable` is not used). -/

theorem r3w3_J4_truncRet_check : R5A.truncRet_check_stmt := R5A.truncRet_check_thm
theorem r3w3_J4_fineEdge_bound : R5A.fineEdge_bound_stmt := R5A.fineEdge_bound_thm
theorem r3w3_J4_FG_bound : R5A.FG_bound_stmt := R5A.FG_bound_thm
theorem r3w3_J4_LamMax_spec : R5A.LamMax_spec_stmt := R5A.LamMax_spec_thm
theorem r3w3_J4_r5D_cor : R5A.r5D_cor_stmt := R5A.r5D_cor_thm

/-! ## The base `TransCh.transCh` (the theorem used in `R3/F28a`) and `ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P` and the mirror corollaries

Corollary 2.3 of Matveev (2000) is made explicit in the statements as the hypothesis `TransCh.MatveevCor23Hyp`. `transCh_stmt` does not depend on Matveev.
The other statements of this group have the form `MatveevCor23Hyp → …`. -/

theorem r3w3_F28a_transCh : TransCh.transCh_stmt := ChainDio.transCh_thm
theorem r3w3_F40_matveev23 : TransCh.matveev23_stmt := ChainDio.matveev23_thm
theorem r3w3_F40_chainDioInhP : ChainDio.chainDioInhP_stmt := ChainDio.chainDioInhP_thm
theorem r3w3_F40_gP_mono : ChainDio.gP_mono_stmt := ChainDio.gP_mono_thm
theorem r3w3_F40_chainDioInhP_cell : ChainDio.chainDioInhP_cell_stmt := ChainDio.chainDioInhP_cell_thm
theorem r3w3_F40_chain3TP : ChainDio.chain3TP_stmt := ChainDio.chain3TP_thm
theorem r3w3_F40_chain23P : ChainDio.chain23P_stmt := ChainDio.chain23P_thm
theorem r3w3_F40_transChMirror : ChainDio.transChMirror_stmt := ChainDio.transChMirror_thm

/-! ## `R3/Q5UB`: upper bounds (propositions 1, 2, the order of the levels, `Q5UB.q5ub`, `Q5UB.q5usual`, the example $f$)

For the example $f$, "the whole formula is not optimal" is given mainly in the form equivalent to the paper, `exF_notopt_full`; the other form `exF_notopt` is its corollary.
**Entries weaker than the paper**: `r3w3_F4_exF_hwalk` ($h_{\mathrm{walk}}(f) > 0$) and
`r3w3_F4_exF_hwalk_third` ($h_{\mathrm{walk}}(f) \ge 1/3$) are only lower bounds, weaker than the value $h_{\mathrm{walk}}(f) = 1 - 1/\log_2 3 \approx 0.36907$ claimed in the written proof;
the equality of the value is not in Lean (the accompanying paper does not state the value as a fact).
The two optional statements (`exF_lev_zero_stmt`, `hinv_le_hwalk_stmt`) are not proved and are not listed here. -/

theorem r3w3_F4_lemma1 : Q5UB.lemma1_stmt := Q5UB.lemma1_thm
theorem r3w3_F4_lemma2 : Q5UB.lemma2_stmt := Q5UB.lemma2_thm
theorem r3w3_F4_lev_order : Q5UB.lev_order_stmt := Q5UB.lev_order_thm
theorem r3w3_F4_levAdm_exists : Q5UB.levAdm_exists_stmt := Q5UB.levAdm_exists_thm
theorem r3w3_F4_q5ub : Q5UB.q5ub_stmt := Q5UB.q5ub_thm
theorem r3w3_F4_q5ub_zero : Q5UB.q5ub_zero_stmt := Q5UB.q5ub_zero_thm
theorem r3w3_F4_q5usual : Q5UB.q5usual_stmt := Q5UB.q5usual_thm
theorem r3w3_F4_spec_growth : Q5UB.spec_growth_stmt := Q5UB.spec_growth_thm
theorem r3w3_F4_q5ub_G : Q5UB.q5ub_G_stmt := Q5UB.q5ub_G_thm
theorem r3w3_F4_q5usual_G : Q5UB.q5usual_G_stmt := Q5UB.q5usual_G_thm
theorem r3w3_F4_exF_hinv : Q5UB.exF_hinv_stmt := Q5UB.exF_hinv_thm
theorem r3w3_F4_exF_hwalk : Q5UB.exF_hwalk_stmt := Q5UB.exF_hwalk_thm
theorem r3w3_F4_exF_hwalk_third : Q5UB.exF_hwalk_third_stmt := Q5UB.exF_hwalk_third_thm
theorem r3w3_F4_exF_gap : Q5UB.exF_gap_stmt := Q5UB.exF_gap_thm
theorem r3w3_F4_exF_notopt : Q5UB.exF_notopt_stmt := Q5UB.exF_notopt_thm
theorem r3w3_F4_exF_notopt_full : Q5UB.exF_notopt_full_stmt := Q5UB.exF_notopt_full_thm

/-! ## `R3/LexMax`: LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`

`LexMax.aff_lb*` is given mainly in the form equivalent to the paper (`*_pos`, relations on the positive integers; `LexMax/AffPos.lean`); the other form is its corollary.
The two optional statements (`window_rate_stmt`, `cstar_lower_H4_stmt`) are not proved and are not listed here. -/

theorem r3w3_F36f_lexmax_order : LexMax.lexmax_order_stmt := LexMax.lexmax_order_thm
theorem r3w3_F36f_lexmax_machine : LexMax.lexmax_machine_stmt := LexMax.lexmax_machine_thm
theorem r3w3_F36f_lexmax_inO : LexMax.lexmax_inO_stmt := LexMax.lexmax_inO_thm
theorem r3w3_F36f_lexmax_fail : LexMax.lexmax_fail_stmt := LexMax.lexmax_fail_thm
theorem r3w3_F36f_lexmax_tail : LexMax.lexmax_tail_stmt := LexMax.lexmax_tail_thm
theorem r3w3_F36f_rho_half : LexMax.rho_half_stmt := LexMax.rho_half_thm
theorem r3w3_F36f_lexmax_cor : LexMax.lexmax_cor_stmt := LexMax.lexmax_cor_thm
theorem r3w3_F36f_lexmax_cor_num : LexMax.lexmax_cor_num_stmt := LexMax.lexmax_cor_num_thm
theorem r3w3_F36f_window_lb : LexMax.window_lb_stmt := LexMax.window_lb_thm
theorem r3w3_F36f_window_lb_strong : LexMax.window_lb_strong_stmt := LexMax.window_lb_strong_thm
theorem r3w3_F36f_window_ratio : LexMax.window_ratio_stmt := LexMax.window_ratio_thm
theorem r3w3_F36f_aff_lb1_pos : LexMax.aff_lb1_pos_stmt.{0} := LexMax.aff_lb1_pos_thm
theorem r3w3_F36f_aff_lb2_pos : LexMax.aff_lb2_pos_stmt.{0} := LexMax.aff_lb2_pos_thm
theorem r3w3_F36f_aff_lb2_explicit_pos : LexMax.aff_lb2_explicit_pos_stmt.{0} := LexMax.aff_lb2_explicit_pos_thm
theorem r3w3_F36f_lexmax_inAff : LexMax.lexmax_inAff_stmt := LexMax.lexmax_inAff_thm
theorem r3w3_F36f_aff_lb3_pos : LexMax.aff_lb3_pos_stmt := LexMax.aff_lb3_pos_thm
theorem r3w3_F36f_aff_lb1 : LexMax.aff_lb1_stmt.{0} := LexMax.aff_lb1_thm
theorem r3w3_F36f_aff_lb2 : LexMax.aff_lb2_stmt.{0} := LexMax.aff_lb2_thm
theorem r3w3_F36f_aff_lb2_explicit : LexMax.aff_lb2_explicit_stmt.{0} := LexMax.aff_lb2_explicit_thm
theorem r3w3_F36f_aff_lb3 : LexMax.aff_lb3_stmt := LexMax.aff_lb3_thm

/-! ### `Z50.claimA_stmt` and `Z50.claimB_stmt` of `R3/Z50`: the barrier for functions of the number of windows

Statements in `R3/Z50/Statements.lean` (all five equivalent to the paper).
`Z50.claimA_stmt`: window width $1 \le b \le 5$, an arbitrary function,
an arbitrary transitive irreflexive relation, descent at every step; `Z50.claimB_stmt`: window width $b \le 2$, $\Psi$ continuous at each point of $M_b$, a bounded wait, intensional. Base 2. -/

theorem r3w3_F44_claimA : Z50.claimA_stmt := Z50.claimA_holds
theorem r3w3_F44_claimA_real : Z50.claimA_real_stmt := Z50.claimA_real_holds
theorem r3w3_F44_claimA_IE : Z50.claimA_IE_stmt := Z50.claimA_IE_holds
theorem r3w3_F44_claimB : Z50.claimB_stmt := Z50.claimB_holds
theorem r3w3_F44 : Z50.f44_stmt := Z50.f44_holds

/-! ### `R3/F28b` (limits of the method: alternating chains, counting runs, the dichotomy of barriers)

Statements in `R3/F28b/Statements.lean` (all 17 are equivalent to the paper or stronger forms
following from the written proof). -/

theorem r3w3_F28b_shadowX : F28b.shadowX_stmt := F28b.shadowX_thm
theorem r3w3_F28b_step : F28b.step_stmt := F28b.step_thm
theorem r3w3_F28b_dense : F28b.dense_stmt := F28b.dense_thm
theorem r3w3_F28b_altChainL : F28b.altChainL_stmt := F28b.altChainL_thm
theorem r3w3_F28b_altChain : F28b.altChain_stmt := F28b.altChain_thm
theorem r3w3_F28b_altChainR : F28b.altChainR_stmt := F28b.altChainR_thm
theorem r3w3_F28b_transNot13 : F28b.transNot13_stmt := F28b.transNot13_thm
theorem r3w3_F28b_selfAvoidRB : F28b.selfAvoidRB_stmt := F28b.selfAvoidRB_thm
theorem r3w3_F28b_runCount : F28b.runCount_stmt := F28b.runCount_thm
theorem r3w3_F28b_rbBar : F28b.rbBar_stmt := F28b.rbBar_thm
theorem r3w3_F28b_rbBarOne : F28b.rbBarOne_stmt := F28b.rbBarOne_thm
theorem r3w3_F28b_dichoA : F28b.dichoA_stmt := F28b.dichoA_thm
theorem r3w3_F28b_dichoABar : F28b.dichoABar_stmt := F28b.dichoABar_thm
theorem r3w3_F28b_dichoB : F28b.dichoB_stmt := F28b.dichoB_thm
theorem r3w3_F28b_noAbsorb : F28b.noAbsorb_stmt := F28b.noAbsorb_thm
theorem r3w3_F28b_noAbsorb13 : F28b.noAbsorb13_stmt := F28b.noAbsorb13_thm
theorem r3w3_F28b_dichoIff : F28b.dichoIff_stmt := F28b.dichoIff_thm

/-! ### `R3/F28a` (chain lemmas, addable cells, corollaries of `TransCh.transCh`)

Statements in `R3/F28a/Statements.lean`
(all 32 are equivalent to the paper or correct forms stronger than the paper, except that `gPow_stmt` is weaker than the paper ($K_a$ is written existentially, which is enough for the use in barriers)).
The 18 statements of the form `MatveevCor23Hyp →` take the transcription of Corollary 2.3 of Matveev (2000)
as a hypothesis. -/

theorem r3w3_F28a_gammaA : F28a.gammaA_stmt := F28a.gammaA_thm
theorem r3w3_F28a_gammaB : F28a.gammaB_stmt := F28a.gammaB_thm
theorem r3w3_F28a_gammaC : F28a.gammaC_stmt := F28a.gammaC_thm
theorem r3w3_F28a_width3 : F28a.width3_stmt := F28a.width3_thm
theorem r3w3_F28a_width3_rate : F28a.width3_rate_stmt := F28a.width3_rate_thm
theorem r3w3_F28a_chainDio : F28a.chainDio_stmt := F28a.chainDio_thm
theorem r3w3_F28a_chainDio_cell : F28a.chainDio_cell_stmt := F28a.chainDio_cell_thm
theorem r3w3_F28a_chainDioInh : F28a.chainDioInh_stmt := F28a.chainDioInh_thm
theorem r3w3_F28a_gO_mono : F28a.gO_mono_stmt := F28a.gO_mono_thm
theorem r3w3_F28a_chainDioInh_cell : F28a.chainDioInh_cell_stmt := F28a.chainDioInh_cell_thm
theorem r3w3_F28a_chain3T : F28a.chain3T_stmt := F28a.chain3T_thm
theorem r3w3_F28a_chain3TEx : F28a.chain3TEx_stmt := F28a.chain3TEx_thm
theorem r3w3_F28a_chain23 : F28a.chain23_stmt := F28a.chain23_thm
theorem r3w3_F28a_chain4T : F28a.chain4T_stmt := F28a.chain4T_thm
theorem r3w3_F28a_chain4TEx : F28a.chain4TEx_stmt := F28a.chain4TEx_thm
theorem r3w3_F28a_transChExCells : F28a.transChExCells_stmt := F28a.transChExCells_thm
theorem r3w3_F28a_cFlat : F28a.cFlat_stmt := F28a.cFlat_thm
theorem r3w3_F28a_transChEx : F28a.transChEx_stmt := F28a.transChEx_thm
theorem r3w3_F28a_gAut : F28a.gAut_stmt.{v} := F28a.gAut_thm
theorem r3w3_F28a_gPow : F28a.gPow_stmt := F28a.gPow_thm
theorem r3w3_F28a_rich : F28a.rich_stmt := F28a.rich_thm
theorem r3w3_F28a_k3 : F28a.k3_stmt := F28a.k3_thm
theorem r3w3_F28a_k2 : F28a.k2_stmt := F28a.k2_thm
theorem r3w3_F28a_width_chainSparse : F28a.width_chainSparse_stmt := F28a.width_chainSparse_thm
theorem r3w3_F28a_win : F28a.win_stmt := F28a.win_thm
theorem r3w3_F28a_saPow : F28a.saPow_stmt := F28a.saPow_thm
theorem r3w3_F28a_saPowEx : F28a.saPowEx_stmt := F28a.saPowEx_thm
theorem r3w3_F28a_transChSA : F28a.transChSA_stmt := F28a.transChSA_thm
theorem r3w3_F28a_transChM : F28a.transChM_stmt := F28a.transChM_thm
theorem r3w3_F28a_trShort : F28a.trShort_stmt := F28a.trShort_thm
theorem r3w3_F28a_addCells : F28a.addCells_stmt.{v} := F28a.addCells_thm
theorem r3w3_F28a_addCellsSA : F28a.addCellsSA_stmt.{v} := F28a.addCellsSA_thm

/-! ### `R3/SRUp` (`SRUp.sr_*`, `SRUp.rho*_eq`: the construction $\prec^{\mathrm{SR}}$ in base 2 with least-significant-digit alignment and the rate $c = 1 - h(\log_3 2)$)

`sr_m1_stmt` contains the fact that $m_1 = 11$ does not depend on $\delta$.
The split of "the effective exponent 0.030" into a numerical part and a heuristic part is only in a docstring note. Statements in `R3/SRUp/Statements.lean`
(all 23 are equivalent to the paper or correct stronger forms as described in the docstrings). -/

theorem r3w3_F37_rho_eq : SRUp.rho_eq_stmt := SRUp.rho_eq_thm
theorem r3w3_F37_rhoStar_eq : SRUp.rhoStar_eq_stmt := SRUp.rhoStar_eq_thm
theorem r3w3_F37_rho_logb4 : SRUp.rho_logb4_stmt := SRUp.rho_logb4_thm
theorem r3w3_F37_lexmax_cor_half : SRUp.lexmax_cor_half_stmt := SRUp.lexmax_cor_half_thm
theorem r3w3_F37_cT_gt : SRUp.cT_gt_stmt := SRUp.cT_gt_thm
theorem r3w3_F37_sr_order : SRUp.sr_order_stmt := SRUp.sr_order_thm
theorem r3w3_F37_sr_machine : SRUp.sr_machine_stmt := SRUp.sr_machine_thm
theorem r3w3_F37_sr_inO : SRUp.sr_inO_stmt := SRUp.sr_inO_thm
theorem r3w3_F37_sr_H_le : SRUp.sr_H_le_stmt := SRUp.sr_H_le_thm
theorem r3w3_F37_sr_bound_le : SRUp.sr_bound_le_stmt := SRUp.sr_bound_le_thm
theorem r3w3_F37_sr_fail : SRUp.sr_fail_stmt := SRUp.sr_fail_thm
theorem r3w3_F37_sr_tail : SRUp.sr_tail_stmt := SRUp.sr_tail_thm
theorem r3w3_F37_rho_delta : SRUp.rho_delta_stmt := SRUp.rho_delta_thm
theorem r3w3_F37_sr_cor1 : SRUp.sr_cor1_stmt := SRUp.sr_cor1_thm
theorem r3w3_F37_sr_cor2 : SRUp.sr_cor2_stmt := SRUp.sr_cor2_thm
theorem r3w3_F37_sr_cor3 : SRUp.sr_cor3_stmt := SRUp.sr_cor3_thm
theorem r3w3_F37_sr_m1 : SRUp.sr_m1_stmt := SRUp.sr_m1_thm
theorem r3w3_F37_sr_cor3_explicit : SRUp.sr_cor3_explicit_stmt := SRUp.sr_cor3_explicit_thm
theorem r3w3_F37_sr_inAff : SRUp.sr_inAff_stmt := SRUp.sr_inAff_thm
theorem r3w3_F37_sr_aff_cor : SRUp.sr_aff_cor_stmt := SRUp.sr_aff_cor_thm
theorem r3w3_F37_cT_num : SRUp.cT_num_stmt := SRUp.cT_num_thm
theorem r3w3_F37_lam0_num : SRUp.lam0_num_stmt := SRUp.lam0_num_thm
theorem r3w3_F37_srC_num : SRUp.srC_num_stmt := SRUp.srC_num_thm

/-! ### `R3/PM2aX1` ((Seg↑$_E$) with least-significant-digit alignment, its leading-digit-aligned versions, corollaries and implications, the reading of $M_\uparrow$; statements in `PM2aX1/Statements.lean`) -/

theorem r3w3_X1_x14a : PM2aX1.x14a_stmt := PM2aX1.x14a
theorem r3w3_X1_x15a : PM2aX1.x15a_stmt := PM2aX1.x15a
theorem r3w3_X1_x15b : PM2aX1.x15b_stmt := PM2aX1.x15b
theorem r3w3_X1_x15d : PM2aX1.x15d_stmt := PM2aX1.x15d
theorem r3w3_X1_x16 : PM2aX1.x16_stmt.{u} := PM2aX1.x16
theorem r3w3_X1_x11 : PM2aX1.x11_stmt.{u} := PM2aX1.x11
theorem r3w3_X1_x11_empty : PM2aX1.x11_empty_stmt.{u} := PM2aX1.x11_empty
theorem r3w3_X1_x13 : PM2aX1.x13_stmt.{u} := PM2aX1.x13
theorem r3w3_X1_x14b_densS : PM2aX1.x14b_densS_stmt.{u} := PM2aX1.x14b_densS
theorem r3w3_X1_x14b_thmA : PM2aX1.x14b_thmA_stmt.{u} := PM2aX1.x14b_thmA
theorem r3w3_X1_x15c_core_low : PM2aX1.x15c_core_low_stmt.{u} := PM2aX1.x15c_core_low
theorem r3w3_X1_x12E : PM2aX1.x12E_stmt.{u} := PM2aX1.x12E
theorem r3w3_X1_x12 : PM2aX1.x12_stmt.{u} := PM2aX1.x12
theorem r3w3_X1_x13up : PM2aX1.x13up_stmt.{u} := PM2aX1.x13up
theorem r3w3_X1_x14b_propTop : PM2aX1.x14b_propTop_stmt.{u} := PM2aX1.x14b_propTop
theorem r3w3_X1_x14b_densSUp : PM2aX1.x14b_densSUp_stmt.{u} := PM2aX1.x14b_densSUp
theorem r3w3_X1_x15c_core_top : PM2aX1.x15c_core_top_stmt.{u} := PM2aX1.x15c_core_top
/-- (Seg↑) with least-significant-digit alignment (`F34.autoWFSegUp_stmt`). The same type as `PM2aX1.x11_empty_stmt` by definition. -/
theorem r3w3_X1_autoWFSegUp : F34.autoWFSegUp_stmt.{u} := PM2aX1.x11_empty

/-! ### `Z01b.fin`, `Z01b.res`, `Z01b.pw`, `Z01b.dec`, `Z01b.mp`, `Z01b.pw3_*` (subclasses of the DM orders on multisets of block lengths; statements in `Z01b/Statements.lean`, `Z01b/DecFull.lean`)

The synchronization theorem (only a proof sketch in the written proof) is not in this list. The counts, the stage shapes and the breakdown of `Z01b.pw3_*` (`pw3_counts_stmt` etc.)
are in Lean (`F48a/`, exhaustive checks by kernel evaluation; the three entries below). -/

theorem r3w3_F48_fin : Z01b.fin_stmt.{u, v} := Z01b.fin
theorem r3w3_F48_res : Z01b.res_stmt.{u} := Z01b.res
theorem r3w3_F48_pw : Z01b.pw_stmt.{u, v} := Z01b.pw
theorem r3w3_F48_layers : Z01b.layers_stmt.{u, v} := Z01b.layers
theorem r3w3_F48_dec : Z01b.dec_stmt.{u, v} := Z01b.dec
/-- The form of proposition `Z01b.dec` with the strength of the paper ((A) is regular, and the weight of $(\mathrm B_v)$ is $c_v(Tm) - c_v(m)$).
`r3w3_F48_dec` is its corollary (`Z01b.dec_of_dec_full`). -/
theorem r3w3_F48_dec_full : Z01b.dec_full_stmt.{u, v} := Z01b.dec_full
theorem r3w3_F48_mp : Z01b.mp_stmt.{u, v} := Z01b.mp
theorem r3w3_F48_pw3_close : Z01b.pw3_close_stmt.{u} := Z01b.pw3_close
/-- The core of this group (the conjunction of the seven statements above, universe 0). -/
theorem r3w3_F48_core : Z01b.F48core_stmt := Z01b.f48core
/-- The counts of theorem `Z01b.pw3_*` (part (a); with 1, 2, 3 states: 0, 0, 342 with stages, 0, 5, 784 in the bounded case with values, 1, 28, 2592 without values). -/
theorem r3w3_F48_pw3_counts : Z01b.pw3_counts_stmt := F48a.pw3_counts
/-- The stage shapes of theorem `Z01b.pw3_*` (part (a)). -/
theorem r3w3_F48_pw3_stage_shape : Z01b.pw3_stage_shape_stmt := F48a.pw3_stage_shape
/-- The breakdown of the terms 1, 2 of theorem `Z01b.pw3_*` (part (a); "monotone at each point" for the 248 finite ones means that the set of violations is finite: see the note in `Z01b/Statements.lean`). -/
theorem r3w3_F48_pw3_split : Z01b.pw3_split_stmt := F48a.pw3_split


/-! ### `R3/RatRd` (lemma 3$_b$: a transitive, forward well-founded relation represented by a rational reader does not go down from $x_a$ to $x_{a+e}$, in every base $b \ge 2$.
The orbit side is the family with $Q = 1$; statements in `RatRd/Statements.lean`)

The direction of well-foundedness is forward (`PosFwdWF`: no infinite forward chain). In the usual direction the claim is false, and the counterexample is `stdDirCounter`. -/

theorem r3w3_F20_lemma3b : RatRd.lemma3b_stmt.{u} := RatRd.lemma3b_holds
theorem r3w3_F20_lemma3bEps : RatRd.lemma3bEps_stmt.{u} := RatRd.lemma3bEps_holds
theorem r3w3_F20_lemma3bGen : RatRd.lemma3bGen_stmt.{u} := RatRd.lemma3bGen_holds
theorem r3w3_F20_coreK : RatRd.coreK_stmt.{u, v} := RatRd.coreK_holds
theorem r3w3_F20_lemma3bMSB : RatRd.lemma3bMSB_stmt.{u} := RatRd.lemma3bMSB_holds
theorem r3w3_F20_stdDirCounter : RatRd.stdDirCounter_stmt := RatRd.stdDirCounter_holds
theorem r3w3_F20_reduction : RatRd.reduction_stmt := RatRd.reduction_holds
theorem r3w3_F20_reductionDelta : RatRd.reductionDelta_stmt := RatRd.reductionDelta_holds
theorem r3w3_F20_shape : RatRd.shape_stmt := RatRd.shape_holds
theorem r3w3_F20_famThm : RatRd.famThm_stmt := RatRd.famThm_holds
theorem r3w3_F20_famCerts : RatRd.famCerts_stmt := RatRd.famCerts_holds
theorem r3w3_F20_orbitFam : RatRd.orbitFam_stmt.{u} := RatRd.orbitFam_holds
theorem r3w3_F20_orbitQ1b3 : RatRd.orbitQ1b3_stmt.{u} := RatRd.orbitQ1b3_holds
theorem r3w3_F20_orbitQ1b6 : RatRd.orbitQ1b6_stmt.{u} := RatRd.orbitQ1b6_holds


/-! ### `R3/Z41` (proportions of the family in the model of the abstraction graph: propositions `Z41.z41B`, `Z41.z41C` and their parts; statements in `Z41/Statements.lean`)

The proposition `Z41.z41Phi_stmt` (the written proof's certificate of a fixed point of the DP) is not used on the route taken and is not in Lean (downstream,
`z41PhiP_stmt` is proved by the generating function of the leaves). -/

theorem r3w3_F36i_z41B : Z41.z41B_stmt := Z41.z41B
theorem r3w3_F36i_z41B_mu : Z41.z41B_mu_stmt := Z41.z41B_mu
theorem r3w3_F36i_z41C : Z41.z41C_stmt := Z41.z41C
theorem r3w3_F36i_z41B_core : Z41.z41B_core_stmt := Z41.z41B_core
theorem r3w3_F36i_z41C_core : Z41.z41C_core_stmt := Z41.z41C_core
theorem r3w3_F36i_resRealized : Z41.resRealized_stmt := Z41.resRealized
theorem r3w3_F36i_resInvariant : Z41.resInvariant_stmt := Z41.resInvariant
theorem r3w3_F36i_z41_0pair : Z41.z41_0pair_stmt := Z41.z41_0pair
theorem r3w3_F36i_z41_1 : Z41.z41_1_stmt := Z41.z41_1
theorem r3w3_F36i_z41_2 : Z41.z41_2_stmt := Z41.z41_2
theorem r3w3_F36i_z41_3 : Z41.z41_3_stmt := Z41.z41_3
theorem r3w3_F36i_z41_3p : Z41.z41_3p_stmt := Z41.z41_3p
theorem r3w3_F36i_z41PhiP : Z41.z41PhiP_stmt := Z41.z41PhiP


/-! ### `R3/R5E`, first part (all of proposition `R5E.e2_*`, part 3 of corollary `R5E.e5_*`, (i)(iii) of proposition `R5E.e6`; statements in `R5E/Statements.lean`)

The group that uses measure-theoretic tools (lemma `R5E.e4_*`, parts 1, 2 of corollary `R5E.e5_*`, the rest of proposition `R5E.e6`) is in the next section. The `…_cond_stmt` of `R5E`
(the forms with `R5E.r5F_1_stmt`, `R5E.r5H_1_stmt` and `R5E.r5L_2b_stmt` as hypotheses) are conditional and are not listed as theorems. -/

theorem r3w3_F47_O_paper : R5E.O_paper_stmt := R5E.O_paper_thm
theorem r3w3_F47_halts_iff : R5E.halts_iff_stmt := R5E.halts_iff_thm
theorem r3w3_F47_e2_1 : R5E.e2_1_stmt := R5E.e2_1_thm
theorem r3w3_F47_e2_2 : R5E.e2_2_stmt := R5E.e2_2_thm
theorem r3w3_F47_e2_3 : R5E.e2_3_stmt := R5E.e2_3_thm
theorem r3w3_F47_e2_4 : R5E.e2_4_stmt := R5E.e2_4_thm
theorem r3w3_F47_e5_3 : R5E.e5_3_stmt := R5E.e5_3_thm
theorem r3w3_F47_e6_unc : R5E.e6_unc_stmt := R5E.e6_unc_thm

/-! ### `R3/R5E`, second part (parts 1, 2 of lemma `R5E.e4_*`, parts 1, 2 of corollary `R5E.e5_*`, proposition `R5E.e6`, and the measure forms `R5E.r5F_1_stmt`, `R5E.r5H_1_stmt`, `R5E.r5L_2b_stmt`)

The measure-theoretic tools (Garsia's maximal ergodic inequality, the pointwise Birkhoff theorem, Kac, coboundaries, the time-reversed measure) are not in Mathlib, so they were built from scratch
(modules `U_GAR`, `U_BUP`, `U_BIRK`, `U_KAC`, `U_COB`, `U_REV1`, `U_REV2` of `R3/R5E`). `R5E.r5H_1_stmt` has the same statement as `R5N.r5H1M` and is a wrapper of it.
For `R5E.r5F_1_stmt`, the upper bound and the existence of the maximum come from the combinatorial form of `R3/R5N` and the bridge `R5N.freqSet_bridge`, and the existence of an ergodic maximizing measure
(`f1_exists_ergodic`) is shown by the intersection of closed sets that maximize the values on cylinders in turn (Krein–Milman is not applied to measures).
The `…_cond_stmt` forms are not listed, since the upstream results hold without conditions. -/

theorem r3w3_F47_r5F_1 : R5E.r5F_1_stmt := R5E.r5F_1_thm
theorem r3w3_F47_r5H_1 : R5E.r5H_1_stmt := R5E.r5H_1_thm
theorem r3w3_F47_r5L_2b : R5E.r5L_2b_stmt := R5E.UE5.r5L_2b_holds
theorem r3w3_F47_e4_1 : R5E.e4_1_stmt := R5E.e4_1_thm
theorem r3w3_F47_e4_2 : R5E.e4_2_stmt := R5E.e4_2_thm
theorem r3w3_F47_e5_1 : R5E.e5_1_stmt := R5E.e5_1_thm
theorem r3w3_F47_e5_2 : R5E.e5_2_stmt := R5E.e5_2_thm
theorem r3w3_F47_e6 : R5E.e6_stmt := R5E.e6_thm

/-! ### `R3/LevL` (proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`; statements in `LevL/Statements.lean`)

Proposition `LevL.lev_stmt` is the form restricted to the letter-wise packing `convL`. With the written proof's (C1)(C2) taken literally, its part (c) is false, and the counterexample is `levC12_false`
(because a lemma of the written proof implicitly uses letter-wise packing). (a)(b) of the statement are weaker than the written proof's (what holds under (C1)(C2) alone
is restricted to `convL`). `transNeeded` does not contain $e^* \ge 2$, so the stronger form `transNeededFull`, which also contains facts about the graph of the same map, is added. -/

theorem r3w3_F27_thmL : LevL.thmL_stmt := LevL.thmL_holds
theorem r3w3_F27_lemE : LevL.lemE_stmt := LevL.lemE_holds
theorem r3w3_F27_thmL_eStar : LevL.thmL_eStar_stmt := LevL.thmL_eStar_holds
theorem r3w3_F27_lev : LevL.lev_stmt := LevL.lev_holds
theorem r3w3_F27_levNat : LevL.levNat_stmt := LevL.levNat_holds
theorem r3w3_F27_levC12_false : LevL.levC12_false_stmt := LevL.levC12_false_holds
theorem r3w3_F27_band : LevL.band_stmt := LevL.band_holds
theorem r3w3_F27_min : LevL.min_stmt := LevL.min_holds
theorem r3w3_F27_min_ge3 : LevL.min_ge3_stmt := LevL.min_ge3_holds
theorem r3w3_F27_t280 : LevL.t280_stmt := LevL.t280_holds
theorem r3w3_F27_transNeeded : LevL.transNeeded_stmt := LevL.transNeeded_holds
theorem r3w3_F27_transNeededFull : LevL.transNeededFull_stmt := LevL.transNeededFull_holds

/-! ### `R3/R5N`, group (ii) (combinatorial forms; statements in `R5N/Statements.lean`)

Part 1 of `R5N.r5N_*` (combinatorial form), part 2, note 1, `R5N.r5M`, `R5N.r5J`, `R5N.r5F1*` (combinatorial form), part 1 of `R5N.r5L_*` (combinatorial form), `R5N.r5Lp` (combinatorial form and
its algebraic form), `R5N.r5O` (combinatorial form and its context-free form), part 2 of `R5N.r5Lpp_*`. External theorems appear in the statements only as hypotheses weakened to the forms used:
for the algebraic form, "the logarithms of the primes of $\mathcal P \cup \{p\}$ are linearly independent over the algebraic numbers" (`BakerPrimesOn`); for the context-free form,
"the closure of the word frequencies of an $\varepsilon$-free context-free language is a rational polyhedron" (`ParikhHullHyp`). That each follows from the original `BakerHyp` (the general form of
Baker's theorem) and `ParikhHyp` (Parikh's theorem), respectively, is also proved in Lean (the three entries below, and two corollaries in the form with the original hypotheses).
The measure forms (groups (iii) to (v)) are in a section below. -/

theorem r3w3_F31b_N_1C : R5N.r5N_1C_stmt := R5N.r5N_1C
theorem r3w3_F31b_N_2 : R5N.r5N_2_stmt := R5N.r5N_2
theorem r3w3_F31b_N_note1 : R5N.r5N_note1_stmt := R5N.r5N_note1
theorem r3w3_F31b_M : R5N.r5M_stmt := R5N.r5M
theorem r3w3_F31b_J : R5N.r5J_stmt := R5N.r5J
theorem r3w3_F31b_F1C : R5N.r5F1C_stmt := R5N.r5F1C
theorem r3w3_F31b_L_1C : R5N.r5L_1C_stmt := R5N.r5L_1C
theorem r3w3_F31b_LpC : R5N.r5LpC_stmt := R5N.r5LpC
theorem r3w3_F31b_Lp_algC : R5N.r5Lp_algC_stmt := R5N.r5Lp_algC
theorem r3w3_F31b_OC : R5N.r5OC_stmt := R5N.r5OC
theorem r3w3_F31b_O_cf : R5N.r5O_cf_stmt := R5N.r5O_cf
theorem r3w3_F31b_Lpp_2 : R5N.r5Lpp_2_stmt := R5N.r5Lpp_2
theorem r3w3_F31b_bakerPrime_of_baker : R5N.bakerPrimeHyp_of_bakerHyp_stmt := R5N.bakerPrimeHyp_of_bakerHyp
theorem r3w3_F31b_parikhHull_of_parikh : R5N.parikhHull_of_parikh_stmt := R5N.parikhHull_of_parikh
theorem r3w3_F31b_parikhHull_of_pump : R5N.parikhHull_of_pump_stmt := R5N.parikhHull_of_pump

/-- The algebraic form of `R5N.r5Lp` (combinatorial form), stated with the original hypothesis `BakerHyp`. -/
theorem r3w3_F31b_Lp_algC_ofBaker :
    ∀ (p K M' : ℕ) (G : R5A.P2Map p K M'), R5N.BakerHyp → R5N.IsAlgPolytope (R5N.USetC G) → ¬ G.InO :=
  R5N.r5Lp_algC_ofBaker R5N.r5Lp_algC

/-- The context-free form of `R5N.r5O`, stated with the original hypothesis `ParikhHyp`. -/
theorem r3w3_F31b_O_cf_ofParikh :
    ∀ (p K M' : ℕ) (G : R5A.P2Map p K M'), R5N.ParikhHyp →
      Language.IsContextFree (show Language (Fin (p ^ K * M')) from {W | R5N.PerWord G W}) → ¬ G.InO :=
  R5N.r5O_cf_ofParikh R5N.r5O_cf

/-! ### `R3/R5N`, groups (iii) to (v) (`R5N.r5H1*`, the combinatorial form of part 2 of `R5N.r5L_*`, parts 1, 3 of `R5N.r5Lpp_*`, the bridge between measures and combinatorics, the measure forms)

The measure forms are obtained by transferring the combinatorial forms through the bridge `freqSet_bridge` (`FreqSet` of `R3/R5E` = `FreqSetC`, Prokhorov compactness and periodic measures)
(a route different from the paper's route through Birkhoff, ergodic decomposition and Kac). The measure form `r5F1M` of `R5N.r5F1*` does not contain the term on the existence of an ergodic maximizing
measure (that term is the module `U_F1B` of `R3/R5E`, second part). As in group (ii), the external hypotheses are weakened to the forms used and placed in the statements. -/

theorem r3w3_F31b_H1C : R5N.r5H1C_stmt := R5N.r5H1C
theorem r3w3_F31b_L_2C : R5N.r5L_2C_stmt := R5N.r5L_2C
theorem r3w3_F31b_L_bakerC : R5N.r5L_bakerC_stmt := R5N.r5L_bakerC
theorem r3w3_F31b_Lpp_1 : R5N.r5Lpp_1_stmt := R5N.r5Lpp_1
theorem r3w3_F31b_Lpp_3 : R5N.r5Lpp_3_stmt := R5N.r5Lpp_3
theorem r3w3_F31b_freqSet_bridge : R5N.freqSet_bridge_stmt := R5N.freqSet_bridge
theorem r3w3_F31b_N_1 : R5N.r5N_1_stmt := R5N.r5N_1
theorem r3w3_F31b_O : R5N.r5O_stmt := R5N.r5O
theorem r3w3_F31b_Lp : R5N.r5Lp_stmt := R5N.r5Lp
theorem r3w3_F31b_Lp_alg : R5N.r5Lp_alg_stmt := R5N.r5Lp_alg
theorem r3w3_F31b_L_1 : R5N.r5L_1_stmt := R5N.r5L_1
theorem r3w3_F31b_L_2 : R5N.r5L_2_stmt := R5N.r5L_2
theorem r3w3_F31b_L_baker : R5N.r5L_baker_stmt := R5N.r5L_baker
theorem r3w3_F31b_H1M : R5N.r5H1_stmt := R5N.r5H1M
theorem r3w3_F31b_F1M : R5N.r5F1M_stmt := R5N.r5F1M

/-- The algebraic form of `R5N.r5Lp` (measure form), stated with the original hypothesis `BakerHyp`. -/
theorem r3w3_F31b_Lp_alg_ofBaker :
    ∀ (p K M' : ℕ) (G : R5A.P2Map p K M'), R5N.BakerHyp → R5N.IsAlgPolytope (R5E.USet G) → ¬ G.InO :=
  R5N.r5Lp_alg_ofBaker R5N.r5Lp_alg

/-- The note on proposition `R5N.r5L_*` (measure form), stated with the original hypothesis `BakerHyp`. -/
theorem r3w3_F31b_L_baker_ofBaker :
    ∀ (p K M' : ℕ) (G : R5A.P2Map p K M') (ν : MeasureTheory.Measure (ℕ → Fin (p ^ K * M'))), R5N.BakerHyp → G.InO →
      R5E.IsErgMax G ν →
      ¬ ∃ (t : ℝ) (β : ℕ → ℝ), (∀ P ∈ R5N.PSet G, IsAlgebraic ℚ (β P)) ∧ (∃ P ∈ R5N.PSet G, β P ≠ 0) ∧
        ∀ P ∈ R5N.PSet G, R5N.phiLin G (R5E.freq ν) P = t * β P :=
  R5N.r5L_baker_ofBaker R5N.r5L_baker

/-- The note on proposition `R5N.r5L_*` (combinatorial form), stated with the original hypothesis `BakerHyp`. -/
theorem r3w3_F31b_L_bakerC_ofBaker :
    ∀ (p K M' : ℕ) (G : R5A.P2Map p K M') (x : Fin (p ^ K * M') → ℝ), R5N.BakerHyp → G.InO → R5N.IsMaxFreqC G x →
      ¬ ∃ (t : ℝ) (β : ℕ → ℝ), (∀ P ∈ R5N.PSet G, IsAlgebraic ℚ (β P)) ∧ (∃ P ∈ R5N.PSet G, β P ≠ 0) ∧
        ∀ P ∈ R5N.PSet G, R5N.phiLin G x P = t * β P :=
  R5N.r5L_bakerC_ofBaker R5N.r5L_bakerC


/-! ## `R3/G1`: $R_T$ satisfies `DescRet`, and the `DescRet` version of the barrier with transitivity dropped would refute the Collatz conjecture ($D = \mathbb N$)

The content of the correction of an error in the second revision of the paper (why (H$_D$) or transitivity is needed in the hypotheses of the theorem), as a Lean proposition.
For $D = \mathbb N$ the return time is only 1, and `DescRet Set.univ R` is the same as descent at every step (`G1.descRet_univ_iff`). -/

theorem r3w3_G1_rT_descRet : G1.rT_descRet_stmt := G1.rT_descRet
theorem r3w3_G1_rK_descRet : G1.rK_descRet_stmt := G1.rK_descRet
theorem r3w3_G1_descRetUniv_iff : G1.descRetUniv_iff_stmt := G1.descRetUniv_iff
theorem r3w3_G1_descRetUniv_barrier : G1.descRetUniv_barrier_stmt := G1.descRetUniv_barrier
theorem r3w3_G1_descRetUniv_barrier_K : G1.descRetUniv_barrier_K_stmt := G1.descRetUniv_barrier_K


/-! ## The pumping lemma for context-free languages (a proof of `R5N.CFPumpHyp`), and the unconditional form of the "in particular" of corollary `R5N.r5O`

The external hypothesis `ParikhHullHyp` is removed by a pumping lemma on Mathlib's `Language.IsContextFree`
(a route not through Chomsky normal form: the predicate `CFPump.Gen` for forests with sizes, and the pigeonhole principle on the sets of ancestors along a path).
The statement of `CFPumpHyp` is not changed (`cfPump_stmt` is `R5N.CFPumpHyp` itself). The listed form is the unconditional `r5O_cf_uncond`;
the forms with `ParikhHullHyp`, `ParikhHyp` as hypotheses (`r3w3_F31b_O_cf`, `r3w3_F31b_O_cf_ofParikh` above) are its corollaries, mentioned only in notes. -/

theorem r3w3_B15_pumpGrammar : CFPump.pumpGrammar_stmt := CFPump.pumpGrammar
theorem r3w3_B15_cfPump : R5N.CFPumpHyp := CFPump.cfPump
theorem r3w3_B15_parikhHull : R5N.ParikhHullHyp := R5N.parikhHull_of_pump CFPump.cfPump
theorem r3w3_B15_O_cf_uncond : CFPump.r5O_cf_uncond_stmt := CFPump.r5O_cf_uncond
theorem r3w3_B15_O_cf_of_uncond : CFPump.r5O_cf_of_uncond_stmt := CFPump.r5O_cf_of_uncond

/-! ## `R3/F22a`: growing waits (`F22a.TW_stmt`, `F22a.PW_stmt`, `F22a.LW_stmt`, `F22a.LWp_stmt`, the corollary `cor61_stmt`) and the strongest form

Source: the written proofs of these theorems.

The listed form is the strongest form `lwAll` (every even base $k \ge 2$, least-significant-digit alignment with □ padding, failures of $n$ steps at width $n$; it follows from `R3.H5.cnt` and
the transfer `zeroOfBox`), and the paper's forms `LWp_stmt`, `LW_stmt`, the corollary `cor61_stmt` and `PW_stmt` are its corollaries. The leading-digit-aligned `TWtop_stmt` takes a separate route (four modules).
The zero-padded forms (`*0`) are corollaries of the □-padded forms. Prior work: for the bases $2^e$, these are contained, via simulation, in Theorems 11 and 12 of Mangano's manuscript;
the other cases here are `TW_stmt`, `LW_stmt`, `LWp_stmt` for the even bases that are not powers of 2, and `PW_stmt` for the bases $2^e3^c$. -/

theorem r3w3_F22a_lwAll : F22a.lwAll_stmt.{u} := F22a.lwAll
theorem r3w3_F22a_lwAll0 : F22a.lwAll0_stmt.{u} := F22a.lwAll0_of_cnt H5.cnt
theorem r3w3_F22a_tw : F22a.TW_stmt.{u} := F22a.tw
theorem r3w3_F22a_twTop : F22a.TWtop_stmt.{u} := F22a.twTop
theorem r3w3_F22a_pw : F22a.PW_stmt.{u} := F22a.pw
theorem r3w3_F22a_lw : F22a.LW_stmt.{u} := F22a.lw
theorem r3w3_F22a_lwp : F22a.LWp_stmt.{u} := F22a.lwp
theorem r3w3_F22a_cor61 : F22a.cor61_stmt.{u} := F22a.cor61
theorem r3w3_F22a_pw0 : F22a.PW0_stmt.{u} := F22a.pw0
theorem r3w3_F22a_lw0 : F22a.LW0_stmt.{u} := F22a.lw0
theorem r3w3_F22a_lwp0 : F22a.LWp0_stmt.{u} := F22a.lwp0

/-! ## Examples for `R3/F9ex`: even for transitive well-founded relations, neither of the classes for least-significant-digit and leading-digit alignment contains the other

Only the examples are in Lean (the direction of the equivalence, a shift lemma of the written proof, is not included).
Every base $k \ge 2$.
Prior work: for base 2, the direction from least-significant-digit to leading-digit alignment is in Theorems 6 and 7 of Mangano's manuscript (for a different relation); the other cases are related to prior work as well, and none is claimed as original. -/

theorem r3w3_F9_lowNotTop : F9ex.f9LowNotTop_stmt.{u} := F9ex.f9LowNotTop
theorem r3w3_F9_topNotLow : F9ex.f9TopNotLow_stmt.{u} := F9ex.f9TopNotLow
theorem r3w3_F9_exII : F9ex.exII_stmt.{u} := F9ex.exII_proof
theorem r3w3_F9_exI : F9ex.exI_stmt.{u} := F9ex.exI_proof

/-! ## `R3/F3` (`F3.q1band`, corollary `F3.q1wait`) and `R3/F8a` (`F8a.topband`, corollary `F8a.topwait`): failures of $r$ steps within a band

Source: the written proofs of `F3.q1band` and of `F8a.topband`.

Every base $k \ge 2$. The strongest forms are about relations on the positive integers (`AutoOn`, `TransPos`, `WFPos` of `R3/F22a`); `R3/F3` uses blank padding.
The paper's forms (zero padding, `RelRecognizedBy`, `RelRecognizedTop` on `ℕ`) are corollaries (`*0`, `*Rec`). The band constants are the paper's
(least-significant-digit alignment: $(4N)^r$, leading-digit alignment: $((2k+2)N)^r$). The $x$-form `q1waitLogLog` of the corollary ($c' < 1/\ln(4N)$) is a reformulation in the written proof of `F3.q1band`, and
`topwaitLogLog` is an additional corollary, not in the written proof of `F8a.topband`.
Prior work: for base 2, Corollary 9 of Mangano's manuscript; for the bases $2^e$ the form follows by simulation. The other cases here are the band and wait claims for bases that are not powers of 2,
and the explicit constants in terms of the base $k$ and the number of states $N$. For bases 2 and $2^e$ the wait forms of the prior work are stronger, so they are not main results here. -/

theorem r3w3_F3_q1band : F3.q1band_stmt.{u} := F3.q1band
theorem r3w3_F3_q1band0 : F3.q1band0_stmt.{u} := F3.q1band0
theorem r3w3_F3_q1bandRec : F3.q1bandRec_stmt.{u} := F3.q1bandRec
theorem r3w3_F3_q1wait : F3.q1wait_stmt.{u} := F3.q1wait
theorem r3w3_F3_q1wait0 : F3.q1wait0_stmt.{u} := F3.q1wait0
theorem r3w3_F3_q1waitRec : F3.q1waitRec_stmt.{u} := F3.q1waitRec
theorem r3w3_F3_q1waitLog : F3.q1waitLog_stmt.{u} := F3.q1waitLog
theorem r3w3_F3_q1waitLogLog : F3.q1waitLogLog_stmt.{u} := F3.q1waitLogLog
theorem r3w3_F8a_topband : F8a.topband_stmt.{u} := F8a.topband
theorem r3w3_F8a_topbandRec : F8a.topbandRec_stmt.{u} := F8a.topbandRec
theorem r3w3_F8a_topwait : F8a.topwait_stmt.{u} := F8a.topwait
theorem r3w3_F8a_topwaitRec : F8a.topwaitRec_stmt.{u} := F8a.topwaitRec
theorem r3w3_F8a_topwaitLog : F8a.topwaitLog_stmt.{u} := F8a.topwaitLog
theorem r3w3_F8a_topwaitLogLog : F8a.topwaitLogLog_stmt.{u} := F8a.topwaitLogLog

end Collatz.Buchi.R3.Paper3
