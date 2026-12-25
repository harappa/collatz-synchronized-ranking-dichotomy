import CollatzProof.Buchi.R3.F12.F2
import CollatzProof.Buchi.R3.F12.F1C
import CollatzProof.Buchi.R3.F34.TopSeg
import CollatzProof.Buchi.R3.F34.Z16Seg
import CollatzProof.Buchi.R3.F34.AccWin
import CollatzProof.Buchi.R3.F34.Order
import CollatzProof.Buchi.R3.F56.Main
import CollatzProof.Buchi.R3.F7.Main
import CollatzProof.Buchi.R3.C.Main

/-!
# Theorems of the accompanying paper (first list)

The Lean theorems are listed in one place, named by the groups F1 to F7 and by the names of the statements
in `Statements.lean`:
`theorem r3_<group>_<statement name> : <statement> := <theorem>`. Every statement is frozen in the `Statements.lean` of its group,
and has been compared independently with the list of written claims.
The group C (`R3/C/`, `r3_C_*`) contains results of the second revision of the paper that had no Lean proof. (Seg↑) with least-significant-digit alignment (`F34.autoWFSegUp_stmt`) is not in this list; it is listed in `Paper3.lean` (`r3w3_X1_autoWFSegUp`).

`lake env leanchecker --fresh CollatzProof.Buchi.R3.Paper` rechecks all declarations of this closure with the kernel.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Paper

universe u v

/-! ## F1: `F12.thm3k` and corollaries (bases that are not powers of 2) -/

theorem r3_F1_thm3k : F12.thm3k_stmt.{u} := F12.thm3k
theorem r3_F1_cor3k_disj : F12.cor3k_disj_stmt.{u} := F12.cor3k_disj_of_thm3k F12.thm3k
theorem r3_F1_cor3k_auto : F12.cor3k_auto_stmt.{u} := F12.cor3k_auto_of_disj r3_F1_cor3k_disj
theorem r3_F1_cor3k_each : F12.cor3k_each_stmt.{u} := F12.cor3k_each_of_auto r3_F1_cor3k_auto
theorem r3_F1_cor3k_Mfull : F12.cor3k_Mfull_stmt.{u} := F12.cor3k_Mfull_of_auto r3_F1_cor3k_auto
theorem r3_F1_cor3k_Mfull_each : F12.cor3k_Mfull_each_stmt.{u} :=
  F12.cor3k_Mfull_each_of_Mfull r3_F1_cor3k_Mfull

/-! ## F2: `F12.thm2sharp` (irreflexive; bases that are not powers of 2) and corollaries -/

theorem r3_F2_thm2sharp : F12.thm2sharp_stmt.{u} := F12.thm2sharp
theorem r3_F2_cor2sharp : F12.cor2sharp_stmt.{u} := F12.cor2sharp_of_thm2sharp F12.thm2sharp

/-! ## F3: forms of descent on segments

(Seg′), (Seg$_D$′), (`F34.Seg4P`) are descents at each end point of a segment and, like (H$_D$), impose **every later visit** (all `s ≥ 1`).
Transitivity is not assumed. The form with only the first return (`DescRet`) is `F56.q4even` of F5, which has transitivity as a hypothesis. -/

theorem r3_F3_propTopSeg : F34.propTopSeg_stmt.{u} := F34.propTopSeg
theorem r3_F3_autoWFSegP : F34.autoWFSegP_stmt.{u} := F34.autoWFSegP
theorem r3_F3_z16SegP : F34.z16SegP_stmt.{u} := F34.z16SegP
theorem r3_F3_z16Seg : F34.z16Seg_stmt.{u} := F34.z16Seg
theorem r3_F3_accSeg : F34.accSeg_stmt.{u} := F34.accSeg
theorem r3_F3_syrSeg : F34.syrSeg_stmt.{u} := F34.syrSeg
theorem r3_F3_windowCh : F34.windowCh_stmt.{u} := F34.windowCh
theorem r3_F3_windowChExists : F34.windowChExists_stmt.{u} := F34.windowChExists
theorem r3_F3_thresholdSeg : F34.thresholdSeg_stmt.{u} := F34.thresholdSeg

/-! ## F4: propositions on $R_T$ -/

theorem r3_F4_orderRecLow : F34.orderRecLow_stmt := F34.orderRecLow
theorem r3_F4_orderRecTop : F34.orderRecTop_stmt := F34.orderRecTop
theorem r3_F4_orderWF : F34.orderWF_stmt := F34.orderWF
theorem r3_F4_orderK : F34.orderK_stmt := F34.orderK
theorem r3_F4_orderK0 : F34.orderK0_stmt := F34.orderK0
theorem r3_F4_orderExists : F34.orderExists_stmt := F34.orderExists
theorem r3_F4_orderExistsAll : F34.orderExistsAll_stmt := F34.orderExistsAll

/-! ## F5: return maps (least-significant-digit alignment)

There are two forms of descent. The theorems `thm0` to `thm3` are negations of (H$_D$) (`F56.HD`: decrease at **every later visit** to `D`)
and assume transitivity. `F56.q4even` (also `q4even_paper`, `q4evenBdd`) is the negation of `DescRet` (decrease only at the **first return**
to `D`) and **has transitivity as a hypothesis of the same statement** (with transitivity, `F56.descHD` gives `DescRet` ⇒ (H$_D$)). -/

theorem r3_F5_thm0 : F56.thm0_stmt.{u} := F56.thm0
theorem r3_F5_thm1 : F56.thm1_stmt.{u} := F56.thm1
theorem r3_F5_thm2 : F56.thm2_stmt.{u} := F56.thm2
theorem r3_F5_thm3 : F56.thm3_stmt.{u} := F56.thm3
theorem r3_F5_q4even : F56.q4even_stmt.{u} := F56.q4even
theorem r3_F5_q4even_paper : F56.q4even_paper_stmt.{u, v} := F56.q4even_paper
theorem r3_F5_q4evenBdd : F56.q4evenBdd_stmt.{u} := F56.q4evenBdd

/-! ## F6: the leading-digit-aligned group

`btopGen` is the negation of (H$_D$) (every later visit) and does not assume transitivity. `btop`, `q4evenTop`, `q4evenTop_paper` are
negations of `DescRet` (the first return) and have transitivity as a hypothesis. `wtop` is with transitivity. -/

theorem r3_F6_wtop : F56.wtop_stmt.{u} := F56.wtop
theorem r3_F6_btop : F56.btop_stmt.{u} := F56.btop
theorem r3_F6_btopGen : F56.btopGen_stmt.{u} := F56.btopGen
theorem r3_F6_q4evenTop : F56.q4evenTop_stmt.{u} := F56.q4evenTop
theorem r3_F6_q4evenTop_paper : F56.q4evenTop_paper_stmt.{u, v} := F56.q4evenTop_paper

/-! ## F7: an extension of the dichotomy for synchronous rank functions -/

theorem r3_F7_bridge : F7.bridge_stmt := F7.bridge
theorem r3_F7_bridge_onto : F7.bridge_onto_stmt := F7.bridge_onto
theorem r3_F7_ab_gen : F7.ab_gen_stmt.{u} := F7.ab_gen
theorem r3_F7_ab_gen_exists : F7.ab_gen_exists_stmt := F7.ab_gen_exists
theorem r3_F7_ca_gen : F7.ca_gen_stmt := F7.ca_gen
theorem r3_F7_ca_nd : F7.ca_nd_stmt := F7.ca_nd
theorem r3_F7_rel_i : F7.rel_i_stmt := F7.rel_i
theorem r3_F7_rel_ii : F7.rel_ii_stmt := F7.rel_ii
theorem r3_F7_rel_iii : F7.rel_iii_stmt := F7.rel_iii
theorem r3_F7_rel_reading : F7.rel_reading_stmt := F7.rel_reading
theorem r3_F7_z44_B1 : F7.z44_B1_stmt := F7.z44_B1
theorem r3_F7_z44_B2 : F7.z44_B2_stmt := F7.z44_B2
theorem r3_F7_z44_B3 : F7.z44_B3_stmt := F7.z44_B3
theorem r3_F7_z44_D : F7.z44_D_stmt := F7.z44_D
theorem r3_F7_z44_D_halt : F7.z44_D_halt_stmt := F7.z44_D_halt
theorem r3_F7_z44_cex : F7.z44_cex_stmt := F7.z44_cex
theorem r3_F7_z44_cex_detail : F7.z44_cex_detail_stmt := F7.z44_cex_detail

/-! ## C: results of the second revision of the paper that had no Lean proof -/

theorem r3_C_lem26 : C.lem26_stmt.{u} := C.lem26
theorem r3_C_lem27b : C.lem27b_stmt := C.lem27b
theorem r3_C_lem27c : C.lem27c_stmt := C.lem27c
theorem r3_C_lem33 : C.lem33_stmt := C.lem33
theorem r3_C_cor38a : C.cor38a_stmt.{u} := C.cor38a
theorem r3_C_lem63 : C.lem63_stmt := C.lem63
theorem r3_C_prop632 : C.prop632_stmt.{u} := C.prop632
theorem r3_C_prop73aAuto : C.prop73aAuto_stmt := C.prop73aAuto
theorem r3_C_prop73aTrans : C.prop73aTrans_stmt := C.prop73aTrans
theorem r3_C_prop73aWF : C.prop73aWF_stmt := C.prop73aWF
theorem r3_C_prop73b : C.prop73b_stmt := C.prop73b
theorem r3_C_prop73c : C.prop73c_stmt := C.prop73c
theorem r3_C_prop73 : C.prop73_stmt := C.prop73

end Collatz.Buchi.R3.Paper
