import CollatzProof.Buchi.Paper

/-!
# Statements and axioms of the results of the paper

Run from the root of the release after `lake build`:

    lake env lean verify/Probe.lean

This file is not part of any library. It prints the statements of the main theorems (Theorems A to D
of the introduction, with the Syracuse map of Theorem B and the Presburger form of Theorem D, and the
theorem on bounded waiting with its corollary), and the definitions they use. Then, for every
theorem `paper_*` of the module `CollatzProof.Buchi.Paper` (the results of the paper under their
numbers, with names `paper_<kind>_<section>_<number>[_<suffix>]`), it prints the statement and the
axioms on which it depends. Every `#print axioms` below should report
`[propext, Classical.choice, Quot.sound]` or a subset of these three. The script
`verify/check_axioms.py` checks this mechanically on the output of this file:

    lake env lean verify/Probe.lean > probe.txt && python3 verify/check_axioms.py probe.txt
-/

/-! ## Main theorems

Theorem A (no automatic well-founded descent for the Collatz map `T` in any base), Theorem B (return
maps to residue classes, and the Syracuse map), Theorem C (synchronized rankings bound excursions,
and its consequence for `T`), Theorem D (the dichotomy, and its Presburger form), and the theorem on
bounded waiting (Theorem 6.18) with Corollary 6.19. -/

#print Collatz.Buchi.Paper.paper_thm_A
#print Collatz.Buchi.Paper.paper_thm_B
#print Collatz.Buchi.Paper.paper_thm_B_syr
#print Collatz.Buchi.Paper.paper_thm_C
#print Collatz.Buchi.Paper.paper_thm_C_T
#print Collatz.Buchi.Paper.paper_thm_D
#print Collatz.Buchi.Paper.paper_thm_D_halt
#print Collatz.Buchi.Paper.paper_thm_D_pres
#print Collatz.Buchi.Paper.paper_thm_6_18
#print Collatz.Buchi.Paper.paper_cor_6_19

/-! ## Definitions used by these statements

The Collatz map `T`, the encoding of pairs of numbers as words over pairs of digits (least significant
digit first, the shorter representation padded with zeros at the high end, with no extra pairs of zeros), automatic relations and synchronized (automatic)
functions, the return times and the Syracuse map, and the family of maps of Section 4 with the
conditions of Theorem D. The automata are the deterministic finite automata `DFA` of Mathlib. -/

#print Collatz.Buchi.T
#print Collatz.Buchi.padTo
#print Collatz.Buchi.encPair
#print Collatz.Buchi.RelRecognizedBy
#print Collatz.Buchi.GraphRecognizedBy
#print Collatz.Buchi.KRecognizable
#print Collatz.Buchi.AutoWFAcc.IsReturn
#print Collatz.Buchi.AutoWFAcc.syr
#print Collatz.SyncDicho.Branch
#print Collatz.SyncDicho.FMap
#print Collatz.SyncDicho.FMap.cls
#print Collatz.SyncDicho.FMap.ActiveClass
#print Collatz.SyncDicho.FMap.Active
#print Collatz.SyncDicho.FMap.step
#print Collatz.SyncDicho.FMap.Halts
#print Collatz.SyncDicho.FMap.AllHalt
#print Collatz.SyncDicho.FMap.coefA
#print Collatz.SyncDicho.FMap.coefD
#print Collatz.SyncDicho.FMap.Edge
#print Collatz.SyncDicho.FMap.Walk
#print Collatz.SyncDicho.FMap.ClosedWalk
#print Collatz.SyncDicho.FMap.prodA
#print Collatz.SyncDicho.FMap.prodD
#print Collatz.SyncDicho.FMap.NoExpanding
#print Collatz.SyncDicho.FMap.NoNeutral
#print Collatz.SyncDicho.FMap.SyncRank
#print Collatz.SyncDicho.FMap.CondA
#print Collatz.SyncDicho.FMap.CondA'
#print Collatz.SyncDicho.FMap.classAffine
#print Collatz.SyncDicho.FMap.CondA''
#print Collatz.SyncDicho.FMap.CondB
#print Collatz.SyncDicho.FMap.CondC
#print Collatz.SyncDicho.FMap.CondAPres

/-! ## Results of the paper: Introduction: Theorems A to D -/

#check @Collatz.Buchi.Paper.paper_thm_A
#print axioms Collatz.Buchi.Paper.paper_thm_A

#check @Collatz.Buchi.Paper.paper_thm_B
#print axioms Collatz.Buchi.Paper.paper_thm_B

#check @Collatz.Buchi.Paper.paper_thm_B_syr
#print axioms Collatz.Buchi.Paper.paper_thm_B_syr

#check @Collatz.Buchi.Paper.paper_thm_C
#print axioms Collatz.Buchi.Paper.paper_thm_C

#check @Collatz.Buchi.Paper.paper_thm_C_T
#print axioms Collatz.Buchi.Paper.paper_thm_C_T

#check @Collatz.Buchi.Paper.paper_thm_D
#print axioms Collatz.Buchi.Paper.paper_thm_D

#check @Collatz.Buchi.Paper.paper_thm_D_halt
#print axioms Collatz.Buchi.Paper.paper_thm_D_halt

#check @Collatz.Buchi.Paper.paper_thm_D_pres
#print axioms Collatz.Buchi.Paper.paper_thm_D_pres

/-! ## Results of the paper: Section 2: preliminaries -/

#check @Collatz.Buchi.Paper.paper_lem_2_2
#print axioms Collatz.Buchi.Paper.paper_lem_2_2

#check @Collatz.Buchi.Paper.paper_lem_2_3
#print axioms Collatz.Buchi.Paper.paper_lem_2_3

#check @Collatz.Buchi.Paper.paper_lem_2_3_weak
#print axioms Collatz.Buchi.Paper.paper_lem_2_3_weak

#check @Collatz.Buchi.Paper.paper_lem_2_4
#print axioms Collatz.Buchi.Paper.paper_lem_2_4

#check @Collatz.Buchi.Paper.paper_lem_2_5
#print axioms Collatz.Buchi.Paper.paper_lem_2_5

#check @Collatz.Buchi.Paper.paper_lem_2_6
#print axioms Collatz.Buchi.Paper.paper_lem_2_6

#check @Collatz.Buchi.Paper.paper_lem_2_6_allFin
#print axioms Collatz.Buchi.Paper.paper_lem_2_6_allFin

#check @Collatz.Buchi.Paper.paper_lem_2_7_a
#print axioms Collatz.Buchi.Paper.paper_lem_2_7_a

#check @Collatz.Buchi.Paper.paper_lem_2_7_c
#print axioms Collatz.Buchi.Paper.paper_lem_2_7_c

#check @Collatz.Buchi.Paper.paper_lem_2_7_d
#print axioms Collatz.Buchi.Paper.paper_lem_2_7_d

#check @Collatz.Buchi.Paper.paper_lem_2_7_d_one
#print axioms Collatz.Buchi.Paper.paper_lem_2_7_d_one

#check @Collatz.Buchi.Paper.paper_lem_2_7_d_ge
#print axioms Collatz.Buchi.Paper.paper_lem_2_7_d_ge

#check @Collatz.Buchi.Paper.paper_lem_2_7_e
#print axioms Collatz.Buchi.Paper.paper_lem_2_7_e

#check @Collatz.Buchi.Paper.paper_lem_2_8
#print axioms Collatz.Buchi.Paper.paper_lem_2_8

#check @Collatz.Buchi.Paper.paper_lem_2_9_a
#print axioms Collatz.Buchi.Paper.paper_lem_2_9_a

#check @Collatz.Buchi.Paper.paper_lem_2_9_b
#print axioms Collatz.Buchi.Paper.paper_lem_2_9_b

#check @Collatz.Buchi.Paper.paper_lem_2_10_a
#print axioms Collatz.Buchi.Paper.paper_lem_2_10_a

#check @Collatz.Buchi.Paper.paper_lem_2_10_a_ge
#print axioms Collatz.Buchi.Paper.paper_lem_2_10_a_ge

#check @Collatz.Buchi.Paper.paper_lem_2_10_b
#print axioms Collatz.Buchi.Paper.paper_lem_2_10_b

#check @Collatz.Buchi.Paper.paper_lem_2_10_c
#print axioms Collatz.Buchi.Paper.paper_lem_2_10_c

/-! ## Results of the paper: Section 3: synchronized rankings bound excursions -/

#check @Collatz.Buchi.Paper.paper_lem_3_1
#print axioms Collatz.Buchi.Paper.paper_lem_3_1

#check @Collatz.Buchi.Paper.paper_lem_3_1_val
#print axioms Collatz.Buchi.Paper.paper_lem_3_1_val

#check @Collatz.Buchi.Paper.paper_lem_3_2_a
#print axioms Collatz.Buchi.Paper.paper_lem_3_2_a

#check @Collatz.Buchi.Paper.paper_lem_3_2_b
#print axioms Collatz.Buchi.Paper.paper_lem_3_2_b

#check @Collatz.Buchi.Paper.paper_lem_3_2_b_val
#print axioms Collatz.Buchi.Paper.paper_lem_3_2_b_val

#check @Collatz.Buchi.Paper.paper_lem_3_3
#print axioms Collatz.Buchi.Paper.paper_lem_3_3

#check @Collatz.Buchi.Paper.paper_thm_3_4
#print axioms Collatz.Buchi.Paper.paper_thm_3_4

#check @Collatz.Buchi.Paper.paper_cor_3_5
#print axioms Collatz.Buchi.Paper.paper_cor_3_5

#check @Collatz.Buchi.Paper.paper_cor_3_5_direct
#print axioms Collatz.Buchi.Paper.paper_cor_3_5_direct

#check @Collatz.Buchi.Paper.paper_cor_3_5_exists
#print axioms Collatz.Buchi.Paper.paper_cor_3_5_exists

#check @Collatz.Buchi.Paper.paper_lem_3_6_a
#print axioms Collatz.Buchi.Paper.paper_lem_3_6_a

#check @Collatz.Buchi.Paper.paper_lem_3_6_b
#print axioms Collatz.Buchi.Paper.paper_lem_3_6_b

#check @Collatz.Buchi.Paper.paper_thm_3_7
#print axioms Collatz.Buchi.Paper.paper_thm_3_7

#check @Collatz.Buchi.Paper.paper_cor_3_8_b
#print axioms Collatz.Buchi.Paper.paper_cor_3_8_b

/-! ## Results of the paper: Section 4: a dichotomy for synchronized rankings of generalized Collatz maps -/

#check @Collatz.Buchi.Paper.paper_thm_4_3
#print axioms Collatz.Buchi.Paper.paper_thm_4_3

#check @Collatz.Buchi.Paper.paper_thm_4_3_halt
#print axioms Collatz.Buchi.Paper.paper_thm_4_3_halt

#check @Collatz.Buchi.Paper.paper_prop_4_4_i
#print axioms Collatz.Buchi.Paper.paper_prop_4_4_i

#check @Collatz.Buchi.Paper.paper_prop_4_4_ii
#print axioms Collatz.Buchi.Paper.paper_prop_4_4_ii

#check @Collatz.Buchi.Paper.paper_prop_4_5
#print axioms Collatz.Buchi.Paper.paper_prop_4_5

#check @Collatz.Buchi.Paper.paper_lem_4_6
#print axioms Collatz.Buchi.Paper.paper_lem_4_6

#check @Collatz.Buchi.Paper.paper_lem_4_6_edge
#print axioms Collatz.Buchi.Paper.paper_lem_4_6_edge

#check @Collatz.Buchi.Paper.paper_lem_4_7_i
#print axioms Collatz.Buchi.Paper.paper_lem_4_7_i

#check @Collatz.Buchi.Paper.paper_lem_4_7_i_pos
#print axioms Collatz.Buchi.Paper.paper_lem_4_7_i_pos

#check @Collatz.Buchi.Paper.paper_lem_4_7_i_active
#print axioms Collatz.Buchi.Paper.paper_lem_4_7_i_active

#check @Collatz.Buchi.Paper.paper_lem_4_7_ii
#print axioms Collatz.Buchi.Paper.paper_lem_4_7_ii

#check @Collatz.Buchi.Paper.paper_prop_4_8
#print axioms Collatz.Buchi.Paper.paper_prop_4_8

#check @Collatz.Buchi.Paper.paper_cor_4_9_i
#print axioms Collatz.Buchi.Paper.paper_cor_4_9_i

#check @Collatz.Buchi.Paper.paper_cor_4_9_ii
#print axioms Collatz.Buchi.Paper.paper_cor_4_9_ii

#check @Collatz.Buchi.Paper.paper_cor_4_9_ii_affine
#print axioms Collatz.Buchi.Paper.paper_cor_4_9_ii_affine

#check @Collatz.Buchi.Paper.paper_cor_4_10
#print axioms Collatz.Buchi.Paper.paper_cor_4_10

#check @Collatz.Buchi.Paper.paper_prop_4_11
#print axioms Collatz.Buchi.Paper.paper_prop_4_11

#check @Collatz.Buchi.Paper.paper_lem_4_12
#print axioms Collatz.Buchi.Paper.paper_lem_4_12

#check @Collatz.Buchi.Paper.paper_prop_4_13
#print axioms Collatz.Buchi.Paper.paper_prop_4_13

#check @Collatz.Buchi.Paper.paper_lem_4_14
#print axioms Collatz.Buchi.Paper.paper_lem_4_14

/-! ## Results of the paper: Section 5: no automatic well-founded descent in any base -/

#check @Collatz.Buchi.Paper.paper_thm_5_1
#print axioms Collatz.Buchi.Paper.paper_thm_5_1

#check @Collatz.Buchi.Paper.paper_lem_5_3_a
#print axioms Collatz.Buchi.Paper.paper_lem_5_3_a

#check @Collatz.Buchi.Paper.paper_lem_5_3_b
#print axioms Collatz.Buchi.Paper.paper_lem_5_3_b

#check @Collatz.Buchi.Paper.paper_lem_5_3_b_le
#print axioms Collatz.Buchi.Paper.paper_lem_5_3_b_le

#check @Collatz.Buchi.Paper.paper_lem_5_3_b_zero
#print axioms Collatz.Buchi.Paper.paper_lem_5_3_b_zero

#check @Collatz.Buchi.Paper.paper_lem_5_3_b_mod3
#print axioms Collatz.Buchi.Paper.paper_lem_5_3_b_mod3

#check @Collatz.Buchi.Paper.paper_lem_5_3_c
#print axioms Collatz.Buchi.Paper.paper_lem_5_3_c

#check @Collatz.Buchi.Paper.paper_lem_5_3_c_q
#print axioms Collatz.Buchi.Paper.paper_lem_5_3_c_q

#check @Collatz.Buchi.Paper.paper_lem_5_3_d
#print axioms Collatz.Buchi.Paper.paper_lem_5_3_d

#check @Collatz.Buchi.Paper.paper_lem_5_3_d_q
#print axioms Collatz.Buchi.Paper.paper_lem_5_3_d_q

#check @Collatz.Buchi.Paper.paper_lem_5_3_d_mono
#print axioms Collatz.Buchi.Paper.paper_lem_5_3_d_mono

#check @Collatz.Buchi.Paper.paper_thm_5_4
#print axioms Collatz.Buchi.Paper.paper_thm_5_4

#check @Collatz.Buchi.Paper.paper_lem_5_5_a
#print axioms Collatz.Buchi.Paper.paper_lem_5_5_a

#check @Collatz.Buchi.Paper.paper_lem_5_5_b
#print axioms Collatz.Buchi.Paper.paper_lem_5_5_b

#check @Collatz.Buchi.Paper.paper_lem_5_5_b_q
#print axioms Collatz.Buchi.Paper.paper_lem_5_5_b_q

#check @Collatz.Buchi.Paper.paper_lem_5_5_c
#print axioms Collatz.Buchi.Paper.paper_lem_5_5_c

#check @Collatz.Buchi.Paper.paper_lem_5_5_c_num
#print axioms Collatz.Buchi.Paper.paper_lem_5_5_c_num

#check @Collatz.Buchi.Paper.paper_lem_5_5_c_q
#print axioms Collatz.Buchi.Paper.paper_lem_5_5_c_q

#check @Collatz.Buchi.Paper.paper_lem_5_5_c_nat
#print axioms Collatz.Buchi.Paper.paper_lem_5_5_c_nat

#check @Collatz.Buchi.Paper.paper_lem_5_6
#print axioms Collatz.Buchi.Paper.paper_lem_5_6

#check @Collatz.Buchi.Paper.paper_lem_5_7
#print axioms Collatz.Buchi.Paper.paper_lem_5_7

#check @Collatz.Buchi.Paper.paper_lem_5_8
#print axioms Collatz.Buchi.Paper.paper_lem_5_8

#check @Collatz.Buchi.Paper.paper_lem_5_9
#print axioms Collatz.Buchi.Paper.paper_lem_5_9

#check @Collatz.Buchi.Paper.paper_lem_5_10_a
#print axioms Collatz.Buchi.Paper.paper_lem_5_10_a

#check @Collatz.Buchi.Paper.paper_lem_5_10_b
#print axioms Collatz.Buchi.Paper.paper_lem_5_10_b

#check @Collatz.Buchi.Paper.paper_lem_5_10_c
#print axioms Collatz.Buchi.Paper.paper_lem_5_10_c

#check @Collatz.Buchi.Paper.paper_lem_5_11
#print axioms Collatz.Buchi.Paper.paper_lem_5_11

#check @Collatz.Buchi.Paper.paper_thm_5_12
#print axioms Collatz.Buchi.Paper.paper_thm_5_12

#check @Collatz.Buchi.Paper.paper_lem_5_13
#print axioms Collatz.Buchi.Paper.paper_lem_5_13

#check @Collatz.Buchi.Paper.paper_lem_5_14
#print axioms Collatz.Buchi.Paper.paper_lem_5_14

#check @Collatz.Buchi.Paper.paper_thm_5_15
#print axioms Collatz.Buchi.Paper.paper_thm_5_15

#check @Collatz.Buchi.Paper.paper_thm_5_16
#print axioms Collatz.Buchi.Paper.paper_thm_5_16

/-! ## Results of the paper: Section 6.1: return maps and the Syracuse map -/

#check @Collatz.Buchi.Paper.paper_lem_6_2_a
#print axioms Collatz.Buchi.Paper.paper_lem_6_2_a

#check @Collatz.Buchi.Paper.paper_lem_6_2_a_iter
#print axioms Collatz.Buchi.Paper.paper_lem_6_2_a_iter

#check @Collatz.Buchi.Paper.paper_lem_6_2_b
#print axioms Collatz.Buchi.Paper.paper_lem_6_2_b

#check @Collatz.Buchi.Paper.paper_lem_6_2_b_after
#print axioms Collatz.Buchi.Paper.paper_lem_6_2_b_after

#check @Collatz.Buchi.Paper.paper_lem_6_2_b_gap
#print axioms Collatz.Buchi.Paper.paper_lem_6_2_b_gap

#check @Collatz.Buchi.Paper.paper_lem_6_2_c
#print axioms Collatz.Buchi.Paper.paper_lem_6_2_c

#check @Collatz.Buchi.Paper.paper_lem_6_2_c_return
#print axioms Collatz.Buchi.Paper.paper_lem_6_2_c_return

#check @Collatz.Buchi.Paper.paper_lem_6_2_c_unique
#print axioms Collatz.Buchi.Paper.paper_lem_6_2_c_unique

#check @Collatz.Buchi.Paper.paper_lem_6_2_d
#print axioms Collatz.Buchi.Paper.paper_lem_6_2_d

#check @Collatz.Buchi.Paper.paper_lem_6_3
#print axioms Collatz.Buchi.Paper.paper_lem_6_3

#check @Collatz.Buchi.Paper.paper_thm_6_4
#print axioms Collatz.Buchi.Paper.paper_thm_6_4

#check @Collatz.Buchi.Paper.paper_thm_6_4_pow2
#print axioms Collatz.Buchi.Paper.paper_thm_6_4_pow2

#check @Collatz.Buchi.Paper.paper_thm_6_4_odd
#print axioms Collatz.Buchi.Paper.paper_thm_6_4_odd

#check @Collatz.Buchi.Paper.paper_cor_6_5
#print axioms Collatz.Buchi.Paper.paper_cor_6_5

#check @Collatz.Buchi.Paper.paper_lem_6_6
#print axioms Collatz.Buchi.Paper.paper_lem_6_6

#check @Collatz.Buchi.Paper.paper_lem_6_7
#print axioms Collatz.Buchi.Paper.paper_lem_6_7

#check @Collatz.Buchi.Paper.paper_lem_6_7_later
#print axioms Collatz.Buchi.Paper.paper_lem_6_7_later

#check @Collatz.Buchi.Paper.paper_lem_6_8_a
#print axioms Collatz.Buchi.Paper.paper_lem_6_8_a

#check @Collatz.Buchi.Paper.paper_lem_6_8_b
#print axioms Collatz.Buchi.Paper.paper_lem_6_8_b

#check @Collatz.Buchi.Paper.paper_lem_6_8_c
#print axioms Collatz.Buchi.Paper.paper_lem_6_8_c

#check @Collatz.Buchi.Paper.paper_lem_6_9
#print axioms Collatz.Buchi.Paper.paper_lem_6_9

#check @Collatz.Buchi.Paper.paper_lem_6_10_a
#print axioms Collatz.Buchi.Paper.paper_lem_6_10_a

#check @Collatz.Buchi.Paper.paper_lem_6_10_b
#print axioms Collatz.Buchi.Paper.paper_lem_6_10_b

#check @Collatz.Buchi.Paper.paper_lem_6_11
#print axioms Collatz.Buchi.Paper.paper_lem_6_11

#check @Collatz.Buchi.Paper.paper_lem_6_12
#print axioms Collatz.Buchi.Paper.paper_lem_6_12

#check @Collatz.Buchi.Paper.paper_lem_6_13
#print axioms Collatz.Buchi.Paper.paper_lem_6_13

#check @Collatz.Buchi.Paper.paper_lem_6_14
#print axioms Collatz.Buchi.Paper.paper_lem_6_14

#check @Collatz.Buchi.Paper.paper_lem_6_15
#print axioms Collatz.Buchi.Paper.paper_lem_6_15

#check @Collatz.Buchi.Paper.paper_lem_6_16
#print axioms Collatz.Buchi.Paper.paper_lem_6_16

/-! ## Results of the paper: Section 6.2: bounded waiting rules and thresholds -/

#check @Collatz.Buchi.Paper.paper_thm_6_18
#print axioms Collatz.Buchi.Paper.paper_thm_6_18

#check @Collatz.Buchi.Paper.paper_thm_6_18_pow2
#print axioms Collatz.Buchi.Paper.paper_thm_6_18_pow2

#check @Collatz.Buchi.Paper.paper_thm_6_18_odd
#print axioms Collatz.Buchi.Paper.paper_thm_6_18_odd

#check @Collatz.Buchi.Paper.paper_cor_6_19
#print axioms Collatz.Buchi.Paper.paper_cor_6_19

#check @Collatz.Buchi.Paper.paper_lem_6_20
#print axioms Collatz.Buchi.Paper.paper_lem_6_20

#check @Collatz.Buchi.Paper.paper_lem_6_20_r
#print axioms Collatz.Buchi.Paper.paper_lem_6_20_r

#check @Collatz.Buchi.Paper.paper_lem_6_21
#print axioms Collatz.Buchi.Paper.paper_lem_6_21

#check @Collatz.Buchi.Paper.paper_lem_6_22_a
#print axioms Collatz.Buchi.Paper.paper_lem_6_22_a

#check @Collatz.Buchi.Paper.paper_lem_6_22_b
#print axioms Collatz.Buchi.Paper.paper_lem_6_22_b

#check @Collatz.Buchi.Paper.paper_lem_6_22_c
#print axioms Collatz.Buchi.Paper.paper_lem_6_22_c

#check @Collatz.Buchi.Paper.paper_lem_6_23
#print axioms Collatz.Buchi.Paper.paper_lem_6_23

#check @Collatz.Buchi.Paper.paper_lem_6_24_a
#print axioms Collatz.Buchi.Paper.paper_lem_6_24_a

#check @Collatz.Buchi.Paper.paper_lem_6_24_b
#print axioms Collatz.Buchi.Paper.paper_lem_6_24_b

#check @Collatz.Buchi.Paper.paper_lem_6_25
#print axioms Collatz.Buchi.Paper.paper_lem_6_25

#check @Collatz.Buchi.Paper.paper_lem_6_26
#print axioms Collatz.Buchi.Paper.paper_lem_6_26

#check @Collatz.Buchi.Paper.paper_lem_6_27
#print axioms Collatz.Buchi.Paper.paper_lem_6_27

#check @Collatz.Buchi.Paper.paper_lem_6_28
#print axioms Collatz.Buchi.Paper.paper_lem_6_28

#check @Collatz.Buchi.Paper.paper_lem_6_29
#print axioms Collatz.Buchi.Paper.paper_lem_6_29

#check @Collatz.Buchi.Paper.paper_lem_6_30
#print axioms Collatz.Buchi.Paper.paper_lem_6_30
