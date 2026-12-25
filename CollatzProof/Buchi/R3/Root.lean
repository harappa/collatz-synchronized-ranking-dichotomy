import CollatzProof.Buchi.R3.Paper3
import CollatzProof.Buchi.R3.Paper4

/-!
# Root entries of the formalization accompanying the paper

One theorem `paper_<label>` for each result of the paper. Its type is a copy of the statement of the corresponding
entry of `Paper.lean` to `Paper4.lean`, and its proof is that entry itself (the kernel checks that the types agree); the root module `CollatzProof/Buchi/Paper.lean` of revision r2 is not changed.
This file was generated from the table that maps the results of the paper to declarations (it is not edited by hand).

`lake env leanchecker --fresh CollatzProof.Buchi.R3.Root` checks every declaration of its closure again in the kernel.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Root

universe u v

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F1_thm3k`. -/
theorem paper_dwf_eligible_paths_chain_np2 : F12.thm3k_stmt.{u} :=
  @Paper.r3_F1_thm3k

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F1_cor3k_disj`. -/
theorem paper_dwf_eligible_pairs_disjunctive_np2 : F12.cor3k_disj_stmt.{u} :=
  @Paper.r3_F1_cor3k_disj

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F1_cor3k_auto`. -/
theorem paper_dwf_eligible_pairs_automatic_union_np2 : F12.cor3k_auto_stmt.{u} :=
  @Paper.r3_F1_cor3k_auto

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F1_cor3k_each`. -/
theorem paper_dwf_eligible_pairs_automatic_each_np2 : F12.cor3k_each_stmt.{u} :=
  @Paper.r3_F1_cor3k_each

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F1_cor3k_Mfull`. -/
theorem paper_dwf_eligible_pairs_full_np2 : F12.cor3k_Mfull_stmt.{u} :=
  @Paper.r3_F1_cor3k_Mfull

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F1_cor3k_Mfull_each`. -/
theorem paper_dwf_eligible_pairs_full_each_np2 : F12.cor3k_Mfull_each_stmt.{u} :=
  @Paper.r3_F1_cor3k_Mfull_each

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F2_thm2sharp`. -/
theorem paper_dwf_transitive_irreflexive_window_np2 : F12.thm2sharp_stmt.{u} :=
  @Paper.r3_F2_thm2sharp

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F2_cor2sharp`. -/
theorem paper_dwf_transitive_irreflexive_window_cor_np2 : F12.cor2sharp_stmt.{u} :=
  @Paper.r3_F2_cor2sharp

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F3_propTopSeg`. -/
theorem paper_win_top_segment_up : F34.propTopSeg_stmt.{u} :=
  @Paper.r3_F3_propTopSeg

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F3_autoWFSegP`. -/
theorem paper_win_segment_positive : F34.autoWFSegP_stmt.{u} :=
  @Paper.r3_F3_autoWFSegP

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F3_z16SegP`. -/
theorem paper_win_time_varying_segment_positive : F34.z16SegP_stmt.{u} :=
  @Paper.r3_F3_z16SegP

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F3_z16Seg`. -/
theorem paper_win_time_varying_segment : F34.z16Seg_stmt.{u} :=
  @Paper.r3_F3_z16Seg

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F3_accSeg`. -/
theorem paper_win_class_union_segment_descent : F34.accSeg_stmt.{u} :=
  @Paper.r3_F3_accSeg

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F3_syrSeg`. -/
theorem paper_win_syracuse_segment : F34.syrSeg_stmt.{u} :=
  @Paper.r3_F3_syrSeg

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F3_windowCh`. -/
theorem paper_win_window_chain_positive_wait : F34.windowCh_stmt.{u} :=
  @Paper.r3_F3_windowCh

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F3_windowChExists`. -/
theorem paper_win_window_chain_witness_positive_wait : F34.windowChExists_stmt.{u} :=
  @Paper.r3_F3_windowChExists

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F3_thresholdSeg`. -/
theorem paper_win_threshold_segment : F34.thresholdSeg_stmt.{u} :=
  @Paper.r3_F3_thresholdSeg

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F4_orderRecLow`. -/
theorem paper_rt_recognized_low : F34.orderRecLow_stmt :=
  @Paper.r3_F4_orderRecLow

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F4_orderRecTop`. -/
theorem paper_rt_recognized_top : F34.orderRecTop_stmt :=
  @Paper.r3_F4_orderRecTop

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F4_orderWF`. -/
theorem paper_rt_wf_iff_collatz : F34.orderWF_stmt :=
  @Paper.r3_F4_orderWF

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F4_orderK`. -/
theorem paper_rt_window_wf_iff_collatz : F34.orderK_stmt :=
  @Paper.r3_F4_orderK

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F4_orderK0`. -/
theorem paper_rt_window_plain_wf_iff_collatz : F34.orderK0_stmt :=
  @Paper.r3_F4_orderK0

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F4_orderExists`. -/
theorem paper_rt_some_base_order_iff_collatz : F34.orderExists_stmt :=
  @Paper.r3_F4_orderExists

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F4_orderExistsAll`. -/
theorem paper_rt_all_base_order_iff_collatz : F34.orderExistsAll_stmt :=
  @Paper.r3_F4_orderExistsAll

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F5_thm1`. -/
theorem paper_ret_contains_class_odd_base : F56.thm1_stmt.{u} :=
  @Paper.r3_F5_thm1

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F5_q4even`. -/
theorem paper_ret_even_set_first_return_np2 : F56.q4even_stmt.{u} :=
  @Paper.r3_F5_q4even

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F5_q4even_paper`. -/
theorem paper_ret_even_set_first_return_paper : F56.q4even_paper_stmt.{u, v} :=
  @Paper.r3_F5_q4even_paper

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F5_q4evenBdd`. -/
theorem paper_ret_even_set_first_return_bounded : F56.q4evenBdd_stmt.{u} :=
  @Paper.r3_F5_q4evenBdd

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F6_wtop`. -/
theorem paper_top_top_window_positive_wait : F56.wtop_stmt.{u} :=
  @Paper.r3_F6_wtop

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F6_btop`. -/
theorem paper_top_top_class_union_first_return : F56.btop_stmt.{u} :=
  @Paper.r3_F6_btop

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F6_btopGen`. -/
theorem paper_top_top_contains_class_later_visit : F56.btopGen_stmt.{u} :=
  @Paper.r3_F6_btopGen

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F6_q4evenTop`. -/
theorem paper_top_top_even_set_first_return : F56.q4evenTop_stmt.{u} :=
  @Paper.r3_F6_q4evenTop

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F6_q4evenTop_paper`. -/
theorem paper_top_top_even_set_first_return_paper : F56.q4evenTop_paper_stmt.{u, v} :=
  @Paper.r3_F6_q4evenTop_paper

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_bridge`. -/
theorem paper_dicho_nondet_embedding_agrees : F7.bridge_stmt :=
  @Paper.r3_F7_bridge

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_bridge_onto`. -/
theorem paper_dicho_nondet_embedding_onto : F7.bridge_onto_stmt :=
  @Paper.r3_F7_bridge_onto

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_ab_gen`. -/
theorem paper_dicho_excursion_bound_explicit : F7.ab_gen_stmt.{u} :=
  @Paper.r3_F7_ab_gen

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_ab_gen_exists`. -/
theorem paper_dicho_excursion_bound : F7.ab_gen_exists_stmt :=
  @Paper.r3_F7_ab_gen_exists

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_ca_gen`. -/
theorem paper_dicho_contracting_conditions : F7.ca_gen_stmt :=
  @Paper.r3_F7_ca_gen

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_ca_nd`. -/
theorem paper_dicho_contracting_nondet_conditions : F7.ca_nd_stmt :=
  @Paper.r3_F7_ca_nd

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_rel_i`. -/
theorem paper_dicho_map_gh_halts : F7.rel_i_stmt :=
  @Paper.r3_F7_rel_i

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_rel_ii`. -/
theorem paper_dicho_map_gh_graph : F7.rel_ii_stmt :=
  @Paper.r3_F7_rel_ii

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_rel_iii`. -/
theorem paper_dicho_map_gh_order : F7.rel_iii_stmt :=
  @Paper.r3_F7_rel_iii

/-- Entry for a remark (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_rel_reading`. -/
theorem paper_dicho_relation_reading_fails : F7.rel_reading_stmt :=
  @Paper.r3_F7_rel_reading

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_z44_B1`. -/
theorem paper_dicho_neutral_walk_sum : F7.z44_B1_stmt :=
  @Paper.r3_F7_z44_B1

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_z44_B2`. -/
theorem paper_dicho_bounded_iff_neutral_sums : F7.z44_B2_stmt :=
  @Paper.r3_F7_z44_B2

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_z44_B3`. -/
theorem paper_dicho_bounded_iff_selections : F7.z44_B3_stmt :=
  @Paper.r3_F7_z44_B3

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_z44_D`. -/
theorem paper_dicho_nondet_dichotomy : F7.z44_D_stmt :=
  @Paper.r3_F7_z44_D

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_z44_D_halt`. -/
theorem paper_dicho_nondet_dichotomy_halting : F7.z44_D_halt_stmt :=
  @Paper.r3_F7_z44_D_halt

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_z44_cex`. -/
theorem paper_dicho_nondet_dichotomy_some_halt_fails : F7.z44_cex_stmt :=
  @Paper.r3_F7_z44_cex

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper.r3_F7_z44_cex_detail`. -/
theorem paper_dicho_nondet_dichotomy_counterexample : F7.z44_cex_detail_stmt :=
  @Paper.r3_F7_z44_cex_detail

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_C_lem26`. -/
theorem paper_prev_fibre_digit_length_bound : C.lem26_stmt.{u} :=
  @Paper.r3_C_lem26

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_C_lem27b`. -/
theorem paper_prev_collatz_step_at_most_double : C.lem27b_stmt :=
  @Paper.r3_C_lem27b

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_C_lem27c`. -/
theorem paper_prev_small_values_stay_small : C.lem27c_stmt :=
  @Paper.r3_C_lem27c

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_C_lem33`. -/
theorem paper_prev_power_rank_bound : C.lem33_stmt :=
  @Paper.r3_C_lem33

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_C_cor38a`. -/
theorem paper_prev_no_finite_fibre_order_descent : C.cor38a_stmt.{u} :=
  @Paper.r3_C_cor38a

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_C_lem63`. -/
theorem paper_prev_odd_first_return_is_syracuse : C.lem63_stmt :=
  @Paper.r3_C_lem63

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_C_prop632`. -/
theorem paper_prev_top_aligned_no_stepwise_descent : C.prop632_stmt.{u} :=
  @Paper.r3_C_prop632

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_C_prop73aAuto`. -/
theorem paper_prev_map_h_order_automatic : C.prop73aAuto_stmt :=
  @Paper.r3_C_prop73aAuto

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_C_prop73aTrans`. -/
theorem paper_prev_map_h_order_transitive : C.prop73aTrans_stmt :=
  @Paper.r3_C_prop73aTrans

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_C_prop73aWF`. -/
theorem paper_prev_map_h_order_wf : C.prop73aWF_stmt :=
  @Paper.r3_C_prop73aWF

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_C_prop73b`. -/
theorem paper_prev_map_h_descends : C.prop73b_stmt :=
  @Paper.r3_C_prop73b

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper.r3_C_prop73c`. -/
theorem paper_prev_map_h_orbit_bound : C.prop73c_stmt :=
  @Paper.r3_C_prop73c

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper.r3_C_prop73`. -/
theorem paper_prev_map_h_descent_order : C.prop73_stmt :=
  @Paper.r3_C_prop73

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_main_classHD_all`. -/
theorem paper_ret_class_union_transitive : ClassAll.classHD_all_stmt.{u} :=
  @Paper2.r3w2_main_classHD_all

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_cor_wideThm0`. -/
theorem paper_ret_type_t0_all_bases_wide : Wide.thm0_stmt.{u} :=
  @Paper2.r3w2_cor_wideThm0

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_cor_wideThm2`. -/
theorem paper_ret_types_t012_np2_even_base_wide : Wide.thm2_stmt.{u} :=
  @Paper2.r3w2_cor_wideThm2

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_cor_wideThm3`. -/
theorem paper_ret_type_t1_pow2_base_wide : Wide.thm3_stmt.{u} :=
  @Paper2.r3w2_cor_wideThm3

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_cor_thm0`. -/
theorem paper_ret_type_t0_all_bases : F56.thm0_stmt.{u} :=
  @Paper2.r3w2_cor_thm0

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_cor_thm2`. -/
theorem paper_ret_types_t012_np2_even_base : F56.thm2_stmt.{u} :=
  @Paper2.r3w2_cor_thm2

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_cor_thm3`. -/
theorem paper_ret_type_t1_pow2_base : F56.thm3_stmt.{u} :=
  @Paper2.r3w2_cor_thm3

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_lemma1`. -/
theorem paper_outside_class_time_lemma_nohalt : H1.lemma1_stmt :=
  @Paper2.r3w2_H1_lemma1

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_rep_indep`. -/
theorem paper_outside_class_time_independent_nohalt : H1.rep_indep_stmt :=
  @Paper2.r3w2_H1_rep_indep

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_sharp_answer`. -/
theorem paper_outside_pow2_multiplier_answer : H1.sharp_answer_stmt :=
  @Paper2.r3w2_H1_sharp_answer

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_e1`. -/
theorem paper_outside_example_bounded_orbits : H1.e1_stmt :=
  @Paper2.r3w2_H1_e1

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_e2`. -/
theorem paper_outside_example_double_bound : H1.e2_stmt :=
  @Paper2.r3w2_H1_e2

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_pow2_rel`. -/
theorem paper_outside_pow2_multiplier_relation : H1.pow2_rel_stmt :=
  @Paper2.r3w2_H1_pow2_rel

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_t2`. -/
theorem paper_outside_example_neutral_cycle : H1.t2_stmt :=
  @Paper2.r3w2_H1_t2

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_t2_norank_false`. -/
theorem paper_outside_example_neutral_cycle_no_rank_false : H1.t2_norank_false_stmt :=
  @Paper2.r3w2_H1_t2_norank_false

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_t2_noAffineMod2`. -/
theorem paper_outside_example_neutral_cycle_not_affine : H1.t2_noAffineMod2_stmt :=
  @Paper2.r3w2_H1_t2_noAffineMod2

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_y5_1_1`. -/
theorem paper_outside_nonnegative_loop_iff_infinite_nohalt : H1.y5_1_1_stmt :=
  @Paper2.r3w2_H1_y5_1_1

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_lemma2`. -/
theorem paper_outside_return_map_lemma_nohalt : H1.lemma2_stmt :=
  @Paper2.r3w2_H1_lemma2

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_return_unique`. -/
theorem paper_outside_return_map_unique_nohalt : H1.return_unique_stmt :=
  @Paper2.r3w2_H1_return_unique

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_y5_1_2`. -/
theorem paper_outside_return_map_characterization_nohalt : H1.y5_1_2_stmt :=
  @Paper2.r3w2_H1_y5_1_2

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_y5_1_3`. -/
theorem paper_outside_sync_rank_characterization_nohalt : H1.y5_1_3_stmt :=
  @Paper2.r3w2_H1_y5_1_3

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_y5_1_4`. -/
theorem paper_outside_finite_check_bounded_forms_nohalt : H1.y5_1_4_stmt :=
  @Paper2.r3w2_H1_y5_1_4

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_y5_2_J`. -/
theorem paper_outside_pow2_modulus_bound : H1.y5_2_J_stmt :=
  @Paper2.r3w2_H1_y5_2_J

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_y5_2`. -/
theorem paper_outside_pow2_modulus_characterization : H1.y5_2_stmt :=
  @Paper2.r3w2_H1_y5_2

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H1_t2_full`. -/
theorem paper_outside_example_neutral_cycle_full : H1.t2_full_stmt :=
  @Paper2.r3w2_H1_t2_full

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_prop71aAuto`. -/
theorem paper_prev_map_f_order_automatic : H2.prop71aAuto_stmt :=
  @Paper2.r3w2_H2_prop71aAuto

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_prop71aTrans`. -/
theorem paper_prev_map_f_order_transitive : H2.prop71aTrans_stmt :=
  @Paper2.r3w2_H2_prop71aTrans

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_prop71aWF`. -/
theorem paper_prev_map_f_order_wf : H2.prop71aWF_stmt :=
  @Paper2.r3w2_H2_prop71aWF

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_prop71b`. -/
theorem paper_prev_map_f_descends : H2.prop71b_stmt :=
  @Paper2.r3w2_H2_prop71b

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_prop71c`. -/
theorem paper_prev_map_f_climb : H2.prop71c_stmt :=
  @Paper2.r3w2_H2_prop71c

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_prop71`. -/
theorem paper_prev_map_f_descent_order : H2.prop71_stmt :=
  @Paper2.r3w2_H2_prop71

/-- Entry for a remark (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_text71`. -/
theorem paper_prev_map_f_text : H2.text71_stmt :=
  @Paper2.r3w2_H2_text71

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_prop72aAuto`. -/
theorem paper_prev_map_g_order_automatic : H2.prop72aAuto_stmt :=
  @Paper2.r3w2_H2_prop72aAuto

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_prop72aTrans`. -/
theorem paper_prev_map_g_order_transitive : H2.prop72aTrans_stmt :=
  @Paper2.r3w2_H2_prop72aTrans

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_prop72aWF`. -/
theorem paper_prev_map_g_order_wf : H2.prop72aWF_stmt :=
  @Paper2.r3w2_H2_prop72aWF

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_prop72b`. -/
theorem paper_prev_map_g_descends : H2.prop72b_stmt :=
  @Paper2.r3w2_H2_prop72b

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_prop72c`. -/
theorem paper_prev_map_g_climb : H2.prop72c_stmt :=
  @Paper2.r3w2_H2_prop72c

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_prop72`. -/
theorem paper_prev_map_g_descent_order : H2.prop72_stmt :=
  @Paper2.r3w2_H2_prop72

/-- Entry for a remark (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_text72`. -/
theorem paper_prev_map_g_text : H2.text72_stmt :=
  @Paper2.r3w2_H2_text72

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_prop74`. -/
theorem paper_prev_pow2_multiplier_maps : H2.prop74_stmt :=
  @Paper2.r3w2_H2_prop74

/-- Entry for a remark (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_rem45a`. -/
theorem paper_prev_hypotheses_needed : H2.rem45a_stmt :=
  @Paper2.r3w2_H2_rem45a

/-- Entry for a remark (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_rem45b`. -/
theorem paper_prev_hypotheses_needed_branch : H2.rem45b_stmt :=
  @Paper2.r3w2_H2_rem45b

/-- Entry for a remark (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_rem45c`. -/
theorem paper_prev_hypotheses_needed_fibre : H2.rem45c_stmt :=
  @Paper2.r3w2_H2_rem45c

/-- Entry for a remark (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_rem46`. -/
theorem paper_prev_collatz_no_sync_rank : H2.rem46_stmt :=
  @Paper2.r3w2_H2_rem46

/-- Entry for a remark (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_rem46_plain`. -/
theorem paper_prev_collatz_no_sync_rank_plain : H2.rem46_plain_stmt.{u} :=
  @Paper2.r3w2_H2_rem46_plain

/-- Entry for a remark (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_rem46_C`. -/
theorem paper_prev_collatz_no_sync_rank_weak : H2.rem46_C_stmt.{u} :=
  @Paper2.r3w2_H2_rem46_C

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_lexPre`. -/
theorem paper_prev_lex_product_automatic : H2.lexPre_stmt :=
  @Paper2.r3w2_H2_lexPre

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_F5`. -/
theorem paper_prev_lex_certificate_no_descent : H2.F5_stmt :=
  @Paper2.r3w2_H2_F5

/-- Entry for a remark (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H2_remRank`. -/
theorem paper_prev_rankings_and_orders : H2.remRank_stmt.{u} :=
  @Paper2.r3w2_H2_remRank

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H3_r6blk`. -/
theorem paper_runs_runs_lex_no_descent : H3.r6blk_stmt.{u, v} :=
  @Paper2.r3w2_H3_r6blk

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H3_r6g`. -/
theorem paper_runs_lambda_graph_connected : H3.r6g_stmt :=
  @Paper2.r3w2_H3_r6g

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H3_r6bar_of_r6g`. -/
theorem paper_runs_lambda_lex_from_graph : H3.r6bar_of_r6g_stmt.{u, v} :=
  @Paper2.r3w2_H3_r6bar_of_r6g

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H3_r6bar`. -/
theorem paper_runs_lambda_lex_no_descent : H3.r6bar_stmt.{u, v} :=
  @Paper2.r3w2_H3_r6bar

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H5_cnt`. -/
theorem paper_count_failure_count_even_base : H5.cnt_stmt.{u} :=
  @Paper2.r3w2_H5_cnt

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H5_optA`. -/
theorem paper_count_failure_count_optimal : H5.optA_stmt :=
  @Paper2.r3w2_H5_optA

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H5_optB`. -/
theorem paper_count_failure_count_usual_order : H5.optB_stmt :=
  @Paper2.r3w2_H5_optB

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H5_optC_lower`. -/
theorem paper_count_failure_count_lower : H5.optC_lower_stmt.{u} :=
  @Paper2.r3w2_H5_optC_lower

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H5_optC_eq`. -/
theorem paper_count_failure_count_equality : H5.optC_eq_stmt :=
  @Paper2.r3w2_H5_optC_eq

/-- Entry for a remark (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H5_noteFracUpper`. -/
theorem paper_count_failing_seed_fraction_upper : H5.noteFracUpper_stmt :=
  @Paper2.r3w2_H5_noteFracUpper

/-- Entry for a remark (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H5_noteFracLower`. -/
theorem paper_count_failing_seed_fraction_lower : H5.noteFracLower_stmt.{u} :=
  @Paper2.r3w2_H5_noteFracLower

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H6_za`. -/
theorem paper_zeckendorf_zeckendorf_barrier : H6.za_stmt.{u} :=
  @Paper2.r3w2_H6_za

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H6_za_msb`. -/
theorem paper_zeckendorf_zeckendorf_barrier_msb : H6.za_msb_stmt.{u} :=
  @Paper2.r3w2_H6_za_msb

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H7_thm2sharp_all`. -/
theorem paper_dwf_transitive_irreflexive_window : H7.thm2sharp_all_stmt.{u} :=
  @Paper2.r3w2_H7_thm2sharp_all

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H7_cor2sharp_all`. -/
theorem paper_dwf_transitive_irreflexive_window_cor : H7.cor2sharp_all_stmt.{u} :=
  @Paper2.r3w2_H7_cor2sharp_all

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H7_thm3k_all`. -/
theorem paper_dwf_eligible_paths_chain : H7.thm3k_all_stmt.{u} :=
  @Paper2.r3w2_H7_thm3k_all

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H7_cor3k_all`. -/
theorem paper_dwf_eligible_pairs_no_disjunctive_wf : H7.cor3k_disj_all_stmt.{u} ∧ H7.cor3k_auto_all_stmt.{u} ∧ H7.cor3k_each_all_stmt.{u} ∧ H7.cor3k_Mfull_all_stmt.{u} ∧ H7.cor3k_Mfull_each_all_stmt.{u} ∧ H7.thmA_base.{u} (fun k => 2 ≤ k) :=
  @Paper2.r3w2_H7_cor3k_all

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H7_thm2sharp_pow2`. -/
theorem paper_dwf_transitive_irreflexive_window_pow2 : H7.thm2sharp_pow2_stmt.{u} :=
  @Paper2.r3w2_H7_thm2sharp_pow2

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H7_cor2sharp_pow2`. -/
theorem paper_dwf_transitive_irreflexive_window_cor_pow2 : H7.cor2sharp_pow2_stmt.{u} :=
  @Paper2.r3w2_H7_cor2sharp_pow2

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H7_thm3k_pow2`. -/
theorem paper_dwf_eligible_paths_chain_pow2 : H7.thm3k_pow2_stmt.{u} :=
  @Paper2.r3w2_H7_thm3k_pow2

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H7_cor3k_pow2`. -/
theorem paper_dwf_eligible_pairs_no_disjunctive_wf_pow2 : H7.cor3k_disj_pow2_stmt.{u} ∧ H7.cor3k_auto_pow2_stmt.{u} ∧ H7.cor3k_each_pow2_stmt.{u} ∧ H7.cor3k_Mfull_pow2_stmt.{u} ∧ H7.cor3k_Mfull_each_pow2_stmt.{u} ∧ H7.thmA_base.{u} H7.PowTwoBase :=
  @Paper2.r3w2_H7_cor3k_pow2

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_Wide_accSeg`. -/
theorem paper_win_odd_set_segment_descent : Wide.accSeg_stmt.{u} :=
  @Paper2.r3w2_Wide_accSeg

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_Wide_windowCh`. -/
theorem paper_win_window_chain : Wide.windowCh_stmt.{u} :=
  @Paper2.r3w2_Wide_windowCh

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_Wide_windowChExists`. -/
theorem paper_win_window_chain_witness : Wide.windowChExists_stmt.{u} :=
  @Paper2.r3w2_Wide_windowChExists

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_Wide_thm1`. -/
theorem paper_win_contains_class_odd_base_wide : Wide.thm1_stmt.{u} :=
  @Paper2.r3w2_Wide_thm1

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_Wide_wtop`. -/
theorem paper_win_top_window_no_descent : Wide.wtop_stmt.{u} :=
  @Paper2.r3w2_Wide_wtop

/-- Entry for the bridge between a definition of the paper and its Lean form (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_udzero_iff_limsup`. -/
theorem paper_density_upper_density_zero_bridge : H4.udzero_iff_limsup_stmt :=
  @Paper2.r3w2_H4_udzero_iff_limsup

/-- Entry for the bridge between a definition of the paper and its Lean form (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_ldge_liminf`. -/
theorem paper_density_lower_density_bridge : H4.ldge_liminf_stmt :=
  @Paper2.r3w2_H4_ldge_liminf

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_eprec_machine_low`. -/
theorem paper_density_failure_set_machine_low : H4.eprec_machine_low_stmt.{u} :=
  @Paper2.r3w2_H4_eprec_machine_low

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_eprec_machine_up`. -/
theorem paper_density_failure_set_machine_top : H4.eprec_machine_up_stmt.{u} :=
  @Paper2.r3w2_H4_eprec_machine_up

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_densS_explicit`. -/
theorem paper_density_failure_lower_density_explicit : H4.densS_explicit_stmt.{u} :=
  @Paper2.r3w2_H4_densS_explicit

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_densSUp_explicit`. -/
theorem paper_density_top_failure_lower_density_explicit : H4.densSUp_explicit_stmt.{u} :=
  @Paper2.r3w2_H4_densSUp_explicit

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_densS_quant_paper`. -/
theorem paper_density_failure_density_paper : H4.densS_quant_paper_stmt.{u} :=
  @Paper2.r3w2_H4_densS_quant_paper

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_densSUp_quant_paper`. -/
theorem paper_density_top_failure_density_paper : H4.densSUp_quant_paper_stmt.{u} :=
  @Paper2.r3w2_H4_densSUp_quant_paper

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_densS_wait`. -/
theorem paper_density_failure_density_bounded_wait : H4.densS_wait_stmt.{u} :=
  @Paper2.r3w2_H4_densS_wait

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_densSUp_wait`. -/
theorem paper_density_top_failure_density_bounded_wait : H4.densSUp_wait_stmt.{u} :=
  @Paper2.r3w2_H4_densSUp_wait

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_lemma1_cyl`. -/
theorem paper_density_regular_set_cylinder : H4.lemma1_cyl_stmt.{u} :=
  @Paper2.r3w2_H4_lemma1_cyl

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_lemma1_density`. -/
theorem paper_density_regular_set_lower_density : H4.lemma1_density_stmt.{u} :=
  @Paper2.r3w2_H4_lemma1_density

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_densS`. -/
theorem paper_density_failure_positive_density : H4.densS_stmt.{u} :=
  @Paper2.r3w2_H4_densS

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_densS_pos`. -/
theorem paper_density_failure_positive_upper_density : H4.densS_pos_stmt.{u} :=
  @Paper2.r3w2_H4_densS_pos

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_densSUp`. -/
theorem paper_density_top_failure_positive_density : H4.densSUp_stmt.{u} :=
  @Paper2.r3w2_H4_densSUp

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H4_densSUp_pos`. -/
theorem paper_density_top_failure_positive_upper_density : H4.densSUp_pos_stmt.{u} :=
  @Paper2.r3w2_H4_densSUp_pos

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H8_guardHit`. -/
theorem paper_ret_guard_hit : H8.guardHit_stmt.{u} :=
  @Paper2.r3w2_H8_guardHit

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H8_evenGuard`. -/
theorem paper_ret_even_base_guard : H8.evenGuard_stmt.{u} :=
  @Paper2.r3w2_H8_evenGuard

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H8_thm1Pow2`. -/
theorem paper_ret_contains_class_pow2_base : H8.thm1Pow2_stmt.{u} :=
  @Paper2.r3w2_H8_thm1Pow2

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H8_thm2Pow2`. -/
theorem paper_ret_types_t012_pow2_base : H8.thm2Pow2_stmt.{u} :=
  @Paper2.r3w2_H8_thm2Pow2

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H8_q4entPow2`. -/
theorem paper_ret_entropy_free_pow2_base : H8.q4entPow2_stmt.{u} :=
  @Paper2.r3w2_H8_q4entPow2

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H8_thm1All`. -/
theorem paper_ret_contains_class_all_bases : H8.thm1All_stmt.{u} :=
  @Paper2.r3w2_H8_thm1All

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H8_q4evenAll`. -/
theorem paper_ret_even_set_first_return : H8.q4evenAll_stmt.{u} :=
  @Paper2.r3w2_H8_q4evenAll

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H8_q4evenPow2`. -/
theorem paper_ret_even_set_first_return_pow2 : H8.q4evenPow2_stmt.{u} :=
  @Paper2.r3w2_H8_q4evenPow2

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper2.r3w2_H8_evenHD`. -/
theorem paper_ret_even_base_no_transitivity : H8.evenHD_stmt.{u} :=
  @Paper2.r3w2_H8_evenHD

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J1_y2u`. -/
theorem paper_mixed_base_union_of_bases : Y2U.y2u_stmt.{u} :=
  @Paper3.r3w3_J1_y2u

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J1_corU1`. -/
theorem paper_mixed_base_union_of_bases_union : Y2U.corU1_stmt :=
  @Paper3.r3w3_J1_corU1

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J1_corU2`. -/
theorem paper_mixed_base_union_of_bases_far_pairs : Y2U.corU2_stmt :=
  @Paper3.r3w3_J1_corU2

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J1_corU3`. -/
theorem paper_mixed_base_union_of_bases_boolean : Y2U.corU3_stmt :=
  @Paper3.r3w3_J1_corU3

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J2_y6a`. -/
theorem paper_four_thirds_barrier : Y6A.y6a_stmt.{u} :=
  @Paper3.r3w3_J2_y6a

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J2_y6a_anyB`. -/
theorem paper_four_thirds_barrier_any_threshold : Y6A.y6a_anyB_stmt.{u} :=
  @Paper3.r3w3_J2_y6a_anyB

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J2_y6a_pow2`. -/
theorem paper_four_thirds_barrier_pow2 : Y6A.y6a_pow2_stmt.{u} :=
  @Paper3.r3w3_J2_y6a_pow2

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J2_y6a_nonpow2`. -/
theorem paper_four_thirds_barrier_np2 : Y6A.y6a_nonpow2_stmt.{u} :=
  @Paper3.r3w3_J2_y6a_nonpow2

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J2_wf_needed`. -/
theorem paper_four_thirds_wf_needed : Y6A.wf_needed_stmt :=
  @Paper3.r3w3_J2_wf_needed

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J3_q5ord`. -/
theorem paper_level_componentwise_order : Q5ORD.q5ord_stmt :=
  @Paper3.r3w3_J3_q5ord

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J3_q5ord_F`. -/
theorem paper_level_componentwise_order_no_failure : Q5ORD.q5ord_F_stmt :=
  @Paper3.r3w3_J3_q5ord_F

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J3_q5ord_orbit`. -/
theorem paper_level_componentwise_order_orbits : Q5ORD.q5ord_orbit_stmt :=
  @Paper3.r3w3_J3_q5ord_orbit

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J3_q5ord_orbit_B`. -/
theorem paper_level_componentwise_order_orbits_bound : Q5ORD.q5ord_orbit_B_stmt :=
  @Paper3.r3w3_J3_q5ord_orbit_B

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J3_exF`. -/
theorem paper_level_example_f_in_family : Q5ORD.exF_stmt :=
  @Paper3.r3w3_J3_exF

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_lemma1p_thm`. -/
theorem paper_growth_residue_steps_lemma : R5A.lemma1p_stmt :=
  @Paper3.r3w3_J4_lemma1p_thm

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_lemma24`. -/
theorem paper_growth_infinite_tree_lemma : R5A.lemma24_stmt :=
  @Paper3.r3w3_J4_lemma24

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_truncRet_exists_thm`. -/
theorem paper_growth_truncated_return_exists : R5A.truncRet_exists_stmt :=
  @Paper3.r3w3_J4_truncRet_exists_thm

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_truncRet_unique_thm`. -/
theorem paper_growth_truncated_return_unique : R5A.truncRet_unique_stmt :=
  @Paper3.r3w3_J4_truncRet_unique_thm

/-- Entry for the bridge between a definition of the paper and its Lean form (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_gam_tendsto_thm`. -/
theorem paper_growth_growth_rate_limit : R5A.gam_tendsto_stmt :=
  @Paper3.r3w3_J4_gam_tendsto_thm

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5B_1`. -/
theorem paper_growth_neutral_loop_obstruction : R5A.r5B_1_stmt :=
  @Paper3.r3w3_J4_r5B_1

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5B_4`. -/
theorem paper_growth_fine_graph_sufficient : R5A.r5B_4_stmt :=
  @Paper3.r3w3_J4_r5B_4

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5C_2`. -/
theorem paper_growth_bounded_implies_rate_at_most_one : R5A.r5C_2_stmt :=
  @Paper3.r3w3_J4_r5C_2

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5C_3`. -/
theorem paper_growth_rate_below_one_semidecidable : R5A.r5C_3_stmt :=
  @Paper3.r3w3_J4_r5C_3

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5C_4`. -/
theorem paper_growth_evidence_search : R5A.r5C_4_stmt :=
  @Paper3.r3w3_J4_r5C_4

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5B_2`. -/
theorem paper_growth_expanding_loop_obstruction : R5A.r5B_2_stmt :=
  @Paper3.r3w3_J4_r5B_2

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5B_3`. -/
theorem paper_growth_expanding_cycle_obstruction : R5A.r5B_3_stmt :=
  @Paper3.r3w3_J4_r5B_3

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5C_1`. -/
theorem paper_growth_rate_below_one_iff_fine_graph : R5A.r5C_1_stmt :=
  @Paper3.r3w3_J4_r5C_1

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5D`. -/
theorem paper_growth_strong_condition_modulus : R5A.r5D_stmt :=
  @Paper3.r3w3_J4_r5D

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5I`. -/
theorem paper_growth_rate_above_one_iff_evidence : R5A.r5I_stmt :=
  @Paper3.r3w3_J4_r5I

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5I_O`. -/
theorem paper_growth_o_has_rate_one : R5A.r5I_O_stmt :=
  @Paper3.r3w3_J4_r5I_O

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5I_cor`. -/
theorem paper_growth_rate_not_one_search : R5A.r5I_cor_stmt :=
  @Paper3.r3w3_J4_r5I_cor

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5C_5`. -/
theorem paper_growth_finite_tree_rate : R5A.r5C_5_stmt :=
  @Paper3.r3w3_J4_r5C_5

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5A`. -/
theorem paper_growth_finite_tree_characterization : R5A.r5A_stmt :=
  @Paper3.r3w3_J4_r5A

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5A_dec`. -/
theorem paper_growth_finite_tree_finite_check : R5A.r5A_dec_stmt :=
  @Paper3.r3w3_J4_r5A_dec

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J5_z01L`. -/
theorem paper_multiset_transducer_low : Z01.Z01L_stmt :=
  @Paper3.r3w3_J5_z01L

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J5_z01M`. -/
theorem paper_multiset_transducer_top : Z01.Z01M_stmt :=
  @Paper3.r3w3_J5_z01M

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J5_countMon`. -/
theorem paper_multiset_count_monotone : Z01.countMon_stmt.{u} :=
  @Paper3.r3w3_J5_countMon

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J5_z01i1`. -/
theorem paper_multiset_transducer_low_lengths : Z01.Z01I1_stmt.{u, v} :=
  @Paper3.r3w3_J5_z01i1

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J5_z02L`. -/
theorem paper_multiset_transducer_two_sided : Z01.Z02L_stmt :=
  @Paper3.r3w3_J5_z02L

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J5_f36a`. -/
theorem paper_multiset_transducer_row : Z01.F36a_stmt :=
  @Paper3.r3w3_J5_f36a

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J6_lemma1`. -/
theorem paper_outside_class_time_lemma : H1h.lemma1_stmt :=
  @Paper3.r3w3_J6_lemma1

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J6_rep_indep`. -/
theorem paper_outside_class_time_independent_row : H1h.rep_indep_stmt :=
  @Paper3.r3w3_J6_rep_indep

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J6_lemma2`. -/
theorem paper_outside_return_map_lemma : H1h.lemma2_stmt :=
  @Paper3.r3w3_J6_lemma2

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J6_return_unique`. -/
theorem paper_outside_return_map_unique : H1h.return_unique_stmt :=
  @Paper3.r3w3_J6_return_unique

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J6_y5_1_1`. -/
theorem paper_outside_nonnegative_loop_iff_infinite : H1h.y5_1_1_stmt :=
  @Paper3.r3w3_J6_y5_1_1

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J6_y5_1_2`. -/
theorem paper_outside_return_map_characterization : H1h.y5_1_2_stmt :=
  @Paper3.r3w3_J6_y5_1_2

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J6_y5_1_3`. -/
theorem paper_outside_sync_rank_characterization : H1h.y5_1_3_stmt :=
  @Paper3.r3w3_J6_y5_1_3

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J6_y5_1_4`. -/
theorem paper_outside_finite_check_bounded_forms : H1h.y5_1_4_stmt :=
  @Paper3.r3w3_J6_y5_1_4

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J6_bridge`. -/
theorem paper_outside_halting_class_bridge_row : H1h.bridge_stmt :=
  @Paper3.r3w3_J6_bridge

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J6_bridge_full`. -/
theorem paper_outside_halting_class_bridge : H1h.bridge_full_stmt :=
  @Paper3.r3w3_J6_bridge_full

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J6_rep_indep_full`. -/
theorem paper_outside_class_time_independent : H1h.rep_indep_full_stmt :=
  @Paper3.r3w3_J6_rep_indep_full

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J6_bridge_return`. -/
theorem paper_outside_halting_class_bridge_return : H1h.bridge_return_stmt :=
  @Paper3.r3w3_J6_bridge_return

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J7_oddNL`. -/
theorem paper_odd_base_failure_count_odd_base : H5.oddNL_stmt.{u} :=
  @Paper3.r3w3_J7_oddNL

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J7_coverL`. -/
theorem paper_odd_base_covering_lemma : OddNL.coverL_stmt :=
  @Paper3.r3w3_J7_coverL

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J7_coverL_suff`. -/
theorem paper_odd_base_covering_lemma_sufficient : OddNL.coverL_suff_stmt :=
  @Paper3.r3w3_J7_coverL_suff

/-- Entry for a remark (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J7_coverL_n0one_false`. -/
theorem paper_odd_base_covering_lemma_threshold_needed : OddNL.coverL_n0one_false_stmt :=
  @Paper3.r3w3_J7_coverL_n0one_false

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J7_hypCoverL`. -/
theorem paper_odd_base_covering_hypothesis_holds : H5.HypCoverL :=
  @Paper3.r3w3_J7_hypCoverL

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J8_z03pCond`. Hypotheses that state theorems of the literature: `MaynardThm34Hyp`. -/
theorem paper_primes_prime_orbit_segment : Z03.z03pCond_stmt :=
  @Paper3.r3w3_J8_z03pCond

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J8_z03skPrimeCond`. Hypotheses that state theorems of the literature: `MaynardThm34Hyp`. -/
theorem paper_primes_prime_permutation_invariant : Z03.z03skPrimeCond_stmt :=
  @Paper3.r3w3_J8_z03skPrimeCond

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J8_z03skCorCond`. Hypotheses that state theorems of the literature: `MaynardThm34Hyp`. -/
theorem paper_primes_multiplicatively_definable : Z03.z03skCorCond_stmt :=
  @Paper3.r3w3_J8_z03skCorCond

/-- Entry for a remark (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J8_z03note`. -/
theorem paper_primes_maynard_note : Z03.z03note_stmt :=
  @Paper3.r3w3_J8_z03note

/-- Entry for a remark (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J8_not_noAdm`. -/
theorem paper_primes_maynard_no_admissible_false : ¬ Z03.MaynardThm34NoAdm :=
  @Paper3.r3w3_J8_not_noAdm

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_densS_noTrans`. -/
theorem paper_sharp_density_needs_transitivity : J9.densS_noTrans_stmt.{u} → ¬ F34.CollatzConj :=
  @Paper3.r3w3_J9_densS_noTrans

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_densSUp_noTrans`. -/
theorem paper_sharp_top_density_needs_transitivity : J9.densSUp_noTrans_stmt.{u} → ¬ F34.CollatzConj :=
  @Paper3.r3w3_J9_densSUp_noTrans

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_r6blk_noTrans`. -/
theorem paper_sharp_runs_needs_transitivity : J9.r6blk_noTrans_stmt.{u, v} → ¬ F34.CollatzConj :=
  @Paper3.r3w3_J9_r6blk_noTrans

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_r6bar_noTrans`. -/
theorem paper_sharp_lambda_needs_transitivity : J9.r6bar_noTrans_stmt.{u, v} → ¬ F34.CollatzConj :=
  @Paper3.r3w3_J9_r6bar_noTrans

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_F5_noSW`. -/
theorem paper_sharp_lex_needs_strict_weak : J9.F5_noSW_stmt → ¬ F34.CollatzConj :=
  @Paper3.r3w3_J9_F5_noSW

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_not_F5_noIncomp`. -/
theorem paper_sharp_lex_needs_incomparability : ¬ J9.F5_noIncomp_stmt :=
  @Paper3.r3w3_J9_not_F5_noIncomp

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_lex_not_wf`. -/
theorem paper_sharp_lex_product_not_wf : ¬ WellFounded (H2.lexProd J9.LR) :=
  @Paper3.r3w3_J9_lex_not_wf

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_not_y5_2_J_noPow2`. -/
theorem paper_sharp_modulus_needs_pow2 : ¬ J9.y5_2_J_noPow2_stmt :=
  @Paper3.r3w3_J9_not_y5_2_J_noPow2

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_sharp_answer_noPow2`. -/
theorem paper_sharp_answer_needs_pow2 : J9.sharp_answer_noPow2_stmt → ¬ F34.CollatzConj :=
  @Paper3.r3w3_J9_sharp_answer_noPow2

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_not_r6g_noX0`. -/
theorem paper_sharp_graph_needs_threshold : ¬ J9.r6g_noX0_stmt :=
  @Paper3.r3w3_J9_not_r6g_noX0

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_not_F5_noSW`. -/
theorem paper_sharp_lex_strict_weak_false : ¬ J9.F5_noSW_stmt :=
  @Paper3.r3w3_J9_not_F5_noSW

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_not_F5_noTrans`. -/
theorem paper_sharp_lex_transitivity_false : ¬ J9.F5_noTrans_stmt :=
  @Paper3.r3w3_J9_not_F5_noTrans

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_not_lexPreWF_noTrans`. -/
theorem paper_sharp_lex_preorder_transitivity_false : ¬ J9.NegLex.lexPreWF_noTrans_stmt :=
  @Paper3.r3w3_J9_not_lexPreWF_noTrans

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_not_exists_condProp`. -/
theorem paper_sharp_propagation_condition_fails : ¬ ∃ J, H1.CondPropAt J9.gTP J :=
  @Paper3.r3w3_J9_not_exists_condProp

/-- Entry for a remark (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_opt2_five`. -/
theorem paper_sharp_count_coefficient_five : ∀ B n : ℕ, H5.FCount 2 B (· < ·) n ≤ 5 * n.choose (H5.kn n) :=
  @Paper3.r3w3_J9_opt2_five

/-- Entry for a remark (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J9_opt2_nine_half`. -/
theorem paper_sharp_count_coefficient_nine_half : ∀ B n : ℕ, 2 * H5.FCount 2 B (· < ·) n ≤ 9 * n.choose (H5.kn n) :=
  @Paper3.r3w3_J9_opt2_nine_half

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_H3_lexpre`. -/
theorem paper_prev_lex_product_preorders : H3.lexpre_stmt.{u} :=
  @Paper3.r3w3_H3_lexpre

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_main_classHD_base`. -/
theorem paper_ret_class_union_no_later_visit_descent : ClassAll.classHD_base_stmt.{u} :=
  @Paper3.r3w3_main_classHD_base

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_main_classHD_all_of_base`. -/
theorem paper_ret_class_union_transitive_from_base : ClassAll.classHD_base_stmt.{u} → ClassAll.classHD_all_stmt.{u} :=
  @Paper3.r3w3_main_classHD_all_of_base

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_H8_evenGuardWide`. -/
theorem paper_ret_even_base_guard_wide : H8.evenGuardWide_stmt.{u} :=
  @Paper3.r3w3_H8_evenGuardWide

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_H8_evenGuard_of_wide`. -/
theorem paper_ret_even_base_guard_from_wide : H8.evenGuardWide_stmt.{u} → H8.evenGuard_stmt.{u} :=
  @Paper3.r3w3_H8_evenGuard_of_wide

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_H8_guard_iff`. -/
theorem paper_ret_guard_hit_iff_class_guard : ∀ (k : ℕ), H8.guardHitAt_stmt.{u} k ↔ H8.classGuardAt_stmt.{u} k :=
  @Paper3.r3w3_H8_guard_iff

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_H8_evenGuardWide_of_guardHit`. -/
theorem paper_ret_even_base_guard_from_hit : H8.guardHit_stmt.{u} → H8.evenGuardWide_stmt.{u} :=
  @Paper3.r3w3_H8_evenGuardWide_of_guardHit

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_H8_j10_iff`. -/
theorem paper_ret_odd_base_guard_iff : ∀ {k : ℕ} (hodd : k % 2 = 1), H8.classGuardAt_stmt.{u} k ↔ H8.guardHitAt_stmt.{u} k :=
  @Paper3.r3w3_H8_j10_iff

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_IV40_topPump`. -/
theorem paper_top_top_pumping : TopFin.topPump_stmt.{u} :=
  @Paper3.r3w3_IV40_topPump

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_IV40_topLen`. -/
theorem paper_top_top_fibre_digit_length_bound : TopFin.topLen_stmt.{u} :=
  @Paper3.r3w3_IV40_topLen

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_IV40_topFin`. -/
theorem paper_top_top_finite_lower_sets : TopFin.topFin_stmt.{u} :=
  @Paper3.r3w3_IV40_topFin

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_truncRet_check`. -/
theorem paper_growth_truncated_return_finite_check : R5A.truncRet_check_stmt :=
  @Paper3.r3w3_J4_truncRet_check

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_fineEdge_bound`. -/
theorem paper_growth_fine_edges_bounded_search : R5A.fineEdge_bound_stmt :=
  @Paper3.r3w3_J4_fineEdge_bound

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_FG_bound`. -/
theorem paper_growth_fine_graph_short_walks : R5A.FG_bound_stmt :=
  @Paper3.r3w3_J4_FG_bound

/-- Entry for the bridge between a definition of the paper and its Lean form (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_LamMax_spec`. -/
theorem paper_growth_lambda_max_reading : R5A.LamMax_spec_stmt :=
  @Paper3.r3w3_J4_LamMax_spec

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_J4_r5D_cor`. -/
theorem paper_growth_strong_condition_fails_on_o : R5A.r5D_cor_stmt :=
  @Paper3.r3w3_J4_r5D_cor

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_transCh`. -/
theorem paper_chains_transversal_chains : TransCh.transCh_stmt :=
  @Paper3.r3w3_F28a_transCh

/-- Entry for the bridge between a definition of the paper and its Lean form (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F40_matveev23`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_matveev_form_used : TransCh.matveev23_stmt :=
  @Paper3.r3w3_F40_matveev23

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F40_chainDioInhP`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_chain_diophantine_inhomogeneous_prime : ChainDio.chainDioInhP_stmt :=
  @Paper3.r3w3_F40_chainDioInhP

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F40_gP_mono`. -/
theorem paper_chains_chain_rate_prime_monotone : ChainDio.gP_mono_stmt :=
  @Paper3.r3w3_F40_gP_mono

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F40_chainDioInhP_cell`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_chain_diophantine_inhomogeneous_prime_cell : ChainDio.chainDioInhP_cell_stmt :=
  @Paper3.r3w3_F40_chainDioInhP_cell

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F40_chain3TP`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_chain_three_terms_prime : ChainDio.chain3TP_stmt :=
  @Paper3.r3w3_F40_chain3TP

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F40_chain23P`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_chain_two_three_prime : ChainDio.chain23P_stmt :=
  @Paper3.r3w3_F40_chain23P

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F40_transChMirror`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_transversal_chains_mirror : ChainDio.transChMirror_stmt :=
  @Paper3.r3w3_F40_transChMirror

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_lemma1`. -/
theorem paper_level_residue_time_lemma : Q5UB.lemma1_stmt :=
  @Paper3.r3w3_F4_lemma1

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_lemma2`. -/
theorem paper_level_all_active_lemma : Q5UB.lemma2_stmt :=
  @Paper3.r3w3_F4_lemma2

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_lev_order`. -/
theorem paper_level_level_order : Q5UB.lev_order_stmt :=
  @Paper3.r3w3_F4_lev_order

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_levAdm_exists`. -/
theorem paper_level_level_numbering_exists : Q5UB.levAdm_exists_stmt :=
  @Paper3.r3w3_F4_levAdm_exists

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_q5ub`. -/
theorem paper_level_level_upper_bound : Q5UB.q5ub_stmt :=
  @Paper3.r3w3_F4_q5ub

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_q5ub_zero`. -/
theorem paper_level_level_upper_bound_zero : Q5UB.q5ub_zero_stmt :=
  @Paper3.r3w3_F4_q5ub_zero

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_q5usual`. -/
theorem paper_level_usual_order_bound : Q5UB.q5usual_stmt :=
  @Paper3.r3w3_F4_q5usual

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_spec_growth`. -/
theorem paper_level_spectral_radius_walk_sums : Q5UB.spec_growth_stmt :=
  @Paper3.r3w3_F4_spec_growth

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_q5ub_G`. -/
theorem paper_level_level_upper_bound_walk_sum : Q5UB.q5ub_G_stmt :=
  @Paper3.r3w3_F4_q5ub_G

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_q5usual_G`. -/
theorem paper_level_usual_order_bound_walk_sum : Q5UB.q5usual_G_stmt :=
  @Paper3.r3w3_F4_q5usual_G

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_exF_hinv`. -/
theorem paper_level_example_f_invariant_entropy : Q5UB.exF_hinv_stmt :=
  @Paper3.r3w3_F4_exF_hinv

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_exF_hwalk`. -/
theorem paper_level_example_f_walk_entropy_positive : Q5UB.exF_hwalk_stmt :=
  @Paper3.r3w3_F4_exF_hwalk

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_exF_hwalk_third`. -/
theorem paper_level_example_f_walk_entropy_third : Q5UB.exF_hwalk_third_stmt :=
  @Paper3.r3w3_F4_exF_hwalk_third

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_exF_gap`. -/
theorem paper_level_example_f_gap : Q5UB.exF_gap_stmt :=
  @Paper3.r3w3_F4_exF_gap

/-- Entry for an example (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_exF_notopt`. -/
theorem paper_level_example_f_not_optimal_row : Q5UB.exF_notopt_stmt :=
  @Paper3.r3w3_F4_exF_notopt

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F4_exF_notopt_full`. -/
theorem paper_level_example_f_not_optimal : Q5UB.exF_notopt_full_stmt :=
  @Paper3.r3w3_F4_exF_notopt_full

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_lexmax_order`. -/
theorem paper_cstar_lexmax_order : LexMax.lexmax_order_stmt :=
  @Paper3.r3w3_F36f_lexmax_order

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_lexmax_machine`. -/
theorem paper_cstar_lexmax_machine : LexMax.lexmax_machine_stmt :=
  @Paper3.r3w3_F36f_lexmax_machine

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_lexmax_inO`. -/
theorem paper_cstar_lexmax_in_class : LexMax.lexmax_inO_stmt :=
  @Paper3.r3w3_F36f_lexmax_inO

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_lexmax_fail`. -/
theorem paper_cstar_lexmax_failure_set : LexMax.lexmax_fail_stmt :=
  @Paper3.r3w3_F36f_lexmax_fail

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_lexmax_tail`. -/
theorem paper_cstar_lexmax_tail : LexMax.lexmax_tail_stmt :=
  @Paper3.r3w3_F36f_lexmax_tail

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_rho_half`. -/
theorem paper_cstar_lexmax_tail_number : LexMax.rho_half_stmt :=
  @Paper3.r3w3_F36f_rho_half

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_lexmax_cor`. -/
theorem paper_cstar_lexmax_upper_bound : LexMax.lexmax_cor_stmt :=
  @Paper3.r3w3_F36f_lexmax_cor

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_lexmax_cor_num`. -/
theorem paper_cstar_lexmax_upper_bound_number : LexMax.lexmax_cor_num_stmt :=
  @Paper3.r3w3_F36f_lexmax_cor_num

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_window_lb`. -/
theorem paper_cstar_window_lower_bound_paper : LexMax.window_lb_stmt :=
  @Paper3.r3w3_F36f_window_lb

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_window_lb_strong`. -/
theorem paper_cstar_window_lower_bound : LexMax.window_lb_strong_stmt :=
  @Paper3.r3w3_F36f_window_lb_strong

/-- Entry for a remark (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_window_ratio`. -/
theorem paper_cstar_window_lower_bound_ratio : LexMax.window_ratio_stmt :=
  @Paper3.r3w3_F36f_window_ratio

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_aff_lb1_pos`. -/
theorem paper_cstar_affine_bound_rational_ratio : LexMax.aff_lb1_pos_stmt.{0} :=
  @Paper3.r3w3_F36f_aff_lb1_pos

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_aff_lb2_pos`. -/
theorem paper_cstar_affine_lower_density : LexMax.aff_lb2_pos_stmt.{0} :=
  @Paper3.r3w3_F36f_aff_lb2_pos

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_aff_lb2_explicit_pos`. -/
theorem paper_cstar_affine_lower_density_explicit : LexMax.aff_lb2_explicit_pos_stmt.{0} :=
  @Paper3.r3w3_F36f_aff_lb2_explicit_pos

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_lexmax_inAff`. -/
theorem paper_cstar_lexmax_affine : LexMax.lexmax_inAff_stmt :=
  @Paper3.r3w3_F36f_lexmax_inAff

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_aff_lb3_pos`. -/
theorem paper_cstar_affine_cstar_bounds : LexMax.aff_lb3_pos_stmt :=
  @Paper3.r3w3_F36f_aff_lb3_pos

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_aff_lb1`. -/
theorem paper_cstar_affine_bound_rational_ratio_nat : LexMax.aff_lb1_stmt.{0} :=
  @Paper3.r3w3_F36f_aff_lb1

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_aff_lb2`. -/
theorem paper_cstar_affine_lower_density_nat : LexMax.aff_lb2_stmt.{0} :=
  @Paper3.r3w3_F36f_aff_lb2

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_aff_lb2_explicit`. -/
theorem paper_cstar_affine_lower_density_explicit_nat : LexMax.aff_lb2_explicit_stmt.{0} :=
  @Paper3.r3w3_F36f_aff_lb2_explicit

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36f_aff_lb3`. -/
theorem paper_cstar_affine_cstar_bounds_nat : LexMax.aff_lb3_stmt :=
  @Paper3.r3w3_F36f_aff_lb3

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F44_claimA`. -/
theorem paper_window_count_count_function_barrier : Z50.claimA_stmt :=
  @Paper3.r3w3_F44_claimA

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F44_claimA_real`. -/
theorem paper_window_count_count_function_barrier_real : Z50.claimA_real_stmt :=
  @Paper3.r3w3_F44_claimA_real

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F44_claimA_IE`. -/
theorem paper_window_count_count_function_barrier_frequencies : Z50.claimA_IE_stmt :=
  @Paper3.r3w3_F44_claimA_IE

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F44_claimB`. -/
theorem paper_window_count_frequency_continuous_barrier : Z50.claimB_stmt :=
  @Paper3.r3w3_F44_claimB

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F44`. -/
theorem paper_window_count_count_function_row : Z50.f44_stmt :=
  @Paper3.r3w3_F44

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_shadowX`. -/
theorem paper_limits_shadow_lemma : F28b.shadowX_stmt :=
  @Paper3.r3w3_F28b_shadowX

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_step`. -/
theorem paper_limits_signed_dirichlet : F28b.step_stmt :=
  @Paper3.r3w3_F28b_step

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_dense`. -/
theorem paper_limits_one_sided_approximation : F28b.dense_stmt :=
  @Paper3.r3w3_F28b_dense

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_altChainL`. -/
theorem paper_limits_alternating_chain_lambda : F28b.altChainL_stmt :=
  @Paper3.r3w3_F28b_altChainL

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_altChain`. -/
theorem paper_limits_alternating_chain : F28b.altChain_stmt :=
  @Paper3.r3w3_F28b_altChain

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_altChainR`. -/
theorem paper_limits_alternating_chain_cells : F28b.altChainR_stmt :=
  @Paper3.r3w3_F28b_altChainR

/-- Entry for a remark (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_transNot13`. -/
theorem paper_limits_transitions_not_sparse : F28b.transNot13_stmt :=
  @Paper3.r3w3_F28b_transNot13

/-- Entry for a remark (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_selfAvoidRB`. -/
theorem paper_limits_self_avoiding_run_bounded : F28b.selfAvoidRB_stmt :=
  @Paper3.r3w3_F28b_selfAvoidRB

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_runCount`. -/
theorem paper_limits_run_count : F28b.runCount_stmt :=
  @Paper3.r3w3_F28b_runCount

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_rbBar`. -/
theorem paper_limits_run_bounded_barrier : F28b.rbBar_stmt :=
  @Paper3.r3w3_F28b_rbBar

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_rbBarOne`. -/
theorem paper_limits_run_bounded_barrier_one : F28b.rbBarOne_stmt :=
  @Paper3.r3w3_F28b_rbBarOne

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_dichoA`. -/
theorem paper_limits_lambda_dichotomy_a : F28b.dichoA_stmt :=
  @Paper3.r3w3_F28b_dichoA

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_dichoABar`. -/
theorem paper_limits_lambda_dichotomy_a_barrier : F28b.dichoABar_stmt :=
  @Paper3.r3w3_F28b_dichoABar

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_dichoB`. -/
theorem paper_limits_lambda_dichotomy_b : F28b.dichoB_stmt :=
  @Paper3.r3w3_F28b_dichoB

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_noAbsorb`. -/
theorem paper_limits_no_absorption : F28b.noAbsorb_stmt :=
  @Paper3.r3w3_F28b_noAbsorb

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_noAbsorb13`. -/
theorem paper_limits_no_absorption_two_classes : F28b.noAbsorb13_stmt :=
  @Paper3.r3w3_F28b_noAbsorb13

/-- Entry for a remark (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28b_dichoIff`. -/
theorem paper_limits_lambda_dichotomy_iff : F28b.dichoIff_stmt :=
  @Paper3.r3w3_F28b_dichoIff

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_gammaA`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_rate_gamma_a : F28a.gammaA_stmt :=
  @Paper3.r3w3_F28a_gammaA

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_gammaB`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_rate_gamma_b : F28a.gammaB_stmt :=
  @Paper3.r3w3_F28a_gammaB

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_gammaC`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_rate_gamma_c : F28a.gammaC_stmt :=
  @Paper3.r3w3_F28a_gammaC

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_width3`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_width_three : F28a.width3_stmt :=
  @Paper3.r3w3_F28a_width3

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_width3_rate`. -/
theorem paper_chains_width_three_rate : F28a.width3_rate_stmt :=
  @Paper3.r3w3_F28a_width3_rate

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_chainDio`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_chain_diophantine : F28a.chainDio_stmt :=
  @Paper3.r3w3_F28a_chainDio

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_chainDio_cell`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_chain_diophantine_cell : F28a.chainDio_cell_stmt :=
  @Paper3.r3w3_F28a_chainDio_cell

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_chainDioInh`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_chain_diophantine_inhomogeneous : F28a.chainDioInh_stmt :=
  @Paper3.r3w3_F28a_chainDioInh

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_gO_mono`. -/
theorem paper_chains_chain_rate_monotone : F28a.gO_mono_stmt :=
  @Paper3.r3w3_F28a_gO_mono

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_chainDioInh_cell`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_chain_diophantine_inhomogeneous_cell : F28a.chainDioInh_cell_stmt :=
  @Paper3.r3w3_F28a_chainDioInh_cell

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_chain3T`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_chain_three_terms : F28a.chain3T_stmt :=
  @Paper3.r3w3_F28a_chain3T

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_chain3TEx`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_chain_three_terms_example : F28a.chain3TEx_stmt :=
  @Paper3.r3w3_F28a_chain3TEx

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_chain23`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_chain_two_three : F28a.chain23_stmt :=
  @Paper3.r3w3_F28a_chain23

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_chain4T`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_chain_four_terms : F28a.chain4T_stmt :=
  @Paper3.r3w3_F28a_chain4T

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_chain4TEx`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_chain_four_terms_example : F28a.chain4TEx_stmt :=
  @Paper3.r3w3_F28a_chain4TEx

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_transChExCells`. -/
theorem paper_chains_transversal_chains_cells : F28a.transChExCells_stmt :=
  @Paper3.r3w3_F28a_transChExCells

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_cFlat`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_transversal_chains_flat_cell : F28a.cFlat_stmt :=
  @Paper3.r3w3_F28a_cFlat

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_transChEx`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_transversal_chains_finite_additions : F28a.transChEx_stmt :=
  @Paper3.r3w3_F28a_transChEx

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_gAut`. -/
theorem paper_chains_automatic_growth : F28a.gAut_stmt.{v} :=
  @Paper3.r3w3_F28a_gAut

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_gPow`. -/
theorem paper_chains_power_class_growth : F28a.gPow_stmt :=
  @Paper3.r3w3_F28a_gPow

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_rich`. -/
theorem paper_chains_rich_lemma : F28a.rich_stmt :=
  @Paper3.r3w3_F28a_rich

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_k3`. -/
theorem paper_chains_three_step_lemma : F28a.k3_stmt :=
  @Paper3.r3w3_F28a_k3

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_k2`. -/
theorem paper_chains_two_step_lemma : F28a.k2_stmt :=
  @Paper3.r3w3_F28a_k2

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_width_chainSparse`. -/
theorem paper_chains_width_implies_sparse : F28a.width_chainSparse_stmt :=
  @Paper3.r3w3_F28a_width_chainSparse

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_win`. -/
theorem paper_chains_long_point_window : F28a.win_stmt :=
  @Paper3.r3w3_F28a_win

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_saPow`. -/
theorem paper_chains_self_avoiding_power : F28a.saPow_stmt :=
  @Paper3.r3w3_F28a_saPow

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_saPowEx`. -/
theorem paper_chains_self_avoiding_power_example : F28a.saPowEx_stmt :=
  @Paper3.r3w3_F28a_saPowEx

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_transChSA`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_transversal_chains_self_avoiding : F28a.transChSA_stmt :=
  @Paper3.r3w3_F28a_transChSA

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_transChM`. -/
theorem paper_chains_transversal_chains_multiplicative : F28a.transChM_stmt :=
  @Paper3.r3w3_F28a_transChM

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_trShort`. -/
theorem paper_chains_short_transitions : F28a.trShort_stmt :=
  @Paper3.r3w3_F28a_trShort

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_addCells`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_added_cells : F28a.addCells_stmt.{v} :=
  @Paper3.r3w3_F28a_addCells

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F28a_addCellsSA`. Hypotheses that state theorems of the literature: `MatveevCor23Hyp`. -/
theorem paper_chains_added_cells_self_avoiding : F28a.addCellsSA_stmt.{v} :=
  @Paper3.r3w3_F28a_addCellsSA

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_rho_eq`. -/
theorem paper_cstar_tail_rate : SRUp.rho_eq_stmt :=
  @Paper3.r3w3_F37_rho_eq

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_rhoStar_eq`. -/
theorem paper_cstar_tail_rate_inf : SRUp.rhoStar_eq_stmt :=
  @Paper3.r3w3_F37_rhoStar_eq

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_rho_logb4`. -/
theorem paper_cstar_tail_rate_exponent : SRUp.rho_logb4_stmt :=
  @Paper3.r3w3_F37_rho_logb4

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_lexmax_cor_half`. -/
theorem paper_cstar_lexmax_upper_bound_half : SRUp.lexmax_cor_half_stmt :=
  @Paper3.r3w3_F37_lexmax_cor_half

/-- Entry for a remark (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_cT_gt`. -/
theorem paper_cstar_exponent_above_twentieth : SRUp.cT_gt_stmt :=
  @Paper3.r3w3_F37_cT_gt

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_sr_order`. -/
theorem paper_cstar_sr_order : SRUp.sr_order_stmt :=
  @Paper3.r3w3_F37_sr_order

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_sr_machine`. -/
theorem paper_cstar_sr_machine : SRUp.sr_machine_stmt :=
  @Paper3.r3w3_F37_sr_machine

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_sr_inO`. -/
theorem paper_cstar_sr_in_class : SRUp.sr_inO_stmt :=
  @Paper3.r3w3_F37_sr_inO

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_sr_H_le`. -/
theorem paper_cstar_sr_height_bound : SRUp.sr_H_le_stmt :=
  @Paper3.r3w3_F37_sr_H_le

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_sr_bound_le`. -/
theorem paper_cstar_sr_state_bound : SRUp.sr_bound_le_stmt :=
  @Paper3.r3w3_F37_sr_bound_le

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_sr_fail`. -/
theorem paper_cstar_sr_failure_set : SRUp.sr_fail_stmt :=
  @Paper3.r3w3_F37_sr_fail

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_sr_tail`. -/
theorem paper_cstar_sr_chernoff : SRUp.sr_tail_stmt :=
  @Paper3.r3w3_F37_sr_tail

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_rho_delta`. -/
theorem paper_cstar_sr_shifted_rate : SRUp.rho_delta_stmt :=
  @Paper3.r3w3_F37_rho_delta

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_sr_cor1`. -/
theorem paper_cstar_sr_exponent_each_delta : SRUp.sr_cor1_stmt :=
  @Paper3.r3w3_F37_sr_cor1

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_sr_cor2`. -/
theorem paper_cstar_sr_exponent : SRUp.sr_cor2_stmt :=
  @Paper3.r3w3_F37_sr_cor2

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_sr_cor3`. -/
theorem paper_cstar_sr_upper_bound : SRUp.sr_cor3_stmt :=
  @Paper3.r3w3_F37_sr_cor3

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_sr_m1`. -/
theorem paper_cstar_sr_start_index : SRUp.sr_m1_stmt :=
  @Paper3.r3w3_F37_sr_m1

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_sr_cor3_explicit`. -/
theorem paper_cstar_sr_upper_bound_explicit : SRUp.sr_cor3_explicit_stmt :=
  @Paper3.r3w3_F37_sr_cor3_explicit

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_sr_inAff`. -/
theorem paper_cstar_sr_affine : SRUp.sr_inAff_stmt :=
  @Paper3.r3w3_F37_sr_inAff

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_sr_aff_cor`. -/
theorem paper_cstar_affine_cstar_bounds_sr : SRUp.sr_aff_cor_stmt :=
  @Paper3.r3w3_F37_sr_aff_cor

/-- Entry for a remark (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_cT_num`. -/
theorem paper_cstar_exponent_number : SRUp.cT_num_stmt :=
  @Paper3.r3w3_F37_cT_num

/-- Entry for a remark (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_lam0_num`. -/
theorem paper_cstar_lambda_zero_number : SRUp.lam0_num_stmt :=
  @Paper3.r3w3_F37_lam0_num

/-- Entry for a remark (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F37_srC_num`. -/
theorem paper_cstar_sr_constant_number : SRUp.srC_num_stmt :=
  @Paper3.r3w3_F37_srC_num

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x14a`. -/
theorem paper_seg_up_transitivity_used_once : PM2aX1.x14a_stmt :=
  @Paper3.r3w3_X1_x14a

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x15a`. -/
theorem paper_seg_up_full_contains_up : PM2aX1.x15a_stmt :=
  @Paper3.r3w3_X1_x15a

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x15b`. -/
theorem paper_seg_up_reading_one : PM2aX1.x15b_stmt :=
  @Paper3.r3w3_X1_x15b

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x15d`. -/
theorem paper_seg_up_reading_zero : PM2aX1.x15d_stmt :=
  @Paper3.r3w3_X1_x15d

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x16`. -/
theorem paper_seg_up_no_low_descent_iff_collatz : PM2aX1.x16_stmt.{u} :=
  @Paper3.r3w3_X1_x16

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x11`. -/
theorem paper_seg_up_low_segment_up_exceptions : PM2aX1.x11_stmt.{u} :=
  @Paper3.r3w3_X1_x11

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x11_empty`. -/
theorem paper_seg_up_low_segment_up : PM2aX1.x11_empty_stmt.{u} :=
  @Paper3.r3w3_X1_x11_empty

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x13`. -/
theorem paper_seg_up_low_segment_up_density : PM2aX1.x13_stmt.{u} :=
  @Paper3.r3w3_X1_x13

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x14b_densS`. -/
theorem paper_seg_up_implies_density : PM2aX1.x14b_densS_stmt.{u} :=
  @Paper3.r3w3_X1_x14b_densS

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x14b_thmA`. -/
theorem paper_seg_up_implies_theorem_a : PM2aX1.x14b_thmA_stmt.{u} :=
  @Paper3.r3w3_X1_x14b_thmA

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x15c_core_low`. -/
theorem paper_seg_up_core_low : PM2aX1.x15c_core_low_stmt.{u} :=
  @Paper3.r3w3_X1_x15c_core_low

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x12E`. -/
theorem paper_seg_up_top_segment_up_exceptions : PM2aX1.x12E_stmt.{u} :=
  @Paper3.r3w3_X1_x12E

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x12`. -/
theorem paper_seg_up_top_segment_up : PM2aX1.x12_stmt.{u} :=
  @Paper3.r3w3_X1_x12

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x13up`. -/
theorem paper_seg_up_top_segment_up_density : PM2aX1.x13up_stmt.{u} :=
  @Paper3.r3w3_X1_x13up

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x14b_propTop`. -/
theorem paper_seg_up_implies_top_stepwise : PM2aX1.x14b_propTop_stmt.{u} :=
  @Paper3.r3w3_X1_x14b_propTop

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x14b_densSUp`. -/
theorem paper_seg_up_implies_top_density : PM2aX1.x14b_densSUp_stmt.{u} :=
  @Paper3.r3w3_X1_x14b_densSUp

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_x15c_core_top`. -/
theorem paper_seg_up_core_top : PM2aX1.x15c_core_top_stmt.{u} :=
  @Paper3.r3w3_X1_x15c_core_top

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_X1_autoWFSegUp`. -/
theorem paper_seg_up_low_segment_up_frozen : F34.autoWFSegUp_stmt.{u} :=
  @Paper3.r3w3_X1_autoWFSegUp

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F48_fin`. -/
theorem paper_multiset_finite_states_proposition : Z01b.fin_stmt.{u, v} :=
  @Paper3.r3w3_F48_fin

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F48_res`. -/
theorem paper_multiset_residue_order_lemma : Z01b.res_stmt.{u} :=
  @Paper3.r3w3_F48_res

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F48_pw`. -/
theorem paper_multiset_stage_proposition : Z01b.pw_stmt.{u, v} :=
  @Paper3.r3w3_F48_pw

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F48_layers`. -/
theorem paper_multiset_stage_layers : Z01b.layers_stmt.{u, v} :=
  @Paper3.r3w3_F48_layers

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F48_dec`. -/
theorem paper_multiset_decomposition_row : Z01b.dec_stmt.{u, v} :=
  @Paper3.r3w3_F48_dec

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F48_dec_full`. -/
theorem paper_multiset_decomposition : Z01b.dec_full_stmt.{u, v} :=
  @Paper3.r3w3_F48_dec_full

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F48_mp`. -/
theorem paper_multiset_terminal_weight_lemma : Z01b.mp_stmt.{u, v} :=
  @Paper3.r3w3_F48_mp

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F48_pw3_close`. -/
theorem paper_multiset_finite_state_theorem_close : Z01b.pw3_close_stmt.{u} :=
  @Paper3.r3w3_F48_pw3_close

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F48_core`. -/
theorem paper_multiset_finite_state_row_core : Z01b.F48core_stmt :=
  @Paper3.r3w3_F48_core

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F48_pw3_counts`. -/
theorem paper_multiset_finite_state_theorem_counts : Z01b.pw3_counts_stmt :=
  @Paper3.r3w3_F48_pw3_counts

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F48_pw3_stage_shape`. -/
theorem paper_multiset_finite_state_theorem_stage_shape : Z01b.pw3_stage_shape_stmt :=
  @Paper3.r3w3_F48_pw3_stage_shape

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F48_pw3_split`. -/
theorem paper_multiset_finite_state_theorem_split : Z01b.pw3_split_stmt :=
  @Paper3.r3w3_F48_pw3_split

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F20_lemma3b`. -/
theorem paper_reader_rational_reader : RatRd.lemma3b_stmt.{u} :=
  @Paper3.r3w3_F20_lemma3b

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F20_lemma3bEps`. -/
theorem paper_reader_rational_reader_empty_word : RatRd.lemma3bEps_stmt.{u} :=
  @Paper3.r3w3_F20_lemma3bEps

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F20_lemma3bGen`. -/
theorem paper_reader_rational_reader_wide : RatRd.lemma3bGen_stmt.{u} :=
  @Paper3.r3w3_F20_lemma3bGen

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F20_coreK`. -/
theorem paper_reader_rational_reader_core : RatRd.coreK_stmt.{u, v} :=
  @Paper3.r3w3_F20_coreK

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F20_lemma3bMSB`. -/
theorem paper_reader_rational_reader_msb : RatRd.lemma3bMSB_stmt.{u} :=
  @Paper3.r3w3_F20_lemma3bMSB

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F20_stdDirCounter`. -/
theorem paper_reader_rational_reader_usual_direction_false : RatRd.stdDirCounter_stmt :=
  @Paper3.r3w3_F20_stdDirCounter

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F20_reduction`. -/
theorem paper_reader_orbit_reduction : RatRd.reduction_stmt :=
  @Paper3.r3w3_F20_reduction

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F20_reductionDelta`. -/
theorem paper_reader_orbit_reduction_delta : RatRd.reductionDelta_stmt :=
  @Paper3.r3w3_F20_reductionDelta

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F20_shape`. -/
theorem paper_reader_orbit_shape : RatRd.shape_stmt :=
  @Paper3.r3w3_F20_shape

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F20_famThm`. -/
theorem paper_reader_orbit_family : RatRd.famThm_stmt :=
  @Paper3.r3w3_F20_famThm

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F20_famCerts`. -/
theorem paper_reader_orbit_family_certificates : RatRd.famCerts_stmt :=
  @Paper3.r3w3_F20_famCerts

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F20_orbitFam`. -/
theorem paper_reader_orbit_family_reader : RatRd.orbitFam_stmt.{u} :=
  @Paper3.r3w3_F20_orbitFam

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F20_orbitQ1b3`. -/
theorem paper_reader_orbit_single_state_base_three : RatRd.orbitQ1b3_stmt.{u} :=
  @Paper3.r3w3_F20_orbitQ1b3

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F20_orbitQ1b6`. -/
theorem paper_reader_orbit_single_state_base_six : RatRd.orbitQ1b6_stmt.{u} :=
  @Paper3.r3w3_F20_orbitQ1b6

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36i_z41B`. -/
theorem paper_typical_typical_unique_sink : Z41.z41B_stmt :=
  @Paper3.r3w3_F36i_z41B

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36i_z41B_mu`. -/
theorem paper_typical_typical_unique_sink_mean : Z41.z41B_mu_stmt :=
  @Paper3.r3w3_F36i_z41B_mu

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36i_z41C`. -/
theorem paper_typical_typical_no_inf_sink : Z41.z41C_stmt :=
  @Paper3.r3w3_F36i_z41C

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36i_z41B_core`. -/
theorem paper_typical_typical_unique_sink_model : Z41.z41B_core_stmt :=
  @Paper3.r3w3_F36i_z41B_core

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36i_z41C_core`. -/
theorem paper_typical_typical_no_inf_sink_model : Z41.z41C_core_stmt :=
  @Paper3.r3w3_F36i_z41C_core

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36i_resRealized`. -/
theorem paper_typical_residues_realized : Z41.resRealized_stmt :=
  @Paper3.r3w3_F36i_resRealized

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36i_resInvariant`. -/
theorem paper_typical_residues_determine_graph : Z41.resInvariant_stmt :=
  @Paper3.r3w3_F36i_resInvariant

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36i_z41_0pair`. -/
theorem paper_typical_pair_lemma : Z41.z41_0pair_stmt :=
  @Paper3.r3w3_F36i_z41_0pair

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36i_z41_1`. -/
theorem paper_typical_closed_set_lemma : Z41.z41_1_stmt :=
  @Paper3.r3w3_F36i_z41_1

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36i_z41_2`. -/
theorem paper_typical_sink_probability : Z41.z41_2_stmt :=
  @Paper3.r3w3_F36i_z41_2

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36i_z41_3`. -/
theorem paper_typical_single_sink_lemma : Z41.z41_3_stmt :=
  @Paper3.r3w3_F36i_z41_3

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36i_z41_3p`. -/
theorem paper_typical_single_sink_corollary : Z41.z41_3p_stmt :=
  @Paper3.r3w3_F36i_z41_3p

/-- Entry for a lemma (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F36i_z41PhiP`. -/
theorem paper_typical_binomial_tail_bound : Z41.z41PhiP_stmt :=
  @Paper3.r3w3_F36i_z41PhiP

/-- Entry for the bridge between a definition of the paper and its Lean form (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_O_paper`. -/
theorem paper_o_class_o_class_definition : R5E.O_paper_stmt :=
  @Paper3.r3w3_F47_O_paper

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_halts_iff`. -/
theorem paper_o_class_procedure_halts_iff_outside_o : R5E.halts_iff_stmt :=
  @Paper3.r3w3_F47_halts_iff

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_e2_1`. -/
theorem paper_o_class_entropy_class_outside_o : R5E.e2_1_stmt :=
  @Paper3.r3w3_F47_e2_1

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_e2_2`. -/
theorem paper_o_class_entropy_class_finite_check : R5E.e2_2_stmt :=
  @Paper3.r3w3_F47_e2_2

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_e2_3`. -/
theorem paper_o_class_entropy_class_union : R5E.e2_3_stmt :=
  @Paper3.r3w3_F47_e2_3

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_e2_4`. -/
theorem paper_o_class_entropy_class_examples : R5E.e2_4_stmt :=
  @Paper3.r3w3_F47_e2_4

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_e5_3`. -/
theorem paper_o_class_entropy_class_not_o : R5E.e5_3_stmt :=
  @Paper3.r3w3_F47_e5_3

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_e6_unc`. -/
theorem paper_o_class_low_height_density_unconditional : R5E.e6_unc_stmt :=
  @Paper3.r3w3_F47_e6_unc

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_r5F_1`. -/
theorem paper_o_class_max_measure_exists : R5E.r5F_1_stmt :=
  @Paper3.r3w3_F47_r5F_1

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_r5H_1`. -/
theorem paper_o_class_max_measure_valuation_zero : R5E.r5H_1_stmt :=
  @Paper3.r3w3_F47_r5H_1

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_r5L_2b`. -/
theorem paper_o_class_max_measure_classes : R5E.r5L_2b_stmt :=
  @Paper3.r3w3_F47_r5L_2b

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_e4_1`. -/
theorem paper_o_class_max_measure_low_height : R5E.e4_1_stmt :=
  @Paper3.r3w3_F47_e4_1

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_e4_2`. -/
theorem paper_o_class_max_measure_low_height_ae : R5E.e4_2_stmt :=
  @Paper3.r3w3_F47_e4_2

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_e5_1`. -/
theorem paper_o_class_low_height_time_density : R5E.e5_1_stmt :=
  @Paper3.r3w3_F47_e5_1

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_e5_2`. -/
theorem paper_o_class_automatic_class_not_o : R5E.e5_2_stmt :=
  @Paper3.r3w3_F47_e5_2

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F47_e6`. -/
theorem paper_o_class_low_height_density : R5E.e6_stmt :=
  @Paper3.r3w3_F47_e6

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F27_thmL`. -/
theorem paper_height_height_two_iff : LevL.thmL_stmt :=
  @Paper3.r3w3_F27_thmL

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F27_lemE`. -/
theorem paper_height_exponent_two_iff : LevL.lemE_stmt :=
  @Paper3.r3w3_F27_lemE

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F27_thmL_eStar`. -/
theorem paper_height_height_two_iff_exponent : LevL.thmL_eStar_stmt :=
  @Paper3.r3w3_F27_thmL_eStar

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F27_lev`. -/
theorem paper_height_level_structure : LevL.lev_stmt :=
  @Paper3.r3w3_F27_lev

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F27_levNat`. -/
theorem paper_height_level_structure_numbers : LevL.levNat_stmt :=
  @Paper3.r3w3_F27_levNat

/-- Entry for a remark (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F27_levC12_false`. -/
theorem paper_height_level_structure_paper_conditions_false : LevL.levC12_false_stmt :=
  @Paper3.r3w3_F27_levC12_false

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F27_band`. -/
theorem paper_height_band_proposition : LevL.band_stmt :=
  @Paper3.r3w3_F27_band

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F27_min`. -/
theorem paper_height_minimal_height : LevL.min_stmt :=
  @Paper3.r3w3_F27_min

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F27_min_ge3`. -/
theorem paper_height_minimal_height_exponent_three : LevL.min_ge3_stmt :=
  @Paper3.r3w3_F27_min_ge3

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F27_t280`. -/
theorem paper_height_trial_map_height : LevL.t280_stmt :=
  @Paper3.r3w3_F27_t280

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F27_transNeeded`. -/
theorem paper_height_transitivity_needed_row : LevL.transNeeded_stmt :=
  @Paper3.r3w3_F27_transNeeded

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F27_transNeededFull`. -/
theorem paper_height_transitivity_needed : LevL.transNeededFull_stmt :=
  @Paper3.r3w3_F27_transNeededFull

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_N_1C`. -/
theorem paper_frequency_frequency_hull : R5N.r5N_1C_stmt :=
  @Paper3.r3w3_F31b_N_1C

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_N_2`. -/
theorem paper_frequency_growth_rate_periodic_words : R5N.r5N_2_stmt :=
  @Paper3.r3w3_F31b_N_2

/-- Entry for a remark (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_N_note1`. -/
theorem paper_frequency_o_class_reformulation : R5N.r5N_note1_stmt :=
  @Paper3.r3w3_F31b_N_note1

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_M`. -/
theorem paper_frequency_power_lemma : R5N.r5M_stmt :=
  @Paper3.r3w3_F31b_M

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_J`. -/
theorem paper_frequency_positive_integer_lemma : R5N.r5J_stmt :=
  @Paper3.r3w3_F31b_J

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_F1C`. -/
theorem paper_frequency_max_frequency_point : R5N.r5F1C_stmt :=
  @Paper3.r3w3_F31b_F1C

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_L_1C`. -/
theorem paper_frequency_max_point_balanced : R5N.r5L_1C_stmt :=
  @Paper3.r3w3_F31b_L_1C

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_LpC`. -/
theorem paper_frequency_rational_vertices_outside_o : R5N.r5LpC_stmt :=
  @Paper3.r3w3_F31b_LpC

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_Lp_algC`. Hypotheses that state theorems of the literature: `BakerPrimesOn`. -/
theorem paper_frequency_algebraic_vertices_outside_o : R5N.r5Lp_algC_stmt :=
  @Paper3.r3w3_F31b_Lp_algC

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_OC`. -/
theorem paper_frequency_semilinear_outside_o : R5N.r5OC_stmt :=
  @Paper3.r3w3_F31b_OC

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_O_cf`. Hypotheses that state theorems of the literature: `ParikhHullHyp`. -/
theorem paper_frequency_context_free_outside_o_conditional : R5N.r5O_cf_stmt :=
  @Paper3.r3w3_F31b_O_cf

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_Lpp_2`. -/
theorem paper_frequency_unit_denominators_outside_o : R5N.r5Lpp_2_stmt :=
  @Paper3.r3w3_F31b_Lpp_2

/-- Entry for the bridge between a definition of the paper and its Lean form (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_bakerPrime_of_baker`. Hypotheses that state theorems of the literature: `BakerHyp`, `BakerPrimeHyp`. -/
theorem paper_frequency_baker_primes_from_baker : R5N.bakerPrimeHyp_of_bakerHyp_stmt :=
  @Paper3.r3w3_F31b_bakerPrime_of_baker

/-- Entry for the bridge between a definition of the paper and its Lean form (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_parikhHull_of_parikh`. Hypotheses that state theorems of the literature: `ParikhHyp`, `ParikhHullHyp`. -/
theorem paper_frequency_parikh_hull_from_parikh : R5N.parikhHull_of_parikh_stmt :=
  @Paper3.r3w3_F31b_parikhHull_of_parikh

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_parikhHull_of_pump`. Hypotheses that state theorems of the literature: `ParikhHullHyp`, `CFPumpHyp`. -/
theorem paper_frequency_parikh_hull_from_pumping : R5N.parikhHull_of_pump_stmt :=
  @Paper3.r3w3_F31b_parikhHull_of_pump

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_Lp_algC_ofBaker`. Hypotheses that state theorems of the literature: `BakerHyp`. -/
theorem paper_frequency_algebraic_vertices_outside_o_baker : ∀ (p K M' : ℕ) (G : R5A.P2Map p K M'), R5N.BakerHyp → R5N.IsAlgPolytope (R5N.USetC G) → ¬ G.InO :=
  @Paper3.r3w3_F31b_Lp_algC_ofBaker

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_O_cf_ofParikh`. Hypotheses that state theorems of the literature: `ParikhHyp`. -/
theorem paper_frequency_context_free_outside_o_parikh : ∀ (p K M' : ℕ) (G : R5A.P2Map p K M'), R5N.ParikhHyp → Language.IsContextFree (show Language (Fin (p ^ K * M')) from {W | R5N.PerWord G W}) → ¬ G.InO :=
  @Paper3.r3w3_F31b_O_cf_ofParikh

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_H1C`. -/
theorem paper_frequency_max_point_valuation_zero : R5N.r5H1C_stmt :=
  @Paper3.r3w3_F31b_H1C

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_L_2C`. -/
theorem paper_frequency_max_point_log_balance : R5N.r5L_2C_stmt :=
  @Paper3.r3w3_F31b_L_2C

/-- Entry for a remark (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_L_bakerC`. Hypotheses that state theorems of the literature: `BakerPrimesOn`. -/
theorem paper_frequency_max_point_log_balance_baker : R5N.r5L_bakerC_stmt :=
  @Paper3.r3w3_F31b_L_bakerC

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_Lpp_1`. -/
theorem paper_frequency_unit_multipliers_outside_o : R5N.r5Lpp_1_stmt :=
  @Paper3.r3w3_F31b_Lpp_1

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_Lpp_3`. -/
theorem paper_frequency_small_subclass_finite_check : R5N.r5Lpp_3_stmt :=
  @Paper3.r3w3_F31b_Lpp_3

/-- Entry for the bridge between a definition of the paper and its Lean form (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_freqSet_bridge`. -/
theorem paper_frequency_measure_combinatorial_bridge : R5N.freqSet_bridge_stmt :=
  @Paper3.r3w3_F31b_freqSet_bridge

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_N_1`. -/
theorem paper_frequency_frequency_hull_measure : R5N.r5N_1_stmt :=
  @Paper3.r3w3_F31b_N_1

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_O`. -/
theorem paper_frequency_semilinear_outside_o_measure : R5N.r5O_stmt :=
  @Paper3.r3w3_F31b_O

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_Lp`. -/
theorem paper_frequency_rational_vertices_outside_o_measure : R5N.r5Lp_stmt :=
  @Paper3.r3w3_F31b_Lp

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_Lp_alg`. Hypotheses that state theorems of the literature: `BakerPrimesOn`. -/
theorem paper_frequency_algebraic_vertices_outside_o_measure : R5N.r5Lp_alg_stmt :=
  @Paper3.r3w3_F31b_Lp_alg

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_L_1`. -/
theorem paper_frequency_max_measure_balanced : R5N.r5L_1_stmt :=
  @Paper3.r3w3_F31b_L_1

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_L_2`. -/
theorem paper_frequency_max_measure_log_balance : R5N.r5L_2_stmt :=
  @Paper3.r3w3_F31b_L_2

/-- Entry for a remark (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_L_baker`. Hypotheses that state theorems of the literature: `BakerPrimesOn`. -/
theorem paper_frequency_max_measure_log_balance_baker : R5N.r5L_baker_stmt :=
  @Paper3.r3w3_F31b_L_baker

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_H1M`. -/
theorem paper_frequency_max_measure_valuation_zero_measure : R5N.r5H1_stmt :=
  @Paper3.r3w3_F31b_H1M

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_F1M`. -/
theorem paper_frequency_max_measure_integral : R5N.r5F1M_stmt :=
  @Paper3.r3w3_F31b_F1M

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_Lp_alg_ofBaker`. Hypotheses that state theorems of the literature: `BakerHyp`. -/
theorem paper_frequency_algebraic_vertices_outside_o_measure_baker : ∀ (p K M' : ℕ) (G : R5A.P2Map p K M'), R5N.BakerHyp → R5N.IsAlgPolytope (R5E.USet G) → ¬ G.InO :=
  @Paper3.r3w3_F31b_Lp_alg_ofBaker

/-- Entry for a remark (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_L_baker_ofBaker`. Hypotheses that state theorems of the literature: `BakerHyp`. -/
theorem paper_frequency_max_measure_log_balance_baker_original : ∀ (p K M' : ℕ) (G : R5A.P2Map p K M') (ν : MeasureTheory.Measure (ℕ → Fin (p ^ K * M'))), R5N.BakerHyp → G.InO → R5E.IsErgMax G ν → ¬ ∃ (t : ℝ) (β : ℕ → ℝ), (∀ P ∈ R5N.PSet G, IsAlgebraic ℚ (β P)) ∧ (∃ P ∈ R5N.PSet G, β P ≠ 0) ∧ ∀ P ∈ R5N.PSet G, R5N.phiLin G (R5E.freq ν) P = t * β P :=
  @Paper3.r3w3_F31b_L_baker_ofBaker

/-- Entry for a remark (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F31b_L_bakerC_ofBaker`. Hypotheses that state theorems of the literature: `BakerHyp`. -/
theorem paper_frequency_max_point_log_balance_baker_original : ∀ (p K M' : ℕ) (G : R5A.P2Map p K M') (x : Fin (p ^ K * M') → ℝ), R5N.BakerHyp → G.InO → R5N.IsMaxFreqC G x → ¬ ∃ (t : ℝ) (β : ℕ → ℝ), (∀ P ∈ R5N.PSet G, IsAlgebraic ℚ (β P)) ∧ (∃ P ∈ R5N.PSet G, β P ≠ 0) ∧ ∀ P ∈ R5N.PSet G, R5N.phiLin G x P = t * β P :=
  @Paper3.r3w3_F31b_L_bakerC_ofBaker

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_G1_rT_descRet`. -/
theorem paper_full_set_rt_first_return : G1.rT_descRet_stmt :=
  @Paper3.r3w3_G1_rT_descRet

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_G1_rK_descRet`. -/
theorem paper_full_set_rk_first_return : G1.rK_descRet_stmt :=
  @Paper3.r3w3_G1_rK_descRet

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_G1_descRetUniv_iff`. -/
theorem paper_full_set_first_return_order_iff_collatz : G1.descRetUniv_iff_stmt :=
  @Paper3.r3w3_G1_descRetUniv_iff

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_G1_descRetUniv_barrier`. -/
theorem paper_full_set_first_return_barrier : G1.descRetUniv_barrier_stmt :=
  @Paper3.r3w3_G1_descRetUniv_barrier

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_G1_descRetUniv_barrier_K`. -/
theorem paper_full_set_first_return_barrier_window : G1.descRetUniv_barrier_K_stmt :=
  @Paper3.r3w3_G1_descRetUniv_barrier_K

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_B15_pumpGrammar`. -/
theorem paper_frequency_pumping_lemma_grammar : CFPump.pumpGrammar_stmt :=
  @Paper3.r3w3_B15_pumpGrammar

/-- Entry for a lemma (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_B15_cfPump`. Hypotheses that state theorems of the literature: `CFPumpHyp`. -/
theorem paper_frequency_pumping_lemma_language : R5N.CFPumpHyp :=
  @Paper3.r3w3_B15_cfPump

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_B15_parikhHull`. Hypotheses that state theorems of the literature: `ParikhHullHyp`. -/
theorem paper_frequency_parikh_hull : R5N.ParikhHullHyp :=
  @Paper3.r3w3_B15_parikhHull

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_B15_O_cf_uncond`. -/
theorem paper_frequency_context_free_outside_o : CFPump.r5O_cf_uncond_stmt :=
  @Paper3.r3w3_B15_O_cf_uncond

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_B15_O_cf_of_uncond`. Hypotheses that state theorems of the literature: `ParikhHullHyp`. -/
theorem paper_frequency_context_free_outside_o_from_uncond : CFPump.r5O_cf_of_uncond_stmt :=
  @Paper3.r3w3_B15_O_cf_of_uncond

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F22a_lwAll`. -/
theorem paper_long_wait_failure_every_length_even_base : F22a.lwAll_stmt.{u} :=
  @Paper3.r3w3_F22a_lwAll

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F22a_lwAll0`. -/
theorem paper_long_wait_failure_every_length_zero_pad : F22a.lwAll0_stmt.{u} :=
  @Paper3.r3w3_F22a_lwAll0

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F22a_tw`. -/
theorem paper_long_wait_failure_top_wait : F22a.TW_stmt.{u} :=
  @Paper3.r3w3_F22a_tw

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F22a_twTop`. -/
theorem paper_long_wait_failure_top_wait_frozen : F22a.TWtop_stmt.{u} :=
  @Paper3.r3w3_F22a_twTop

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F22a_pw`. -/
theorem paper_long_wait_failure_polynomial_wait : F22a.PW_stmt.{u} :=
  @Paper3.r3w3_F22a_pw

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F22a_lw`. -/
theorem paper_long_wait_failure_long_wait : F22a.LW_stmt.{u} :=
  @Paper3.r3w3_F22a_lw

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F22a_lwp`. -/
theorem paper_long_wait_failure_long_wait_prime : F22a.LWp_stmt.{u} :=
  @Paper3.r3w3_F22a_lwp

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F22a_cor61`. -/
theorem paper_long_wait_failure_square_wait : F22a.cor61_stmt.{u} :=
  @Paper3.r3w3_F22a_cor61

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F22a_pw0`. -/
theorem paper_long_wait_failure_polynomial_wait_zero_pad : F22a.PW0_stmt.{u} :=
  @Paper3.r3w3_F22a_pw0

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F22a_lw0`. -/
theorem paper_long_wait_failure_long_wait_zero_pad : F22a.LW0_stmt.{u} :=
  @Paper3.r3w3_F22a_lw0

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F22a_lwp0`. -/
theorem paper_long_wait_failure_long_wait_prime_zero_pad : F22a.LWp0_stmt.{u} :=
  @Paper3.r3w3_F22a_lwp0

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F9_lowNotTop`. -/
theorem paper_top_low_not_in_top : F9ex.f9LowNotTop_stmt.{u} :=
  @Paper3.r3w3_F9_lowNotTop

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F9_topNotLow`. -/
theorem paper_top_top_not_in_low : F9ex.f9TopNotLow_stmt.{u} :=
  @Paper3.r3w3_F9_topNotLow

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F9_exII`. -/
theorem paper_top_low_not_in_top_example : F9ex.exII_stmt.{u} :=
  @Paper3.r3w3_F9_exII

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F9_exI`. -/
theorem paper_top_top_not_in_low_example : F9ex.exI_stmt.{u} :=
  @Paper3.r3w3_F9_exI

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F3_q1band`. -/
theorem paper_band_low_band_failure : F3.q1band_stmt.{u} :=
  @Paper3.r3w3_F3_q1band

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F3_q1band0`. -/
theorem paper_band_low_band_failure_zero_pad : F3.q1band0_stmt.{u} :=
  @Paper3.r3w3_F3_q1band0

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F3_q1bandRec`. -/
theorem paper_band_low_band_failure_frozen : F3.q1bandRec_stmt.{u} :=
  @Paper3.r3w3_F3_q1bandRec

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F3_q1wait`. -/
theorem paper_band_low_band_wait : F3.q1wait_stmt.{u} :=
  @Paper3.r3w3_F3_q1wait

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F3_q1wait0`. -/
theorem paper_band_low_band_wait_zero_pad : F3.q1wait0_stmt.{u} :=
  @Paper3.r3w3_F3_q1wait0

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F3_q1waitRec`. -/
theorem paper_band_low_band_wait_frozen : F3.q1waitRec_stmt.{u} :=
  @Paper3.r3w3_F3_q1waitRec

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F3_q1waitLog`. -/
theorem paper_band_low_band_log_wait : F3.q1waitLog_stmt.{u} :=
  @Paper3.r3w3_F3_q1waitLog

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F3_q1waitLogLog`. -/
theorem paper_band_low_band_loglog_wait : F3.q1waitLogLog_stmt.{u} :=
  @Paper3.r3w3_F3_q1waitLogLog

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F8a_topband`. -/
theorem paper_band_top_band_failure : F8a.topband_stmt.{u} :=
  @Paper3.r3w3_F8a_topband

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F8a_topbandRec`. -/
theorem paper_band_top_band_failure_frozen : F8a.topbandRec_stmt.{u} :=
  @Paper3.r3w3_F8a_topbandRec

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F8a_topwait`. -/
theorem paper_band_top_band_wait : F8a.topwait_stmt.{u} :=
  @Paper3.r3w3_F8a_topwait

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F8a_topwaitRec`. -/
theorem paper_band_top_band_wait_frozen : F8a.topwaitRec_stmt.{u} :=
  @Paper3.r3w3_F8a_topwaitRec

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F8a_topwaitLog`. -/
theorem paper_band_top_band_log_wait : F8a.topwaitLog_stmt.{u} :=
  @Paper3.r3w3_F8a_topwaitLog

/-- Entry for a corollary (a result stated in the paper). Original name `Collatz.Buchi.R3.Paper3.r3w3_F8a_topwaitLogLog`. -/
theorem paper_band_top_band_loglog_wait : F8a.topwaitLogLog_stmt.{u} :=
  @Paper3.r3w3_F8a_topwaitLogLog

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.QStar.f7_all`. -/
theorem paper_sharp_sharp_maps_state_bounds : QStar.f7h_stmt ∧ QStar.f7f_stmt ∧ QStar.f7g_stmt ∧ QStar.unif_iff_stmt :=
  @Paper4.r3w4_F7_all

/-- Entry for an example (a form of a result of the paper). Original name `Collatz.Buchi.R3.QStar.f7_qStar`. -/
theorem paper_sharp_sharp_maps_state_bounds_qstar : ∀ (r : ℕ) (hr : 1 ≤ r) (N : ℕ), QStar.qStar C.hMap 2 2 N r ≤ 5 ∧ QStar.qStar H2.fMap 2 2 N r ≤ 10 ∧ QStar.qStar H2.gMap 2 2 N r ≤ 22 :=
  @Paper4.r3w4_F7_qStar

/-- Entry for a lemma (a result stated in the paper). Original name `Collatz.Buchi.R3.PB.halts`. -/
theorem paper_dwf_program_pb_halts : PB.halts_stmt :=
  @Paper4.r3w4_PB_halts

/-- Entry for a remark (a form of a result of the paper). Original name `Collatz.Buchi.R3.PB.not_halts_zero`. -/
theorem paper_dwf_program_pb_zero_loops : ¬ WellFounded (PB.stepPB 0) :=
  @Paper4.r3w4_PB_not_halts_zero

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.PB.stepPB_one_four`. -/
theorem paper_dwf_program_pb_sample_step : PB.stepPB 1 2 4 :=
  @Paper4.r3w4_PB_stepPB_one_four

/-- Entry for a theorem (a result stated in the paper). Original name `Collatz.Buchi.R3.PB.noAutoTI`. -/
theorem paper_dwf_program_pb_no_automatic_ti : PB.noAutoTI_stmt.{u} :=
  @Paper4.r3w4_PB_noAutoTI

/-- Entry for a theorem (a form of a result of the paper). Original name `Collatz.Buchi.R3.PB.noAutoTI_each`. -/
theorem paper_dwf_program_pb_no_automatic_ti_each : PB.noAutoTI_each_stmt.{u} :=
  @Paper4.r3w4_PB_noAutoTI_each

/-- Entry for a corollary (a form of a result of the paper). Original name `Collatz.Buchi.R3.PB.exists_halting_noAutoTI`. -/
theorem paper_dwf_halting_program_without_automatic_ti : PB.exists_halting_noAutoTI_stmt.{u} :=
  @Paper4.r3w4_PB_exists_halting_noAutoTI

/-- Entry for an example (an example of the paper). Original name `Collatz.Buchi.R3.PsiEx.psi_example`. -/
theorem paper_psi_top_density_example_psi : PsiEx.psi_example_stmt :=
  @Paper4.r3w4_PsiEx_psi_example

/-- Entry for an example (a form of a result of the paper). Original name `Collatz.Buchi.R3.PsiEx.psi_eprec_paper`. -/
theorem paper_psi_top_density_example_psi_paper : ∀ n, n ∈ H4.EPrec PsiEx.psiRel ↔ 2 < n ∧ n % 2 = 0 ∧ n % 3 = 2 :=
  @Paper4.r3w4_PsiEx_psi_eprec_paper

/-- Entry for a proposition (a result stated in the paper). Original name `Collatz.Buchi.R3.PsiEx.not_densSUp_le`. -/
theorem paper_psi_top_density_upper_bound_false : ∀ p q : ℕ, q ≤ 6 * p → ¬ PsiEx.densSUp_le_stmt p q :=
  @Paper4.r3w4_PsiEx_not_densSUp_le

/-- Entry for a proposition (a form of a result of the paper). Original name `Collatz.Buchi.R3.PsiEx.not_densSUp_le_one_sixth`. -/
theorem paper_psi_top_density_upper_bound_one_sixth_false : ¬ PsiEx.densSUp_le_stmt 1 6 :=
  @Paper4.r3w4_PsiEx_not_densSUp_le_one_sixth

/-- Entry for the bridge between a definition of the paper and its Lean form (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.PsiEx.densSUp_le_zero_iff`. -/
theorem paper_psi_top_density_zero_bound_bridge : PsiEx.densSUp_le_stmt 0 1 ↔ H4.densSUp_stmt.{0} :=
  @Paper4.r3w4_PsiEx_densSUp_le_zero_iff

/-- Entry for the bridge between a definition of the paper and its Lean form (an auxiliary result used in the paper). Original name `Collatz.Buchi.R3.PsiEx.udle_zero_one_iff`. -/
theorem paper_psi_upper_density_zero_bound_bridge : ∀ S : Set ℕ, PsiEx.UDLe S 0 1 ↔ H4.UDZero S :=
  @Paper4.r3w4_PsiEx_udle_zero_one_iff

end Collatz.Buchi.R3.Root
