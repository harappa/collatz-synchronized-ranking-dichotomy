import CollatzProof.Buchi.R3.Root
import CollatzProof.Buchi.R3.Half.Claims
import CollatzProof.Buchi.R3.Half.Fails
import CollatzProof.Buchi.R3.Half.FailsH6
import CollatzProof.Buchi.R3.Half.Holds
import CollatzProof.Buchi.R3.Half.O5
import CollatzProof.Buchi.R3.Half.PwDicho
import CollatzProof.Buchi.R3.Extra.MfullRT

/-!
# Statements and axioms of the results of the paper

Run from the root of the release after `lake build`:

    lake env lean verify/Probe.lean > probe.txt && python3 verify/check_axioms.py probe.txt

This file is not part of any library. For every theorem `paper_<label>` of the root module
`CollatzProof.Buchi.R3.Root` (one for each result of the paper, in the order of that file), it prints the
statement and the axioms on which it depends. Then it does the same for the theorems of the modules
`CollatzProof.Buchi.R3.Half.*` (the controls with the map replaced by `n / 2` and other maps, named in the
paper) and `CollatzProof.Buchi.R3.Extra.*` (an auxiliary declaration named in the paper), which are outside
the root module. Every `#print axioms` below should report `[propext, Classical.choice, Quot.sound]` or a
subset of these three; `verify/check_axioms.py` checks this mechanically. This file is generated from the
sources (it is not edited by hand).
-/

/-! ## Root entries -/

#check @Collatz.Buchi.R3.Root.paper_dwf_eligible_paths_chain_np2
#print axioms Collatz.Buchi.R3.Root.paper_dwf_eligible_paths_chain_np2

#check @Collatz.Buchi.R3.Root.paper_dwf_eligible_pairs_disjunctive_np2
#print axioms Collatz.Buchi.R3.Root.paper_dwf_eligible_pairs_disjunctive_np2

#check @Collatz.Buchi.R3.Root.paper_dwf_eligible_pairs_automatic_union_np2
#print axioms Collatz.Buchi.R3.Root.paper_dwf_eligible_pairs_automatic_union_np2

#check @Collatz.Buchi.R3.Root.paper_dwf_eligible_pairs_automatic_each_np2
#print axioms Collatz.Buchi.R3.Root.paper_dwf_eligible_pairs_automatic_each_np2

#check @Collatz.Buchi.R3.Root.paper_dwf_eligible_pairs_full_np2
#print axioms Collatz.Buchi.R3.Root.paper_dwf_eligible_pairs_full_np2

#check @Collatz.Buchi.R3.Root.paper_dwf_eligible_pairs_full_each_np2
#print axioms Collatz.Buchi.R3.Root.paper_dwf_eligible_pairs_full_each_np2

#check @Collatz.Buchi.R3.Root.paper_dwf_transitive_irreflexive_window_np2
#print axioms Collatz.Buchi.R3.Root.paper_dwf_transitive_irreflexive_window_np2

#check @Collatz.Buchi.R3.Root.paper_dwf_transitive_irreflexive_window_cor_np2
#print axioms Collatz.Buchi.R3.Root.paper_dwf_transitive_irreflexive_window_cor_np2

#check @Collatz.Buchi.R3.Root.paper_win_top_segment_up
#print axioms Collatz.Buchi.R3.Root.paper_win_top_segment_up

#check @Collatz.Buchi.R3.Root.paper_win_segment_positive
#print axioms Collatz.Buchi.R3.Root.paper_win_segment_positive

#check @Collatz.Buchi.R3.Root.paper_win_time_varying_segment_positive
#print axioms Collatz.Buchi.R3.Root.paper_win_time_varying_segment_positive

#check @Collatz.Buchi.R3.Root.paper_win_time_varying_segment
#print axioms Collatz.Buchi.R3.Root.paper_win_time_varying_segment

#check @Collatz.Buchi.R3.Root.paper_win_class_union_segment_descent
#print axioms Collatz.Buchi.R3.Root.paper_win_class_union_segment_descent

#check @Collatz.Buchi.R3.Root.paper_win_syracuse_segment
#print axioms Collatz.Buchi.R3.Root.paper_win_syracuse_segment

#check @Collatz.Buchi.R3.Root.paper_win_window_chain_positive_wait
#print axioms Collatz.Buchi.R3.Root.paper_win_window_chain_positive_wait

#check @Collatz.Buchi.R3.Root.paper_win_window_chain_witness_positive_wait
#print axioms Collatz.Buchi.R3.Root.paper_win_window_chain_witness_positive_wait

#check @Collatz.Buchi.R3.Root.paper_win_threshold_segment
#print axioms Collatz.Buchi.R3.Root.paper_win_threshold_segment

#check @Collatz.Buchi.R3.Root.paper_rt_recognized_low
#print axioms Collatz.Buchi.R3.Root.paper_rt_recognized_low

#check @Collatz.Buchi.R3.Root.paper_rt_recognized_top
#print axioms Collatz.Buchi.R3.Root.paper_rt_recognized_top

#check @Collatz.Buchi.R3.Root.paper_rt_wf_iff_collatz
#print axioms Collatz.Buchi.R3.Root.paper_rt_wf_iff_collatz

#check @Collatz.Buchi.R3.Root.paper_rt_window_wf_iff_collatz
#print axioms Collatz.Buchi.R3.Root.paper_rt_window_wf_iff_collatz

#check @Collatz.Buchi.R3.Root.paper_rt_window_plain_wf_iff_collatz
#print axioms Collatz.Buchi.R3.Root.paper_rt_window_plain_wf_iff_collatz

#check @Collatz.Buchi.R3.Root.paper_rt_some_base_order_iff_collatz
#print axioms Collatz.Buchi.R3.Root.paper_rt_some_base_order_iff_collatz

#check @Collatz.Buchi.R3.Root.paper_rt_all_base_order_iff_collatz
#print axioms Collatz.Buchi.R3.Root.paper_rt_all_base_order_iff_collatz

#check @Collatz.Buchi.R3.Root.paper_ret_contains_class_odd_base
#print axioms Collatz.Buchi.R3.Root.paper_ret_contains_class_odd_base

#check @Collatz.Buchi.R3.Root.paper_ret_even_set_first_return_np2
#print axioms Collatz.Buchi.R3.Root.paper_ret_even_set_first_return_np2

#check @Collatz.Buchi.R3.Root.paper_ret_even_set_first_return_paper
#print axioms Collatz.Buchi.R3.Root.paper_ret_even_set_first_return_paper

#check @Collatz.Buchi.R3.Root.paper_ret_even_set_first_return_bounded
#print axioms Collatz.Buchi.R3.Root.paper_ret_even_set_first_return_bounded

#check @Collatz.Buchi.R3.Root.paper_top_top_window_positive_wait
#print axioms Collatz.Buchi.R3.Root.paper_top_top_window_positive_wait

#check @Collatz.Buchi.R3.Root.paper_top_top_class_union_first_return
#print axioms Collatz.Buchi.R3.Root.paper_top_top_class_union_first_return

#check @Collatz.Buchi.R3.Root.paper_top_top_contains_class_later_visit
#print axioms Collatz.Buchi.R3.Root.paper_top_top_contains_class_later_visit

#check @Collatz.Buchi.R3.Root.paper_top_top_even_set_first_return
#print axioms Collatz.Buchi.R3.Root.paper_top_top_even_set_first_return

#check @Collatz.Buchi.R3.Root.paper_top_top_even_set_first_return_paper
#print axioms Collatz.Buchi.R3.Root.paper_top_top_even_set_first_return_paper

#check @Collatz.Buchi.R3.Root.paper_dicho_nondet_embedding_agrees
#print axioms Collatz.Buchi.R3.Root.paper_dicho_nondet_embedding_agrees

#check @Collatz.Buchi.R3.Root.paper_dicho_nondet_embedding_onto
#print axioms Collatz.Buchi.R3.Root.paper_dicho_nondet_embedding_onto

#check @Collatz.Buchi.R3.Root.paper_dicho_excursion_bound_explicit
#print axioms Collatz.Buchi.R3.Root.paper_dicho_excursion_bound_explicit

#check @Collatz.Buchi.R3.Root.paper_dicho_excursion_bound
#print axioms Collatz.Buchi.R3.Root.paper_dicho_excursion_bound

#check @Collatz.Buchi.R3.Root.paper_dicho_contracting_conditions
#print axioms Collatz.Buchi.R3.Root.paper_dicho_contracting_conditions

#check @Collatz.Buchi.R3.Root.paper_dicho_contracting_nondet_conditions
#print axioms Collatz.Buchi.R3.Root.paper_dicho_contracting_nondet_conditions

#check @Collatz.Buchi.R3.Root.paper_dicho_map_gh_halts
#print axioms Collatz.Buchi.R3.Root.paper_dicho_map_gh_halts

#check @Collatz.Buchi.R3.Root.paper_dicho_map_gh_graph
#print axioms Collatz.Buchi.R3.Root.paper_dicho_map_gh_graph

#check @Collatz.Buchi.R3.Root.paper_dicho_map_gh_order
#print axioms Collatz.Buchi.R3.Root.paper_dicho_map_gh_order

#check @Collatz.Buchi.R3.Root.paper_dicho_relation_reading_fails
#print axioms Collatz.Buchi.R3.Root.paper_dicho_relation_reading_fails

#check @Collatz.Buchi.R3.Root.paper_dicho_neutral_walk_sum
#print axioms Collatz.Buchi.R3.Root.paper_dicho_neutral_walk_sum

#check @Collatz.Buchi.R3.Root.paper_dicho_bounded_iff_neutral_sums
#print axioms Collatz.Buchi.R3.Root.paper_dicho_bounded_iff_neutral_sums

#check @Collatz.Buchi.R3.Root.paper_dicho_bounded_iff_selections
#print axioms Collatz.Buchi.R3.Root.paper_dicho_bounded_iff_selections

#check @Collatz.Buchi.R3.Root.paper_dicho_nondet_dichotomy
#print axioms Collatz.Buchi.R3.Root.paper_dicho_nondet_dichotomy

#check @Collatz.Buchi.R3.Root.paper_dicho_nondet_dichotomy_halting
#print axioms Collatz.Buchi.R3.Root.paper_dicho_nondet_dichotomy_halting

#check @Collatz.Buchi.R3.Root.paper_dicho_nondet_dichotomy_some_halt_fails
#print axioms Collatz.Buchi.R3.Root.paper_dicho_nondet_dichotomy_some_halt_fails

#check @Collatz.Buchi.R3.Root.paper_dicho_nondet_dichotomy_counterexample
#print axioms Collatz.Buchi.R3.Root.paper_dicho_nondet_dichotomy_counterexample

#check @Collatz.Buchi.R3.Root.paper_prev_fibre_digit_length_bound
#print axioms Collatz.Buchi.R3.Root.paper_prev_fibre_digit_length_bound

#check @Collatz.Buchi.R3.Root.paper_prev_collatz_step_at_most_double
#print axioms Collatz.Buchi.R3.Root.paper_prev_collatz_step_at_most_double

#check @Collatz.Buchi.R3.Root.paper_prev_small_values_stay_small
#print axioms Collatz.Buchi.R3.Root.paper_prev_small_values_stay_small

#check @Collatz.Buchi.R3.Root.paper_prev_power_rank_bound
#print axioms Collatz.Buchi.R3.Root.paper_prev_power_rank_bound

#check @Collatz.Buchi.R3.Root.paper_prev_no_finite_fibre_order_descent
#print axioms Collatz.Buchi.R3.Root.paper_prev_no_finite_fibre_order_descent

#check @Collatz.Buchi.R3.Root.paper_prev_odd_first_return_is_syracuse
#print axioms Collatz.Buchi.R3.Root.paper_prev_odd_first_return_is_syracuse

#check @Collatz.Buchi.R3.Root.paper_prev_top_aligned_no_stepwise_descent
#print axioms Collatz.Buchi.R3.Root.paper_prev_top_aligned_no_stepwise_descent

#check @Collatz.Buchi.R3.Root.paper_prev_map_h_order_automatic
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_h_order_automatic

#check @Collatz.Buchi.R3.Root.paper_prev_map_h_order_transitive
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_h_order_transitive

#check @Collatz.Buchi.R3.Root.paper_prev_map_h_order_wf
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_h_order_wf

#check @Collatz.Buchi.R3.Root.paper_prev_map_h_descends
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_h_descends

#check @Collatz.Buchi.R3.Root.paper_prev_map_h_orbit_bound
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_h_orbit_bound

#check @Collatz.Buchi.R3.Root.paper_prev_map_h_descent_order
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_h_descent_order

#check @Collatz.Buchi.R3.Root.paper_ret_class_union_transitive
#print axioms Collatz.Buchi.R3.Root.paper_ret_class_union_transitive

#check @Collatz.Buchi.R3.Root.paper_ret_type_t0_all_bases_wide
#print axioms Collatz.Buchi.R3.Root.paper_ret_type_t0_all_bases_wide

#check @Collatz.Buchi.R3.Root.paper_ret_types_t012_np2_even_base_wide
#print axioms Collatz.Buchi.R3.Root.paper_ret_types_t012_np2_even_base_wide

#check @Collatz.Buchi.R3.Root.paper_ret_type_t1_pow2_base_wide
#print axioms Collatz.Buchi.R3.Root.paper_ret_type_t1_pow2_base_wide

#check @Collatz.Buchi.R3.Root.paper_ret_type_t0_all_bases
#print axioms Collatz.Buchi.R3.Root.paper_ret_type_t0_all_bases

#check @Collatz.Buchi.R3.Root.paper_ret_types_t012_np2_even_base
#print axioms Collatz.Buchi.R3.Root.paper_ret_types_t012_np2_even_base

#check @Collatz.Buchi.R3.Root.paper_ret_type_t1_pow2_base
#print axioms Collatz.Buchi.R3.Root.paper_ret_type_t1_pow2_base

#check @Collatz.Buchi.R3.Root.paper_outside_class_time_lemma_nohalt
#print axioms Collatz.Buchi.R3.Root.paper_outside_class_time_lemma_nohalt

#check @Collatz.Buchi.R3.Root.paper_outside_class_time_independent_nohalt
#print axioms Collatz.Buchi.R3.Root.paper_outside_class_time_independent_nohalt

#check @Collatz.Buchi.R3.Root.paper_outside_pow2_multiplier_answer
#print axioms Collatz.Buchi.R3.Root.paper_outside_pow2_multiplier_answer

#check @Collatz.Buchi.R3.Root.paper_outside_example_bounded_orbits
#print axioms Collatz.Buchi.R3.Root.paper_outside_example_bounded_orbits

#check @Collatz.Buchi.R3.Root.paper_outside_example_double_bound
#print axioms Collatz.Buchi.R3.Root.paper_outside_example_double_bound

#check @Collatz.Buchi.R3.Root.paper_outside_pow2_multiplier_relation
#print axioms Collatz.Buchi.R3.Root.paper_outside_pow2_multiplier_relation

#check @Collatz.Buchi.R3.Root.paper_outside_example_neutral_cycle
#print axioms Collatz.Buchi.R3.Root.paper_outside_example_neutral_cycle

#check @Collatz.Buchi.R3.Root.paper_outside_example_neutral_cycle_no_rank_false
#print axioms Collatz.Buchi.R3.Root.paper_outside_example_neutral_cycle_no_rank_false

#check @Collatz.Buchi.R3.Root.paper_outside_example_neutral_cycle_not_affine
#print axioms Collatz.Buchi.R3.Root.paper_outside_example_neutral_cycle_not_affine

#check @Collatz.Buchi.R3.Root.paper_outside_nonnegative_loop_iff_infinite_nohalt
#print axioms Collatz.Buchi.R3.Root.paper_outside_nonnegative_loop_iff_infinite_nohalt

#check @Collatz.Buchi.R3.Root.paper_outside_return_map_lemma_nohalt
#print axioms Collatz.Buchi.R3.Root.paper_outside_return_map_lemma_nohalt

#check @Collatz.Buchi.R3.Root.paper_outside_return_map_unique_nohalt
#print axioms Collatz.Buchi.R3.Root.paper_outside_return_map_unique_nohalt

#check @Collatz.Buchi.R3.Root.paper_outside_return_map_characterization_nohalt
#print axioms Collatz.Buchi.R3.Root.paper_outside_return_map_characterization_nohalt

#check @Collatz.Buchi.R3.Root.paper_outside_sync_rank_characterization_nohalt
#print axioms Collatz.Buchi.R3.Root.paper_outside_sync_rank_characterization_nohalt

#check @Collatz.Buchi.R3.Root.paper_outside_finite_check_bounded_forms_nohalt
#print axioms Collatz.Buchi.R3.Root.paper_outside_finite_check_bounded_forms_nohalt

#check @Collatz.Buchi.R3.Root.paper_outside_pow2_modulus_bound
#print axioms Collatz.Buchi.R3.Root.paper_outside_pow2_modulus_bound

#check @Collatz.Buchi.R3.Root.paper_outside_pow2_modulus_characterization
#print axioms Collatz.Buchi.R3.Root.paper_outside_pow2_modulus_characterization

#check @Collatz.Buchi.R3.Root.paper_outside_example_neutral_cycle_full
#print axioms Collatz.Buchi.R3.Root.paper_outside_example_neutral_cycle_full

#check @Collatz.Buchi.R3.Root.paper_prev_map_f_order_automatic
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_f_order_automatic

#check @Collatz.Buchi.R3.Root.paper_prev_map_f_order_transitive
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_f_order_transitive

#check @Collatz.Buchi.R3.Root.paper_prev_map_f_order_wf
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_f_order_wf

#check @Collatz.Buchi.R3.Root.paper_prev_map_f_descends
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_f_descends

#check @Collatz.Buchi.R3.Root.paper_prev_map_f_climb
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_f_climb

#check @Collatz.Buchi.R3.Root.paper_prev_map_f_descent_order
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_f_descent_order

#check @Collatz.Buchi.R3.Root.paper_prev_map_f_text
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_f_text

#check @Collatz.Buchi.R3.Root.paper_prev_map_g_order_automatic
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_g_order_automatic

#check @Collatz.Buchi.R3.Root.paper_prev_map_g_order_transitive
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_g_order_transitive

#check @Collatz.Buchi.R3.Root.paper_prev_map_g_order_wf
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_g_order_wf

#check @Collatz.Buchi.R3.Root.paper_prev_map_g_descends
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_g_descends

#check @Collatz.Buchi.R3.Root.paper_prev_map_g_climb
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_g_climb

#check @Collatz.Buchi.R3.Root.paper_prev_map_g_descent_order
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_g_descent_order

#check @Collatz.Buchi.R3.Root.paper_prev_map_g_text
#print axioms Collatz.Buchi.R3.Root.paper_prev_map_g_text

#check @Collatz.Buchi.R3.Root.paper_prev_pow2_multiplier_maps
#print axioms Collatz.Buchi.R3.Root.paper_prev_pow2_multiplier_maps

#check @Collatz.Buchi.R3.Root.paper_prev_hypotheses_needed
#print axioms Collatz.Buchi.R3.Root.paper_prev_hypotheses_needed

#check @Collatz.Buchi.R3.Root.paper_prev_hypotheses_needed_branch
#print axioms Collatz.Buchi.R3.Root.paper_prev_hypotheses_needed_branch

#check @Collatz.Buchi.R3.Root.paper_prev_hypotheses_needed_fibre
#print axioms Collatz.Buchi.R3.Root.paper_prev_hypotheses_needed_fibre

#check @Collatz.Buchi.R3.Root.paper_prev_collatz_no_sync_rank
#print axioms Collatz.Buchi.R3.Root.paper_prev_collatz_no_sync_rank

#check @Collatz.Buchi.R3.Root.paper_prev_collatz_no_sync_rank_plain
#print axioms Collatz.Buchi.R3.Root.paper_prev_collatz_no_sync_rank_plain

#check @Collatz.Buchi.R3.Root.paper_prev_collatz_no_sync_rank_weak
#print axioms Collatz.Buchi.R3.Root.paper_prev_collatz_no_sync_rank_weak

#check @Collatz.Buchi.R3.Root.paper_prev_lex_product_automatic
#print axioms Collatz.Buchi.R3.Root.paper_prev_lex_product_automatic

#check @Collatz.Buchi.R3.Root.paper_prev_lex_certificate_no_descent
#print axioms Collatz.Buchi.R3.Root.paper_prev_lex_certificate_no_descent

#check @Collatz.Buchi.R3.Root.paper_prev_rankings_and_orders
#print axioms Collatz.Buchi.R3.Root.paper_prev_rankings_and_orders

#check @Collatz.Buchi.R3.Root.paper_runs_runs_lex_no_descent
#print axioms Collatz.Buchi.R3.Root.paper_runs_runs_lex_no_descent

#check @Collatz.Buchi.R3.Root.paper_runs_lambda_graph_connected
#print axioms Collatz.Buchi.R3.Root.paper_runs_lambda_graph_connected

#check @Collatz.Buchi.R3.Root.paper_runs_lambda_lex_from_graph
#print axioms Collatz.Buchi.R3.Root.paper_runs_lambda_lex_from_graph

#check @Collatz.Buchi.R3.Root.paper_runs_lambda_lex_no_descent
#print axioms Collatz.Buchi.R3.Root.paper_runs_lambda_lex_no_descent

#check @Collatz.Buchi.R3.Root.paper_count_failure_count_even_base
#print axioms Collatz.Buchi.R3.Root.paper_count_failure_count_even_base

#check @Collatz.Buchi.R3.Root.paper_count_failure_count_optimal
#print axioms Collatz.Buchi.R3.Root.paper_count_failure_count_optimal

#check @Collatz.Buchi.R3.Root.paper_count_failure_count_usual_order
#print axioms Collatz.Buchi.R3.Root.paper_count_failure_count_usual_order

#check @Collatz.Buchi.R3.Root.paper_count_failure_count_lower
#print axioms Collatz.Buchi.R3.Root.paper_count_failure_count_lower

#check @Collatz.Buchi.R3.Root.paper_count_failure_count_equality
#print axioms Collatz.Buchi.R3.Root.paper_count_failure_count_equality

#check @Collatz.Buchi.R3.Root.paper_count_failing_seed_fraction_upper
#print axioms Collatz.Buchi.R3.Root.paper_count_failing_seed_fraction_upper

#check @Collatz.Buchi.R3.Root.paper_count_failing_seed_fraction_lower
#print axioms Collatz.Buchi.R3.Root.paper_count_failing_seed_fraction_lower

#check @Collatz.Buchi.R3.Root.paper_zeckendorf_zeckendorf_barrier
#print axioms Collatz.Buchi.R3.Root.paper_zeckendorf_zeckendorf_barrier

#check @Collatz.Buchi.R3.Root.paper_zeckendorf_zeckendorf_barrier_msb
#print axioms Collatz.Buchi.R3.Root.paper_zeckendorf_zeckendorf_barrier_msb

#check @Collatz.Buchi.R3.Root.paper_dwf_transitive_irreflexive_window
#print axioms Collatz.Buchi.R3.Root.paper_dwf_transitive_irreflexive_window

#check @Collatz.Buchi.R3.Root.paper_dwf_transitive_irreflexive_window_cor
#print axioms Collatz.Buchi.R3.Root.paper_dwf_transitive_irreflexive_window_cor

#check @Collatz.Buchi.R3.Root.paper_dwf_eligible_paths_chain
#print axioms Collatz.Buchi.R3.Root.paper_dwf_eligible_paths_chain

#check @Collatz.Buchi.R3.Root.paper_dwf_eligible_pairs_no_disjunctive_wf
#print axioms Collatz.Buchi.R3.Root.paper_dwf_eligible_pairs_no_disjunctive_wf

#check @Collatz.Buchi.R3.Root.paper_dwf_transitive_irreflexive_window_pow2
#print axioms Collatz.Buchi.R3.Root.paper_dwf_transitive_irreflexive_window_pow2

#check @Collatz.Buchi.R3.Root.paper_dwf_transitive_irreflexive_window_cor_pow2
#print axioms Collatz.Buchi.R3.Root.paper_dwf_transitive_irreflexive_window_cor_pow2

#check @Collatz.Buchi.R3.Root.paper_dwf_eligible_paths_chain_pow2
#print axioms Collatz.Buchi.R3.Root.paper_dwf_eligible_paths_chain_pow2

#check @Collatz.Buchi.R3.Root.paper_dwf_eligible_pairs_no_disjunctive_wf_pow2
#print axioms Collatz.Buchi.R3.Root.paper_dwf_eligible_pairs_no_disjunctive_wf_pow2

#check @Collatz.Buchi.R3.Root.paper_win_odd_set_segment_descent
#print axioms Collatz.Buchi.R3.Root.paper_win_odd_set_segment_descent

#check @Collatz.Buchi.R3.Root.paper_win_window_chain
#print axioms Collatz.Buchi.R3.Root.paper_win_window_chain

#check @Collatz.Buchi.R3.Root.paper_win_window_chain_witness
#print axioms Collatz.Buchi.R3.Root.paper_win_window_chain_witness

#check @Collatz.Buchi.R3.Root.paper_win_contains_class_odd_base_wide
#print axioms Collatz.Buchi.R3.Root.paper_win_contains_class_odd_base_wide

#check @Collatz.Buchi.R3.Root.paper_win_top_window_no_descent
#print axioms Collatz.Buchi.R3.Root.paper_win_top_window_no_descent

#check @Collatz.Buchi.R3.Root.paper_density_upper_density_zero_bridge
#print axioms Collatz.Buchi.R3.Root.paper_density_upper_density_zero_bridge

#check @Collatz.Buchi.R3.Root.paper_density_lower_density_bridge
#print axioms Collatz.Buchi.R3.Root.paper_density_lower_density_bridge

#check @Collatz.Buchi.R3.Root.paper_density_failure_set_machine_low
#print axioms Collatz.Buchi.R3.Root.paper_density_failure_set_machine_low

#check @Collatz.Buchi.R3.Root.paper_density_failure_set_machine_top
#print axioms Collatz.Buchi.R3.Root.paper_density_failure_set_machine_top

#check @Collatz.Buchi.R3.Root.paper_density_failure_lower_density_explicit
#print axioms Collatz.Buchi.R3.Root.paper_density_failure_lower_density_explicit

#check @Collatz.Buchi.R3.Root.paper_density_top_failure_lower_density_explicit
#print axioms Collatz.Buchi.R3.Root.paper_density_top_failure_lower_density_explicit

#check @Collatz.Buchi.R3.Root.paper_density_failure_density_paper
#print axioms Collatz.Buchi.R3.Root.paper_density_failure_density_paper

#check @Collatz.Buchi.R3.Root.paper_density_top_failure_density_paper
#print axioms Collatz.Buchi.R3.Root.paper_density_top_failure_density_paper

#check @Collatz.Buchi.R3.Root.paper_density_failure_density_bounded_wait
#print axioms Collatz.Buchi.R3.Root.paper_density_failure_density_bounded_wait

#check @Collatz.Buchi.R3.Root.paper_density_top_failure_density_bounded_wait
#print axioms Collatz.Buchi.R3.Root.paper_density_top_failure_density_bounded_wait

#check @Collatz.Buchi.R3.Root.paper_density_regular_set_cylinder
#print axioms Collatz.Buchi.R3.Root.paper_density_regular_set_cylinder

#check @Collatz.Buchi.R3.Root.paper_density_regular_set_lower_density
#print axioms Collatz.Buchi.R3.Root.paper_density_regular_set_lower_density

#check @Collatz.Buchi.R3.Root.paper_density_failure_positive_density
#print axioms Collatz.Buchi.R3.Root.paper_density_failure_positive_density

#check @Collatz.Buchi.R3.Root.paper_density_failure_positive_upper_density
#print axioms Collatz.Buchi.R3.Root.paper_density_failure_positive_upper_density

#check @Collatz.Buchi.R3.Root.paper_density_top_failure_positive_density
#print axioms Collatz.Buchi.R3.Root.paper_density_top_failure_positive_density

#check @Collatz.Buchi.R3.Root.paper_density_top_failure_positive_upper_density
#print axioms Collatz.Buchi.R3.Root.paper_density_top_failure_positive_upper_density

#check @Collatz.Buchi.R3.Root.paper_ret_guard_hit
#print axioms Collatz.Buchi.R3.Root.paper_ret_guard_hit

#check @Collatz.Buchi.R3.Root.paper_ret_even_base_guard
#print axioms Collatz.Buchi.R3.Root.paper_ret_even_base_guard

#check @Collatz.Buchi.R3.Root.paper_ret_contains_class_pow2_base
#print axioms Collatz.Buchi.R3.Root.paper_ret_contains_class_pow2_base

#check @Collatz.Buchi.R3.Root.paper_ret_types_t012_pow2_base
#print axioms Collatz.Buchi.R3.Root.paper_ret_types_t012_pow2_base

#check @Collatz.Buchi.R3.Root.paper_ret_entropy_free_pow2_base
#print axioms Collatz.Buchi.R3.Root.paper_ret_entropy_free_pow2_base

#check @Collatz.Buchi.R3.Root.paper_ret_contains_class_all_bases
#print axioms Collatz.Buchi.R3.Root.paper_ret_contains_class_all_bases

#check @Collatz.Buchi.R3.Root.paper_ret_even_set_first_return
#print axioms Collatz.Buchi.R3.Root.paper_ret_even_set_first_return

#check @Collatz.Buchi.R3.Root.paper_ret_even_set_first_return_pow2
#print axioms Collatz.Buchi.R3.Root.paper_ret_even_set_first_return_pow2

#check @Collatz.Buchi.R3.Root.paper_ret_even_base_no_transitivity
#print axioms Collatz.Buchi.R3.Root.paper_ret_even_base_no_transitivity

#check @Collatz.Buchi.R3.Root.paper_mixed_base_union_of_bases
#print axioms Collatz.Buchi.R3.Root.paper_mixed_base_union_of_bases

#check @Collatz.Buchi.R3.Root.paper_mixed_base_union_of_bases_union
#print axioms Collatz.Buchi.R3.Root.paper_mixed_base_union_of_bases_union

#check @Collatz.Buchi.R3.Root.paper_mixed_base_union_of_bases_far_pairs
#print axioms Collatz.Buchi.R3.Root.paper_mixed_base_union_of_bases_far_pairs

#check @Collatz.Buchi.R3.Root.paper_mixed_base_union_of_bases_boolean
#print axioms Collatz.Buchi.R3.Root.paper_mixed_base_union_of_bases_boolean

#check @Collatz.Buchi.R3.Root.paper_four_thirds_barrier
#print axioms Collatz.Buchi.R3.Root.paper_four_thirds_barrier

#check @Collatz.Buchi.R3.Root.paper_four_thirds_barrier_any_threshold
#print axioms Collatz.Buchi.R3.Root.paper_four_thirds_barrier_any_threshold

#check @Collatz.Buchi.R3.Root.paper_four_thirds_barrier_pow2
#print axioms Collatz.Buchi.R3.Root.paper_four_thirds_barrier_pow2

#check @Collatz.Buchi.R3.Root.paper_four_thirds_barrier_np2
#print axioms Collatz.Buchi.R3.Root.paper_four_thirds_barrier_np2

#check @Collatz.Buchi.R3.Root.paper_four_thirds_wf_needed
#print axioms Collatz.Buchi.R3.Root.paper_four_thirds_wf_needed

#check @Collatz.Buchi.R3.Root.paper_level_componentwise_order
#print axioms Collatz.Buchi.R3.Root.paper_level_componentwise_order

#check @Collatz.Buchi.R3.Root.paper_level_componentwise_order_no_failure
#print axioms Collatz.Buchi.R3.Root.paper_level_componentwise_order_no_failure

#check @Collatz.Buchi.R3.Root.paper_level_componentwise_order_orbits
#print axioms Collatz.Buchi.R3.Root.paper_level_componentwise_order_orbits

#check @Collatz.Buchi.R3.Root.paper_level_componentwise_order_orbits_bound
#print axioms Collatz.Buchi.R3.Root.paper_level_componentwise_order_orbits_bound

#check @Collatz.Buchi.R3.Root.paper_level_example_f_in_family
#print axioms Collatz.Buchi.R3.Root.paper_level_example_f_in_family

#check @Collatz.Buchi.R3.Root.paper_growth_residue_steps_lemma
#print axioms Collatz.Buchi.R3.Root.paper_growth_residue_steps_lemma

#check @Collatz.Buchi.R3.Root.paper_growth_infinite_tree_lemma
#print axioms Collatz.Buchi.R3.Root.paper_growth_infinite_tree_lemma

#check @Collatz.Buchi.R3.Root.paper_growth_truncated_return_exists
#print axioms Collatz.Buchi.R3.Root.paper_growth_truncated_return_exists

#check @Collatz.Buchi.R3.Root.paper_growth_truncated_return_unique
#print axioms Collatz.Buchi.R3.Root.paper_growth_truncated_return_unique

#check @Collatz.Buchi.R3.Root.paper_growth_growth_rate_limit
#print axioms Collatz.Buchi.R3.Root.paper_growth_growth_rate_limit

#check @Collatz.Buchi.R3.Root.paper_growth_neutral_loop_obstruction
#print axioms Collatz.Buchi.R3.Root.paper_growth_neutral_loop_obstruction

#check @Collatz.Buchi.R3.Root.paper_growth_fine_graph_sufficient
#print axioms Collatz.Buchi.R3.Root.paper_growth_fine_graph_sufficient

#check @Collatz.Buchi.R3.Root.paper_growth_bounded_implies_rate_at_most_one
#print axioms Collatz.Buchi.R3.Root.paper_growth_bounded_implies_rate_at_most_one

#check @Collatz.Buchi.R3.Root.paper_growth_rate_below_one_semidecidable
#print axioms Collatz.Buchi.R3.Root.paper_growth_rate_below_one_semidecidable

#check @Collatz.Buchi.R3.Root.paper_growth_evidence_search
#print axioms Collatz.Buchi.R3.Root.paper_growth_evidence_search

#check @Collatz.Buchi.R3.Root.paper_growth_expanding_loop_obstruction
#print axioms Collatz.Buchi.R3.Root.paper_growth_expanding_loop_obstruction

#check @Collatz.Buchi.R3.Root.paper_growth_expanding_cycle_obstruction
#print axioms Collatz.Buchi.R3.Root.paper_growth_expanding_cycle_obstruction

#check @Collatz.Buchi.R3.Root.paper_growth_rate_below_one_iff_fine_graph
#print axioms Collatz.Buchi.R3.Root.paper_growth_rate_below_one_iff_fine_graph

#check @Collatz.Buchi.R3.Root.paper_growth_strong_condition_modulus
#print axioms Collatz.Buchi.R3.Root.paper_growth_strong_condition_modulus

#check @Collatz.Buchi.R3.Root.paper_growth_rate_above_one_iff_evidence
#print axioms Collatz.Buchi.R3.Root.paper_growth_rate_above_one_iff_evidence

#check @Collatz.Buchi.R3.Root.paper_growth_o_has_rate_one
#print axioms Collatz.Buchi.R3.Root.paper_growth_o_has_rate_one

#check @Collatz.Buchi.R3.Root.paper_growth_rate_not_one_search
#print axioms Collatz.Buchi.R3.Root.paper_growth_rate_not_one_search

#check @Collatz.Buchi.R3.Root.paper_growth_finite_tree_rate
#print axioms Collatz.Buchi.R3.Root.paper_growth_finite_tree_rate

#check @Collatz.Buchi.R3.Root.paper_growth_finite_tree_characterization
#print axioms Collatz.Buchi.R3.Root.paper_growth_finite_tree_characterization

#check @Collatz.Buchi.R3.Root.paper_growth_finite_tree_finite_check
#print axioms Collatz.Buchi.R3.Root.paper_growth_finite_tree_finite_check

#check @Collatz.Buchi.R3.Root.paper_multiset_transducer_low
#print axioms Collatz.Buchi.R3.Root.paper_multiset_transducer_low

#check @Collatz.Buchi.R3.Root.paper_multiset_transducer_top
#print axioms Collatz.Buchi.R3.Root.paper_multiset_transducer_top

#check @Collatz.Buchi.R3.Root.paper_multiset_count_monotone
#print axioms Collatz.Buchi.R3.Root.paper_multiset_count_monotone

#check @Collatz.Buchi.R3.Root.paper_multiset_transducer_low_lengths
#print axioms Collatz.Buchi.R3.Root.paper_multiset_transducer_low_lengths

#check @Collatz.Buchi.R3.Root.paper_multiset_transducer_two_sided
#print axioms Collatz.Buchi.R3.Root.paper_multiset_transducer_two_sided

#check @Collatz.Buchi.R3.Root.paper_multiset_transducer_row
#print axioms Collatz.Buchi.R3.Root.paper_multiset_transducer_row

#check @Collatz.Buchi.R3.Root.paper_outside_class_time_lemma
#print axioms Collatz.Buchi.R3.Root.paper_outside_class_time_lemma

#check @Collatz.Buchi.R3.Root.paper_outside_class_time_independent_row
#print axioms Collatz.Buchi.R3.Root.paper_outside_class_time_independent_row

#check @Collatz.Buchi.R3.Root.paper_outside_return_map_lemma
#print axioms Collatz.Buchi.R3.Root.paper_outside_return_map_lemma

#check @Collatz.Buchi.R3.Root.paper_outside_return_map_unique
#print axioms Collatz.Buchi.R3.Root.paper_outside_return_map_unique

#check @Collatz.Buchi.R3.Root.paper_outside_nonnegative_loop_iff_infinite
#print axioms Collatz.Buchi.R3.Root.paper_outside_nonnegative_loop_iff_infinite

#check @Collatz.Buchi.R3.Root.paper_outside_return_map_characterization
#print axioms Collatz.Buchi.R3.Root.paper_outside_return_map_characterization

#check @Collatz.Buchi.R3.Root.paper_outside_sync_rank_characterization
#print axioms Collatz.Buchi.R3.Root.paper_outside_sync_rank_characterization

#check @Collatz.Buchi.R3.Root.paper_outside_finite_check_bounded_forms
#print axioms Collatz.Buchi.R3.Root.paper_outside_finite_check_bounded_forms

#check @Collatz.Buchi.R3.Root.paper_outside_halting_class_bridge_row
#print axioms Collatz.Buchi.R3.Root.paper_outside_halting_class_bridge_row

#check @Collatz.Buchi.R3.Root.paper_outside_halting_class_bridge
#print axioms Collatz.Buchi.R3.Root.paper_outside_halting_class_bridge

#check @Collatz.Buchi.R3.Root.paper_outside_class_time_independent
#print axioms Collatz.Buchi.R3.Root.paper_outside_class_time_independent

#check @Collatz.Buchi.R3.Root.paper_outside_halting_class_bridge_return
#print axioms Collatz.Buchi.R3.Root.paper_outside_halting_class_bridge_return

#check @Collatz.Buchi.R3.Root.paper_odd_base_failure_count_odd_base
#print axioms Collatz.Buchi.R3.Root.paper_odd_base_failure_count_odd_base

#check @Collatz.Buchi.R3.Root.paper_odd_base_covering_lemma
#print axioms Collatz.Buchi.R3.Root.paper_odd_base_covering_lemma

#check @Collatz.Buchi.R3.Root.paper_odd_base_covering_lemma_sufficient
#print axioms Collatz.Buchi.R3.Root.paper_odd_base_covering_lemma_sufficient

#check @Collatz.Buchi.R3.Root.paper_odd_base_covering_lemma_threshold_needed
#print axioms Collatz.Buchi.R3.Root.paper_odd_base_covering_lemma_threshold_needed

#check @Collatz.Buchi.R3.Root.paper_odd_base_covering_hypothesis_holds
#print axioms Collatz.Buchi.R3.Root.paper_odd_base_covering_hypothesis_holds

#check @Collatz.Buchi.R3.Root.paper_primes_prime_orbit_segment
#print axioms Collatz.Buchi.R3.Root.paper_primes_prime_orbit_segment

#check @Collatz.Buchi.R3.Root.paper_primes_prime_permutation_invariant
#print axioms Collatz.Buchi.R3.Root.paper_primes_prime_permutation_invariant

#check @Collatz.Buchi.R3.Root.paper_primes_multiplicatively_definable
#print axioms Collatz.Buchi.R3.Root.paper_primes_multiplicatively_definable

#check @Collatz.Buchi.R3.Root.paper_primes_maynard_note
#print axioms Collatz.Buchi.R3.Root.paper_primes_maynard_note

#check @Collatz.Buchi.R3.Root.paper_primes_maynard_no_admissible_false
#print axioms Collatz.Buchi.R3.Root.paper_primes_maynard_no_admissible_false

#check @Collatz.Buchi.R3.Root.paper_sharp_density_needs_transitivity
#print axioms Collatz.Buchi.R3.Root.paper_sharp_density_needs_transitivity

#check @Collatz.Buchi.R3.Root.paper_sharp_top_density_needs_transitivity
#print axioms Collatz.Buchi.R3.Root.paper_sharp_top_density_needs_transitivity

#check @Collatz.Buchi.R3.Root.paper_sharp_runs_needs_transitivity
#print axioms Collatz.Buchi.R3.Root.paper_sharp_runs_needs_transitivity

#check @Collatz.Buchi.R3.Root.paper_sharp_lambda_needs_transitivity
#print axioms Collatz.Buchi.R3.Root.paper_sharp_lambda_needs_transitivity

#check @Collatz.Buchi.R3.Root.paper_sharp_lex_needs_strict_weak
#print axioms Collatz.Buchi.R3.Root.paper_sharp_lex_needs_strict_weak

#check @Collatz.Buchi.R3.Root.paper_sharp_lex_needs_incomparability
#print axioms Collatz.Buchi.R3.Root.paper_sharp_lex_needs_incomparability

#check @Collatz.Buchi.R3.Root.paper_sharp_lex_product_not_wf
#print axioms Collatz.Buchi.R3.Root.paper_sharp_lex_product_not_wf

#check @Collatz.Buchi.R3.Root.paper_sharp_modulus_needs_pow2
#print axioms Collatz.Buchi.R3.Root.paper_sharp_modulus_needs_pow2

#check @Collatz.Buchi.R3.Root.paper_sharp_answer_needs_pow2
#print axioms Collatz.Buchi.R3.Root.paper_sharp_answer_needs_pow2

#check @Collatz.Buchi.R3.Root.paper_sharp_graph_needs_threshold
#print axioms Collatz.Buchi.R3.Root.paper_sharp_graph_needs_threshold

#check @Collatz.Buchi.R3.Root.paper_sharp_lex_strict_weak_false
#print axioms Collatz.Buchi.R3.Root.paper_sharp_lex_strict_weak_false

#check @Collatz.Buchi.R3.Root.paper_sharp_lex_transitivity_false
#print axioms Collatz.Buchi.R3.Root.paper_sharp_lex_transitivity_false

#check @Collatz.Buchi.R3.Root.paper_sharp_lex_preorder_transitivity_false
#print axioms Collatz.Buchi.R3.Root.paper_sharp_lex_preorder_transitivity_false

#check @Collatz.Buchi.R3.Root.paper_sharp_propagation_condition_fails
#print axioms Collatz.Buchi.R3.Root.paper_sharp_propagation_condition_fails

#check @Collatz.Buchi.R3.Root.paper_sharp_count_coefficient_five
#print axioms Collatz.Buchi.R3.Root.paper_sharp_count_coefficient_five

#check @Collatz.Buchi.R3.Root.paper_sharp_count_coefficient_nine_half
#print axioms Collatz.Buchi.R3.Root.paper_sharp_count_coefficient_nine_half

#check @Collatz.Buchi.R3.Root.paper_prev_lex_product_preorders
#print axioms Collatz.Buchi.R3.Root.paper_prev_lex_product_preorders

#check @Collatz.Buchi.R3.Root.paper_ret_class_union_no_later_visit_descent
#print axioms Collatz.Buchi.R3.Root.paper_ret_class_union_no_later_visit_descent

#check @Collatz.Buchi.R3.Root.paper_ret_class_union_transitive_from_base
#print axioms Collatz.Buchi.R3.Root.paper_ret_class_union_transitive_from_base

#check @Collatz.Buchi.R3.Root.paper_ret_even_base_guard_wide
#print axioms Collatz.Buchi.R3.Root.paper_ret_even_base_guard_wide

#check @Collatz.Buchi.R3.Root.paper_ret_even_base_guard_from_wide
#print axioms Collatz.Buchi.R3.Root.paper_ret_even_base_guard_from_wide

#check @Collatz.Buchi.R3.Root.paper_ret_guard_hit_iff_class_guard
#print axioms Collatz.Buchi.R3.Root.paper_ret_guard_hit_iff_class_guard

#check @Collatz.Buchi.R3.Root.paper_ret_even_base_guard_from_hit
#print axioms Collatz.Buchi.R3.Root.paper_ret_even_base_guard_from_hit

#check @Collatz.Buchi.R3.Root.paper_ret_odd_base_guard_iff
#print axioms Collatz.Buchi.R3.Root.paper_ret_odd_base_guard_iff

#check @Collatz.Buchi.R3.Root.paper_top_top_pumping
#print axioms Collatz.Buchi.R3.Root.paper_top_top_pumping

#check @Collatz.Buchi.R3.Root.paper_top_top_fibre_digit_length_bound
#print axioms Collatz.Buchi.R3.Root.paper_top_top_fibre_digit_length_bound

#check @Collatz.Buchi.R3.Root.paper_top_top_finite_lower_sets
#print axioms Collatz.Buchi.R3.Root.paper_top_top_finite_lower_sets

#check @Collatz.Buchi.R3.Root.paper_growth_truncated_return_finite_check
#print axioms Collatz.Buchi.R3.Root.paper_growth_truncated_return_finite_check

#check @Collatz.Buchi.R3.Root.paper_growth_fine_edges_bounded_search
#print axioms Collatz.Buchi.R3.Root.paper_growth_fine_edges_bounded_search

#check @Collatz.Buchi.R3.Root.paper_growth_fine_graph_short_walks
#print axioms Collatz.Buchi.R3.Root.paper_growth_fine_graph_short_walks

#check @Collatz.Buchi.R3.Root.paper_growth_lambda_max_reading
#print axioms Collatz.Buchi.R3.Root.paper_growth_lambda_max_reading

#check @Collatz.Buchi.R3.Root.paper_growth_strong_condition_fails_on_o
#print axioms Collatz.Buchi.R3.Root.paper_growth_strong_condition_fails_on_o

#check @Collatz.Buchi.R3.Root.paper_chains_transversal_chains
#print axioms Collatz.Buchi.R3.Root.paper_chains_transversal_chains

#check @Collatz.Buchi.R3.Root.paper_chains_matveev_form_used
#print axioms Collatz.Buchi.R3.Root.paper_chains_matveev_form_used

#check @Collatz.Buchi.R3.Root.paper_chains_chain_diophantine_inhomogeneous_prime
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_diophantine_inhomogeneous_prime

#check @Collatz.Buchi.R3.Root.paper_chains_chain_rate_prime_monotone
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_rate_prime_monotone

#check @Collatz.Buchi.R3.Root.paper_chains_chain_diophantine_inhomogeneous_prime_cell
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_diophantine_inhomogeneous_prime_cell

#check @Collatz.Buchi.R3.Root.paper_chains_chain_three_terms_prime
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_three_terms_prime

#check @Collatz.Buchi.R3.Root.paper_chains_chain_two_three_prime
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_two_three_prime

#check @Collatz.Buchi.R3.Root.paper_chains_transversal_chains_mirror
#print axioms Collatz.Buchi.R3.Root.paper_chains_transversal_chains_mirror

#check @Collatz.Buchi.R3.Root.paper_level_residue_time_lemma
#print axioms Collatz.Buchi.R3.Root.paper_level_residue_time_lemma

#check @Collatz.Buchi.R3.Root.paper_level_all_active_lemma
#print axioms Collatz.Buchi.R3.Root.paper_level_all_active_lemma

#check @Collatz.Buchi.R3.Root.paper_level_level_order
#print axioms Collatz.Buchi.R3.Root.paper_level_level_order

#check @Collatz.Buchi.R3.Root.paper_level_level_numbering_exists
#print axioms Collatz.Buchi.R3.Root.paper_level_level_numbering_exists

#check @Collatz.Buchi.R3.Root.paper_level_level_upper_bound
#print axioms Collatz.Buchi.R3.Root.paper_level_level_upper_bound

#check @Collatz.Buchi.R3.Root.paper_level_level_upper_bound_zero
#print axioms Collatz.Buchi.R3.Root.paper_level_level_upper_bound_zero

#check @Collatz.Buchi.R3.Root.paper_level_usual_order_bound
#print axioms Collatz.Buchi.R3.Root.paper_level_usual_order_bound

#check @Collatz.Buchi.R3.Root.paper_level_spectral_radius_walk_sums
#print axioms Collatz.Buchi.R3.Root.paper_level_spectral_radius_walk_sums

#check @Collatz.Buchi.R3.Root.paper_level_level_upper_bound_walk_sum
#print axioms Collatz.Buchi.R3.Root.paper_level_level_upper_bound_walk_sum

#check @Collatz.Buchi.R3.Root.paper_level_usual_order_bound_walk_sum
#print axioms Collatz.Buchi.R3.Root.paper_level_usual_order_bound_walk_sum

#check @Collatz.Buchi.R3.Root.paper_level_example_f_invariant_entropy
#print axioms Collatz.Buchi.R3.Root.paper_level_example_f_invariant_entropy

#check @Collatz.Buchi.R3.Root.paper_level_example_f_walk_entropy_positive
#print axioms Collatz.Buchi.R3.Root.paper_level_example_f_walk_entropy_positive

#check @Collatz.Buchi.R3.Root.paper_level_example_f_walk_entropy_third
#print axioms Collatz.Buchi.R3.Root.paper_level_example_f_walk_entropy_third

#check @Collatz.Buchi.R3.Root.paper_level_example_f_gap
#print axioms Collatz.Buchi.R3.Root.paper_level_example_f_gap

#check @Collatz.Buchi.R3.Root.paper_level_example_f_not_optimal_row
#print axioms Collatz.Buchi.R3.Root.paper_level_example_f_not_optimal_row

#check @Collatz.Buchi.R3.Root.paper_level_example_f_not_optimal
#print axioms Collatz.Buchi.R3.Root.paper_level_example_f_not_optimal

#check @Collatz.Buchi.R3.Root.paper_cstar_lexmax_order
#print axioms Collatz.Buchi.R3.Root.paper_cstar_lexmax_order

#check @Collatz.Buchi.R3.Root.paper_cstar_lexmax_machine
#print axioms Collatz.Buchi.R3.Root.paper_cstar_lexmax_machine

#check @Collatz.Buchi.R3.Root.paper_cstar_lexmax_in_class
#print axioms Collatz.Buchi.R3.Root.paper_cstar_lexmax_in_class

#check @Collatz.Buchi.R3.Root.paper_cstar_lexmax_failure_set
#print axioms Collatz.Buchi.R3.Root.paper_cstar_lexmax_failure_set

#check @Collatz.Buchi.R3.Root.paper_cstar_lexmax_tail
#print axioms Collatz.Buchi.R3.Root.paper_cstar_lexmax_tail

#check @Collatz.Buchi.R3.Root.paper_cstar_lexmax_tail_number
#print axioms Collatz.Buchi.R3.Root.paper_cstar_lexmax_tail_number

#check @Collatz.Buchi.R3.Root.paper_cstar_lexmax_upper_bound
#print axioms Collatz.Buchi.R3.Root.paper_cstar_lexmax_upper_bound

#check @Collatz.Buchi.R3.Root.paper_cstar_lexmax_upper_bound_number
#print axioms Collatz.Buchi.R3.Root.paper_cstar_lexmax_upper_bound_number

#check @Collatz.Buchi.R3.Root.paper_cstar_window_lower_bound_paper
#print axioms Collatz.Buchi.R3.Root.paper_cstar_window_lower_bound_paper

#check @Collatz.Buchi.R3.Root.paper_cstar_window_lower_bound
#print axioms Collatz.Buchi.R3.Root.paper_cstar_window_lower_bound

#check @Collatz.Buchi.R3.Root.paper_cstar_window_lower_bound_ratio
#print axioms Collatz.Buchi.R3.Root.paper_cstar_window_lower_bound_ratio

#check @Collatz.Buchi.R3.Root.paper_cstar_affine_bound_rational_ratio
#print axioms Collatz.Buchi.R3.Root.paper_cstar_affine_bound_rational_ratio

#check @Collatz.Buchi.R3.Root.paper_cstar_affine_lower_density
#print axioms Collatz.Buchi.R3.Root.paper_cstar_affine_lower_density

#check @Collatz.Buchi.R3.Root.paper_cstar_affine_lower_density_explicit
#print axioms Collatz.Buchi.R3.Root.paper_cstar_affine_lower_density_explicit

#check @Collatz.Buchi.R3.Root.paper_cstar_lexmax_affine
#print axioms Collatz.Buchi.R3.Root.paper_cstar_lexmax_affine

#check @Collatz.Buchi.R3.Root.paper_cstar_affine_cstar_bounds
#print axioms Collatz.Buchi.R3.Root.paper_cstar_affine_cstar_bounds

#check @Collatz.Buchi.R3.Root.paper_cstar_affine_bound_rational_ratio_nat
#print axioms Collatz.Buchi.R3.Root.paper_cstar_affine_bound_rational_ratio_nat

#check @Collatz.Buchi.R3.Root.paper_cstar_affine_lower_density_nat
#print axioms Collatz.Buchi.R3.Root.paper_cstar_affine_lower_density_nat

#check @Collatz.Buchi.R3.Root.paper_cstar_affine_lower_density_explicit_nat
#print axioms Collatz.Buchi.R3.Root.paper_cstar_affine_lower_density_explicit_nat

#check @Collatz.Buchi.R3.Root.paper_cstar_affine_cstar_bounds_nat
#print axioms Collatz.Buchi.R3.Root.paper_cstar_affine_cstar_bounds_nat

#check @Collatz.Buchi.R3.Root.paper_window_count_count_function_barrier
#print axioms Collatz.Buchi.R3.Root.paper_window_count_count_function_barrier

#check @Collatz.Buchi.R3.Root.paper_window_count_count_function_barrier_real
#print axioms Collatz.Buchi.R3.Root.paper_window_count_count_function_barrier_real

#check @Collatz.Buchi.R3.Root.paper_window_count_count_function_barrier_frequencies
#print axioms Collatz.Buchi.R3.Root.paper_window_count_count_function_barrier_frequencies

#check @Collatz.Buchi.R3.Root.paper_window_count_frequency_continuous_barrier
#print axioms Collatz.Buchi.R3.Root.paper_window_count_frequency_continuous_barrier

#check @Collatz.Buchi.R3.Root.paper_window_count_count_function_row
#print axioms Collatz.Buchi.R3.Root.paper_window_count_count_function_row

#check @Collatz.Buchi.R3.Root.paper_limits_shadow_lemma
#print axioms Collatz.Buchi.R3.Root.paper_limits_shadow_lemma

#check @Collatz.Buchi.R3.Root.paper_limits_signed_dirichlet
#print axioms Collatz.Buchi.R3.Root.paper_limits_signed_dirichlet

#check @Collatz.Buchi.R3.Root.paper_limits_one_sided_approximation
#print axioms Collatz.Buchi.R3.Root.paper_limits_one_sided_approximation

#check @Collatz.Buchi.R3.Root.paper_limits_alternating_chain_lambda
#print axioms Collatz.Buchi.R3.Root.paper_limits_alternating_chain_lambda

#check @Collatz.Buchi.R3.Root.paper_limits_alternating_chain
#print axioms Collatz.Buchi.R3.Root.paper_limits_alternating_chain

#check @Collatz.Buchi.R3.Root.paper_limits_alternating_chain_cells
#print axioms Collatz.Buchi.R3.Root.paper_limits_alternating_chain_cells

#check @Collatz.Buchi.R3.Root.paper_limits_transitions_not_sparse
#print axioms Collatz.Buchi.R3.Root.paper_limits_transitions_not_sparse

#check @Collatz.Buchi.R3.Root.paper_limits_self_avoiding_run_bounded
#print axioms Collatz.Buchi.R3.Root.paper_limits_self_avoiding_run_bounded

#check @Collatz.Buchi.R3.Root.paper_limits_run_count
#print axioms Collatz.Buchi.R3.Root.paper_limits_run_count

#check @Collatz.Buchi.R3.Root.paper_limits_run_bounded_barrier
#print axioms Collatz.Buchi.R3.Root.paper_limits_run_bounded_barrier

#check @Collatz.Buchi.R3.Root.paper_limits_run_bounded_barrier_one
#print axioms Collatz.Buchi.R3.Root.paper_limits_run_bounded_barrier_one

#check @Collatz.Buchi.R3.Root.paper_limits_lambda_dichotomy_a
#print axioms Collatz.Buchi.R3.Root.paper_limits_lambda_dichotomy_a

#check @Collatz.Buchi.R3.Root.paper_limits_lambda_dichotomy_a_barrier
#print axioms Collatz.Buchi.R3.Root.paper_limits_lambda_dichotomy_a_barrier

#check @Collatz.Buchi.R3.Root.paper_limits_lambda_dichotomy_b
#print axioms Collatz.Buchi.R3.Root.paper_limits_lambda_dichotomy_b

#check @Collatz.Buchi.R3.Root.paper_limits_no_absorption
#print axioms Collatz.Buchi.R3.Root.paper_limits_no_absorption

#check @Collatz.Buchi.R3.Root.paper_limits_no_absorption_two_classes
#print axioms Collatz.Buchi.R3.Root.paper_limits_no_absorption_two_classes

#check @Collatz.Buchi.R3.Root.paper_limits_lambda_dichotomy_iff
#print axioms Collatz.Buchi.R3.Root.paper_limits_lambda_dichotomy_iff

#check @Collatz.Buchi.R3.Root.paper_chains_rate_gamma_a
#print axioms Collatz.Buchi.R3.Root.paper_chains_rate_gamma_a

#check @Collatz.Buchi.R3.Root.paper_chains_rate_gamma_b
#print axioms Collatz.Buchi.R3.Root.paper_chains_rate_gamma_b

#check @Collatz.Buchi.R3.Root.paper_chains_rate_gamma_c
#print axioms Collatz.Buchi.R3.Root.paper_chains_rate_gamma_c

#check @Collatz.Buchi.R3.Root.paper_chains_width_three
#print axioms Collatz.Buchi.R3.Root.paper_chains_width_three

#check @Collatz.Buchi.R3.Root.paper_chains_width_three_rate
#print axioms Collatz.Buchi.R3.Root.paper_chains_width_three_rate

#check @Collatz.Buchi.R3.Root.paper_chains_chain_diophantine
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_diophantine

#check @Collatz.Buchi.R3.Root.paper_chains_chain_diophantine_cell
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_diophantine_cell

#check @Collatz.Buchi.R3.Root.paper_chains_chain_diophantine_inhomogeneous
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_diophantine_inhomogeneous

#check @Collatz.Buchi.R3.Root.paper_chains_chain_rate_monotone
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_rate_monotone

#check @Collatz.Buchi.R3.Root.paper_chains_chain_diophantine_inhomogeneous_cell
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_diophantine_inhomogeneous_cell

#check @Collatz.Buchi.R3.Root.paper_chains_chain_three_terms
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_three_terms

#check @Collatz.Buchi.R3.Root.paper_chains_chain_three_terms_example
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_three_terms_example

#check @Collatz.Buchi.R3.Root.paper_chains_chain_two_three
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_two_three

#check @Collatz.Buchi.R3.Root.paper_chains_chain_four_terms
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_four_terms

#check @Collatz.Buchi.R3.Root.paper_chains_chain_four_terms_example
#print axioms Collatz.Buchi.R3.Root.paper_chains_chain_four_terms_example

#check @Collatz.Buchi.R3.Root.paper_chains_transversal_chains_cells
#print axioms Collatz.Buchi.R3.Root.paper_chains_transversal_chains_cells

#check @Collatz.Buchi.R3.Root.paper_chains_transversal_chains_flat_cell
#print axioms Collatz.Buchi.R3.Root.paper_chains_transversal_chains_flat_cell

#check @Collatz.Buchi.R3.Root.paper_chains_transversal_chains_finite_additions
#print axioms Collatz.Buchi.R3.Root.paper_chains_transversal_chains_finite_additions

#check @Collatz.Buchi.R3.Root.paper_chains_automatic_growth
#print axioms Collatz.Buchi.R3.Root.paper_chains_automatic_growth

#check @Collatz.Buchi.R3.Root.paper_chains_power_class_growth
#print axioms Collatz.Buchi.R3.Root.paper_chains_power_class_growth

#check @Collatz.Buchi.R3.Root.paper_chains_rich_lemma
#print axioms Collatz.Buchi.R3.Root.paper_chains_rich_lemma

#check @Collatz.Buchi.R3.Root.paper_chains_three_step_lemma
#print axioms Collatz.Buchi.R3.Root.paper_chains_three_step_lemma

#check @Collatz.Buchi.R3.Root.paper_chains_two_step_lemma
#print axioms Collatz.Buchi.R3.Root.paper_chains_two_step_lemma

#check @Collatz.Buchi.R3.Root.paper_chains_width_implies_sparse
#print axioms Collatz.Buchi.R3.Root.paper_chains_width_implies_sparse

#check @Collatz.Buchi.R3.Root.paper_chains_long_point_window
#print axioms Collatz.Buchi.R3.Root.paper_chains_long_point_window

#check @Collatz.Buchi.R3.Root.paper_chains_self_avoiding_power
#print axioms Collatz.Buchi.R3.Root.paper_chains_self_avoiding_power

#check @Collatz.Buchi.R3.Root.paper_chains_self_avoiding_power_example
#print axioms Collatz.Buchi.R3.Root.paper_chains_self_avoiding_power_example

#check @Collatz.Buchi.R3.Root.paper_chains_transversal_chains_self_avoiding
#print axioms Collatz.Buchi.R3.Root.paper_chains_transversal_chains_self_avoiding

#check @Collatz.Buchi.R3.Root.paper_chains_transversal_chains_multiplicative
#print axioms Collatz.Buchi.R3.Root.paper_chains_transversal_chains_multiplicative

#check @Collatz.Buchi.R3.Root.paper_chains_short_transitions
#print axioms Collatz.Buchi.R3.Root.paper_chains_short_transitions

#check @Collatz.Buchi.R3.Root.paper_chains_added_cells
#print axioms Collatz.Buchi.R3.Root.paper_chains_added_cells

#check @Collatz.Buchi.R3.Root.paper_chains_added_cells_self_avoiding
#print axioms Collatz.Buchi.R3.Root.paper_chains_added_cells_self_avoiding

#check @Collatz.Buchi.R3.Root.paper_cstar_tail_rate
#print axioms Collatz.Buchi.R3.Root.paper_cstar_tail_rate

#check @Collatz.Buchi.R3.Root.paper_cstar_tail_rate_inf
#print axioms Collatz.Buchi.R3.Root.paper_cstar_tail_rate_inf

#check @Collatz.Buchi.R3.Root.paper_cstar_tail_rate_exponent
#print axioms Collatz.Buchi.R3.Root.paper_cstar_tail_rate_exponent

#check @Collatz.Buchi.R3.Root.paper_cstar_lexmax_upper_bound_half
#print axioms Collatz.Buchi.R3.Root.paper_cstar_lexmax_upper_bound_half

#check @Collatz.Buchi.R3.Root.paper_cstar_exponent_above_twentieth
#print axioms Collatz.Buchi.R3.Root.paper_cstar_exponent_above_twentieth

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_order
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_order

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_machine
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_machine

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_in_class
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_in_class

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_height_bound
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_height_bound

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_state_bound
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_state_bound

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_failure_set
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_failure_set

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_chernoff
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_chernoff

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_shifted_rate
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_shifted_rate

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_exponent_each_delta
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_exponent_each_delta

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_exponent
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_exponent

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_upper_bound
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_upper_bound

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_start_index
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_start_index

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_upper_bound_explicit
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_upper_bound_explicit

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_affine
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_affine

#check @Collatz.Buchi.R3.Root.paper_cstar_affine_cstar_bounds_sr
#print axioms Collatz.Buchi.R3.Root.paper_cstar_affine_cstar_bounds_sr

#check @Collatz.Buchi.R3.Root.paper_cstar_exponent_number
#print axioms Collatz.Buchi.R3.Root.paper_cstar_exponent_number

#check @Collatz.Buchi.R3.Root.paper_cstar_lambda_zero_number
#print axioms Collatz.Buchi.R3.Root.paper_cstar_lambda_zero_number

#check @Collatz.Buchi.R3.Root.paper_cstar_sr_constant_number
#print axioms Collatz.Buchi.R3.Root.paper_cstar_sr_constant_number

#check @Collatz.Buchi.R3.Root.paper_seg_up_transitivity_used_once
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_transitivity_used_once

#check @Collatz.Buchi.R3.Root.paper_seg_up_full_contains_up
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_full_contains_up

#check @Collatz.Buchi.R3.Root.paper_seg_up_reading_one
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_reading_one

#check @Collatz.Buchi.R3.Root.paper_seg_up_reading_zero
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_reading_zero

#check @Collatz.Buchi.R3.Root.paper_seg_up_no_low_descent_iff_collatz
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_no_low_descent_iff_collatz

#check @Collatz.Buchi.R3.Root.paper_seg_up_low_segment_up_exceptions
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_low_segment_up_exceptions

#check @Collatz.Buchi.R3.Root.paper_seg_up_low_segment_up
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_low_segment_up

#check @Collatz.Buchi.R3.Root.paper_seg_up_low_segment_up_density
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_low_segment_up_density

#check @Collatz.Buchi.R3.Root.paper_seg_up_implies_density
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_implies_density

#check @Collatz.Buchi.R3.Root.paper_seg_up_implies_theorem_a
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_implies_theorem_a

#check @Collatz.Buchi.R3.Root.paper_seg_up_core_low
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_core_low

#check @Collatz.Buchi.R3.Root.paper_seg_up_top_segment_up_exceptions
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_top_segment_up_exceptions

#check @Collatz.Buchi.R3.Root.paper_seg_up_top_segment_up
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_top_segment_up

#check @Collatz.Buchi.R3.Root.paper_seg_up_top_segment_up_density
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_top_segment_up_density

#check @Collatz.Buchi.R3.Root.paper_seg_up_implies_top_stepwise
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_implies_top_stepwise

#check @Collatz.Buchi.R3.Root.paper_seg_up_implies_top_density
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_implies_top_density

#check @Collatz.Buchi.R3.Root.paper_seg_up_core_top
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_core_top

#check @Collatz.Buchi.R3.Root.paper_seg_up_low_segment_up_frozen
#print axioms Collatz.Buchi.R3.Root.paper_seg_up_low_segment_up_frozen

#check @Collatz.Buchi.R3.Root.paper_multiset_finite_states_proposition
#print axioms Collatz.Buchi.R3.Root.paper_multiset_finite_states_proposition

#check @Collatz.Buchi.R3.Root.paper_multiset_residue_order_lemma
#print axioms Collatz.Buchi.R3.Root.paper_multiset_residue_order_lemma

#check @Collatz.Buchi.R3.Root.paper_multiset_stage_proposition
#print axioms Collatz.Buchi.R3.Root.paper_multiset_stage_proposition

#check @Collatz.Buchi.R3.Root.paper_multiset_stage_layers
#print axioms Collatz.Buchi.R3.Root.paper_multiset_stage_layers

#check @Collatz.Buchi.R3.Root.paper_multiset_decomposition_row
#print axioms Collatz.Buchi.R3.Root.paper_multiset_decomposition_row

#check @Collatz.Buchi.R3.Root.paper_multiset_decomposition
#print axioms Collatz.Buchi.R3.Root.paper_multiset_decomposition

#check @Collatz.Buchi.R3.Root.paper_multiset_terminal_weight_lemma
#print axioms Collatz.Buchi.R3.Root.paper_multiset_terminal_weight_lemma

#check @Collatz.Buchi.R3.Root.paper_multiset_finite_state_theorem_close
#print axioms Collatz.Buchi.R3.Root.paper_multiset_finite_state_theorem_close

#check @Collatz.Buchi.R3.Root.paper_multiset_finite_state_row_core
#print axioms Collatz.Buchi.R3.Root.paper_multiset_finite_state_row_core

#check @Collatz.Buchi.R3.Root.paper_multiset_finite_state_theorem_counts
#print axioms Collatz.Buchi.R3.Root.paper_multiset_finite_state_theorem_counts

#check @Collatz.Buchi.R3.Root.paper_multiset_finite_state_theorem_stage_shape
#print axioms Collatz.Buchi.R3.Root.paper_multiset_finite_state_theorem_stage_shape

#check @Collatz.Buchi.R3.Root.paper_multiset_finite_state_theorem_split
#print axioms Collatz.Buchi.R3.Root.paper_multiset_finite_state_theorem_split

#check @Collatz.Buchi.R3.Root.paper_reader_rational_reader
#print axioms Collatz.Buchi.R3.Root.paper_reader_rational_reader

#check @Collatz.Buchi.R3.Root.paper_reader_rational_reader_empty_word
#print axioms Collatz.Buchi.R3.Root.paper_reader_rational_reader_empty_word

#check @Collatz.Buchi.R3.Root.paper_reader_rational_reader_wide
#print axioms Collatz.Buchi.R3.Root.paper_reader_rational_reader_wide

#check @Collatz.Buchi.R3.Root.paper_reader_rational_reader_core
#print axioms Collatz.Buchi.R3.Root.paper_reader_rational_reader_core

#check @Collatz.Buchi.R3.Root.paper_reader_rational_reader_msb
#print axioms Collatz.Buchi.R3.Root.paper_reader_rational_reader_msb

#check @Collatz.Buchi.R3.Root.paper_reader_rational_reader_usual_direction_false
#print axioms Collatz.Buchi.R3.Root.paper_reader_rational_reader_usual_direction_false

#check @Collatz.Buchi.R3.Root.paper_reader_orbit_reduction
#print axioms Collatz.Buchi.R3.Root.paper_reader_orbit_reduction

#check @Collatz.Buchi.R3.Root.paper_reader_orbit_reduction_delta
#print axioms Collatz.Buchi.R3.Root.paper_reader_orbit_reduction_delta

#check @Collatz.Buchi.R3.Root.paper_reader_orbit_shape
#print axioms Collatz.Buchi.R3.Root.paper_reader_orbit_shape

#check @Collatz.Buchi.R3.Root.paper_reader_orbit_family
#print axioms Collatz.Buchi.R3.Root.paper_reader_orbit_family

#check @Collatz.Buchi.R3.Root.paper_reader_orbit_family_certificates
#print axioms Collatz.Buchi.R3.Root.paper_reader_orbit_family_certificates

#check @Collatz.Buchi.R3.Root.paper_reader_orbit_family_reader
#print axioms Collatz.Buchi.R3.Root.paper_reader_orbit_family_reader

#check @Collatz.Buchi.R3.Root.paper_reader_orbit_single_state_base_three
#print axioms Collatz.Buchi.R3.Root.paper_reader_orbit_single_state_base_three

#check @Collatz.Buchi.R3.Root.paper_reader_orbit_single_state_base_six
#print axioms Collatz.Buchi.R3.Root.paper_reader_orbit_single_state_base_six

#check @Collatz.Buchi.R3.Root.paper_typical_typical_unique_sink
#print axioms Collatz.Buchi.R3.Root.paper_typical_typical_unique_sink

#check @Collatz.Buchi.R3.Root.paper_typical_typical_unique_sink_mean
#print axioms Collatz.Buchi.R3.Root.paper_typical_typical_unique_sink_mean

#check @Collatz.Buchi.R3.Root.paper_typical_typical_no_inf_sink
#print axioms Collatz.Buchi.R3.Root.paper_typical_typical_no_inf_sink

#check @Collatz.Buchi.R3.Root.paper_typical_typical_unique_sink_model
#print axioms Collatz.Buchi.R3.Root.paper_typical_typical_unique_sink_model

#check @Collatz.Buchi.R3.Root.paper_typical_typical_no_inf_sink_model
#print axioms Collatz.Buchi.R3.Root.paper_typical_typical_no_inf_sink_model

#check @Collatz.Buchi.R3.Root.paper_typical_residues_realized
#print axioms Collatz.Buchi.R3.Root.paper_typical_residues_realized

#check @Collatz.Buchi.R3.Root.paper_typical_residues_determine_graph
#print axioms Collatz.Buchi.R3.Root.paper_typical_residues_determine_graph

#check @Collatz.Buchi.R3.Root.paper_typical_pair_lemma
#print axioms Collatz.Buchi.R3.Root.paper_typical_pair_lemma

#check @Collatz.Buchi.R3.Root.paper_typical_closed_set_lemma
#print axioms Collatz.Buchi.R3.Root.paper_typical_closed_set_lemma

#check @Collatz.Buchi.R3.Root.paper_typical_sink_probability
#print axioms Collatz.Buchi.R3.Root.paper_typical_sink_probability

#check @Collatz.Buchi.R3.Root.paper_typical_single_sink_lemma
#print axioms Collatz.Buchi.R3.Root.paper_typical_single_sink_lemma

#check @Collatz.Buchi.R3.Root.paper_typical_single_sink_corollary
#print axioms Collatz.Buchi.R3.Root.paper_typical_single_sink_corollary

#check @Collatz.Buchi.R3.Root.paper_typical_binomial_tail_bound
#print axioms Collatz.Buchi.R3.Root.paper_typical_binomial_tail_bound

#check @Collatz.Buchi.R3.Root.paper_o_class_o_class_definition
#print axioms Collatz.Buchi.R3.Root.paper_o_class_o_class_definition

#check @Collatz.Buchi.R3.Root.paper_o_class_procedure_halts_iff_outside_o
#print axioms Collatz.Buchi.R3.Root.paper_o_class_procedure_halts_iff_outside_o

#check @Collatz.Buchi.R3.Root.paper_o_class_entropy_class_outside_o
#print axioms Collatz.Buchi.R3.Root.paper_o_class_entropy_class_outside_o

#check @Collatz.Buchi.R3.Root.paper_o_class_entropy_class_finite_check
#print axioms Collatz.Buchi.R3.Root.paper_o_class_entropy_class_finite_check

#check @Collatz.Buchi.R3.Root.paper_o_class_entropy_class_union
#print axioms Collatz.Buchi.R3.Root.paper_o_class_entropy_class_union

#check @Collatz.Buchi.R3.Root.paper_o_class_entropy_class_examples
#print axioms Collatz.Buchi.R3.Root.paper_o_class_entropy_class_examples

#check @Collatz.Buchi.R3.Root.paper_o_class_entropy_class_not_o
#print axioms Collatz.Buchi.R3.Root.paper_o_class_entropy_class_not_o

#check @Collatz.Buchi.R3.Root.paper_o_class_low_height_density_unconditional
#print axioms Collatz.Buchi.R3.Root.paper_o_class_low_height_density_unconditional

#check @Collatz.Buchi.R3.Root.paper_o_class_max_measure_exists
#print axioms Collatz.Buchi.R3.Root.paper_o_class_max_measure_exists

#check @Collatz.Buchi.R3.Root.paper_o_class_max_measure_valuation_zero
#print axioms Collatz.Buchi.R3.Root.paper_o_class_max_measure_valuation_zero

#check @Collatz.Buchi.R3.Root.paper_o_class_max_measure_classes
#print axioms Collatz.Buchi.R3.Root.paper_o_class_max_measure_classes

#check @Collatz.Buchi.R3.Root.paper_o_class_max_measure_low_height
#print axioms Collatz.Buchi.R3.Root.paper_o_class_max_measure_low_height

#check @Collatz.Buchi.R3.Root.paper_o_class_max_measure_low_height_ae
#print axioms Collatz.Buchi.R3.Root.paper_o_class_max_measure_low_height_ae

#check @Collatz.Buchi.R3.Root.paper_o_class_low_height_time_density
#print axioms Collatz.Buchi.R3.Root.paper_o_class_low_height_time_density

#check @Collatz.Buchi.R3.Root.paper_o_class_automatic_class_not_o
#print axioms Collatz.Buchi.R3.Root.paper_o_class_automatic_class_not_o

#check @Collatz.Buchi.R3.Root.paper_o_class_low_height_density
#print axioms Collatz.Buchi.R3.Root.paper_o_class_low_height_density

#check @Collatz.Buchi.R3.Root.paper_height_height_two_iff
#print axioms Collatz.Buchi.R3.Root.paper_height_height_two_iff

#check @Collatz.Buchi.R3.Root.paper_height_exponent_two_iff
#print axioms Collatz.Buchi.R3.Root.paper_height_exponent_two_iff

#check @Collatz.Buchi.R3.Root.paper_height_height_two_iff_exponent
#print axioms Collatz.Buchi.R3.Root.paper_height_height_two_iff_exponent

#check @Collatz.Buchi.R3.Root.paper_height_level_structure
#print axioms Collatz.Buchi.R3.Root.paper_height_level_structure

#check @Collatz.Buchi.R3.Root.paper_height_level_structure_numbers
#print axioms Collatz.Buchi.R3.Root.paper_height_level_structure_numbers

#check @Collatz.Buchi.R3.Root.paper_height_level_structure_paper_conditions_false
#print axioms Collatz.Buchi.R3.Root.paper_height_level_structure_paper_conditions_false

#check @Collatz.Buchi.R3.Root.paper_height_band_proposition
#print axioms Collatz.Buchi.R3.Root.paper_height_band_proposition

#check @Collatz.Buchi.R3.Root.paper_height_minimal_height
#print axioms Collatz.Buchi.R3.Root.paper_height_minimal_height

#check @Collatz.Buchi.R3.Root.paper_height_minimal_height_exponent_three
#print axioms Collatz.Buchi.R3.Root.paper_height_minimal_height_exponent_three

#check @Collatz.Buchi.R3.Root.paper_height_trial_map_height
#print axioms Collatz.Buchi.R3.Root.paper_height_trial_map_height

#check @Collatz.Buchi.R3.Root.paper_height_transitivity_needed_row
#print axioms Collatz.Buchi.R3.Root.paper_height_transitivity_needed_row

#check @Collatz.Buchi.R3.Root.paper_height_transitivity_needed
#print axioms Collatz.Buchi.R3.Root.paper_height_transitivity_needed

#check @Collatz.Buchi.R3.Root.paper_frequency_frequency_hull
#print axioms Collatz.Buchi.R3.Root.paper_frequency_frequency_hull

#check @Collatz.Buchi.R3.Root.paper_frequency_growth_rate_periodic_words
#print axioms Collatz.Buchi.R3.Root.paper_frequency_growth_rate_periodic_words

#check @Collatz.Buchi.R3.Root.paper_frequency_o_class_reformulation
#print axioms Collatz.Buchi.R3.Root.paper_frequency_o_class_reformulation

#check @Collatz.Buchi.R3.Root.paper_frequency_power_lemma
#print axioms Collatz.Buchi.R3.Root.paper_frequency_power_lemma

#check @Collatz.Buchi.R3.Root.paper_frequency_positive_integer_lemma
#print axioms Collatz.Buchi.R3.Root.paper_frequency_positive_integer_lemma

#check @Collatz.Buchi.R3.Root.paper_frequency_max_frequency_point
#print axioms Collatz.Buchi.R3.Root.paper_frequency_max_frequency_point

#check @Collatz.Buchi.R3.Root.paper_frequency_max_point_balanced
#print axioms Collatz.Buchi.R3.Root.paper_frequency_max_point_balanced

#check @Collatz.Buchi.R3.Root.paper_frequency_rational_vertices_outside_o
#print axioms Collatz.Buchi.R3.Root.paper_frequency_rational_vertices_outside_o

#check @Collatz.Buchi.R3.Root.paper_frequency_algebraic_vertices_outside_o
#print axioms Collatz.Buchi.R3.Root.paper_frequency_algebraic_vertices_outside_o

#check @Collatz.Buchi.R3.Root.paper_frequency_semilinear_outside_o
#print axioms Collatz.Buchi.R3.Root.paper_frequency_semilinear_outside_o

#check @Collatz.Buchi.R3.Root.paper_frequency_context_free_outside_o_conditional
#print axioms Collatz.Buchi.R3.Root.paper_frequency_context_free_outside_o_conditional

#check @Collatz.Buchi.R3.Root.paper_frequency_unit_denominators_outside_o
#print axioms Collatz.Buchi.R3.Root.paper_frequency_unit_denominators_outside_o

#check @Collatz.Buchi.R3.Root.paper_frequency_baker_primes_from_baker
#print axioms Collatz.Buchi.R3.Root.paper_frequency_baker_primes_from_baker

#check @Collatz.Buchi.R3.Root.paper_frequency_parikh_hull_from_parikh
#print axioms Collatz.Buchi.R3.Root.paper_frequency_parikh_hull_from_parikh

#check @Collatz.Buchi.R3.Root.paper_frequency_parikh_hull_from_pumping
#print axioms Collatz.Buchi.R3.Root.paper_frequency_parikh_hull_from_pumping

#check @Collatz.Buchi.R3.Root.paper_frequency_algebraic_vertices_outside_o_baker
#print axioms Collatz.Buchi.R3.Root.paper_frequency_algebraic_vertices_outside_o_baker

#check @Collatz.Buchi.R3.Root.paper_frequency_context_free_outside_o_parikh
#print axioms Collatz.Buchi.R3.Root.paper_frequency_context_free_outside_o_parikh

#check @Collatz.Buchi.R3.Root.paper_frequency_max_point_valuation_zero
#print axioms Collatz.Buchi.R3.Root.paper_frequency_max_point_valuation_zero

#check @Collatz.Buchi.R3.Root.paper_frequency_max_point_log_balance
#print axioms Collatz.Buchi.R3.Root.paper_frequency_max_point_log_balance

#check @Collatz.Buchi.R3.Root.paper_frequency_max_point_log_balance_baker
#print axioms Collatz.Buchi.R3.Root.paper_frequency_max_point_log_balance_baker

#check @Collatz.Buchi.R3.Root.paper_frequency_unit_multipliers_outside_o
#print axioms Collatz.Buchi.R3.Root.paper_frequency_unit_multipliers_outside_o

#check @Collatz.Buchi.R3.Root.paper_frequency_small_subclass_finite_check
#print axioms Collatz.Buchi.R3.Root.paper_frequency_small_subclass_finite_check

#check @Collatz.Buchi.R3.Root.paper_frequency_measure_combinatorial_bridge
#print axioms Collatz.Buchi.R3.Root.paper_frequency_measure_combinatorial_bridge

#check @Collatz.Buchi.R3.Root.paper_frequency_frequency_hull_measure
#print axioms Collatz.Buchi.R3.Root.paper_frequency_frequency_hull_measure

#check @Collatz.Buchi.R3.Root.paper_frequency_semilinear_outside_o_measure
#print axioms Collatz.Buchi.R3.Root.paper_frequency_semilinear_outside_o_measure

#check @Collatz.Buchi.R3.Root.paper_frequency_rational_vertices_outside_o_measure
#print axioms Collatz.Buchi.R3.Root.paper_frequency_rational_vertices_outside_o_measure

#check @Collatz.Buchi.R3.Root.paper_frequency_algebraic_vertices_outside_o_measure
#print axioms Collatz.Buchi.R3.Root.paper_frequency_algebraic_vertices_outside_o_measure

#check @Collatz.Buchi.R3.Root.paper_frequency_max_measure_balanced
#print axioms Collatz.Buchi.R3.Root.paper_frequency_max_measure_balanced

#check @Collatz.Buchi.R3.Root.paper_frequency_max_measure_log_balance
#print axioms Collatz.Buchi.R3.Root.paper_frequency_max_measure_log_balance

#check @Collatz.Buchi.R3.Root.paper_frequency_max_measure_log_balance_baker
#print axioms Collatz.Buchi.R3.Root.paper_frequency_max_measure_log_balance_baker

#check @Collatz.Buchi.R3.Root.paper_frequency_max_measure_valuation_zero_measure
#print axioms Collatz.Buchi.R3.Root.paper_frequency_max_measure_valuation_zero_measure

#check @Collatz.Buchi.R3.Root.paper_frequency_max_measure_integral
#print axioms Collatz.Buchi.R3.Root.paper_frequency_max_measure_integral

#check @Collatz.Buchi.R3.Root.paper_frequency_algebraic_vertices_outside_o_measure_baker
#print axioms Collatz.Buchi.R3.Root.paper_frequency_algebraic_vertices_outside_o_measure_baker

#check @Collatz.Buchi.R3.Root.paper_frequency_max_measure_log_balance_baker_original
#print axioms Collatz.Buchi.R3.Root.paper_frequency_max_measure_log_balance_baker_original

#check @Collatz.Buchi.R3.Root.paper_frequency_max_point_log_balance_baker_original
#print axioms Collatz.Buchi.R3.Root.paper_frequency_max_point_log_balance_baker_original

#check @Collatz.Buchi.R3.Root.paper_full_set_rt_first_return
#print axioms Collatz.Buchi.R3.Root.paper_full_set_rt_first_return

#check @Collatz.Buchi.R3.Root.paper_full_set_rk_first_return
#print axioms Collatz.Buchi.R3.Root.paper_full_set_rk_first_return

#check @Collatz.Buchi.R3.Root.paper_full_set_first_return_order_iff_collatz
#print axioms Collatz.Buchi.R3.Root.paper_full_set_first_return_order_iff_collatz

#check @Collatz.Buchi.R3.Root.paper_full_set_first_return_barrier
#print axioms Collatz.Buchi.R3.Root.paper_full_set_first_return_barrier

#check @Collatz.Buchi.R3.Root.paper_full_set_first_return_barrier_window
#print axioms Collatz.Buchi.R3.Root.paper_full_set_first_return_barrier_window

#check @Collatz.Buchi.R3.Root.paper_frequency_pumping_lemma_grammar
#print axioms Collatz.Buchi.R3.Root.paper_frequency_pumping_lemma_grammar

#check @Collatz.Buchi.R3.Root.paper_frequency_pumping_lemma_language
#print axioms Collatz.Buchi.R3.Root.paper_frequency_pumping_lemma_language

#check @Collatz.Buchi.R3.Root.paper_frequency_parikh_hull
#print axioms Collatz.Buchi.R3.Root.paper_frequency_parikh_hull

#check @Collatz.Buchi.R3.Root.paper_frequency_context_free_outside_o
#print axioms Collatz.Buchi.R3.Root.paper_frequency_context_free_outside_o

#check @Collatz.Buchi.R3.Root.paper_frequency_context_free_outside_o_from_uncond
#print axioms Collatz.Buchi.R3.Root.paper_frequency_context_free_outside_o_from_uncond

#check @Collatz.Buchi.R3.Root.paper_long_wait_failure_every_length_even_base
#print axioms Collatz.Buchi.R3.Root.paper_long_wait_failure_every_length_even_base

#check @Collatz.Buchi.R3.Root.paper_long_wait_failure_every_length_zero_pad
#print axioms Collatz.Buchi.R3.Root.paper_long_wait_failure_every_length_zero_pad

#check @Collatz.Buchi.R3.Root.paper_long_wait_failure_top_wait
#print axioms Collatz.Buchi.R3.Root.paper_long_wait_failure_top_wait

#check @Collatz.Buchi.R3.Root.paper_long_wait_failure_top_wait_frozen
#print axioms Collatz.Buchi.R3.Root.paper_long_wait_failure_top_wait_frozen

#check @Collatz.Buchi.R3.Root.paper_long_wait_failure_polynomial_wait
#print axioms Collatz.Buchi.R3.Root.paper_long_wait_failure_polynomial_wait

#check @Collatz.Buchi.R3.Root.paper_long_wait_failure_long_wait
#print axioms Collatz.Buchi.R3.Root.paper_long_wait_failure_long_wait

#check @Collatz.Buchi.R3.Root.paper_long_wait_failure_long_wait_prime
#print axioms Collatz.Buchi.R3.Root.paper_long_wait_failure_long_wait_prime

#check @Collatz.Buchi.R3.Root.paper_long_wait_failure_square_wait
#print axioms Collatz.Buchi.R3.Root.paper_long_wait_failure_square_wait

#check @Collatz.Buchi.R3.Root.paper_long_wait_failure_polynomial_wait_zero_pad
#print axioms Collatz.Buchi.R3.Root.paper_long_wait_failure_polynomial_wait_zero_pad

#check @Collatz.Buchi.R3.Root.paper_long_wait_failure_long_wait_zero_pad
#print axioms Collatz.Buchi.R3.Root.paper_long_wait_failure_long_wait_zero_pad

#check @Collatz.Buchi.R3.Root.paper_long_wait_failure_long_wait_prime_zero_pad
#print axioms Collatz.Buchi.R3.Root.paper_long_wait_failure_long_wait_prime_zero_pad

#check @Collatz.Buchi.R3.Root.paper_top_low_not_in_top
#print axioms Collatz.Buchi.R3.Root.paper_top_low_not_in_top

#check @Collatz.Buchi.R3.Root.paper_top_top_not_in_low
#print axioms Collatz.Buchi.R3.Root.paper_top_top_not_in_low

#check @Collatz.Buchi.R3.Root.paper_top_low_not_in_top_example
#print axioms Collatz.Buchi.R3.Root.paper_top_low_not_in_top_example

#check @Collatz.Buchi.R3.Root.paper_top_top_not_in_low_example
#print axioms Collatz.Buchi.R3.Root.paper_top_top_not_in_low_example

#check @Collatz.Buchi.R3.Root.paper_band_low_band_failure
#print axioms Collatz.Buchi.R3.Root.paper_band_low_band_failure

#check @Collatz.Buchi.R3.Root.paper_band_low_band_failure_zero_pad
#print axioms Collatz.Buchi.R3.Root.paper_band_low_band_failure_zero_pad

#check @Collatz.Buchi.R3.Root.paper_band_low_band_failure_frozen
#print axioms Collatz.Buchi.R3.Root.paper_band_low_band_failure_frozen

#check @Collatz.Buchi.R3.Root.paper_band_low_band_wait
#print axioms Collatz.Buchi.R3.Root.paper_band_low_band_wait

#check @Collatz.Buchi.R3.Root.paper_band_low_band_wait_zero_pad
#print axioms Collatz.Buchi.R3.Root.paper_band_low_band_wait_zero_pad

#check @Collatz.Buchi.R3.Root.paper_band_low_band_wait_frozen
#print axioms Collatz.Buchi.R3.Root.paper_band_low_band_wait_frozen

#check @Collatz.Buchi.R3.Root.paper_band_low_band_log_wait
#print axioms Collatz.Buchi.R3.Root.paper_band_low_band_log_wait

#check @Collatz.Buchi.R3.Root.paper_band_low_band_loglog_wait
#print axioms Collatz.Buchi.R3.Root.paper_band_low_band_loglog_wait

#check @Collatz.Buchi.R3.Root.paper_band_top_band_failure
#print axioms Collatz.Buchi.R3.Root.paper_band_top_band_failure

#check @Collatz.Buchi.R3.Root.paper_band_top_band_failure_frozen
#print axioms Collatz.Buchi.R3.Root.paper_band_top_band_failure_frozen

#check @Collatz.Buchi.R3.Root.paper_band_top_band_wait
#print axioms Collatz.Buchi.R3.Root.paper_band_top_band_wait

#check @Collatz.Buchi.R3.Root.paper_band_top_band_wait_frozen
#print axioms Collatz.Buchi.R3.Root.paper_band_top_band_wait_frozen

#check @Collatz.Buchi.R3.Root.paper_band_top_band_log_wait
#print axioms Collatz.Buchi.R3.Root.paper_band_top_band_log_wait

#check @Collatz.Buchi.R3.Root.paper_band_top_band_loglog_wait
#print axioms Collatz.Buchi.R3.Root.paper_band_top_band_loglog_wait

#check @Collatz.Buchi.R3.Root.paper_sharp_sharp_maps_state_bounds
#print axioms Collatz.Buchi.R3.Root.paper_sharp_sharp_maps_state_bounds

#check @Collatz.Buchi.R3.Root.paper_sharp_sharp_maps_state_bounds_qstar
#print axioms Collatz.Buchi.R3.Root.paper_sharp_sharp_maps_state_bounds_qstar

#check @Collatz.Buchi.R3.Root.paper_dwf_program_pb_halts
#print axioms Collatz.Buchi.R3.Root.paper_dwf_program_pb_halts

#check @Collatz.Buchi.R3.Root.paper_dwf_program_pb_zero_loops
#print axioms Collatz.Buchi.R3.Root.paper_dwf_program_pb_zero_loops

#check @Collatz.Buchi.R3.Root.paper_dwf_program_pb_sample_step
#print axioms Collatz.Buchi.R3.Root.paper_dwf_program_pb_sample_step

#check @Collatz.Buchi.R3.Root.paper_dwf_program_pb_no_automatic_ti
#print axioms Collatz.Buchi.R3.Root.paper_dwf_program_pb_no_automatic_ti

#check @Collatz.Buchi.R3.Root.paper_dwf_program_pb_no_automatic_ti_each
#print axioms Collatz.Buchi.R3.Root.paper_dwf_program_pb_no_automatic_ti_each

#check @Collatz.Buchi.R3.Root.paper_dwf_halting_program_without_automatic_ti
#print axioms Collatz.Buchi.R3.Root.paper_dwf_halting_program_without_automatic_ti

#check @Collatz.Buchi.R3.Root.paper_psi_top_density_example_psi
#print axioms Collatz.Buchi.R3.Root.paper_psi_top_density_example_psi

#check @Collatz.Buchi.R3.Root.paper_psi_top_density_example_psi_paper
#print axioms Collatz.Buchi.R3.Root.paper_psi_top_density_example_psi_paper

#check @Collatz.Buchi.R3.Root.paper_psi_top_density_upper_bound_false
#print axioms Collatz.Buchi.R3.Root.paper_psi_top_density_upper_bound_false

#check @Collatz.Buchi.R3.Root.paper_psi_top_density_upper_bound_one_sixth_false
#print axioms Collatz.Buchi.R3.Root.paper_psi_top_density_upper_bound_one_sixth_false

#check @Collatz.Buchi.R3.Root.paper_psi_top_density_zero_bound_bridge
#print axioms Collatz.Buchi.R3.Root.paper_psi_top_density_zero_bound_bridge

#check @Collatz.Buchi.R3.Root.paper_psi_upper_density_zero_bound_bridge
#print axioms Collatz.Buchi.R3.Root.paper_psi_upper_density_zero_bound_bridge

/-! ## Controls and the auxiliary declaration outside the root module -/

#check @Collatz.Buchi.R3.Half.Claims.wins1_count
#print axioms Collatz.Buchi.R3.Half.Claims.wins1_count

#check @Collatz.Buchi.R3.Half.Claims.wd_half_length
#print axioms Collatz.Buchi.R3.Half.Claims.wd_half_length

#check @Collatz.Buchi.R3.Half.Claims.not_claimA_half
#print axioms Collatz.Buchi.R3.Half.Claims.not_claimA_half

#check @Collatz.Buchi.R3.Half.Claims.bits_mersenne
#print axioms Collatz.Buchi.R3.Half.Claims.bits_mersenne

#check @Collatz.Buchi.R3.Half.Claims.wins_rep_count
#print axioms Collatz.Buchi.R3.Half.Claims.wins_rep_count

#check @Collatz.Buchi.R3.Half.Claims.mu_mersenne
#print axioms Collatz.Buchi.R3.Half.Claims.mu_mersenne

#check @Collatz.Buchi.R3.Half.Claims.iter_half
#print axioms Collatz.Buchi.R3.Half.Claims.iter_half

#check @Collatz.Buchi.R3.Half.Claims.claimB_half
#print axioms Collatz.Buchi.R3.Half.Claims.claimB_half

#check @Collatz.Buchi.R3.Half.Claims.wins1_snoc_false
#print axioms Collatz.Buchi.R3.Half.Claims.wins1_snoc_false

#check @Collatz.Buchi.R3.Half.Claims.wins1_count_true
#print axioms Collatz.Buchi.R3.Half.Claims.wins1_count_true

#check @Collatz.Buchi.R3.Half.Claims.true_mem_bits
#print axioms Collatz.Buchi.R3.Half.Claims.true_mem_bits

#check @Collatz.Buchi.R3.Half.Claims.double_decrease
#print axioms Collatz.Buchi.R3.Half.Claims.double_decrease

#check @Collatz.Buchi.R3.Half.Claims.not_claimB_double
#print axioms Collatz.Buchi.R3.Half.Claims.not_claimB_double

#check @Collatz.Buchi.R3.Half.Claims.not_claimA_I_double
#print axioms Collatz.Buchi.R3.Half.Claims.not_claimA_I_double

#check @Collatz.Buchi.R3.Half.Claims.not_claimA_real_half
#print axioms Collatz.Buchi.R3.Half.Claims.not_claimA_real_half

#check @Collatz.Buchi.R3.Half.Claims.not_claimA_IE_half
#print axioms Collatz.Buchi.R3.Half.Claims.not_claimA_IE_half

#check @Collatz.Buchi.R3.Half.Claims.claimA_I_half
#print axioms Collatz.Buchi.R3.Half.Claims.claimA_I_half

#check @Collatz.Buchi.R3.Half.Claims.claimB_map_T_iff
#print axioms Collatz.Buchi.R3.Half.Claims.claimB_map_T_iff

#check @Collatz.Buchi.R3.Half.Claims.claimA_map_T_iff
#print axioms Collatz.Buchi.R3.Half.Claims.claimA_map_T_iff

#check @Collatz.Buchi.R3.Half.Claims.claimA_I_half_all
#print axioms Collatz.Buchi.R3.Half.Claims.claimA_I_half_all

#check @Collatz.Buchi.R3.Half.Fails.half_lt
#print axioms Collatz.Buchi.R3.Half.Fails.half_lt

#check @Collatz.Buchi.R3.Half.Fails.not_cor38a_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_cor38a_half

#check @Collatz.Buchi.R3.Half.Fails.not_classHD_all_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_classHD_all_half

#check @Collatz.Buchi.R3.Half.Fails.not_thm1All_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_thm1All_half

#check @Collatz.Buchi.R3.Half.Fails.not_q4evenAll_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_q4evenAll_half

#check @Collatz.Buchi.R3.Half.Fails.not_evenHD_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_evenHD_half

#check @Collatz.Buchi.R3.Half.Fails.not_F5_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_F5_half

#check @Collatz.Buchi.R3.Half.Fails.not_rem46_plain_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_rem46_plain_half

#check @Collatz.Buchi.R3.Half.Fails.not_rem46_C_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_rem46_C_half

#check @Collatz.Buchi.R3.Half.Fails.not_densS_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_densS_half

#check @Collatz.Buchi.R3.Half.Fails.not_densS_wait_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_densS_wait_half

#check @Collatz.Buchi.R3.Half.Fails.not_prop632_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_prop632_half

#check @Collatz.Buchi.R3.Half.Fails.not_q4evenTop_paper_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_q4evenTop_paper_half

#check @Collatz.Buchi.R3.Half.Fails.not_densSUp_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_densSUp_half

#check @Collatz.Buchi.R3.Half.Fails.EPrecF_half_lt
#print axioms Collatz.Buchi.R3.Half.Fails.EPrecF_half_lt

#check @Collatz.Buchi.R3.Half.Fails.not_LDGe_empty
#print axioms Collatz.Buchi.R3.Half.Fails.not_LDGe_empty

#check @Collatz.Buchi.R3.Half.Fails.not_densS_explicit_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_densS_explicit_half

#check @Collatz.Buchi.R3.Half.Fails.not_densSUp_quant_paper_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_densSUp_quant_paper_half

#check @Collatz.Buchi.R3.Half.Fails.hEnt_pos
#print axioms Collatz.Buchi.R3.Half.Fails.hEnt_pos

#check @Collatz.Buchi.R3.Half.Fails.not_optC_eq_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_optC_eq_half

#check @Collatz.Buchi.R3.Half.Fails.not_lem63_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_lem63_half

#check @Collatz.Buchi.R3.Half.Fails.not_text71_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_text71_half

#check @Collatz.Buchi.R3.Half.Fails.not_rem46_first_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_rem46_first_half

#check @Collatz.Buchi.R3.Half.Fails.not_cor2sharp_all_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_cor2sharp_all_half

#check @Collatz.Buchi.R3.Half.Fails.not_thmA_base_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_thmA_base_half

#check @Collatz.Buchi.R3.Half.Fails.not_cor3k_all_bundle_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_cor3k_all_bundle_half

#check @Collatz.Buchi.R3.Half.Fails.not_cor3k_pow2_bundle_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_cor3k_pow2_bundle_half

#check @Collatz.Buchi.R3.Half.Fails.not_optC_lower_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_optC_lower_half

#check @Collatz.Buchi.R3.Half.Fails.not_noteFracLower_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_noteFracLower_half

#check @Collatz.Buchi.R3.Half.Fails.not_densS_pos_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_densS_pos_half

#check @Collatz.Buchi.R3.Half.Fails.not_densSUp_pos_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_densSUp_pos_half

#check @Collatz.Buchi.R3.Half.Fails.not_densSUp_wait_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_densSUp_wait_half

#check @Collatz.Buchi.R3.Half.Fails.not_densSUp_explicit_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_densSUp_explicit_half

#check @Collatz.Buchi.R3.Half.Fails.not_densS_quant_paper_half
#print axioms Collatz.Buchi.R3.Half.Fails.not_densS_quant_paper_half

#check @Collatz.Buchi.R3.Half.FailsH6Aux.zdAux_zero_arg
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.zdAux_zero_arg

#check @Collatz.Buchi.R3.Half.FailsH6Aux.two_le_greatestFib
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.two_le_greatestFib

#check @Collatz.Buchi.R3.Half.FailsH6Aux.zdAux_spec
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.zdAux_spec

#check @Collatz.Buchi.R3.Half.FailsH6Aux.zlen_zero
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.zlen_zero

#check @Collatz.Buchi.R3.Half.FailsH6Aux.zlen_of_ne
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.zlen_of_ne

#check @Collatz.Buchi.R3.Half.FailsH6Aux.zd_getLast
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.zd_getLast

#check @Collatz.Buchi.R3.Half.FailsH6Aux.zlen_pos
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.zlen_pos

#check @Collatz.Buchi.R3.Half.FailsH6Aux.zlen_eq_zero_iff
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.zlen_eq_zero_iff

#check @Collatz.Buchi.R3.Half.FailsH6Aux.zlen_half_lt
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.zlen_half_lt

#check @Collatz.Buchi.R3.Half.FailsH6Aux.length_padTo
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.length_padTo

#check @Collatz.Buchi.R3.Half.FailsH6Aux.padTo_self'
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.padTo_self'

#check @Collatz.Buchi.R3.Half.FailsH6Aux.getLast?_fst_zip
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.getLast?_fst_zip

#check @Collatz.Buchi.R3.Half.FailsH6Aux.getLast?_snd_zip
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.getLast?_snd_zip

#check @Collatz.Buchi.R3.Half.FailsH6Aux.getLast?_padTo_lt
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.getLast?_padTo_lt

#check @Collatz.Buchi.R3.Half.FailsH6Aux.encPairZ_last
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.encPairZ_last

#check @Collatz.Buchi.R3.Half.FailsH6Aux.lastDFA_accepts
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.lastDFA_accepts

#check @Collatz.Buchi.R3.Half.FailsH6Aux.lenRel_recZ
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.lenRel_recZ

#check @Collatz.Buchi.R3.Half.FailsH6Aux.firstDFA_evalFrom_some
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.firstDFA_evalFrom_some

#check @Collatz.Buchi.R3.Half.FailsH6Aux.firstDFA_accepts
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.firstDFA_accepts

#check @Collatz.Buchi.R3.Half.FailsH6Aux.lenRel_recZMsb
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.lenRel_recZMsb

#check @Collatz.Buchi.R3.Half.FailsH6Aux.lenRel_trans
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.lenRel_trans

#check @Collatz.Buchi.R3.Half.FailsH6Aux.lenRel_wf
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.lenRel_wf

#check @Collatz.Buchi.R3.Half.FailsH6Aux.za_half_false
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.za_half_false

#check @Collatz.Buchi.R3.Half.FailsH6Aux.za_msb_half_false
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.za_msb_half_false

#check @Collatz.Buchi.R3.Half.FailsH6Aux.za_without_wf_false
#print axioms Collatz.Buchi.R3.Half.FailsH6Aux.za_without_wf_false

#check @Collatz.Buchi.R3.Half.FailsH6.not_za_half
#print axioms Collatz.Buchi.R3.Half.FailsH6.not_za_half

#check @Collatz.Buchi.R3.Half.FailsH6.not_za_msb_half
#print axioms Collatz.Buchi.R3.Half.FailsH6.not_za_msb_half

#check @Collatz.Buchi.R3.Half.Holds.rec_half_iter
#print axioms Collatz.Buchi.R3.Half.Holds.rec_half_iter

#check @Collatz.Buchi.R3.Half.Holds.orderRecLow_half
#print axioms Collatz.Buchi.R3.Half.Holds.orderRecLow_half

#check @Collatz.Buchi.R3.Half.Holds.conj_half
#print axioms Collatz.Buchi.R3.Half.Holds.conj_half

#check @Collatz.Buchi.R3.Half.Holds.wf_of_lt
#print axioms Collatz.Buchi.R3.Half.Holds.wf_of_lt

#check @Collatz.Buchi.R3.Half.Holds.orderWF_half
#print axioms Collatz.Buchi.R3.Half.Holds.orderWF_half

#check @Collatz.Buchi.R3.Half.Holds.gt_two_of_big
#print axioms Collatz.Buchi.R3.Half.Holds.gt_two_of_big

#check @Collatz.Buchi.R3.Half.Holds.rec_RKf_half
#print axioms Collatz.Buchi.R3.Half.Holds.rec_RKf_half

#check @Collatz.Buchi.R3.Half.Holds.rec_RK0f_half
#print axioms Collatz.Buchi.R3.Half.Holds.rec_RK0f_half

#check @Collatz.Buchi.R3.Half.Holds.orderK_half
#print axioms Collatz.Buchi.R3.Half.Holds.orderK_half

#check @Collatz.Buchi.R3.Half.Holds.orderK0_half
#print axioms Collatz.Buchi.R3.Half.Holds.orderK0_half

#check @Collatz.Buchi.R3.Half.Holds.orderExists_half
#print axioms Collatz.Buchi.R3.Half.Holds.orderExists_half

#check @Collatz.Buchi.R3.Half.Holds.orderExistsAll_half
#print axioms Collatz.Buchi.R3.Half.Holds.orderExistsAll_half

#check @Collatz.Buchi.R3.Half.Holds.recTop_of_low
#print axioms Collatz.Buchi.R3.Half.Holds.recTop_of_low

#check @Collatz.Buchi.R3.Half.Holds.RTf_half_iff
#print axioms Collatz.Buchi.R3.Half.Holds.RTf_half_iff

#check @Collatz.Buchi.R3.Half.Holds.R10h_iff
#print axioms Collatz.Buchi.R3.Half.Holds.R10h_iff

#check @Collatz.Buchi.R3.Half.Holds.R01h_iff
#print axioms Collatz.Buchi.R3.Half.Holds.R01h_iff

#check @Collatz.Buchi.R3.Half.Holds.rec_R10h
#print axioms Collatz.Buchi.R3.Half.Holds.rec_R10h

#check @Collatz.Buchi.R3.Half.Holds.rec_R01h
#print axioms Collatz.Buchi.R3.Half.Holds.rec_R01h

#check @Collatz.Buchi.R3.Half.Holds.len_RTf_half
#print axioms Collatz.Buchi.R3.Half.Holds.len_RTf_half

#check @Collatz.Buchi.R3.Half.Holds.orderRecTop_half
#print axioms Collatz.Buchi.R3.Half.Holds.orderRecTop_half

#check @Collatz.Buchi.R3.Half.Holds.lem27b_half
#print axioms Collatz.Buchi.R3.Half.Holds.lem27b_half

#check @Collatz.Buchi.R3.Half.Holds.lem27c_half
#print axioms Collatz.Buchi.R3.Half.Holds.lem27c_half

#check @Collatz.Buchi.R3.Half.Holds.optB_half
#print axioms Collatz.Buchi.R3.Half.Holds.optB_half

#check @Collatz.Buchi.R3.Half.Holds.noteFracUpper_half
#print axioms Collatz.Buchi.R3.Half.Holds.noteFracUpper_half

#check @Collatz.Buchi.R3.Half.Holds.r6bar_of_r6g_half
#print axioms Collatz.Buchi.R3.Half.Holds.r6bar_of_r6g_half

#check @Collatz.Buchi.R3.Half.O5Six.iterate_Hh
#print axioms Collatz.Buchi.R3.Half.O5Six.iterate_Hh

#check @Collatz.Buchi.R3.Half.O5Six.ofDigits_rep5
#print axioms Collatz.Buchi.R3.Half.O5Six.ofDigits_rep5

#check @Collatz.Buchi.R3.Half.O5Six.digits_rep5
#print axioms Collatz.Buchi.R3.Half.O5Six.digits_rep5

#check @Collatz.Buchi.R3.Half.O5Six.out5
#print axioms Collatz.Buchi.R3.Half.O5Six.out5

#check @Collatz.Buchi.R3.Half.O5Six.count5
#print axioms Collatz.Buchi.R3.Half.O5Six.count5

#check @Collatz.Buchi.R3.Half.O5Six.orbitQ1b6H_holds
#print axioms Collatz.Buchi.R3.Half.O5Six.orbitQ1b6H_holds

#check @Collatz.Buchi.R3.Half.O5.orbitQ1b6_half
#print axioms Collatz.Buchi.R3.Half.O5.orbitQ1b6_half

#check @Collatz.Buchi.R3.Half.O5.ofDigits_rep2
#print axioms Collatz.Buchi.R3.Half.O5.ofDigits_rep2

#check @Collatz.Buchi.R3.Half.O5.digits_rep2
#print axioms Collatz.Buchi.R3.Half.O5.digits_rep2

#check @Collatz.Buchi.R3.Half.O5.out2
#print axioms Collatz.Buchi.R3.Half.O5.out2

#check @Collatz.Buchi.R3.Half.O5.count2
#print axioms Collatz.Buchi.R3.Half.O5.count2

#check @Collatz.Buchi.R3.Half.O5.iterate_half
#print axioms Collatz.Buchi.R3.Half.O5.iterate_half

#check @Collatz.Buchi.R3.Half.O5.three_pow_two_pow
#print axioms Collatz.Buchi.R3.Half.O5.three_pow_two_pow

#check @Collatz.Buchi.R3.Half.O5.pow3_mod
#print axioms Collatz.Buchi.R3.Half.O5.pow3_mod

#check @Collatz.Buchi.R3.Half.O5.two19_dvd
#print axioms Collatz.Buchi.R3.Half.O5.two19_dvd

#check @Collatz.Buchi.R3.Half.O5.digits_580
#print axioms Collatz.Buchi.R3.Half.O5.digits_580

#check @Collatz.Buchi.R3.Half.O5.orbitQ1b3_half
#print axioms Collatz.Buchi.R3.Half.O5.orbitQ1b3_half

#check @Collatz.Buchi.R3.Half.PwDicho.pw_for_all
#print axioms Collatz.Buchi.R3.Half.PwDicho.pw_for_all

#check @Collatz.Buchi.R3.Half.PwDicho.pw_half
#print axioms Collatz.Buchi.R3.Half.PwDicho.pw_half

#check @Collatz.Buchi.R3.Half.PwDicho.half_iter_le
#print axioms Collatz.Buchi.R3.Half.PwDicho.half_iter_le

#check @Collatz.Buchi.R3.Half.PwDicho.not_firstLong_half
#print axioms Collatz.Buchi.R3.Half.PwDicho.not_firstLong_half

#check @Collatz.Buchi.R3.Half.PwDicho.dichoA_half
#print axioms Collatz.Buchi.R3.Half.PwDicho.dichoA_half

#check @Collatz.Buchi.R3.Half.PwDicho.isChain_half_len_zero
#print axioms Collatz.Buchi.R3.Half.PwDicho.isChain_half_len_zero

#check @Collatz.Buchi.R3.Extra.mfull_transGen_RT
#print axioms Collatz.Buchi.R3.Extra.mfull_transGen_RT
