import DPS

#print DPS.word
#print DPS.ext
#print DPS.raj
#print DPS.inv
#print DPS.majFrom
#print DPS.v
#print DPS.V
#print DPS.den
#print DPS.C
#print DPS.gamma
#print DPS.fSeries
#print DPS.boundarySeries
#check DPS.ext_max
#check DPS.defect_sum
#check DPS.zero_iff
#check DPS.step_costs
#check DPS.mark_spec
#check DPS.before_maximum
#check DPS.mark_blocks
#check DPS.prefix_marks
#check DPS.clone_bijection
#check DPS.core_bound
#check DPS.prefix_series
#check DPS.P_cert
#check DPS.T_stable
#check DPS.T_star
#check DPS.stable_formula
#check DPS.short_norm
#check DPS.tail_degree
#check DPS.star_one
#check DPS.assemble
#check DPS.exact_denominator
#check DPS.conjecture_5_11
#check DPS.pole_half
#check DPS.pole_one
#check DPS.coeff_after_bound
#check DPS.coeff_eventual
#check DPS.euler_limit
#check DPS.gap_inverse
#check DPS.partition_formula
#check DPS.infinity_unit
#check DPS.example_marks
#check DPS.example_piece
#check DPS.missed_encode
#check DPS.history_exists
#check DPS.history_bounds
#check DPS.record_bound
#check DPS.V_no_U
#check DPS.V00
#check DPS.V10
#check DPS.v10_coeff
#check DPS.only_132
#check DPS.raj_eq_inv_iff
#check DPS.maximum_stats
#check DPS.maximum_exists
#check DPS.maximum_unique
#check DPS.maximum_formula
#check DPS.ascent_recurrence
#check DPS.W_h0
#check DPS.W_h1
#check DPS.W_12
#check DPS.W_13
#check DPS.W_22
#check DPS.P03
#check DPS.P04
#check DPS.V03
#check DPS.V04

-- DPS.Assembly
#print axioms DPS.K.weaken
#print axioms DPS.K.add
#print axioms DPS.K.mul
#print axioms DPS.K.zero
#print axioms DPS.K.sum
#print axioms DPS.paid_cert
#print axioms DPS.main_cert
#print axioms DPS.ranked_step
#print axioms DPS.code_exact

-- DPS.AvoidSeries
#print axioms DPS.nonrecord_maximum
#print axioms DPS.av_zero
#print axioms DPS.coeff_summand
#print axioms DPS.earlier_sum
#print axioms DPS.P_earlier
#print axioms DPS.maximum_formula

-- DPS.Boundary
#print axioms DPS.ways_complete
#print axioms DPS.end_counts
#print axioms DPS.C_recurrence

-- DPS.Checks
#print axioms DPS.missed_encode
#print axioms DPS.step_bounds
#print axioms DPS.history_exists
#print axioms DPS.history_bounds
#print axioms DPS.record_bound
#print axioms DPS.only_132

-- DPS.Code
#print axioms DPS.mem_codes
#print axioms DPS.sum_codes
#print axioms DPS.first_cons
#print axioms DPS.E_le
#print axioms DPS.E_zero
#print axioms DPS.E_mono
#print axioms DPS.E_H
#print axioms DPS.E_cost
#print axioms DPS.balance
#print axioms DPS.rises_cons
#print axioms DPS.last_cons
#print axioms DPS.last_lt

-- DPS.CoreSeries
#print axioms DPS.mem_cores
#print axioms DPS.shrink_core
#print axioms DPS.prefix_series
#print axioms DPS.core_slots
#print axioms DPS.prefix_norm
#print axioms DPS.atQ_X
#print axioms DPS.prefix_one
#print axioms DPS.prefix_half
#print axioms DPS.prefix_cert

-- DPS.Correction
#print axioms DPS.long_fix
#print axioms DPS.fix_coeff
#print axioms DPS.adjusted_coeff
#print axioms DPS.block_sum
#print axioms DPS.assemble

-- DPS.Costs
#print axioms DPS.bump_lt
#print axioms DPS.cut_take
#print axioms DPS.E_push
#print axioms DPS.step_costs

-- DPS.Counting
#print axioms DPS.coeff_enum
#print axioms DPS.budget_zero
#print axioms DPS.budget_step
#print axioms DPS.cut_count
#print axioms DPS.P_eq
#print axioms DPS.P_cert

-- DPS.Cut
#print axioms DPS.carry_zero
#print axioms DPS.carry_pos
#print axioms DPS.sum_carry
#print axioms DPS.telescope
#print axioms DPS.cut_count_all

-- DPS.Euler
#print axioms DPS.euler_succ
#print axioms DPS.euler_limit
#print axioms DPS.gap_inverse
#print axioms DPS.piles_step
#print axioms DPS.piles_euler
#print axioms DPS.infinity_step
#print axioms DPS.layers_euler

-- DPS.Eventual
#print axioms DPS.partial_fractions
#print axioms DPS.bounded_fractions
#print axioms DPS.overQ_eval
#print axioms DPS.overQ_coe
#print axioms DPS.eventual_split
#print axioms DPS.coeff_after_bound
#print axioms DPS.coeff_eventual

-- DPS.Exit
#print axioms DPS.extend_nil
#print axioms DPS.extend_cons
#print axioms DPS.E_len
#print axioms DPS.extend_height
#print axioms DPS.extend_E
#print axioms DPS.extend_low
#print axioms DPS.extend_cost
#print axioms DPS.mem_box
#print axioms DPS.sum_box
#print axioms DPS.cost_cons
#print axioms DPS.digit_le
#print axioms DPS.complete_step

-- DPS.Expansion
#print axioms DPS.expand_len
#print axioms DPS.expand_repeat
#print axioms DPS.shrink_many
#print axioms DPS.valid_many
#print axioms DPS.shrink_expand
#print axioms DPS.expand_surjective
#print axioms DPS.expand_injective
#print axioms DPS.clone_bijection

-- DPS.Faithful
#print axioms DPS.G_append
#print axioms DPS.push_encode
#print axioms DPS.last_encode
#print axioms DPS.rises_encode
#print axioms DPS.down_encode
#print axioms DPS.rank_encode
#print axioms DPS.before_maximum
#print axioms DPS.height_flat
#print axioms DPS.mark_blocks

-- DPS.Fibers
#print axioms DPS.shrink_length
#print axioms DPS.join_fiber
#print axioms DPS.shrink_threshold
#print axioms DPS.fiber_step
#print axioms DPS.fiber_eq
#print axioms DPS.fiber_series
#print axioms DPS.core_stats
#print axioms DPS.core_bound

-- DPS.FinalRecord
#print axioms DPS.av_step
#print axioms DPS.family_rec
#print axioms DPS.final_record
#print axioms DPS.ascent_zero
#print axioms DPS.ascent_recurrence

-- DPS.GapCount
#print axioms DPS.mem_gaps
#print axioms DPS.mem_pairs
#print axioms DPS.decor_pair
#print axioms DPS.completion_pairs
#print axioms DPS.completion_sum
#print axioms DPS.raise_sum
#print axioms DPS.gap_step

-- DPS.GapStats
#print axioms DPS.aligned_ins
#print axioms DPS.aligned_tail
#print axioms DPS.Decor.opt
#print axioms DPS.Decor.cmp
#print axioms DPS.Decor.stats

-- DPS.Gaps
#print axioms DPS.sorted_insert
#print axioms DPS.sorted_unique
#print axioms DPS.Decor.spec
#print axioms DPS.decor_exists
#print axioms DPS.Decor.unique
#print axioms DPS.Decor.dress_eq
#print axioms DPS.dress_decor

-- DPS.Insert
#print axioms DPS.length_push
#print axioms DPS.push_ne
#print axioms DPS.rest_le
#print axioms DPS.valid_push
#print axioms DPS.last_push
#print axioms DPS.pop_cons
#print axioms DPS.pop_push
#print axioms DPS.push_onto
#print axioms DPS.sum_push
#print axioms DPS.step_cmp
#print axioms DPS.rises_push
#print axioms DPS.H_push

-- DPS.Layers
#print axioms DPS.layer_weight
#print axioms DPS.unsaturated
#print axioms DPS.C_layers

-- DPS.Left
#print axioms DPS.left_eq
#print axioms DPS.h_bounds
#print axioms DPS.fits_bound
#print axioms DPS.ways_stable
#print axioms DPS.left_vanish
#print axioms DPS.top_fail
#print axioms DPS.good_prev
#print axioms DPS.good_cost
#print axioms DPS.bad_cost
#print axioms DPS.canon_E

-- DPS.Main
#print axioms DPS.coe_two
#print axioms DPS.coe_den
#print axioms DPS.coprime_linear
#print axioms DPS.reduced
#print axioms DPS.exact_denominator
#print axioms DPS.conjecture_5_11

-- DPS.Marks
#print axioms DPS.threshold_nil
#print axioms DPS.threshold_step
#print axioms DPS.canon_zero
#print axioms DPS.mark_spec
#print axioms DPS.q_good
#print axioms DPS.q_bad
#print axioms DPS.rise_height
#print axioms DPS.good_record
#print axioms DPS.q_le
#print axioms DPS.mark_good
#print axioms DPS.q_inc
#print axioms DPS.mark_pair
#print axioms DPS.run_bound
#print axioms DPS.unmarked_bound
#print axioms DPS.unmarked_prefix
#print axioms DPS.prefix_marks

-- DPS.Maximum
#print axioms DPS.valid_join
#print axioms DPS.E_join
#print axioms DPS.E_over
#print axioms DPS.H_join
#print axioms DPS.join_stats
#print axioms DPS.maximum_stats
#print axioms DPS.maximum_exists
#print axioms DPS.maximum_unique
#print axioms DPS.mem_av
#print axioms DPS.av_sum

-- DPS.Normalize
#print axioms DPS.left_split
#print axioms DPS.normalize_left
#print axioms DPS.prefix_bound

-- DPS.PartialFractions
#print axioms DPS.geom_step
#print axioms DPS.geom_cancel
#print axioms DPS.basis_degree
#print axioms DPS.basis_coeff
#print axioms DPS.basis_eval
#print axioms DPS.break_pole
#print axioms DPS.lin_degree
#print axioms DPS.mul_degree_bound
#print axioms DPS.single_pole
#print axioms DPS.exact_degree

-- DPS.Partition
#print axioms DPS.f_codes
#print axioms DPS.f_zero
#print axioms DPS.boundary_term
#print axioms DPS.boundary_eq
#print axioms DPS.partition_formula
#print axioms DPS.infinity_unit

-- DPS.Parts
#print axioms DPS.piles_zero
#print axioms DPS.piles_eq
#print axioms DPS.has_except
#print axioms DPS.first_layer
#print axioms DPS.residue_direct

-- DPS.Permutations
#print axioms DPS.length_word
#print axioms DPS.nodup_word
#print axioms DPS.mem_word
#print axioms DPS.encode_inj
#print axioms DPS.code_inj
#print axioms DPS.card_codes
#print axioms DPS.all_codes
#print axioms DPS.V_eq

-- DPS.Poles
#print axioms DPS.num_spec
#print axioms DPS.pole_numerators
#print axioms DPS.pole_half
#print axioms DPS.pole_one

-- DPS.Prefix
#print axioms DPS.good_bounds
#print axioms DPS.bad_bounds
#print axioms DPS.pick_info

-- DPS.Recurrence
#print axioms DPS.record_term
#print axioms DPS.descent_term
#print axioms DPS.noncut_sum
#print axioms DPS.W_rec
#print axioms DPS.V_rec

-- DPS.Residue
#print axioms DPS.Has.read
#print axioms DPS.Has.unique
#print axioms DPS.Has.zero
#print axioms DPS.Has.one
#print axioms DPS.Has.xmul
#print axioms DPS.Has.sum
#print axioms DPS.Has.higher
#print axioms DPS.pos_has
#print axioms DPS.higher_left
#print axioms DPS.higher_next
#print axioms DPS.good_down
#print axioms DPS.residue_loop

-- DPS.Series
#print axioms DPS.Cert.weaken
#print axioms DPS.Cert.zero
#print axioms DPS.Cert.one
#print axioms DPS.Cert.x
#print axioms DPS.Cert.mul
#print axioms DPS.Cert.add
#print axioms DPS.Cert.sub
#print axioms DPS.Cert.pow
#print axioms DPS.Cert.denA
#print axioms DPS.Cert.denB
#print axioms DPS.Cert.sum
#print axioms DPS.Cert.finite
#print axioms DPS.Pos.weaken
#print axioms DPS.Pos.zero
#print axioms DPS.Pos.one
#print axioms DPS.Pos.xmul
#print axioms DPS.Pos.raise
#print axioms DPS.Pos.add
#print axioms DPS.Pos.sum

-- DPS.Short
#print axioms DPS.cut_last
#print axioms DPS.short_P
#print axioms DPS.short_R
#print axioms DPS.correction
#print axioms DPS.split_rank
#print axioms DPS.split_zero

-- DPS.Shrink
#print axioms DPS.dup_iff
#print axioms DPS.first_join
#print axioms DPS.join_ne
#print axioms DPS.shrink_reduced
#print axioms DPS.shrink_id
#print axioms DPS.Same.trans
#print axioms DPS.Same.cons
#print axioms DPS.dup_same
#print axioms DPS.shrink_spec

-- DPS.Small
#print axioms DPS.example_marks
#print axioms DPS.example_piece
#print axioms DPS.V_no_U
#print axioms DPS.V_zero_left
#print axioms DPS.V00
#print axioms DPS.V10
#print axioms DPS.v10_coeff

-- DPS.Statistics
#print axioms DPS.ext_max
#print axioms DPS.G_cons
#print axioms DPS.G_anti
#print axioms DPS.G_strict
#print axioms DPS.G_compl
#print axioms DPS.length_encode
#print axioms DPS.valid_encode
#print axioms DPS.ext_code
#print axioms DPS.H_code
#print axioms DPS.maj_shift
#print axioms DPS.maj_code
#print axioms DPS.defect_sum

-- DPS.Table
#print axioms DPS.av_one
#print axioms DPS.av_two
#print axioms DPS.av_three
#print axioms DPS.earlier_zero
#print axioms DPS.earlier_one
#print axioms DPS.earlier_two
#print axioms DPS.earlier_three
#print axioms DPS.P03_sum
#print axioms DPS.P04_sum
#print axioms DPS.W_h0
#print axioms DPS.W_h1
#print axioms DPS.W_12
#print axioms DPS.W_13
#print axioms DPS.W_22
#print axioms DPS.P03
#print axioms DPS.P04
#print axioms DPS.V03
#print axioms DPS.V04

-- DPS.Tail
#print axioms DPS.T_rec
#print axioms DPS.T_eq
#print axioms DPS.T_stable
#print axioms DPS.T_star
#print axioms DPS.stable_rec
#print axioms DPS.T_free
#print axioms DPS.stable_formula

-- DPS.TailDegree
#print axioms DPS.stable_norm
#print axioms DPS.short_norm
#print axioms DPS.weight_cert
#print axioms DPS.stable_degree
#print axioms DPS.tail_degree
#print axioms DPS.star_one

-- DPS.Terminal
#print axioms DPS.terminal
#print axioms DPS.canon_up
#print axioms DPS.canon_next
#print axioms DPS.canon_loop
#print axioms DPS.exit_ready

-- DPS.Zero
#print axioms DPS.tops_length
#print axioms DPS.ext_eq_G
#print axioms DPS.larger_sub_tops
#print axioms DPS.zero_iff
#print axioms DPS.avoids_iff
#print axioms DPS.raj_eq_inv_iff
