import Sources

/-! Kernel axiom checks for every named theorem and the types of the public results. -/
#print Block20.Admits
#print Block20.NoCut
#print Block20.MaximalBlock
#print Block20.inducedCount
#print Block20.Minimum
#print Block20.Maximum
#print Block20.Fan
#print Block20.Ends
#print Block20.Tail
#print Block20.Split
#print Block20.Oriented
#print Block20.price
#print Block20.budget
#print Block20.gap
#print Block20.gapUp
#print Block20.choices
#print Block20.BestRoot
#print Block20.Joint
#check Block20.simple_feasible
#check Block20.simple_extremes
#check Block20.simple_attained
#check Block20.simple_unique
#check Block20.envelope_all
#check Block20.endpoint
#check Block20.one_block
#check Block20.recover_each
#check Block20.choices_complete
#check Block20.choices_size
#check Block20.Split.replace
#check Block20.Slots.partition
#check Block20.mathlib_predicate
#check Block20.block_iff_mathlib
#check Block20.Good.profiles
#check Block20.Good.minimum_iff
#check Block20.Good.maximum_iff
#check Block20.Ends.root_cases
#check Block20.Ends.root_counts
#check Block20.Ends.each_joint
#check Block20.Fan.root_counts
#check Block20.Domain.output_bound
#check Block20.exact_outer_weights
#print axioms Block20.near_pair
#print axioms Block20.balanced_min
#print axioms Block20.cut_adm
#print axioms Block20.cut_eq_iff
#print axioms Block20.halves
#print axioms Block20.mid_adm
#print axioms Block20.mid_iff
#print axioms Block20.back_and_forth
#print axioms Block20.walk_stable
#print axioms Block20.conn_iff_preconnected
#print axioms Block20.nonempty_connected
#print axioms Block20.mathlib_predicate
#print axioms Block20.count_induced
#print axioms Block20.Iso.mathlib
#print axioms Block20.robust_iff
#print axioms Block20.block_iff_mathlib
#print axioms Block20.count_blocks
#print axioms Block20.domain_mathlib
#print axioms Block20.simple_extremes
#print axioms Block20.Slots.nested
#print axioms Block20.Slots.twins
#print axioms Block20.Slots.good
#print axioms Block20.Slots.hit
#print axioms Block20.off_split
#print axioms Block20.Slots.outside
#print axioms Block20.Slots.total
#print axioms Block20.middle_part
#print axioms Block20.Slots.partition
#print axioms Block20.Agree.mono
#print axioms Block20.Agree.cl
#print axioms Block20.Agree.split
#print axioms Block20.Tail.change
#print axioms Block20.paste_lemma
#print axioms Block20.make_tail
#print axioms Block20.make_ends
#print axioms Block20.make_min
#print axioms Block20.make_max
#print axioms Block20.attained
#print axioms Block20.mem_both
#print axioms Block20.partitionN
#print axioms Block20.partitionH
#print axioms Block20.Complete.num
#print axioms Block20.Complete.hit
#print axioms Block20.Split.decomp_both
#print axioms Block20.Split.hit
#print axioms Block20.Split.avoids
#print axioms Block20.Split.num
#print axioms Block20.Split.avoid_hit
#print axioms Block20.Twins.flip
#print axioms Block20.Twins.add
#print axioms Block20.Twins.drop
#print axioms Block20.Twins.toggle
#print axioms Block20.Twins.half
#print axioms Block20.Split.twin_hit
#print axioms Block20.price_zero
#print axioms Block20.valid_mid
#print axioms Block20.best_zero
#print axioms Block20.endpoint
#print axioms Block20.one_block
#print axioms Block20.upper_attained
#print axioms Block20.tri_add
#print axioms Block20.tri_merge
#print axioms Block20.dpos
#print axioms Block20.flor
#print axioms Block20.peak_mul
#print axioms Block20.adm_shift
#print axioms Block20.adm_flip
#print axioms Block20.root_strict
#print axioms Block20.twin_slack
#print axioms Block20.pivot_base
#print axioms Block20.shift_exists
#print axioms Block20.lower_identity
#print axioms Block20.lower_combine
#print axioms Block20.Fan.center
#print axioms Block20.Complete.fan
#print axioms Block20.at_center
#print axioms Block20.Fan.star
#print axioms Block20.Split.join_star
#print axioms Block20.Split.join_fan
#print axioms Block20.Good.fan_if
#print axioms Block20.Good.max_if
#print axioms Block20.Fan.peel
#print axioms Block20.Fan.spec
#print axioms Block20.Good.maximum_iff
#print axioms Block20.Complete.rootIso
#print axioms Block20.patchL
#print axioms Block20.patchR
#print axioms Block20.Maps.bind
#print axioms Block20.Maps.congr
#print axioms Block20.Maps.glue
#print axioms Block20.Good.of_count_one
#print axioms Block20.Complete.twins
#print axioms Block20.Tail.spec
#print axioms Block20.Ends.spec
#print axioms Block20.Minimum.spec
#print axioms Block20.Split.small_rigidity
#print axioms Block20.Good.minimum_iff
#print axioms Block20.simple_attained
#print axioms Block20.simple_unique
#print axioms Block20.simple_feasible
#print axioms Block20.Complete.profile
#print axioms Block20.upper_h
#print axioms Block20.Profile.at_least
#print axioms Block20.Profile.excess
#print axioms Block20.Good.two
#print axioms Block20.Split.domain
#print axioms Block20.Split.profile
#print axioms Block20.Good.profiles
#print axioms Block20.Good.profile
#print axioms Block20.Good.domain
#print axioms Block20.Good.bounds
#print axioms Block20.one_hit
#print axioms Block20.unit_profile
#print axioms Block20.Split.external
#print axioms Block20.Split.replace
#print axioms Block20.realize_oriented
#print axioms Block20.selected_cut
#print axioms Block20.best_valid
#print axioms Block20.tight_iff_source
#print axioms Block20.envelope_all
#print axioms Block20.recover_each
#print axioms Block20.Split.restrict
#print axioms Block20.arms_to_ends
#print axioms Block20.Ends.rev
#print axioms Block20.Joint.hit
#print axioms Block20.roots_on_right
#print axioms Block20.Ends.root_cases
#print axioms Block20.Ends.root_counts
#print axioms Block20.both_universal
#print axioms Block20.Fan.root_counts
#print axioms Block20.move_joint
#print axioms Block20.Ends.each_joint
#print axioms Block20.exact_outer_weights
#print axioms Block20.Good.block_entries
#print axioms Block20.Domain.output_bound
#print axioms Block20.mem_blocks
#print axioms Block20.mem_sets
#print axioms Block20.mem_hits
#print axioms Block20.conn_mono_complete
#print axioms Block20.Split.flip
#print axioms Block20.Split.ca
#print axioms Block20.Split.cb
#print axioms Block20.Split.cs
#print axioms Block20.Split.asub
#print axioms Block20.Split.bsub
#print axioms Block20.Split.union_eq
#print axioms Block20.Split.inter_eq
#print axioms Block20.Split.size
#print axioms Block20.Split.lt
#print axioms Block20.Split.project
#print axioms Block20.Split.left_conn
#print axioms Block20.Split.one_side
#print axioms Block20.Split.robust_side
#print axioms Block20.Split.disjoint_big
#print axioms Block20.Split.lift_block
#print axioms Block20.Split.lower_block
#print axioms Block20.Split.block_iff
#print axioms Block20.Split.blocks_sum
#print axioms Block20.Split.left_good
#print axioms Block20.conn_glue
#print axioms Block20.Split.good
#print axioms Block20.Complete.robust
#print axioms Block20.Complete.good
#print axioms Block20.Complete.single
#print axioms Block20.Good.split
#print axioms Block20.Split.regroup
#print axioms Block20.Split.keep_twins
#print axioms Block20.Good.split_right
#print axioms Block20.Good.root_split
#print axioms Block20.Good.leaf_split
#print axioms Block20.step_eq
#print axioms Block20.step_increases
#print axioms Block20.step_end
#print axioms Block20.first_exists
#print axioms Block20.First.left
#print axioms Block20.First.right
#print axioms Block20.First.minimizes
#print axioms Block20.First.ties
#print axioms Block20.First.has_next
#print axioms Block20.First.test
#print axioms Block20.First.locate_eq
#print axioms Block20.choices_complete
#print axioms Block20.choices_size
#print axioms Block20.tri_twice
#print axioms Block20.decode_low
#print axioms Block20.decode_high
#print axioms Block20.Domain.valid
#print axioms Block20.Domain.extremes
#print axioms Block20.realizable
#print axioms Block20.feasible
#print axioms Block20.unique_min
#print axioms Block20.unique_max
#print axioms Block20.Tail.iso
#print axioms Block20.Ends.iso
#print axioms Block20.Fan.iso
#print axioms Block20.Maximum.unique
#print axioms Block20.Minimum.view
#print axioms Block20.Minimum.unique
#print axioms Block20.pow_one
#print axioms Block20.upper_loss
#print axioms Block20.upper_d
#print axioms Block20.upper_product
#print axioms Block20.upper_combine
#print axioms Block20.shift_nonneg
#print axioms Block20.validCost.shift_left
#print axioms Block20.validCost.shift_right
#print axioms Block20.cross_le
#print axioms Block20.gap_formula
#print axioms Block20.gap_parts
#print axioms Block20.clique_gap
#print axioms Block20.Good.all_weights
#print axioms Block20.Oriented.ends
#print axioms Block20.Oriented.hit
#print axioms Block20.Oriented.gap_zero
#print axioms Block20.BestRoot.zero
#print axioms Block20.Good.lower_weights
#print axioms Block20.Good.upper_weights
