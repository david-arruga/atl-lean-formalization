import ATL.Examples.InfiniteBranching
import ATL.Examples.SafetyWitnesses
import ATL.Examples.PlayerSupport
import ATL.Examples.MergedOutcomes
import ATL.Examples.Release
import ATL.Examples.Railway
import ATL.Examples.Countdown
import ATL
import ATL.Examples.Switch
import ATL.Examples.MatchingBits

#check ATL.Game.strategic_next_iff_cpre
#print axioms ATL.Game.exists_completion
#print axioms ATL.Game.moveOutcome_nonempty
#print axioms ATL.Game.outcome_first
#print axioms ATL.Game.extend_first
#print axioms ATL.Game.strategic_next_iff_cpre
#print axioms ATL.Game.cpre_mono
#print axioms ATL.Game.cpre_congr_successors

#check ATL.Model.Satisfies
#print axioms ATL.Game.outcome_nonempty
#print axioms ATL.Model.satisfies_next_iff_cpre
#print axioms ATL.Model.satisfies_of_always
#print axioms ATL.Model.satisfies_until_of_right
#print axioms ATL.Examples.Switch.player_next_on
#print axioms ATL.Examples.Switch.nobody_cannot_force_until_on
#print axioms ATL.Examples.Switch.player_always_off

#check ATL.FiniteCGS.toModel
#print axioms ATL.Game.cpre_empty_iff
#print axioms ATL.Game.cpre_all_iff
#print axioms ATL.Game.outcome_prepend
#print axioms ATL.Model.satisfies_always_greatest

#print axioms ATL.Game.reachUntil_induction
#print axioms ATL.Game.untilLayer_positional
#print axioms ATL.Game.untilLayer_stable
#print axioms ATL.FiniteCGS.satisfies_until_least
#print axioms ATL.FiniteCGS.satisfies_until_positional

#print axioms ATL.Game.cpre_true
#print axioms ATL.Effectivity.Playable.nonempty
#print axioms ATL.Effectivity.Playable.grand
#print axioms ATL.Effectivity.Playable.restrict
#print axioms ATL.Effectivity.Playable.coalition
#print axioms ATL.Effectivity.Minimal.generates
#print axioms ATL.Effectivity.Generates.truly
#print axioms ATL.Effectivity.truly_iff_generator
#print axioms ATL.Effectivity.Generates.grand
#print axioms ATL.Effectivity.truly_iff_crown
#print axioms ATL.Effectivity.Playable.finite
#print axioms ATL.Game.playable
#print axioms ATL.Game.attained_generates
#print axioms ATL.Game.attained_nonempty
#print axioms ATL.Branching.members_singleton
#print axioms ATL.Branching.both_iff
#print axioms ATL.Branching.choice_iff
#print axioms ATL.Branching.chain_iff
#print axioms ATL.Branching.tree_iff
#print axioms ATL.Branching.realizes
#print axioms ATL.Branching.distinct_successors
#print axioms ATL.Branching.branching_bound
#print axioms ATL.Branching.next_label
#print axioms ATL.Branching.all_attained
#print axioms ATL.Branching.table_satisfies
#print axioms ATL.Branching.satisfiable
#print axioms ATL.Branching.state_bound
#print axioms ATL.Branching.sharp
#print axioms ATL.Branching.chain_nodes
#print axioms ATL.Branching.chain_masks
#print axioms ATL.Branching.chain_payload
#print axioms ATL.Branching.nodes
#print axioms ATL.Branching.masks
#print axioms ATL.Branching.mask_bits
#print axioms ATL.Branching.payload
#print axioms ATL.Branching.encoded_length
#print axioms ATL.Branching.support_chain
#print axioms ATL.Branching.all_named
#print axioms ATL.Branching.accepted
#print axioms ATL.Branching.root_profiles
#print axioms ATL.Branching.transition_bound
#print axioms ATL.Branching.sparse_satisfies
#print axioms ATL.Branching.sparse_count
#print axioms ATL.Game.trulyPlayable
#print axioms ATL.Effectivity.Representation.overlap
#print axioms ATL.Effectivity.Representation.allowed_power
#print axioms ATL.Effectivity.Representation.result_allowed
#print axioms ATL.Effectivity.Representation.realizes
#print axioms ATL.Effectivity.Representation.reflects
#print axioms ATL.Effectivity.representable_iff
#print axioms ATL.Effectivity.finite_representable_iff
#print axioms ATL.CofinitePower.playable
#print axioms ATL.CofinitePower.not_truly
#print axioms ATL.CofinitePower.no_game
#print axioms ATL.PlayableModel.always_unfold
#print axioms ATL.PlayableModel.step_mono
#print axioms ATL.PlayableModel.until_unfold
#print axioms ATL.PlayableModel.localize
#print axioms ATL.PlayableModel.guarded_always
#print axioms ATL.PlayableModel.guarded_until
#print axioms ATL.Model.induced_truth
#print axioms ATL.PlayableModel.prop_eval
#print axioms ATL.PlayableModel.conj_eq
#print axioms ATL.PlayableModel.imp_eq
#print axioms ATL.PlayableModel.equiv_iff
#print axioms ATL.Derivable.sound_playable
#print axioms ATL.finiteValid_iff_playable
#print axioms ATL.finiteValid_iff_trulyPlayable
#print axioms ATL.finiteSat_iff_playable
#print axioms ATL.Game.not_cpre_false
#print axioms ATL.Game.cpre_coalition_mono
#print axioms ATL.Game.cpre_superadditive
#print axioms ATL.Game.cpre_regular
#print axioms ATL.Game.not_cpre_compl_iff_responses
#print axioms ATL.Game.cpre_all_iff_not_empty_compl
#print axioms ATL.Model.satisfies_next_coalition_mono
#print axioms ATL.Model.satisfies_next_superadditive
#print axioms ATL.Model.satisfies_next_regular
#print axioms ATL.Examples.MatchingBits.regularity_converse_fails
#print axioms ATL.Examples.Switch.overlapping_guarantees
#print axioms ATL.Model.satisfies_empty_always_iff_reachable
#print axioms ATL.Game.safe_of_reachable_invariant
#print axioms ATL.Game.reachUntil_induction_reachable

#check ATL.Derivable.sound
#print axioms ATL.Derivable.sound
#print axioms ATL.Derivable.regular
#print axioms ATL.Derivable.next_conj_left
#print axioms ATL.Examples.MatchingBits.regularity_converse_not_derivable

#print axioms ATL.Derivable.next_coalition_mono
#print axioms ATL.Derivable.always_mono
#print axioms ATL.Derivable.until_mono
#print axioms ATL.Derivable.always_necessitate
#print axioms ATL.Derivable.always_induction
#print axioms ATL.Derivable.until_induction
#print axioms ATL.Derivable.grand_maximality
#print axioms ATL.Derivable.empty_maximality
#print axioms ATL.FiniteSatisfiable.consistent
#print axioms ATL.finiteCompleteness_iff_modelExistence
#print axioms ATL.Derivable.disjoint_coalition_consistency

#print axioms ATL.Derivable.normalize_equiv
#print axioms ATL.Formula.normalize_toFormula
#print axioms ATL.NormalForm.closure_closed
#print axioms ATL.NormalForm.closure_least
#print axioms ATL.NormalForm.closure_length_le
#print axioms ATL.NormalForm.mem_generators
#print axioms ATL.NormalForm.extendedClosure_finite
#print axioms ATL.NormalForm.localConditions_of_satisfaction
#print axioms ATL.NormalForm.equiv_of_class_eq

#print axioms ATL.MoveTable.index_profile
#print axioms ATL.MoveTable.profile_index
#print axioms ATL.MoveTable.reply
#print axioms ATL.OneStep.child_consistent
#print axioms ATL.OneStep.locally_consistent_tree

#print axioms ATL.NormalForm.ExtendedClosure.extend
#print axioms ATL.NormalForm.ExtendedClosure.extend_normal_label
#print axioms ATL.NormalForm.ExtendedClosure.gamma_finite
#print axioms ATL.NormalForm.ExtendedClosure.valuation_of_maximal
#print axioms ATL.NormalForm.ExtendedClosure.mem_description_iff
#print axioms ATL.NormalForm.ExtendedClosure.characteristic_formula

#print axioms ATL.LabelledTree.outcome_length_le_height
#print axioms ATL.LabelledTree.response_step
#print axioms ATL.LabelledTree.untilOn_iff_prefix
#print axioms ATL.LabelledTree.blocksUntil_iff
#print axioms ATL.LabelledTree.realizes_until_fork
#print axioms ATL.LabelledTree.realizes_negAlways_fork
#print axioms ATL.NormalForm.ExtendedClosure.successors_with_request
#print axioms ATL.NormalForm.ExtendedClosure.project_context
#print axioms ATL.NormalForm.ExtendedClosure.winning_until
#print axioms ATL.NormalForm.ExtendedClosure.winning_negAlways
#print axioms ATL.NormalForm.ExtendedClosure.eventuality_realization
#print axioms ATL.NormalForm.ExtendedClosure.component_exists

#print axioms ATL.FinalTree.empty_agenda_children
#print axioms ATL.FinalTree.initial_exists
#print axioms ATL.FinalTree.local_at
#print axioms ATL.FinalTree.scheduled_on_play
#print axioms ATL.FinalTree.realizes_until
#print axioms ATL.FinalTree.realizes_negAlways
#print axioms ATL.FinalTree.realizes_always
#print axioms ATL.FinalTree.realizes_negUntil
#print axioms ATL.FinalTree.enforces_of_wins
#print axioms ATL.FinalTree.outcome_of_response
#print axioms ATL.FinalTree.truth
#print axioms ATL.FinalTree.tree_model_exists
#print axioms ATL.FinalTree.countermodel_of_not_derivable

#print axioms ATL.Game.reachUntil_unfold
#print axioms ATL.Derivable.sound_model
#print axioms ATL.Model.satisfies_of_transition_relation
#print axioms ATL.Model.Moore.own
#print axioms ATL.Model.Moore.sectionLaw
#print axioms ATL.Model.Moore.commute
#print axioms ATL.Model.Moore.truth
#print axioms ATL.Model.Moore.local_iff_agreement
#print axioms ATL.Model.Moore.concurrent_of_moore
#print axioms ATL.Model.Moore.moore_of_satisfies
#print axioms ATL.Model.Moore.moore_of_concurrent
#print axioms ATL.Model.Moore.concurrent_iff_moore
#print axioms ATL.Model.Moore.general_iff_moore
#print axioms ATL.Model.Moore.generallySatisfiable_iff_moore
#print axioms ATL.FinalTree.Folded.transition_state
#print axioms ATL.FinalTree.Folded.satisfies_state
#print axioms ATL.FinalTree.Folded.finite_model_of_satisfies
#print axioms ATL.finiteSatisfiable_of_satisfies
#print axioms ATL.finiteSatisfiable_iff_consistent
#print axioms ATL.finiteValid_iff_derivable
#print axioms ATL.finite_countermodel_of_not_derivable

#print axioms ATL.NormalForm.generators_length_le
#print axioms ATL.Formula.normalized_length_le
#print axioms ATL.FinalTree.moveBound_le_uniform
#print axioms ATL.Model.satisfies_action_copies
#print axioms ATL.FinalTree.regularTree_successor_iff
#print axioms ATL.FinalTree.regularTree_of_root
#print axioms ATL.FinalTree.bounded_branching_model

#print axioms ATL.Game.next_positional
#print axioms ATL.Game.invariant_positional
#print axioms ATL.Model.positional_next_iff
#print axioms ATL.Model.positional_always_iff
#print axioms ATL.Model.positional_until_iff
#print axioms ATL.Model.satisfiesPositional_eq
#print axioms ATL.Examples.MatchingBits.match_then_always_positional

#print axioms ATL.Game.MatchesMoves.cpre
#print axioms ATL.Game.MatchesMoves.safe
#print axioms ATL.Game.MatchesMoves.reachUntil
#print axioms ATL.Model.AlternatingBisimulation.satisfies_iff
#print axioms ATL.Game.MatchesFor.cpre
#print axioms ATL.Game.MatchesFor.safe
#print axioms ATL.Game.MatchesFor.reachUntil
#print axioms ATL.Game.MatchesMoves.forCoalition
#print axioms ATL.Formula.SupportedBy.transfer
#print axioms ATL.Model.match_for_of_fragment
#print axioms ATL.Model.BisimulationFor.agree
#print axioms ATL.Model.restrictedNext_bisimulation
#print axioms ATL.Model.restrictedNext_iff_bisimilar
#print axioms ATL.Model.supported_iff_bisimilar
#print axioms ATL.Model.unrestricted_iff
#print axioms ATL.IndexedATS.response_iff
#print axioms ATL.IndexedATS.matches_iff
#print axioms ATL.IndexedATS.transfer
#print axioms ATL.Encoding.Listed.pick_spec
#print axioms ATL.Encoding.Listed.probe_spec
#print axioms ATL.Encoding.Listed.probe_cost
#print axioms ATL.Encoding.Listed.test_spec
#print axioms ATL.Encoding.Listed.test_cost
#print axioms ATL.Encoding.Listed.scan_filter
#print axioms ATL.Encoding.Listed.scan_cost
#print axioms ATL.Encoding.Listed.unique_iff
#print axioms ATL.Encoding.Listed.resolve_iff
#print axioms ATL.Encoding.Listed.resolve_cost
#print axioms ATL.Encoding.Listed.Row.select_spec
#print axioms ATL.Encoding.Listed.Row.evaluate_iff
#print axioms ATL.Encoding.Listed.Row.evaluated
#print axioms ATL.Encoding.Listed.Row.singleton
#print axioms ATL.Encoding.Listed.Row.emit_ok
#print axioms ATL.Encoding.Listed.Row.emit_bits
#print axioms ATL.Encoding.Listed.Row.run_ok
#print axioms ATL.Encoding.Listed.Row.run_bits
#print axioms ATL.Encoding.Listed.Row.read_after_run
#print axioms ATL.Encoding.Listed.entries_bound
#print axioms ATL.Encoding.Listed.Row.proposal_nonempty
#print axioms ATL.Encoding.Listed.Row.choices_le
#print axioms ATL.Encoding.Listed.Row.profiles_le
#print axioms ATL.Encoding.Listed.Row.selected_mass
#print axioms ATL.Encoding.Listed.Row.select_bound
#print axioms ATL.Encoding.Listed.Row.evaluate_bound
#print axioms ATL.Encoding.Listed.Row.emit_bound
#print axioms ATL.Encoding.Listed.Row.run_bound
#print axioms ATL.Encoding.Listed.Row.valid_bound
#print axioms ATL.Encoding.Listed.Row.bits_length
#print axioms ATL.Encoding.Listed.Source.target_unique
#print axioms ATL.Encoding.Listed.Source.same_model
#print axioms ATL.Encoding.Listed.Source.covers
#print axioms ATL.Encoding.Listed.Source.valid_iff
#print axioms ATL.Encoding.Listed.Source.compiled
#print axioms ATL.Encoding.Listed.Source.rejected
#print axioms ATL.Encoding.Listed.Source.decode_compiled
#print axioms ATL.Encoding.Listed.Source.check_compiled
#print axioms ATL.Encoding.Listed.Source.faithful
#print axioms ATL.Encoding.Listed.Row.build_profiles
#print axioms ATL.Encoding.Listed.Row.build_bound
#print axioms ATL.Encoding.Listed.Source.local_weight
#print axioms ATL.Encoding.Listed.Source.local_choices
#print axioms ATL.Encoding.Listed.Source.menu_bound
#print axioms ATL.Encoding.Listed.Source.total_le
#print axioms ATL.Encoding.Listed.Source.profile_bound
#print axioms ATL.Encoding.Listed.Source.inspection_bound
#print axioms ATL.Encoding.Listed.Source.valid_inspections
#print axioms ATL.Encoding.Listed.Source.valid_profiles
#print axioms ATL.Encoding.Listed.Source.output_length
#print axioms ATL.Encoding.Listed.Source.output_bound
#print axioms ATL.Encoding.Listed.Source.explicit_size
#print axioms ATL.Encoding.Listed.Source.players_le
#print axioms ATL.Encoding.Listed.Source.events
#print axioms ATL.Encoding.Listed.Field.roundTrip
#print axioms ATL.Encoding.Listed.Field.readN_bound
#print axioms ATL.Encoding.Listed.Field.readN_iff
#print axioms ATL.Encoding.Listed.Field.pack_map
#print axioms ATL.Encoding.Listed.Field.map_pack
#print axioms ATL.Encoding.Listed.Wire.read_iff
#print axioms ATL.Encoding.Listed.Wire.decode_iff
#print axioms ATL.Encoding.Listed.Wire.roundTrip
#print axioms ATL.Encoding.Listed.Wire.prefix_free
#print axioms ATL.Encoding.Listed.Wire.trailing
#print axioms ATL.Encoding.Listed.Wire.truncated
#print axioms ATL.Encoding.Listed.Wire.syntax_iff
#print axioms ATL.Encoding.Listed.Wire.validate_bound
#print axioms ATL.Encoding.Listed.Wire.validate_iff
#print axioms ATL.Encoding.Listed.Wire.validate_eq
#print axioms ATL.Encoding.Listed.Wire.attempts
#print axioms ATL.Encoding.Listed.Wire.accepted_attempts
#print axioms ATL.Encoding.Listed.Wire.malformed_iff
#print axioms ATL.Encoding.Listed.Wire.run_encode
#print axioms ATL.Encoding.Listed.Wire.invalid_iff
#print axioms ATL.Encoding.Listed.Wire.emitted_iff
#print axioms ATL.Encoding.Listed.Wire.check_iff
#print axioms ATL.Encoding.Listed.Wire.proposal_length
#print axioms ATL.Encoding.Listed.Wire.menu_length
#print axioms ATL.Encoding.Listed.Wire.row_length
#print axioms ATL.Encoding.Listed.Wire.rows_length
#print axioms ATL.Encoding.Listed.Wire.length
#print axioms ATL.Encoding.Listed.Wire.fits
#print axioms ATL.Encoding.Listed.Wire.decoded
#print axioms ATL.Encoding.Listed.measure_eq
#print axioms ATL.Encoding.Listed.Row.widths_cache
#print axioms ATL.Encoding.Listed.Row.visits_cache
#print axioms ATL.Encoding.Listed.Row.runWith_eq
#print axioms ATL.Encoding.Listed.Row.prepared_eq
#print axioms ATL.Encoding.Listed.Row.partial_bits
#print axioms ATL.Encoding.Listed.Row.run_length_le
#print axioms ATL.Encoding.Listed.Wire.batch_eq
#print axioms ATL.Encoding.Listed.Wire.process_result
#print axioms ATL.Encoding.Listed.Wire.erasure
#print axioms ATL.Encoding.Listed.Wire.fields_eq
#print axioms ATL.Encoding.Listed.Wire.output_eq
#print axioms ATL.Encoding.Listed.Wire.process_on
#print axioms ATL.Encoding.Listed.Wire.menu_total
#print axioms ATL.Encoding.Listed.Wire.profile_total
#print axioms ATL.Encoding.Listed.Wire.inspection_total
#print axioms ATL.Encoding.Listed.Wire.row_total
#print axioms ATL.Encoding.Listed.Wire.Within.total
#print axioms ATL.Encoding.Listed.Wire.Fits.profiles
#print axioms ATL.Encoding.Listed.Wire.Fits.scans
#print axioms ATL.Encoding.Listed.Wire.Fits.rows
#print axioms ATL.Encoding.Listed.Wire.Fits.output
#print axioms ATL.Encoding.Listed.Wire.suffix_bound
#print axioms ATL.Encoding.Listed.Wire.encoded_bound
#print axioms ATL.Encoding.Listed.Wire.malformed_cost
#print axioms ATL.Encoding.Listed.Wire.all_words
#print axioms ATL.Encoding.Listed.Wire.profile_power
#print axioms ATL.Encoding.Listed.Wire.row_power
#print axioms ATL.Encoding.Listed.Wire.scan_power
#print axioms ATL.Encoding.Listed.Wire.budget_power
#print axioms ATL.Encoding.Listed.Wire.exponential
#print axioms ATL.Encoding.Listed.Wire.menus_half
#print axioms ATL.Encoding.Listed.Wire.menus_quarter
#print axioms ATL.Encoding.Listed.Wire.profile_cap
#print axioms ATL.Encoding.Listed.Wire.valid_cap
#print axioms ATL.Encoding.Listed.Wire.emitted_length
#print axioms ATL.Encoding.Listed.Wire.target_length
#print axioms ATL.Encoding.Listed.Wire.length_balance
#print axioms ATL.Encoding.Listed.Wire.compact_bound
#print axioms ATL.Encoding.Listed.Wire.decide_eq
#print axioms ATL.Encoding.Listed.Wire.decide_none
#print axioms ATL.Encoding.Listed.Wire.decide_some
#print axioms ATL.Encoding.Listed.Wire.end_to_end
#print axioms ATL.Encoding.Listed.Wire.Growth.valid
#print axioms ATL.Encoding.Listed.Wire.Growth.per_state
#print axioms ATL.Encoding.Listed.Wire.Growth.transitions
#print axioms ATL.Encoding.Listed.Wire.Growth.source_length
#print axioms ATL.Encoding.Listed.Wire.Growth.target_size
#print axioms ATL.Encoding.Listed.Wire.Growth.expansion
#print axioms ATL.Encoding.Listed.Wire.Growth.small_length
#print axioms ATL.Encoding.Listed.Wire.Growth.collapse
#print axioms ATL.Encoding.Listed.Wire.Growth.same_truth
#print axioms ATL.Encoding.Listed.Wire.Pull.done
#print axioms ATL.Encoding.Listed.Wire.Pull.failed
#print axioms ATL.Encoding.Listed.Wire.Pull.liftDepth
#print axioms ATL.Encoding.Listed.Wire.Pull.join
#print axioms ATL.Encoding.Listed.Wire.Pull.unary_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.cut_spec
#print axioms ATL.Encoding.Listed.Wire.Pull.positive_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.fixed_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.dest_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.labels_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.many_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.counted_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.choices_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.flat_min
#print axioms ATL.Encoding.Listed.Wire.Pull.directory_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.line_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.skip_spec
#print axioms ATL.Encoding.Listed.Wire.Pull.mask_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.atom_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.tag_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.token_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.syntax_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.split_seq
#print axioms ATL.Encoding.Listed.Wire.Pull.pays_seq
#print axioms ATL.Encoding.Listed.Wire.Pull.pays_zero
#print axioms ATL.Encoding.Listed.Wire.Pull.pays_many
#print axioms ATL.Encoding.Listed.Wire.Pull.pays_directory
#print axioms ATL.Encoding.Listed.Wire.Pull.pays_line
#print axioms ATL.Encoding.Listed.Wire.Pull.pays_front
#print axioms ATL.Encoding.Listed.Wire.Pull.row_floor
#print axioms ATL.Encoding.Listed.Wire.Pull.rows_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.front_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.front_size
#print axioms ATL.Encoding.Listed.Wire.Pull.discarded
#print axioms ATL.Encoding.Listed.Wire.Pull.query_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.compatible
#print axioms ATL.Encoding.Listed.Wire.Pull.result_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.slots_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.bits_range
#print axioms ATL.Encoding.Listed.Wire.Pull.syntax_end
#print axioms ATL.Encoding.Listed.Wire.Pull.query_all
#print axioms ATL.Encoding.Listed.Wire.Pull.bits_exact
#print axioms ATL.Encoding.Listed.Wire.Pull.slots_exact
#print axioms ATL.Encoding.Listed.Wire.Pull.tight_slots
#print axioms ATL.Encoding.Listed.Wire.Pull.decoded_total
#print axioms ATL.Encoding.Listed.Wire.Pull.bad_total
#print axioms ATL.Encoding.Listed.Wire.Pull.global
#print axioms ATL.Encoding.Listed.Wire.Pull.bad_query
#print axioms ATL.Encoding.Listed.Wire.Pull.old_token_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.legacy_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.chain_step
#print axioms ATL.Encoding.Listed.Wire.Pull.chain_size
#print axioms ATL.Encoding.Listed.Wire.Pull.chain_guard
#print axioms ATL.Encoding.Listed.Wire.Pull.separation
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.add_total
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.free_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.widen
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.bind_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.prefix_exact
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.fixed_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.idx_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.label_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.index_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.extra
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.collect_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.consumes
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.proposals_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.menu_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.pack_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.row_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.frame_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.token_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.tree_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.query_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.erase
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.result
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.local_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.malformed_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.arbitrary
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.leading
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.late_failure
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.successful
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.balanced_free
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.balanced_bind
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.balanced_collect
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.balanced_pack
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.balanced_idx
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.balanced_menu
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.balanced_row
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.balanced_frame
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.clean_token
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.clean_tree
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.accounting
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.complete_frame
#print axioms ATL.Encoding.Listed.Wire.Pull.Local.idx_read
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.append_bit
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.representation
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.width
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.step_width
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.prefix_width
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.prepare_size
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.prepare_value
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.bound_width
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.limit_value
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.pairs
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.compare_spec
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.check_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.check_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.finish_some
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.finish_reject
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.cut_size
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.read_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.short
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.one_state
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.free_cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.bind_cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.collect_cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.pack_cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.index_cells
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.idx_cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.menu_cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.row_cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.frame_cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.token_cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.tree_cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.cells_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.cells_input
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.steps_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.prep_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.observe_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.field_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.full_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.short_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.header_cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.domain_width
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.register_bounds
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.reserve_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.additive
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.field_reserve
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.reserve_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.malformed
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.all_words
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.cons_number
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.nil_number
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.slide_size
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.slide_value
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.slide_exact
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.pred_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.pred_value
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.split_low
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.step_refinement
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.fill_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.fill_value
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.zeros
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.register_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.pred_limit
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.accepts_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.visits_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Arithmetic.covered
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.inc_value
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.potential
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.growth
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.minimal_inc
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.value_build
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.minimal_build
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.visits_exact
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.size_build
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.pad_value
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.pad_length
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.width_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.limit_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.cached_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.scan_build
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.scan_unary
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.scan_suffix
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.unterminated
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.trace_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.consumed
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.carry_total
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.scan_cache
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.extra_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.missing_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.project_bind
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.out_value
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.stage_project
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.stage_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.row_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.body_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.frame_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.frame_extra
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.tree_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.receipt_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.result_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.extra_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.malformed
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.all_inputs
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.fee_identity
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.stage_success
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.stage_failure
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.stage_zero
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.signature_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.truncated_third
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.zero_third
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.saving
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.cached_pairs
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.covered_shift
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.successor_width
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.balance
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.overhead
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.bad_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Header.global_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.write_spec
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.old_cell
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.new_cell
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.array_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.counts
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.indexed_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.lookup
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.block_size
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.block_read
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.stamp_size
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.stamp_read
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.block_lt
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.no_alias
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.lower_size
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.base_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.size_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.costs
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.menu_read
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.state_read
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.fetch_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.past_state
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.past_menu
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.fetch_none
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.digit_spec
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.ripple_spec
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.address_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.fits_end
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.safe
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.probe_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.height
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.access_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.access_bad
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.access_agrees
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.get_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.view_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.packed_read
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.execute_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.result
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.size_input
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.read_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.menu_failure
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.row_failure
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.failed_tail
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.failed_last
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.broken_frame
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.broken_compiler
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.advance_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.construction_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.construction_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.bill_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.slots_input
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.reserve_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.reserve_failure
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.reserve_source
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.covers_image
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.width_mono
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.global
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.malformed
#print axioms ATL.Encoding.Listed.Wire.Pull.Directory.with_requests
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.select_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.evaluate_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.repeat_length
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.emit_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.generate_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.headers_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.twice
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.measured
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.finish_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.run_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.drive_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.channel_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.rows_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.outputs
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.sweep_size
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.direct_size
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.direct_count
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.buffered_count
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.internal_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.no_local
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.saved
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.profiles_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.each_state
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.sweep_valid
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.repeat_valid
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.requests_valid
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.cost_exact
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.direct_bill
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.buffered_bill
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.strictly_less
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.stage_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.erase
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.result
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.front_matches
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.log_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.encoded
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.malformed
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.size_cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.once_cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.full_cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.direct_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.valid_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.external_length
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.local_length
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.local_exact
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.requests_iff
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.concrete
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.flat_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.pairs_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.vector_exact
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.no_requests
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.direct_budget
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.buffered_budget
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.charge_saved
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.split_total
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.direct_exact
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.buffered_exact
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.buffering_iff
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.family_counts
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.family_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.small_prefers_direct
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.large_prefers_buffer
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.finish_reference
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.size
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.head_step
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.seek_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.lookup
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.outside
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.distinct
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.prepend_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.expand_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.build_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.order
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.count
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.unique_items
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.mem
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.double_triangle
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.restart_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.cursor_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.take_ok
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.walk_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.select_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.evaluate_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.emit_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.run_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.same_report
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.cursor_actions
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.restart_actions
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.row_cells
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.nodes_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.projections_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.measured_reads
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.restart_formula
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.strict
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.one
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.previous
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.meter_source
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.failed_meter
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.meter_bad
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.mode_independent
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.node_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.cursor_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.extra_source
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.extra_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.valid_extra
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.direct
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.buffered
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.unchanged
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.malformed
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.single_valid
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.one_entry
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.single_count
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.single_size
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.single_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.single_nodes
#print axioms ATL.Encoding.Listed.Wire.Pull.Path.no_linear_restart
#print axioms ATL.Encoding.Listed.Wire.Pull.Schedule.runRow_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.blocks_succ
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.down_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.down_expand
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.header_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.header_append
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.cursor_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.prepare_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.product_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.fold_product
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.fold_header
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.fold_counts
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.ready
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.pred_potential
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.zero_weight
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.drain_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.drain_width
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.down_visits
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.visits_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.descending
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.replay_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.binary_expand
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.write_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.binary_header
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.measure_register
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.width_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.digits_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.positive_sizes
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.row_ceiling
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.measured_sizes
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.row_counts
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.source_ceiling
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.pairs_le_choices
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.ceiling_bits
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.allowance_source
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.allowance_failure
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.covers
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.linear
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.slots_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.balance
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.preserved
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.failed
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.action_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.direct_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.buffered_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.nested_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.nested_steps
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.one_pass
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.same_product
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.strict
#print axioms ATL.Encoding.Listed.Wire.Pull.Radix.single_reservation
#print axioms ATL.Encoding.Listed.StateDigits.comparison
#print axioms ATL.Encoding.Listed.StateDigits.diagonal
#print axioms ATL.Encoding.Listed.StateDigits.first_difference
#print axioms ATL.Encoding.Listed.StateDigits.faithful
#print axioms ATL.Encoding.Listed.StateDigits.cost
#print axioms ATL.Encoding.Listed.StateDigits.match_cost
#print axioms ATL.Encoding.Listed.StateDigits.search_eq
#print axioms ATL.Encoding.Listed.StateDigits.skip
#print axioms ATL.Encoding.Listed.StateDigits.duplicates
#print axioms ATL.Encoding.Listed.StateDigits.search_bound
#print axioms ATL.Encoding.Listed.StateDigits.check_eq
#print axioms ATL.Encoding.Listed.StateDigits.check_bound
#print axioms ATL.Encoding.Listed.StateDigits.collect_eq
#print axioms ATL.Encoding.Listed.StateDigits.collect_bound
#print axioms ATL.Encoding.Listed.StateDigits.intersection_eq
#print axioms ATL.Encoding.Listed.StateDigits.intersection_iff
#print axioms ATL.Encoding.Listed.StateDigits.intersection_bound
#print axioms ATL.Encoding.Listed.StateDigits.charged
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.emit_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.row_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.model_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.source_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.profiles
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.weighted_row
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.weighted_source
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.payload
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.by_size
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.all_decoded
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.valid
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.failed
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.encoded_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.covers
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.bound
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.preserved
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.malformed
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.direct_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.StateWork.buffered_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.seek_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.terminal
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.full
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.limited
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.lookup_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.selected
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.exhausted
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.width
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.exact_price
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.ceiling
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.linear
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.cursor_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.one
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.row_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.tags
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.involution
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.perm
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.paired
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.paired_row
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.surplus
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.aggregate
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.projection_limit
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.envelope
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.valid
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.failed
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.encoded_cost
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.covers
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.independent
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.preserved
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.malformed
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.direct_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.buffered_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.single_row
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.single_work
#print axioms ATL.Encoding.Listed.Wire.Pull.Selection.single_exact
#print axioms ATL.Encoding.Listed.Sets.member
#print axioms ATL.Encoding.Listed.Sets.same
#print axioms ATL.Encoding.Listed.Sets.distinct
#print axioms ATL.Encoding.Listed.Sets.cardinal
#print axioms ATL.Encoding.Listed.Sets.occurs
#print axioms ATL.Encoding.Listed.Sets.family
#print axioms ATL.Encoding.Listed.Sets.simple_moves
#print axioms ATL.Encoding.Listed.Sets.mass_le
#print axioms ATL.Encoding.Listed.Sets.mass_eq
#print axioms ATL.Encoding.Listed.Sets.forward
#print axioms ATL.Encoding.Listed.Sets.backward
#print axioms ATL.Encoding.Listed.Sets.valid_of
#print axioms ATL.Encoding.Listed.Sets.validity
#print axioms ATL.Encoding.Listed.Sets.reduced
#print axioms ATL.Encoding.Listed.Sets.proposal
#print axioms ATL.Encoding.Listed.Sets.match_moves
#print axioms ATL.Encoding.Listed.Sets.bisim
#print axioms ATL.Encoding.Listed.Sets.invariant
#print axioms ATL.Encoding.Listed.Sets.normalized_count
#print axioms ATL.Encoding.Listed.Sets.count_le
#print axioms ATL.Encoding.Listed.Sets.count_eq
#print axioms ATL.Encoding.Listed.Sets.stable
#print axioms ATL.Encoding.Listed.Sets.split_length
#print axioms ATL.Encoding.Listed.Sets.lower
#print axioms ATL.Encoding.Listed.Sets.estimate
#print axioms ATL.Encoding.Listed.Sets.upper
#print axioms ATL.Encoding.Listed.Sets.normalized_bounds
#print axioms ATL.Encoding.Listed.Sets.width_le
#print axioms ATL.Encoding.Listed.Sets.polynomial
#print axioms ATL.Encoding.Listed.Sets.input_bound
#print axioms ATL.Encoding.Listed.Sets.table
#print axioms ATL.Encoding.Listed.Sets.table_bound
#print axioms ATL.Encoding.Listed.Sets.output_bound
#print axioms ATL.Encoding.Listed.Sets.Repetition.valid
#print axioms ATL.Encoding.Listed.Sets.Repetition.single_support
#print axioms ATL.Encoding.Listed.Sets.Repetition.single_menu
#print axioms ATL.Encoding.Listed.Sets.Repetition.constant_size
#print axioms ATL.Encoding.Listed.Sets.Repetition.counts
#print axioms ATL.Encoding.Listed.Sets.Repetition.bits
#print axioms ATL.Encoding.Listed.Sets.Repetition.transitions
#print axioms ATL.Encoding.Listed.Sets.Repetition.unbounded
#print axioms ATL.Encoding.Listed.Sets.Repetition.identifiers
#print axioms ATL.Encoding.Listed.Sets.profile_limit
#print axioms ATL.Encoding.Listed.Sets.selection
#print axioms ATL.Encoding.Listed.Sets.comparisons
#print axioms ATL.Encoding.Listed.Sets.wire_events
#print axioms ATL.Encoding.Listed.Sets.endpoint
#print axioms ATL.Model.cell_nonempty
#print axioms ATL.Model.cell_unique
#print axioms ATL.Model.cell_intersection
#print axioms ATL.Model.arrival_bisimulation
#print axioms ATL.Model.arrival_cover
#print axioms ATL.Model.arrival_truth
#print axioms ATL.FiniteCGS.mem_copies
#print axioms ATL.FiniteCGS.length_copies
#print axioms ATL.FiniteCGS.finite_arrival
#print axioms ATL.FiniteCGS.mem_memberships
#print axioms ATL.FiniteCGS.length_memberships
#print axioms ATL.FiniteCGS.membership_bound
#print axioms ATL.FiniteCGS.membership_cubic
#print axioms ATL.Model.SimulationFor.preserves
#print axioms ATL.Model.positive_simulation
#print axioms ATL.Model.positive_iff_simulated
#print axioms ATL.IndexedATS.positive_iff
#print axioms ATL.IndexedATS.agree_iff
#print axioms ATL.FixedCoalitionTest.intersection
#print axioms ATL.FixedCoalitionTest.absorbing
#print axioms ATL.FixedCoalitionTest.labels
#print axioms ATL.FixedCoalitionTest.both_rows
#print axioms ATL.FixedCoalitionTest.rows_match
#print axioms ATL.FixedCoalitionTest.left
#print axioms ATL.FixedCoalitionTest.right
#print axioms ATL.FixedCoalitionTest.counterexample
#print axioms ATL.FixedCoalitionTest.fixed
#print axioms ATL.FixedCoalitionTest.ats_both
#print axioms ATL.FixedCoalitionTest.fixed_iff
#print axioms ATL.FixedCoalitionTest.no_complement
#print axioms ATL.FixedCoalitionTest.no_bisimulation
#print axioms ATL.Examples.Switch.switch_bisimulation
#print axioms ATL.Examples.Switch.switchWithHistory_agrees

#print axioms ATL.Game.imageFinite_fin
#print axioms ATL.Model.nextEquivalent_bisimulation
#print axioms ATL.Model.nextEquivalent_iff_logicallyEquivalent
#print axioms ATL.Model.logicallyEquivalent_bisimulation
#print axioms ATL.Model.logicallyEquivalent_iff_bisimilar
#print axioms ATL.Model.exists_next_separator_of_not_bisimilar

#print axioms ATL.Model.bisimRound_iff_agreeOn
#print axioms ATL.Model.bisimRound_stable
#print axioms ATL.Model.bisimRound_bisimulation
#print axioms ATL.Model.bisimRound_iff_logicallyEquivalent
#print axioms ATL.Model.exists_bounded_separator
#print axioms ATL.Examples.Countdown.agree_up_to_iff

#print axioms ATL.Game.grand_strategy_for_path
#print axioms ATL.Model.enforces_iff_pathQuantifier
#print axioms ATL.Model.satisfies_toATL
#print axioms ATL.CTL.onePlayer_satisfies
#print axioms ATL.CTL.ofOnePlayerATL_satisfies
#print axioms ATL.CTL.Control.no_ctl_definition

#print axioms ATL.FiniteCGS.turnBased_iff_moveCount
#print axioms ATL.Game.Controls.cpre_of_member
#print axioms ATL.Game.Controls.cpre_of_nonmember
#print axioms ATL.Model.turnBased_next_duality
#print axioms ATL.Game.TurnBased.not_reach_iff_safe_complement
#print axioms ATL.Examples.MatchingBits.no_controller_at_choice
#print axioms ATL.Examples.Railway.turnBased
#print axioms ATL.Examples.Railway.train_cannot_force_eventual_grant

#print axioms ATL.Game.releaseOn_iff_through_first
#print axioms ATL.Game.releaseOn_iff_always_of_never
#print axioms ATL.Game.not_untilOn_iff_releaseOn
#print axioms ATL.Game.release_positional_of_postfixed
#print axioms ATL.Game.release_unfold
#print axioms ATL.Game.not_until_of_complement_release
#print axioms ATL.Game.TurnBased.not_until_iff_release_complement
#print axioms ATL.Model.turnBased_release_iff_satisfies
#print axioms ATL.Examples.MatchingBits.until_release_gap
#print axioms ATL.Examples.Release.mixed_outcomes

#print axioms ATL.ReleaseFamily.zero_loses
#print axioms ATL.ReleaseFamily.primed_wins
#print axioms ATL.ReleaseFamily.unprimed_loses
#print axioms ATL.ReleaseFamily.cpre_first_root
#print axioms ATL.ReleaseFamily.cpre_second_root
#print axioms ATL.ReleaseFamily.no_definition_of_top_agreement
#print axioms ATL.Game.safe_local
#print axioms ATL.Game.reachUntil_local
#print axioms ATL.ReleaseFamily.root_pre
#print axioms ATL.ReleaseFamily.roots_agree
#print axioms ATL.ReleaseFamily.b_agree
#print axioms ATL.ReleaseFamily.release_not_definable

#print axioms ATL.ReleaseFamily.location_number
#print axioms ATL.ReleaseFamily.number_location
#print axioms ATL.ReleaseFamily.indexed_satisfies
#print axioms ATL.ReleaseFamily.indexed_wins
#print axioms ATL.ReleaseFamily.finite_separating_pair
#print axioms ATL.ReleaseFamily.finiteCGS_release_not_definable
#print axioms ATL.AMC.dual_dual
#print axioms ATL.AMC.Admissible.scoped
#print axioms ATL.AMC.AFSentence.closed
#print axioms ATL.AMC.Admissible.dual
#print axioms ATL.AMC.AFSentence.dual
#print axioms ATL.AMC.monotone
#print axioms ATL.AMC.body_mono
#print axioms ATL.AMC.mu_unfold
#print axioms ATL.AMC.nu_unfold
#print axioms ATL.AMC.scoped_eval
#print axioms ATL.AMC.closed_eval
#print axioms ATL.AMC.dual_eval
#print axioms ATL.Formula.toAMC_admissible
#print axioms ATL.Formula.toAMC_af
#print axioms ATL.Formula.toAMC_truth
#print axioms ATL.Formula.amc_embedding
#print axioms ATL.AMC.release_af
#print axioms ATL.AMC.release_eval
#print axioms ATL.AMC.witness_af
#print axioms ATL.AMC.witness_eval
#print axioms ATL.AMC.witness_pair
#print axioms ATL.AMC.witness_separates
#print axioms ATL.AMC.strictly_more_expressive
#print axioms ATL.Recurrence.wait
#print axioms ATL.Recurrence.serial
#print axioms ATL.Recurrence.closed
#print axioms ATL.Recurrence.model_edge
#print axioms ATL.Recurrence.ex
#print axioms ATL.Recurrence.ax
#print axioms ATL.Recurrence.pulse_pre
#print axioms ATL.Recurrence.eg
#print axioms ATL.Recurrence.ag
#print axioms ATL.Recurrence.au
#print axioms ATL.Recurrence.eu
#print axioms ATL.Recurrence.Stable.raise
#print axioms ATL.Recurrence.match_step
#print axioms ATL.Recurrence.ex_agree
#print axioms ATL.Recurrence.ax_agree
#print axioms ATL.Recurrence.Stable.next
#print axioms ATL.Recurrence.Stable.always
#print axioms ATL.Recurrence.Stable.strongUntil
#print axioms ATL.Recurrence.agreement
#print axioms ATL.Recurrence.path_dual
#print axioms ATL.Recurrence.graph_dual
#print axioms ATL.Recurrence.top_often
#print axioms ATL.Recurrence.rank_nonincreasing
#print axioms ATL.Recurrence.rank_drop
#print axioms ATL.Recurrence.below_stops
#print axioms ATL.Recurrence.ctl_pair
#print axioms ATL.Recurrence.table_edge
#print axioms ATL.Recurrence.read_path
#print axioms ATL.Recurrence.number_path
#print axioms ATL.Recurrence.transport
#print axioms ATL.Recurrence.table_truth
#print axioms ATL.Recurrence.recurring_iff
#print axioms ATL.Recurrence.persistent_iff
#print axioms ATL.Recurrence.threshold_bound
#print axioms ATL.Recurrence.same_table
#print axioms ATL.Recurrence.recurring_pair
#print axioms ATL.Recurrence.persistent_pair
#print axioms ATL.Recurrence.recurring_not_definable
#print axioms ATL.Recurrence.persistent_not_definable
#print axioms ATL.Recurrence.suffix
#print axioms ATL.Recurrence.splice
#print axioms ATL.Recurrence.existential_persistence
#print axioms ATL.Recurrence.universal_recurrence
#print axioms ATL.Recurrence.grand_persistence
#print axioms ATL.Recurrence.empty_recurrence
#print axioms ATL.Model.satisfies_conj
#print axioms ATL.Model.satisfies_imp
#print axioms ATL.Model.satisfies_equiv
#print axioms ATL.Model.satisfies_truth
#print axioms ATL.Model.not_satisfies_falsity
#print axioms ATL.Model.satisfies_eventually_iff
#print axioms ATL.Model.enforces_coalition_mono
#print axioms ATL.Game.restrict_extend
#print axioms ATL.Game.legalOutcome_restrict_iff
#print axioms ATL.Model.enforces_iff_legalStrategy

#print axioms ATL.Model.unavoidable_iff
#print axioms ATL.Model.satisfies_dualNext
#print axioms ATL.Model.satisfies_dualAlways
#print axioms ATL.Model.satisfies_dualEventually
#print axioms ATL.Model.satisfies_dualRelease
#print axioms ATL.Model.unavoidable_grand_iff
#print axioms ATL.Formula.subst_atom_id
#print axioms ATL.Formula.subst_comp
#print axioms ATL.Model.satisfies_subst
#print axioms ATL.FiniteValid.subst
#print axioms ATL.Derivable.uniform_subst
#print axioms ATL.ReleaseFamily.finiteCGS_dualUntil_not_definable
#print axioms ATL.Model.satisfies_revalue_of_reachable
#print axioms ATL.Model.satisfies_subst_congr_reachable
#print axioms ATL.Model.replacement_iff_reachable
#print axioms ATL.Derivable.replace_equiv
#print axioms ATL.Examples.Switch.root_agreement_insufficient
#print axioms ATL.Game.reachable_le_of_closed
#print axioms ATL.Game.reachable_closed
#print axioms ATL.Model.restrictClosed_bisimulation
#print axioms ATL.Model.restrictClosed_reachable_iff
#print axioms ATL.Model.generated_reachable
#print axioms ATL.Model.generated_satisfies_iff
#print axioms ATL.Game.HistoryNode.legal
#print axioms ATL.Model.unfolding_next_eq_iff
#print axioms ATL.Model.unfolding_reachable
#print axioms ATL.Model.unfolding_no_edge_to_root
#print axioms ATL.Model.unfolding_unique_parent
#print axioms ATL.Model.reachable_iff_last
#print axioms ATL.Model.unfolding_path_lift
#print axioms ATL.Model.unfolding_bisimulation
#print axioms ATL.Model.unfolding_satisfies_iff
#print axioms ATL.Model.unfold_foldStrategy
#print axioms ATL.Model.unfolding_outcome_iff
#print axioms ATL.Model.outcome_iff_exists_unfolding
#print axioms ATL.Model.enforces_iff_positional_unfolding
#print axioms ATL.Examples.Switch.delayed_switch_memory

#print axioms ATL.Game.compatible_union_iff
#print axioms ATL.Game.outcome_union_implies
#print axioms ATL.Game.outcome_union_iff_of_unique_profiles
#print axioms ATL.Model.enforces_superadditive
#print axioms ATL.Model.enforces_incompatible
#print axioms ATL.Examples.MergedOutcomes.separate_but_not_joint

#print axioms ATL.Game.profile_outcome_unique
#print axioms ATL.Game.profilePlay_outcome
#print axioms ATL.Game.outcome_iff_exists_profilePlay
#print axioms ATL.Model.enforces_iff_all_opponent_strategies

#print axioms ATL.Game.complement_outcome_iff_exists_profilePlay
#print axioms ATL.Model.unavoidable_iff_strategy_responses
#print axioms ATL.Model.complement_enforces_iff_uniform_response
#print axioms ATL.Examples.MatchingBits.response_order_gap

#print axioms ATL.finiteLayer_stable
#print axioms ATL.Game.safeLayer_stable
#print axioms ATL.Game.safe_iff_layer
#print axioms ATL.Model.region_eq_satisfies

#print axioms ATL.FiniteCGS.cpreBool_correct
#print axioms ATL.Examples.MatchingBits.computed_match_regions

#print axioms ATL.FiniteCGS.check_correct
#print axioms ATL.Examples.MatchingBits.permanentMatchAnswers_expected

#print axioms ATL.FiniteCGS.cpreStats_spec
#print axioms ATL.Examples.MatchingBits.match_visit_counts

#print axioms ATL.Game.MoveArena.turnBased
#print axioms ATL.Game.MoveArena.cpre_original
#print axioms ATL.Game.MoveArena.cpre_pending
#print axioms ATL.Game.MoveArena.until_iff
#print axioms ATL.Game.MoveArena.safe_iff
#print axioms ATL.Game.MoveArena.eventually_iff

#print axioms ATL.FiniteCGS.arenaEdgeList_length
#print axioms ATL.FiniteCGS.mem_arenaEdgeList
#print axioms ATL.FiniteCGS.moveArena_size

#print axioms ATL.Attractor.remaining_correct
#print axioms ATL.FiniteCGS.attractorCheck_correct

#print axioms ATL.Attractor.Indexed.build_counts
#print axioms ATL.Attractor.Indexed.seen_marks
#print axioms ATL.Attractor.Indexed.exact_marks
#print axioms ATL.Attractor.Indexed.universal_eligible
#print axioms ATL.Attractor.Indexed.solve_spec
#print axioms ATL.FiniteCGS.numberedReach_correct
#print axioms ATL.FiniteCGS.numberedSafe_correct
#print axioms ATL.FiniteCGS.stoppedReach_iff
#print axioms ATL.FiniteCGS.numberedUntil_correct
#print axioms ATL.FiniteCGS.numberedUntil_work
#print axioms ATL.Attractor.Indexed.solve_work
#print axioms ATL.FiniteCGS.numberedReach_work

#print axioms ATL.InputFormula.exists_input
#print axioms ATL.InputFormula.decode_encode
#print axioms ATL.InputFormula.check_correct
#print axioms ATL.InputFormula.finiteSatisfiable_iff
#print axioms ATL.Candidate.represents
#print axioms ATL.Candidate.accepts_iff
#print axioms ATL.Candidate.finiteSatisfiable_iff
#print axioms ATL.CandidateSearch.search_sound
#print axioms ATL.CandidateSearch.search_complete
#print axioms ATL.CandidateSearch.finiteSatisfiable_iff_found
#print axioms ATL.InputFormula.decode_inj
#print axioms ATL.InputFormula.isTautology_correct
#print axioms ATL.InputFormula.derivable_of_isTautology
#print axioms ATL.Certificate.proves_sound
#print axioms ATL.Certificate.refutation_sound
#print axioms ATL.Certificate.derivable_iff_certificate
#print axioms ATL.Certificate.unsatisfiable_iff_refutation
#print axioms ATL.CertificateSearch.search_complete
#print axioms ATL.Satisfiability.check_correct
#print axioms ATL.CTL.Formula.finiteSatisfiable_toInput
#print axioms ATL.CTL.Formula.toInput_payloadBits
#print axioms ATL.TypeElimination.mem_closure_iff
#print axioms ATL.TypeElimination.closure_size
#print axioms ATL.TypeElimination.stateType_isType
#print axioms ATL.TypeElimination.isType_iff_enumerated
#print axioms ATL.TypeElimination.types_length_le
#print axioms ATL.TypeElimination.stateType_nextCompatible
#print axioms ATL.TypeElimination.next_mem_iff
#print axioms ATL.TypeElimination.checkNext_correct

#print axioms ATL.TypeElimination.Voting.unique_coalition
#print axioms ATL.TypeElimination.Voting.refutation_complete
#print axioms ATL.TypeElimination.Voting.grand_negative
#print axioms ATL.TypeElimination.Voting.opposite_label
#print axioms ATL.TypeElimination.Voting.mem_slots
#print axioms ATL.TypeElimination.Voting.mem_slots_negative
#print axioms ATL.TypeElimination.Voting.slots_size
#print axioms ATL.TypeElimination.Voting.chooseSuccessor_sound
#print axioms ATL.TypeElimination.Voting.chooseSuccessor_none
#print axioms ATL.TypeElimination.Voting.local_successor_iff
#print axioms ATL.TypeElimination.Voting.blocking_reply
#print axioms ATL.TypeElimination.Voting.selected_nextCompatible
#print axioms ATL.TypeElimination.Voting.survivesNext_iff
#print axioms ATL.TypeElimination.Voting.survivesNext_realizes
#print axioms ATL.TypeElimination.Voting.matching_successor
#print axioms ATL.TypeElimination.Voting.stateType_survivesNext
#print axioms ATL.TypeElimination.Voting.represented_after_nextRounds
#print axioms ATL.TypeElimination.Voting.Eventuality.layer_correct
#print axioms ATL.TypeElimination.Voting.Eventuality.hasWitness_iff
#print axioms ATL.TypeElimination.Voting.matching_targets
#print axioms ATL.TypeElimination.Voting.Eventuality.reach_hasWitness
#print axioms ATL.TypeElimination.Voting.Eventuality.escape_hasWitness
#print axioms ATL.TypeElimination.passes_iff
#print axioms ATL.TypeElimination.survivors_fixed
#print axioms ATL.TypeElimination.survivor_isType
#print axioms ATL.TypeElimination.represented_in_survivors
#print axioms ATL.TypeElimination.satisfied_has_survivor
#print axioms ATL.TypeElimination.survivor_obligations
#print axioms ATL.TypeElimination.rejects_sound
#print axioms ATL.TypeElimination.Voting.matching_nextCompatible
#print axioms ATL.TypeElimination.Voting.Eventuality.witnessStep_spec
#print axioms ATL.TypeElimination.ScheduledModel.reaches_block
#print axioms ATL.TypeElimination.ScheduledModel.nextCompatible
#print axioms ATL.TypeElimination.ScheduledModel.inside_block
#print axioms ATL.TypeElimination.ScheduledModel.witness_progress
#print axioms ATL.TypeElimination.ScheduledModel.scheduled_induction
#print axioms ATL.TypeElimination.ScheduledModel.labelled_until_iff
#print axioms ATL.TypeElimination.ScheduledModel.labelled_always_iff
#print axioms ATL.TypeElimination.ScheduledModel.truth
#print axioms ATL.TypeElimination.ScheduledModel.survives_iff_satisfied
#print axioms ATL.TypeElimination.ScheduledModel.accepts_iff_satisfiable
#print axioms ATL.TypeElimination.Voting.Eventuality.witnessTable_correct
#print axioms ATL.TypeElimination.Voting.Eventuality.witnessTable_cell_count
#print axioms ATL.TypeElimination.Voting.Eventuality.directions_length_le
#print axioms ATL.TypeElimination.prune_eq_individual
#print axioms ATL.TypeElimination.MatchingCost.cell_spec
#print axioms ATL.TypeElimination.MatchingCost.cell_profile_bound
#print axioms ATL.TypeElimination.MatchingCost.next_spec
#print axioms ATL.TypeElimination.MatchingCost.table_spec

-- Agreement, regrouping of players and general satisfiability.
#print axioms ATL.Formula.baseAtom
#print axioms ATL.TypeElimination.finiteSatisfiable_iff
#print axioms ATL.TypeElimination.accepts_iff_finiteSatisfiable
#print axioms ATL.TypeElimination.rejects_iff_refutation
#print axioms ATL.TypeElimination.zero_players_atom
#print axioms ATL.Satisfiability.check_iff_accepts
#print axioms ATL.Satisfiability.check_eq_not_rejects
#print axioms ATL.Satisfiability.check_base_independent
#print axioms ATL.Formula.renamePlayers_id
#print axioms ATL.Formula.support_renamePlayers
#print axioms ATL.Formula.satisfies_renamePlayers
#print axioms ATL.Formula.satisfies_dummy_extension
#print axioms ATL.Formula.exists_regrouping
#print axioms ATL.Formula.rename_finiteSatisfiable
#print axioms ATL.Formula.tight_iff
#print axioms ATL.Formula.general_iff_strict
#print axioms ATL.Formula.strict_extensions_iff
#print axioms ATL.Formula.general_iff_one_more
#print axioms ATL.Formula.empty_support
#print axioms ATL.InputFormula.decode_withOutsider
#print axioms ATL.InputFormula.checkGeneral_correct
#print axioms ATL.Examples.PlayerSupport.not_tight
#print axioms ATL.Examples.PlayerSupport.general
#print axioms ATL.Examples.PlayerSupport.separation
#print axioms ATL.Model.bundlePlayers_dummy
#print axioms ATL.Model.outcome_bundlePlayers_iff
#print axioms ATL.Model.enforces_bundlePlayers_iff
#print axioms ATL.Model.cpre_bundlePlayers_iff

section
open ATL
open ATL.TypeElimination

-- (certificate answer, rejection flag) for an atom, a contradiction and nested X.
/-- info: [(true, false), (false, true), (true, false)] -/
#guard_msgs in
#eval
  let a : InputFormula 1 1 := .atom 0
  let impossible := InputFormula.neg (.disj (.neg a) (.neg (.neg a)))
  let nested := InputFormula.next #v[false] (.next #v[true] a)
  [a, impossible, nested].map fun f => (Satisfiability.check (by decide) 0 f, rejects f)

example : rejects (.atom 0 : InputFormula 0 1) = false ∧
    ¬ FiniteSatisfiable (InputFormula.atom 0 : InputFormula 0 1).decode :=
  zero_players_atom 0

-- Supplied rejection, general acceptance and the empty namespace.
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let a : InputFormula 1 1 := .atom 0
  let pos := InputFormula.next #v[true] a
  let neg := InputFormula.next #v[true] (.neg a)
  let gap := InputFormula.neg (.disj pos neg)
  (rejects gap, gap.checkGeneral, (InputFormula.atom 0 : InputFormula 0 1).checkGeneral)
end

-- Co-strategies, image-finite positional truth and boundary tests.
#print axioms ATL.Game.project_liftMove
#print axioms ATL.Game.project_liftStrategy
#print axioms ATL.Game.completionOutcome_iff
#print axioms ATL.Game.liftStrategy_outcome_iff
#print axioms ATL.Game.coPlay_joint
#print axioms ATL.Game.jointPlay_iff
#print axioms ATL.Game.coPlay_outcomes
#print axioms ATL.Game.coPlay_liftStrategy
#print axioms ATL.Game.coOutcome_iff_exists_coPlay
#print axioms ATL.Game.dpre_iff
#print axioms ATL.Game.not_cpre_iff_dpre
#print axioms ATL.Game.not_safe_least
#print axioms ATL.Game.not_reachUntil_greatest
#print axioms ATL.Game.responseOutcome_iff
#print axioms ATL.Game.response_cpre_iff
#print axioms ATL.Game.response_reach_of_not_safe
#print axioms ATL.Game.not_safe_iff_coStrategy
#print axioms ATL.Game.not_reachUntil_positional
#print axioms ATL.Game.not_reachUntil_iff_coStrategy
#print axioms ATL.Game.coStrategy_iff_completion
#print axioms ATL.Model.not_satisfies_next_iff_completion
#print axioms ATL.Model.not_satisfies_always_iff_completion
#print axioms ATL.Model.not_satisfies_until_iff_completion
#print axioms ATL.Game.predecessor_stage
#print axioms ATL.Game.reachUntil_iff_exists_layer
#print axioms ATL.Game.responseGame_imageFinite
#print axioms ATL.Game.not_safe_positional
#print axioms ATL.Model.satisfiesPositional_eq_of_imageFinite
#print axioms ATL.FiniteClock.step_yes
#print axioms ATL.FiniteClock.step_no
#print axioms ATL.FiniteClock.until_yes
#print axioms ATL.FiniteClock.until_no
#print axioms ATL.FiniteClock.release_yes
#print axioms ATL.FiniteClock.release_no
#print axioms ATL.FiniteClock.always_succ
#print axioms ATL.FiniteClock.safe_iff_all_clocks
#print axioms ATL.FiniteClock.policy_wins
#print axioms ATL.FiniteClock.verifier_iff_region
#print axioms ATL.FiniteClock.falsifier_iff_not_region
#print axioms ATL.FiniteClock.verifier_always
#print axioms ATL.FiniteClock.verifier_until
#print axioms ATL.FiniteClock.region_eq_satisfies
#print axioms ATL.FiniteClock.verifier_iff_positional
#print axioms ATL.FiniteClock.falsifier_iff_not_positional
#print axioms ATL.FiniteClock.verifier_false
#print axioms ATL.FiniteClock.verifier_eventually
#print axioms ATL.Model.not_always_iff_positional_completion
#print axioms ATL.Model.not_until_iff_positional_completion
#print axioms ATL.Examples.MergedOutcomes.coOutcome_intersection_gap
#print axioms ATL.Examples.InfiniteBranching.eventual
#print axioms ATL.Examples.InfiniteBranching.delay_after
#print axioms ATL.Examples.InfiniteBranching.no_finite_layer
#print axioms ATL.Examples.InfiniteBranching.not_imageFinite
#print axioms ATL.Examples.SafetyWitnesses.separate_safety
#print axioms ATL.Model.always_mp_shared
#print axioms ATL.Model.always_mp_of_empty
#print axioms ATL.Game.untilLayer_succ
#print axioms ATL.Model.satisfiesPositional_eq_of_until

-- A target at time zero precludes blocking, even if the guard is false.
example {Agent State : Type} (G : ATL.Game Agent State) (A : Agent → Prop) (s : State) :
    ¬ ∃ R : G.CoStrategy A, ∀ u, G.CoOutcome A s R u →
      ∀ i, (fun _ : State => True) (u i) → ∃ j < i, ¬ (fun _ : State => False) (u j) := by
  intro block
  have lose := (G.not_reachUntil_iff_coStrategy A (fun _ => False) (fun _ => True) s).mpr block
  exact lose ((G.reachUntil_unfold ..).mpr (.inl trivial))

-- Formula words, exact support, decisions and transfers.
#print axioms ATL.Encoding.putHeader_append
#print axioms ATL.Encoding.putHeader_length
#print axioms ATL.Encoding.readHeader_putHeader
#print axioms ATL.Encoding.readHeader_iff
#print axioms ATL.Encoding.indexWidth_pos
#print axioms ATL.Encoding.indexWidth_fits
#print axioms ATL.Encoding.indexWidth_le_iff
#print axioms ATL.Encoding.putIndex_append
#print axioms ATL.Encoding.putIndex_length
#print axioms ATL.Encoding.readIndex_putIndex
#print axioms ATL.Encoding.readIndex_iff
#print axioms ATL.Encoding.readMask_iff
#print axioms ATL.Encoding.readMask_append
#print axioms ATL.Encoding.putTree_append
#print axioms ATL.Encoding.putTree_length
#print axioms ATL.Encoding.nodes_le_payload
#print axioms ATL.Encoding.readTreeAux_putTree
#print axioms ATL.Encoding.readTreeAux_sound
#print axioms ATL.Encoding.readTree_putTree
#print axioms ATL.Encoding.readTree_iff
#print axioms ATL.Encoding.putTree_inj
#print axioms ATL.Encoding.ctl_payload_length
#print axioms ATL.Encoding.FormulaInput.atoms_pos
#print axioms ATL.Encoding.putFormula_eq
#print axioms ATL.Encoding.encodeFormula_length
#print axioms ATL.Encoding.readFormula_encode
#print axioms ATL.Encoding.readFormula_iff
#print axioms ATL.Encoding.decodeFormula_iff
#print axioms ATL.Encoding.decodeFormula_encode
#print axioms ATL.Encoding.decodeFormula_none_iff
#print axioms ATL.Encoding.encodeFormula_prefix
#print axioms ATL.Encoding.decodeFormula_trailing
#print axioms ATL.InputFormula.mentions_iff
#print axioms ATL.InputFormula.mem_namedPlayers
#print axioms ATL.InputFormula.namedPlayers_nodup
#print axioms ATL.InputFormula.namedPlayers_length_le
#print axioms ATL.InputFormula.compact_exact
#print axioms ATL.InputFormula.compact_iff
#print axioms ATL.InputFormula.checkTight_correct
#print axioms ATL.InputFormula.compact_payload_le
#print axioms ATL.Encoding.onFormula_iff
#print axioms ATL.Encoding.onFormula_encode
#print axioms ATL.Encoding.FormulaInput.sat_iff
#print axioms ATL.Encoding.suppliedSAT_iff
#print axioms ATL.Encoding.fixedSAT_iff
#print axioms ATL.Encoding.tightSAT_iff
#print axioms ATL.Encoding.generalSAT_iff
#print axioms ATL.Encoding.encodeFormula_neg_length
#print axioms ATL.Encoding.mapFormula_encode
#print axioms ATL.Encoding.negateWord_encode
#print axioms ATL.Encoding.finiteValid_iff_neg_unsat
#print axioms ATL.Encoding.fixedValid_iff
#print axioms ATL.Encoding.invalid_rejected
#print axioms ATL.Encoding.fixedSAT_ctl
#print axioms ATL.InputFormula.maskCount_le_nodes
#print axioms ATL.InputFormula.withOutsider_payload
#print axioms ATL.Encoding.encodeFormula_tight_le
#print axioms ATL.Encoding.encodeFormula_general_length
#print axioms ATL.Encoding.tightSAT_transfer
#print axioms ATL.Encoding.generalSAT_transfer
#print axioms ATL.Encoding.mapFormula_lengths
#print axioms ATL.Encoding.fixedWellFormed_iff
#print axioms ATL.Encoding.fixedValid_encode
#print axioms ATL.Encoding.negateOrTruth_wellFormed
#print axioms ATL.Encoding.not_fixedSAT_eq_fixedValid
#print axioms ATL.Encoding.fixedValid_eq_not_fixedSAT
#print axioms ATL.Encoding.negateOrTruth_length

namespace BinaryRegression
open ATL ATL.Encoding

-- A hand-specified word with all six constructors, all three atom indices,
-- distinct coalition masks and the unused atom code 11 excluded.
private def sample : FormulaInput :=
  ⟨2, 3, .until #v[true, false] (.always #v[false, true] (.atom 2))
    (.disj (.neg (.atom 1)) (.next #v[true, true] (.atom 0)))⟩

private def bits (s : String) : Word := s.toList.map (· == '1')

example : encodeFormula sample = bits "1101110101101000100010010001000010111100000" := by decide

example : decodeFormula (bits "1101110101101000100010010001000010111100000") = some sample := by
  rw [decodeFormula_iff]
  decide

-- Structural rejection, independent of the mathematical decision.
-- Unterminated header, zero atoms, invalid index for p=1 and p=3,
-- unused tags, short mask, missing operand, trailing bit.
example :
    ["1", "1000000", "10100001", "10111000011", "1010110",
      "1010111", "110100111", "10100100000", "101000000"].all
      (fun s => (decodeFormula (bits s)).isNone) = true := by decide

-- Index 2 out of 3 uses big-endian 10. Only the prefix is consumed.
example : readIndex 3 [true, false, true] = some (2, [true]) := by decide
example : readIndex 3 [true, true] = none := by decide
example : readMask 2 [true] = none := by decide

-- The two children mention different players. Each keeps its own bit
-- in the same compact signature, with the unused slots 0 and 2 removed.
example :
    let f : InputFormula 4 1 := .disj (.next #v[false,true,false,false] (.atom 0))
      (.always #v[false,false,false,true] (.atom 0))
    encodeFormula (FormulaInput.tight ⟨4,1,f⟩) =
      encodeFormula ⟨2,1,.disj (.next #v[true,false] (.atom 0)) (.always #v[false,true] (.atom 0))⟩ :=
  by decide

/-- info: (true, false, false, true) -/
#guard_msgs in
#eval
  let a : InputFormula 2 1 := .atom 0
  let gap := InputFormula.neg (.disj (.next #v[false,true] a) (.next #v[false,true] (.neg a)))
  let w := encodeFormula ⟨2,1,gap⟩
  (suppliedSAT w, fixedSAT 1 w, tightSAT w, generalSAT w)

/-- info: (false, false, true, false) -/
#guard_msgs in
#eval
  let w := encodeFormula ⟨0,1,.atom 0⟩
  (suppliedSAT w, tightSAT w, generalSAT w, fixedValid 0 w)

/-- info: (true, false, false, false) -/
#guard_msgs in
#eval
  let a : InputFormula 1 1 := .atom 0
  let w := encodeFormula ⟨1,1,.disj a (.neg a)⟩
  (fixedValid 1 w, fixedValid 2 w, fixedValid 1 (w ++ [false]), fixedSAT 1 (negateWord w))

-- A failed parse and a wrong signature both receive the valid fallback.
example :
    negateOrTruth 1 [] = encodeFormula (truthInput 1) ∧
    negateOrTruth 1 (encodeFormula sample) = encodeFormula (truthInput 1) := by
  decide

end BinaryRegression

-- Binary pointed games and the word-level model checker.
#print axioms ATL.Encoding.Block.roundTrip
#print axioms ATL.Encoding.Block.seq_bits
#print axioms ATL.Encoding.mem_fullProfiles
#print axioms ATL.Encoding.fullProfiles_succ
#print axioms ATL.Encoding.fullProfiles_nodup
#print axioms ATL.Encoding.fullProfiles_length
#print axioms ATL.Encoding.entries_pos
#print axioms ATL.Encoding.fits_iff
#print axioms ATL.Encoding.tableBlock_order
#print axioms ATL.Encoding.tableBlock_length
#print axioms ATL.Encoding.rowCapacity
#print axioms ATL.Encoding.readRow_iff
#print axioms ATL.Encoding.GameInput.check_correct
#print axioms ATL.Encoding.readGame_iff
#print axioms ATL.Encoding.decodeGame_iff
#print axioms ATL.Encoding.decodeGame_encode
#print axioms ATL.Encoding.decodeGame_none_iff
#print axioms ATL.Encoding.decodeGame_trailing
#print axioms ATL.Encoding.modelCheck_iff
#print axioms ATL.Encoding.modelCheck_encode
#print axioms ATL.Encoding.fromCGS_game
#print axioms ATL.Encoding.modelCheck_fromCGS
#print axioms ATL.Encoding.Block.seq_length
#print axioms ATL.Encoding.GameRow.bits_length
#print axioms ATL.Encoding.encodeGame_length

namespace PointedRegression
open ATL.Encoding

private def bits (s : String) : Word := s.toList.map (· == '1')

-- State 0 has two by three actions. The first player can force p in
-- one step by choosing action 1. The second player cannot.
private def gameBits := bits "110101100" ++ bits "01101110000111" ++ bits "110101"
private def yes := gameBits ++ bits "011100000"
private def no := gameBits ++ bits "011010000"

#guard modelCheck yes
#guard modelCheck no == false
#guard (decodeGame no).isSome
#guard (decodeGame yes).map encodeGame == some yes
#guard (decodeGame (yes ++ [false])).isNone
#guard (decodeGame (yes.take 37)).isNone

-- Zero player, atom or state count, bad initial index, empty menu,
-- unused successor code for q = 1, and a second formula header.
#guard [bits "01010001000000", bits "10010001000000", bits "10100001000000",
    bits "101010101000000", bits "10101000000000", bits "101010001010000",
    bits "1010100010010100000"].all (fun w => (decodeGame w).isNone)

-- A 64-player row claims 2^64 entries but supplies only four bits.
#guard (readRow 64 1 1 ([false] ++ (List.replicate 64 (bits "110")).flatten ++
  bits "0000")).isNone

end PointedRegression

-- Deterministic time and complement closure.
#print axioms ATL.Complexity.Machine.initialTape_get
#print axioms ATL.Complexity.Machine.initialTape_blank
#print axioms ATL.Complexity.Machine.tick_halted
#print axioms ATL.Complexity.Machine.tick_tape
#print axioms ATL.Complexity.Machine.head_bound
#print axioms ATL.Complexity.Machine.tape_outside
#print axioms ATL.Complexity.Machine.run_frozen
#print axioms ATL.Complexity.Machine.persists
#print axioms ATL.Complexity.Machine.unique_answer
#print axioms ATL.Complexity.Machine.firstHalt_zero
#print axioms ATL.Complexity.Machine.firstHalt_unique
#print axioms ATL.Complexity.Machine.observe_iff
#print axioms ATL.Complexity.Machine.decidesWithin_iff
#print axioms ATL.Complexity.Machine.DecidesWithin.mono
#print axioms ATL.Complexity.Machine.DecidesWithin.accepts
#print axioms ATL.Complexity.Machine.DecidesWithin.rejects
#print axioms ATL.Complexity.Machine.flip_tick
#print axioms ATL.Complexity.Machine.flip_run
#print axioms ATL.Complexity.Machine.flip_observe
#print axioms ATL.Complexity.Machine.flip_firstHalt
#print axioms ATL.Complexity.Machine.DecidesWithin.flip
#print axioms ATL.Complexity.DTime.complement_closed
#print axioms ATL.Complexity.InP.complement_closed
#print axioms ATL.Complexity.InEXPTIME.complement_closed
#print axioms ATL.Complexity.DTime.mono
#print axioms ATL.Complexity.absorb_coefficient
#print axioms ATL.Complexity.InP.of_bound
#print axioms ATL.Complexity.InEXPTIME.of_bound
#print axioms ATL.Complexity.InP.inEXPTIME

namespace MachineRegression
open ATL.Complexity

-- State 0 reads the first input cell. States 1 and 2 halt.
private def first : Machine 3 1 where
  start := 0
  answer q := if q = 0 then none else some (q = 1)
  transition _ s := ⟨match s with | .input true => 1 | _ => 2, .work 0, .left⟩

private def startsOne : Language := fun w => w.head? = some true

private theorem first_correct : first.DecidesWithin startsOne (fun _ => 1) := by
  rw [Machine.decidesWithin_iff]
  intro w
  cases w with
  | nil => exact ⟨false,rfl,by simp [startsOne]⟩
  | cons b w =>
    cases b
    · exact ⟨false,rfl,by simp [startsOne]⟩
    · exact ⟨true,rfl,by simp [startsOne]⟩

example : first.flip.DecidesWithin (complement startsOne) (fun _ => 1) := first_correct.flip

example : InP startsOne := ⟨0,3,1,first,first_correct⟩

example : first.FirstHalt [] 1 false :=
  ⟨rfl, fun s h => by simpa only [show s = 0 by omega] using (show first.observe [] 0 = none from rfl)⟩

example : first.observe [] 0 = none := rfl
example : (first.run [true] 1).head = -1 := rfl
example : (first.run [true] 1).tape 0 = .work 0 := rfl
example : (first.run [true] 1).tape (-1) = .blank := rfl
example : (first.run [true,false] 1).tape 1 = .input false := rfl

private def immediate : Machine 3 1 := { first with start := 1 }

example (w : List Bool) : immediate.FirstHalt w 0 true :=
  (immediate.firstHalt_zero w true).mpr rfl

example (w : List Bool) (t : Nat) : immediate.run w t = immediate.initial w :=
  immediate.run_frozen (t := 0) (b := true) rfl (Nat.zero_le _)

private def loop : Machine 1 0 where
  start := 0
  answer _ := none
  transition _ s := ⟨0,s,.right⟩

example (L : Language) (T : Nat → Nat) : ¬ loop.DecidesWithin L T := by
  intro h
  obtain ⟨_,_,_,halt,_⟩ := h []
  have e := halt.1
  change none = some _ at e
  contradiction

end MachineRegression

-- Local simulation and backward cell claims.
#print axioms ATL.Complexity.Config.row_control
#print axioms ATL.Complexity.Config.row_legal
#print axioms ATL.Complexity.Row.legal_iff
#print axioms ATL.Complexity.Config.row_injective
#print axioms ATL.Complexity.Machine.update_row
#print axioms ATL.Complexity.Machine.update_legal
#print axioms ATL.Complexity.Machine.evolution_eq
#print axioms ATL.Complexity.Machine.evolution_legal
#print axioms ATL.Complexity.Machine.update_halted
#print axioms ATL.Complexity.Layout.claim_iff
#print axioms ATL.Complexity.Machine.line_claim_iff
#print axioms ATL.Complexity.Machine.line_claim_unique
#print axioms ATL.Complexity.Machine.marked_claim_iff
#print axioms ATL.Complexity.Machine.line_reports_iff
#print axioms ATL.Complexity.Machine.line_reports_firstHalt
#print axioms ATL.Complexity.Machine.DecidesWithin.local_accepts
#print axioms ATL.Complexity.Machine.DecidesWithin.local_rejects

namespace LocalRegression
open ATL.Complexity

-- On the empty tape write a mark, move in the selected direction and
-- accept. A second tick would overwrite the target if halting were ignored.
private def mark (d : Motion) : Machine 2 1 where
  start := 0
  answer q := if q = 0 then none else some true
  transition _ _ := ⟨1,.work 0,d⟩

example : (mark .right).evolution [] 1 0 = ⟨.work 0,none⟩ := rfl
example : (mark .right).evolution [] 1 1 = ⟨.blank,some 1⟩ := rfl
example : (mark .left).evolution [] 1 (-1) = ⟨.blank,some 1⟩ := rfl
example : (mark .stay).evolution [] 1 0 = ⟨.work 0,some 1⟩ := rfl
example : (mark .right).evolution [false,true] 2 1 = ⟨.input true,some 1⟩ := rfl

example (d : Motion) : ¬ ((mark d).line []).Reports (mark d) 0 false := by
  rw [Machine.line_reports_iff]
  intro h
  change none = some false at h
  contradiction

example : ((mark .left).line []).Reports (mark .left) 1 true :=
  (Machine.line_reports_iff ..).mpr rfl

example : ¬ ((mark .right).line []).Claim (mark .right) 1 0 ⟨.work 0,some 1⟩ := by
  rw [Machine.marked_claim_iff]
  exact fun h => (by decide : (0 : Int) ≠ 1) h.2.1

-- A row carrying control at every position violates uniqueness.
example :
    ¬ Row.Legal (fun _ : Int => (⟨.blank,some 0⟩ : Cell 2 1)) := by
  rintro ⟨h,q,H⟩
  have bad := H (h+1)
  simp at bad
  omega

end LocalRegression

-- Finite circular simulation and deadlines.
#print axioms ATL.Complexity.Circular.width_clock
#print axioms ATL.Complexity.Circular.addr_pos
#print axioms ATL.Complexity.Circular.pos_injective
#print axioms ATL.Complexity.Circular.pos_addr
#print axioms ATL.Complexity.Circular.addr_injective
#print axioms ATL.Complexity.Circular.left_val
#print axioms ATL.Complexity.Circular.right_val
#print axioms ATL.Complexity.Circular.left_right
#print axioms ATL.Complexity.Circular.right_left
#print axioms ATL.Complexity.Circular.left_boundary
#print axioms ATL.Complexity.Circular.right_boundary
#print axioms ATL.Complexity.Machine.outside_blank
#print axioms ATL.Complexity.Machine.circle_seed
#print axioms ATL.Complexity.Machine.circularRun_eq
#print axioms ATL.Complexity.Machine.circularRun_addr
#print axioms ATL.Complexity.Machine.circularRun_blank
#print axioms ATL.Complexity.Machine.circularRun_control
#print axioms ATL.Complexity.Machine.circle_claim_iff
#print axioms ATL.Complexity.Machine.circle_line_claim
#print axioms ATL.Complexity.Machine.circle_reports_iff
#print axioms ATL.Complexity.Machine.circle_reports_firstHalt
#print axioms ATL.Complexity.Machine.DecidesWithin.circular_accepts
#print axioms ATL.Complexity.Machine.DecidesWithin.circular_rejects
#print axioms ATL.Complexity.Circular.bits_spec
#print axioms ATL.Complexity.Circular.bits_minimal
#print axioms ATL.Complexity.Circular.exponential_spec
#print axioms ATL.Complexity.Machine.DecidesWithin.explicit_reports
#print axioms ATL.Complexity.Machine.DecidesWithin.exponential_reports

namespace CircularRegression
open ATL.Complexity ATL.Complexity.Circular

-- Visit -1, return to zero, then halt with the input bit erased.
private def back : Machine 3 1 where
  start := 0
  answer q := if q = 2 then some false else none
  transition q _ := if q = 0 then ⟨1,.blank,.left⟩ else ⟨2,.work 0,.right⟩

example : left (0 : Index 3) = 15 := by decide
example : right (15 : Index 3) = 0 := by decide
example : pos (8 : Index 3) = -8 := by decide
example : addr 3 (-1) = 15 := by decide
example : bits 0 0 = 1 ∧ bits 3 4 = 3 ∧ bits 7 3 = 3 := by decide
example : back.circularRun 0 [] 0 0 = ⟨.blank,some 0⟩ := by decide
example : back.circularRun 3 [true] 1 15 = ⟨.blank,some 1⟩ := by decide
example : back.circularRun 3 [true] 2 0 = ⟨.blank,some 2⟩ := by decide
example : back.circularRun 3 [true] 3 15 = ⟨.work 0,none⟩ := by decide
example : back.circularRun 3 [true] 3 8 = ⟨.blank,none⟩ := by decide
example : (back.circle 3 [true]).Reports back 3 false := by
  rw [back.circle_reports_iff (by decide) (by decide)]
  rfl

-- Beyond the clock, four right moves wrap a width-four tape back to zero.
private def walk : Machine 1 0 where
  start := 0
  answer _ := none
  transition _ s := ⟨0,s,.right⟩

#guard (walk.circularRun 0 [] 4 0).control == some 0
#guard ((walk.run [] 4).row 0).control == none

end CircularRegression

-- Fixed-query reachability on finite cell claims.
#print axioms ATL.Complexity.ClaimGame.inactive
#print axioms ATL.Complexity.ClaimGame.turnBased
#print axioms ATL.Complexity.ClaimGame.proposer_step
#print axioms ATL.Complexity.ClaimGame.challenger_step
#print axioms ATL.Complexity.ClaimGame.rank_step
#print axioms ATL.Complexity.ClaimGame.sink_by_deadline
#print axioms ATL.Complexity.ClaimGame.wins_win
#print axioms ATL.Complexity.ClaimGame.not_wins_lose
#print axioms ATL.Complexity.ClaimGame.wins_challenge
#print axioms ATL.Complexity.ClaimGame.wins_zero
#print axioms ATL.Complexity.ClaimGame.wins_succ
#print axioms ATL.Complexity.ClaimGame.wins_claim
#print axioms ATL.Complexity.ClaimGame.wins_root
#print axioms ATL.Complexity.ClaimGame.query_iff
#print axioms ATL.Complexity.ClaimGame.query_root
#print axioms ATL.Complexity.ClaimGame.machine_iff
#print axioms ATL.Complexity.ClaimGame.reduction
#print axioms ATL.Complexity.ClaimGame.impossible_claim
#print axioms ATL.Complexity.ClaimGame.of_inP

namespace ClaimRegression
open ATL.Complexity ATL.Complexity.ClaimGame

private def halt (b : Bool) : Machine 1 0 :=
  ⟨0,fun _ => some b,fun _ s => ⟨0,s,.stay⟩⟩

private def blank : Cell 1 0 := ⟨.blank,none⟩
private def headCell : Cell 1 0 := ⟨.blank,some 0⟩
private def wrong : Cell 1 0 := ⟨.input true,none⟩
private def board := (halt true).circle 1 []

example : (model (halt true) ((halt true).circle 0 [])).Satisfies query .root :=
  (machine_iff _ _ (by decide)).mpr rfl

example : ¬ (model (halt false) ((halt false).circle 1 [])).Satisfies query .root := by
  rw [machine_iff _ _ (by decide)]
  intro h
  change some false = some true at h
  contradiction

-- A triple can yield the right center while lying about the left cell.
example : step (halt true) board (.claim 1 0 headCell) (wrong,headCell,blank) =
    .challenge 0 0 (wrong,headCell,blank) := by decide

example : ¬ Wins (halt true) board (.challenge 0 0 (wrong,headCell,blank)) := by
  rw [wins_challenge]
  intro h
  have bad := (wins_zero ..).mp h.1
  exact (by decide : board.seed (board.left 0) ≠ wrong) bad

example : Wins (halt true) board (.challenge 0 0 (blank,headCell,blank)) := by
  rw [wins_challenge]
  exact ⟨(wins_zero ..).mpr (by decide), (wins_zero ..).mpr (by decide),
    (wins_zero ..).mpr (by decide)⟩

example : step (halt true) board (.claim 1 0 headCell) (blank,blank,blank) = .lose := by decide

example : step (halt false) ((halt false).circle 1 []) .root (0,.blank,0) = .lose := by decide

example : step (halt true) board .lose () = .lose ∧
    step (halt true) board .win () = .win := ⟨rfl,rfl⟩

end ClaimRegression

-- Numbered claim games and exact sizes.
#print axioms ATL.Complexity.Numbering.decode_encode
#print axioms ATL.Complexity.Numbering.encode_decode
#print axioms ATL.Complexity.Numbering.bisimulation
#print axioms ATL.Complexity.ClaimGame.numbered_turnBased
#print axioms ATL.Complexity.ClaimGame.numbered_satisfies
#print axioms ATL.Complexity.ClaimGame.input_game
#print axioms ATL.Complexity.ClaimGame.word_iff
#print axioms ATL.Complexity.ClaimGame.word_reduction
#print axioms ATL.Complexity.Numbering.weight_const
#print axioms ATL.Complexity.Numbering.weight_sum
#print axioms ATL.Complexity.ClaimGame.row_product
#print axioms ATL.Complexity.ClaimGame.transition_count
#print axioms ATL.Complexity.ClaimGame.row_size
#print axioms ATL.Complexity.ClaimGame.word_length

namespace NumberingRegression
open ATL.Complexity ATL.Complexity.ClaimGame ATL.Encoding

private def immediate (b : Bool) : Machine 1 0 :=
  ⟨0,fun _ => some b,fun _ s => ⟨0,s,.stay⟩⟩

private def emptyWord (b : Bool) :=
  encodeGame (input (immediate b) ((immediate b).circle 0 []))

-- Three special states, 24 initial claims and no challenges.
example : stateCount 1 0 0 = 27 ∧ entryCount 1 0 0 = 5198 := by decide
example : (states 1 0 0).encode .root = 0 := by decide
example : (states 1 0 0).decode 1 = .win := by decide
example : (states 1 0 0).decode 2 = .lose := by decide
example : (states 1 0 0).decode 26 = .claim 0 3 ⟨.input true,some 0⟩ := by decide

-- At H = 1 the challenge block starts at 3 + 2 * 8 * 6.
private def blank : Cell 1 0 := ⟨.blank,none⟩
example : (states 1 0 1).decode 99 = .challenge 0 0 (blank,blank,blank) := by decide
example : (states 1 0 1).encode (.challenge 0 0 (blank,blank,blank)) = 99 := by decide
example : (symbols 2).decode 4 = .work 1 := by decide
example : branches.decode 2 = .right := by decide

-- Different joint moves at time zero have the same target.
private def S := numbered (immediate true) ((immediate true).circle 0 [])
example : S.moveCount 3 0 = 216 ∧ S.moveCount 3 1 = 1 := by decide
example : S.transition 3 (fun _ => ⟨0,by apply S.moves_pos⟩) =
    S.transition 3 (fun i => ⟨S.moveCount 3 i - 1,Nat.sub_lt (S.moves_pos ..) (by decide)⟩) := by
  rfl

#guard (emptyWord true).length == 31357
#guard (decodeGame (emptyWord false)).isSome
#guard modelCheck (emptyWord true)
#guard !(modelCheck (emptyWord false))

example (b : Bool) : modelCheck (emptyWord b) = true ↔ b = true := by
  unfold emptyWord
  rw [word_iff, (immediate b).circle_reports_iff (w := []) (H := 0) (t := 0) (by decide) (by decide)]
  change some b = some true ↔ _
  simp

#guard (List.finRange (stateCount 1 1 1)).all fun i =>
  (states 1 1 1).encode ((states 1 1 1).decode i) == i

end NumberingRegression

-- One-way output, visited work cells and configuration bounds.
#print axioms ATL.Complexity.Transducer.read_left
#print axioms ATL.Complexity.Transducer.read_bit
#print axioms ATL.Complexity.Transducer.read_right
#print axioms ATL.Complexity.Transducer.frozen
#print axioms ATL.Complexity.Transducer.firstHalt_unique
#print axioms ATL.Complexity.Transducer.output_length
#print axioms ATL.Complexity.Transducer.continuation
#print axioms ATL.Complexity.Transducer.no_repeat
#print axioms ATL.Complexity.Transducer.space_mono
#print axioms ATL.Complexity.Transducer.head_lt
#print axioms ATL.Complexity.Transducer.head_step
#print axioms ATL.Complexity.Transducer.visited_iff
#print axioms ATL.Complexity.Transducer.blank_outside
#print axioms ATL.Complexity.Transducer.Computes.unique
#print axioms ATL.Complexity.Transducer.time_bound
#print axioms ATL.Complexity.Transducer.capacity_poly
#print axioms ATL.Complexity.Transducer.Computes.poly_time
#print axioms ATL.Complexity.LogSpaceMap.poly_length
#print axioms ATL.Complexity.Transducer.copy_space
#print axioms ATL.Complexity.Transducer.copy_prefix
#print axioms ATL.Complexity.Transducer.copy_result
#print axioms ATL.Complexity.LogSpaceMap.identity
#print axioms ATL.Complexity.LogSpaceReduces.refl
#print axioms ATL.Complexity.ClaimGame.fixed_iff
#print axioms ATL.Complexity.ClaimGame.hard_of_writer

namespace WriterRegression
open ATL.Complexity ATL.Complexity.Transducer

example : read [] 0 = .left ∧ read [] 1 = .right := by decide
example : shift (w := []) 0 .left = 0 ∧ shift (w := []) 1 .right = 1 := by decide
example : copy.FirstHalt [] 2 := (copy_result []).1
#guard copy.output [true,false,true,false] 20 == [true,false,true,false]

-- Visiting blank cells costs space even if no bit is emitted.
private def walk : Transducer 1 0 :=
  ⟨0,fun _ => false,fun _ _ s => ⟨0,.stay,s,.right,none⟩⟩

example : walk.space [] 4 = 5 ∧ walk.output [] 4 = [] := by decide

private def stopped : Transducer 1 0 :=
  ⟨0,fun _ => true,fun _ _ _ => ⟨0,.right,.input true,.right,some true⟩⟩

example : stopped.FirstHalt [] 0 := ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
example : stopped.output [] 3 = [] ∧ stopped.space [] 3 = 1 := by decide

-- The stream grows even though the same internal configuration recurs.
private def loop : Transducer 1 0 :=
  ⟨0,fun _ => false,fun _ _ s => ⟨0,.stay,s,.stay,some true⟩⟩

example : loop.run [] 0 = loop.run [] 1 := by
  simp [run,initial,tick,loop,move,shift]

example : loop.output [] 0 ≠ loop.output [] 1 := by decide

end WriterRegression

-- Streaming the numbered claim game.
#print axioms ATL.Encoding.emitIndex_eq
#print axioms ATL.Encoding.owner_order
#print axioms ATL.Complexity.ClaimGame.ownerCount_eq
#print axioms ATL.Complexity.ClaimGame.row_targets
#print axioms ATL.Complexity.ClaimGame.row_fields
#print axioms ATL.Complexity.ClaimGame.Stream.visit_eq
#print axioms ATL.Complexity.ClaimGame.Stream.header_eq
#print axioms ATL.Complexity.ClaimGame.Stream.row_eq
#print axioms ATL.Complexity.ClaimGame.Stream.write_eq
#print axioms ATL.Complexity.ClaimGame.Stream.step_probe
#print axioms ATL.Complexity.ClaimGame.Stream.target_probe
#print axioms ATL.Complexity.ClaimGame.Stream.singleReadRow_eq
#print axioms ATL.Complexity.ClaimGame.Stream.stream_eq
#print axioms ATL.Complexity.ClaimGame.Stream.streamedWord_eq
#print axioms ATL.Complexity.ClaimGame.Stream.hard_of_streamed_writer
#print axioms ATL.Complexity.ClaimGame.Stream.limits
#print axioms ATL.Complexity.ClaimGame.Stream.ceiling_poly
#print axioms ATL.Complexity.ClaimGame.Stream.counter_bits

namespace StreamRegression
open ATL.Encoding ATL.Complexity ATL.Complexity.ClaimGame
open ATL.Complexity.ClaimGame.Stream

private def stopped : Machine 1 0 :=
  ⟨0,fun _ => some true,fun _ s => ⟨0,s,.stay⟩⟩

private def tally (z : Nat) (_ : Bool) := z+1
private def blank : Cell 1 0 := ⟨.blank,none⟩

example : probe [false] (.claim (0 : Fin 2) 0 blank) = some false := rfl
example : probe [true] (.claim (0 : Fin 2) 1 blank) = none := rfl
example : request (.claim (1 : Fin 2) 0 blank) = none := rfl
example : request (.challenge (0 : Fin 1) 0 (blank,blank,blank)) = none := rfl

-- At H = 1 state 3 is a time-zero claim, state 99 the first challenge.
-- The 216 equal targets of the former are all emitted.
#guard singleReadRow (H := 1) stopped tally [] 0 3 == 4 + 216 * 12
#guard singleReadRow (H := 1) stopped tally [] 0 99 == 4 + 3 * 12
#guard write tally stopped (stopped.circle 0 []) 7 == 31357 + 7
#guard stream stopped tally 0 [] 0 == 320527

end StreamRegression

-- Work-tape registers.
#print axioms ATL.Complexity.Transducer.advance_add
#print axioms ATL.Complexity.Transducer.Silent.execution
#print axioms ATL.Complexity.BinaryCounter.width
#print axioms ATL.Complexity.BinaryCounter.test_digits
#print axioms ATL.Complexity.BinaryCounter.zero_iff
#print axioms ATL.Complexity.BinaryCounter.fits
#print axioms ATL.Complexity.BinaryCounter.increment
#print axioms ATL.Complexity.BinaryCounter.overflow_iff
#print axioms ATL.Complexity.BinaryCounter.outside
#print axioms ATL.Complexity.BinaryCounter.frame
#print axioms ATL.Complexity.BinaryCounter.succ_of_no_overflow
#print axioms ATL.Complexity.BinaryCounter.wrap
#print axioms ATL.Complexity.BinaryCounter.segment
#print axioms ATL.Complexity.BinaryCounter.halts

section CounterRegression
open ATL.Complexity ATL.Complexity.BinaryCounter

-- Start two cells from the tape origin, with nonblank neighbours.
private def checkRegister (inc : Bool) (bs out : List Bool) (f : Bool) (steps : Nat) : Bool :=
  let t : Tape := fun _ => .input true
  let i : Transducer.Position [false] := 1
  let x := cfg i 0 2 (layout 2 bs t)
  let y := (machine inc).advance x steps
  y.control == done f && y.head == 2 && y.input == i &&
    (List.range (bs.length + 6)).all fun j => y.tape j == layout 2 out t j

#guard checkRegister true [] [] true 3
#guard checkRegister true [true,true,false,true] [false,false,true,true] false 7
#guard checkRegister true [true,true] [false,false] true 7
#guard checkRegister false [false,false] [false,false] true 7
#guard checkRegister false [false,true] [false,true] false 5

end CounterRegression

-- Transfer of silent segments and register exits.
#print axioms ATL.Complexity.Transducer.Silent.widen
#print axioms ATL.Complexity.Transducer.Silent.transfer
#print axioms ATL.Complexity.Transducer.Silent.realize
#print axioms ATL.Complexity.CounterControl.simulation
#print axioms ATL.Complexity.CounterControl.call
#print axioms ATL.Complexity.CounterControl.test
#print axioms ATL.Complexity.CounterControl.inc
#print axioms ATL.Complexity.CounterControl.test_then_inc
#print axioms ATL.Complexity.CounterControl.run_pair

section ControlRegression
open ATL.Complexity ATL.Complexity.CounterControl

-- From blank tape, emit one bit and prepare a one-bit register.
-- A true zero flag can either return immediately or start increment.
private def branchProgram (b stopOnZero : Bool) : Program 5 where
  start := 8
  exit inc f := if inc then (if f then 12 else 11)
                else if f && stopOnZero then 10 else entry true
  halt q := decide (2 ≤ q.val)
  instruction q _ _ :=
    if q = 0 then ⟨9,.stay,.work 0,.right,some b⟩
    else ⟨entry false,.stay,.input b,.left,none⟩

private def checkBranch (b stopOnZero out : Bool) (q : Fin 13) (k cells : Nat) : Bool :=
  let M := host (branchProgram b stopOnZero)
  let y := M.run [true] k
  y.control == q && M.halt y.control && y.head == 0 && y.input.val == 0 &&
    y.tape 0 == .work 0 && y.tape 1 == .input out && y.tape 2 == .blank &&
    M.output [true] k == [b] && M.space [true] k == cells &&
    (List.range k).all fun j => !(M.halt (M.run [true] j).control)

#guard checkBranch false true false 10 7 3
#guard checkBranch false false true 11 10 3
#guard checkBranch true true false 12 10 3

end ControlRegression

-- Blank-tape input length computation.
#print axioms ATL.Complexity.LengthRegister.high_one
#print axioms ATL.Complexity.LengthRegister.next_value
#print axioms ATL.Complexity.LengthRegister.bits_value
#print axioms ATL.Complexity.LengthRegister.width_mono
#print axioms ATL.Complexity.LengthRegister.width_bound
#print axioms ATL.Complexity.LengthRegister.extend_body
#print axioms ATL.Complexity.LengthRegister.extend
#print axioms ATL.Complexity.LengthRegister.advance_register
#print axioms ATL.Complexity.LengthRegister.consume
#print axioms ATL.Complexity.LengthRegister.install_marker
#print axioms ATL.Complexity.LengthRegister.prefix_run
#print axioms ATL.Complexity.LengthRegister.result
#print axioms ATL.Complexity.LengthRegister.length_logspace

section LengthRegression
open ATL.Complexity ATL.Complexity.LengthRegister

private def checkLength (w bs : List Bool) (k cells : Nat) : Bool :=
  let y := counter.run w k
  counter.halt y.control && y.head == 0 && y.input.val == w.length+1 &&
    y.tape 0 == .work 0 && y.tape (bs.length+1) == .blank &&
    (List.range bs.length).all (fun j => y.tape (j+1) == .input (bs[j]?.getD false)) &&
    counter.output w k == [] && counter.space w k == cells &&
    !(counter.halt (counter.run w (k-1)).control)

#guard checkLength [] [] 2 1
#guard checkLength [false] [true] 9 2
#guard checkLength [true,true] [false,true] 20 3
#guard checkLength [false,true,false] [true,true] 24 3
#guard checkLength [true,true,false,true] [false,false,true] 39 4

end LengthRegression

-- Continuation after length computation.
#print axioms ATL.Complexity.ClaimGame.Stream.measured_capacity
#print axioms ATL.Complexity.Transducer.chain_left
#print axioms ATL.Complexity.Transducer.chain_right
#print axioms ATL.Complexity.Transducer.Simulates.prefix
#print axioms ATL.Complexity.LengthNavigation.legs
#print axioms ATL.Complexity.LengthNavigation.handoff
#print axioms ATL.Complexity.LengthNavigation.unused
#print axioms ATL.Complexity.LengthNavigation.round_trip
#print axioms ATL.Complexity.LengthNavigation.navigation_logspace

section NavigationRegression
open ATL.Complexity ATL.Complexity.LengthNavigation

private def checkTrip (w : List Bool) (k d : Nat) : Bool :=
  let s := k+d+2
  let t := s+d+3
  let y := machine.run w s
  let z := machine.run w t
  y.head == d+2 && y.control == 14 && y.tape (d+2) == .blank &&
    z.head == 0 && z.control == 16 && machine.halt z.control &&
    !(machine.halt (machine.run w (t-1)).control) && machine.output w t == [] &&
    machine.space w t == d+3 && y.input.val == w.length+1 && z.input == y.input &&
    (List.range (d+3)).all (fun j => z.tape j == y.tape j)

#guard checkTrip [] 2 0
#guard checkTrip [true] 9 1
#guard checkTrip [true,false] 20 2
#guard checkTrip [false,true,true] 24 2
#guard checkTrip [true,false,false,true] 39 3

end NavigationRegression

-- Fixed-width extensions on a blank suffix.
#print axioms ATL.Complexity.ScratchBlock.append_block
#print axioms ATL.Complexity.ScratchBlock.append_value
#print axioms ATL.Complexity.ScratchBlock.tail_blank
#print axioms ATL.Complexity.ScratchBlock.preserve
#print axioms ATL.Complexity.ScratchBlock.prepare
#print axioms ATL.Complexity.ScratchBlock.grow
#print axioms ATL.Complexity.ScratchBlock.dispatch
#print axioms ATL.Complexity.ScratchBlock.padding_run
#print axioms ATL.Complexity.ScratchBlock.padding_logspace

section ScratchRegression
open ATL.Complexity ATL.Complexity.ScratchBlock ATL.Complexity.BinaryCounter

private def checkPadding (w : List Bool) (k d c : Nat) : Bool :=
  let m := padding c
  let t := k+d+2*c+7
  let y := m.run w t
  m.halt y.control && !(m.halt (m.run w (t-1)).control) &&
    y.head == d+2 && y.input.val == w.length+1 && m.output w t == [] &&
    m.space w t == d+c+4 && y.tape 0 == .work 0 && y.tape (d+1) == .blank &&
    y.tape (d+2) == .work 0 && y.tape (d+c+3) == .blank &&
    (List.range d).all (fun j => y.tape (j+1) == .input (w.length.testBit j)) &&
    (List.range c).all (fun j => y.tape (d+3+j) == .input false)

#guard checkPadding [] 2 0 0
#guard checkPadding [] 2 0 3
#guard checkPadding [true] 9 1 1
#guard checkPadding [true,false,false,true] 39 3 5

private def checkAppend (bs : List Bool) (c : Nat) : Bool :=
  let i : Transducer.Position [false] := 2
  let t : Tape := fun j => if j < 3 then .input true else .blank
  let x := atCell i c 0 3 (layout 3 bs t)
  let y := (writer c).advance x (2*(bs.length+c)+4)
  let expected := layout 3 (bs ++ List.replicate c false) t
  y.head == 3 && y.input == i && (writer c).halt y.control &&
    (List.range (bs.length+c+6)).all fun j => y.tape j == expected j

#guard checkAppend [true,false,true] 0
#guard checkAppend [true,false,true] 4

end ScratchRegression

-- One zero block per length digit plus padding.
#print axioms ATL.Complexity.LengthNavigation.earliest
#print axioms ATL.Complexity.ScratchLoop.embed
#print axioms ATL.Complexity.ScratchLoop.shuttle
#print axioms ATL.Complexity.ScratchLoop.after_digits
#print axioms ATL.Complexity.ScratchLoop.allocation
#print axioms ATL.Complexity.ScratchLoop.run_allocator
#print axioms ATL.Complexity.ScratchLoop.stream_register

section AllocationRegression
open ATL.Complexity ATL.Complexity.ScratchLoop

private def checkAllocation (w : List Bool) (d c : Nat) : Bool := Id.run do
  let m := allocator c
  let mut y := m.initial w
  let mut high := 0
  let k := c*(d+1)
  for _ in [:30*w.length+20+(d+1)*(2*k+3*d+20)] do
    if m.halt y.control then break
    let (z,b) := m.tick y
    if b.isSome then return false
    high := max high z.head
    y := z
  return m.halt y.control && y.head == d+2 && y.input.val == w.length+1 &&
    high+1 == d+k+4 && y.tape 0 == .work 0 && y.tape (d+1) == .blank &&
    y.tape (d+2) == .work 0 && y.tape (d+k+3) == .blank &&
    (List.range d).all (fun j => y.tape (j+1) == .input (w.length.testBit j)) &&
    (List.range k).all (fun j => y.tape (d+3+j) == .input false)

#guard checkAllocation [] 0 0
#guard checkAllocation [] 0 3
#guard checkAllocation [true] 1 0
#guard checkAllocation [false,true] 2 2
#guard checkAllocation [true,false,true] 2 1
#guard checkAllocation (List.replicate 8 false) 4 3

end AllocationRegression

-- Adjacent equal-width registers.
#print axioms ATL.Complexity.ScratchBlock.before_pair
#print axioms ATL.Complexity.ScratchBlock.prepareAt
#print axioms ATL.Complexity.ScratchLoop.shuttleAt
#print axioms ATL.Complexity.ScratchLoop.blocks
#print axioms ATL.Complexity.ScratchLoop.allocationAt
#print axioms ATL.Complexity.Adjacent.append
#print axioms ATL.Complexity.Adjacent.preserve_source
#print axioms ATL.Complexity.Adjacent.stride
#print axioms ATL.Complexity.Adjacent.fresh
#print axioms ATL.Complexity.Adjacent.earlier
#print axioms ATL.Complexity.Adjacent.initial_bank
#print axioms ATL.Complexity.Adjacent.Ready.next
#print axioms ATL.Complexity.Adjacent.ready_bank
#print axioms ATL.Complexity.Adjacent.stable
#print axioms ATL.Complexity.Adjacent.stream_bank

section AdjacentRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter

-- With an added zero-width register the last delimiter remains unvisited.
private def checkBank (w : List Bool) (c r : Nat) : Bool := Id.run do
  let m := build c r
  let d := if w.isEmpty then 0 else w.length.log2+1
  let k := c*(d+1)
  let endPos := d+2+(r+1)*(k+2)
  let mut y := m.initial w
  let mut high := 0
  for _ in [:30*w.length+10*endPos*endPos] do
    if m.halt y.control then break
    let (z,b) := m.tick y
    if b.isSome then return false
    high := max high z.head
    y := z
  unless m.halt y.control && y.head == d+2+r*(k+2) && y.input.val == w.length+1 &&
      high+1 == (if k == 0 && r > 0 then endPos-1 else endPos) && y.tape 0 == .work 0 && y.tape (d+1) == .blank &&
      (List.range d).all (fun j => y.tape (j+1) == .input (w.length.testBit j)) do
    return false
  for a in [:r+1] do
    let p := d+2+a*(k+2)
    unless y.tape p == .work 0 && y.tape (p+k+1) == .blank &&
        (List.range k).all (fun j => y.tape (p+1+j) == .input false) do
      return false
  return true

#guard checkBank [] 0 3
#guard checkBank [] 2 2
#guard checkBank [true] 0 1
#guard checkBank [false,true] 2 0
#guard checkBank [true,true,false,true] 1 3

private def checkOffset : Bool := Id.run do
  let t : Tape := fun j => if j < 3 then .input true else .blank
  let i : Transducer.Position [false] := 1
  let src := layout 3 [true,false,true] t
  let mut y := cell i extend.start 3 src
  for _ in [:150] do
    if extend.halt y.control then break
    let (z,b) := extend.tick y
    unless b.isNone && z.head >= 3 && z.head <= 12 && z.input == i do return false
    y := z
  return extend.halt y.control && y.head == 8 &&
    (List.range 8).all (fun j => y.tape j == src j) &&
    y.tape 8 == .work 0 && y.tape 12 == .blank &&
    (List.range 3).all (fun j => y.tape (9+j) == .input false)

#guard checkOffset

end AdjacentRegression

-- Bidirectional movement on occupied registers.
#print axioms ATL.Complexity.RegisterMove.stores_of_agreement
#print axioms ATL.Complexity.RegisterMove.bank_valid
#print axioms ATL.Complexity.RegisterMove.Stores.marker
#print axioms ATL.Complexity.RegisterMove.Valid.neighbours
#print axioms ATL.Complexity.RegisterMove.to_right
#print axioms ATL.Complexity.RegisterMove.to_left
#print axioms ATL.Complexity.RegisterMove.visit_legs
#print axioms ATL.Complexity.RegisterMove.visit_run
#print axioms ATL.Complexity.RegisterMove.ready_visit
#print axioms ATL.Complexity.RegisterMove.allocated_visit
#print axioms ATL.Complexity.RegisterMove.Stores.other
#print axioms ATL.Complexity.RegisterMove.Valid.replace

section MoveRegression
open ATL.Complexity ATL.Complexity.RegisterMove ATL.Complexity.BinaryCounter

-- Compare every intermediate configuration with the expected walk.
private def checkMove (p : Nat) (xs ys : List Bool) (right : Bool) : Bool := Id.run do
  let q := p+xs.length+2
  let t := layout q ys (layout p xs (fun _ => .input true))
  let i : Transducer.Position [false,true] := 2
  let mut y := Adjacent.cell i (0 : Fin 3) (if right then p else q) t
  for k in [:xs.length+3] do
    let x := if right then p+k else q-k
    unless y.head == x && !(seek right).halt y.control do return false
    let (z,b) := (seek right).tick y
    unless b.isNone && z.input == i &&
        (List.range (q+ys.length+3)).all (fun j => z.tape j == t j) do return false
    y := z
  return (seek right).halt y.control && y.head == (if right then q else p)

#guard checkMove 0 [] [] false
#guard checkMove 0 [] [] true
#guard checkMove 4 [false,true,false] [true,false,true] false
#guard checkMove 4 [true,true,false] [false,true,true] true

private def checkVisit (w : List Bool) (c r : Nat) : Bool := Id.run do
  let m := (Adjacent.build c (r+1)).chain visit
  let d := if w.isEmpty then 0 else w.length.log2+1
  let k := c*(d+1)
  let q := d+2+(r+1)*(k+2)
  let mut y := m.initial w
  let mut high := 0
  let mut initialSpace := 0
  let mut seen := false
  for _ in [:30*w.length+10*(q+k+2)^2] do
    if m.halt y.control then break
    if y.control.val == Adjacent.states c (r+1) then initialSpace := high+1
    if y.control.val == Adjacent.states c (r+1)+3 then seen := y.head == q-(k+2)
    let (z,b) := m.tick y
    if b.isSome then return false
    high := max high z.head
    y := z
  return seen && m.halt y.control && y.head == q && y.input.val == w.length+1 &&
    high+1 == initialSpace &&
    (List.range (q+k+3)).all (fun j => y.tape j == Adjacent.bank c w (r+2) j)

#guard checkVisit [] 0 0
#guard checkVisit [true,false,true] 2 2

end MoveRegression

-- Register calls returning a result bit.
#print axioms ATL.Complexity.RegisterAccess.Routine.inner_sim
#print axioms ATL.Complexity.RegisterAccess.Routine.return_sim
#print axioms ATL.Complexity.RegisterAccess.Routine.distinct
#print axioms ATL.Complexity.RegisterAccess.wrap
#print axioms ATL.Complexity.RegisterAccess.valid_update
#print axioms ATL.Complexity.RegisterAccess.other_slot
#print axioms ATL.Complexity.RegisterAccess.access
#print axioms ATL.Complexity.RegisterAccess.remote
#print axioms ATL.Complexity.RegisterAccess.remote_run
#print axioms ATL.Complexity.RegisterAccess.bank_slot
#print axioms ATL.Complexity.RegisterAccess.allocated_call

section AccessRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter
open ATL.Complexity.RegisterAccess

private def checkCallResult (R : Routine) (k v d result : Nat) (f : Bool) : Bool := Id.run do
  let pos : Transducer.Position [true,false] := 2
  let start := 3
  let home := start+d*(k+2)
  let mut t : Tape := fun _ => .input true
  for a in [:d+1] do
    let x := if a == 0 then v else a+1
    t := layout (start+a*(k+2)) ((List.range k).map x.testBit) t
  let mut y := cell pos R.runOn.start home t
  for _ in [:4*(d+1)*(k+3)+4] do
    if R.runOn.halt y.control then break
    let (z,b) := R.runOn.tick y
    unless z.head >= start && z.head <= max home (start+k+1) &&
        z.input == pos && b.isNone do return false
    y := z
  return R.runOn.halt y.control && y.head == home && R.readFlag y.control == f &&
    (List.range (home+k+3)).all fun x =>
      if start < x && x <= start+k then y.tape x == .input (result.testBit (x-start-1))
      else y.tape x == t x

private def testCall (inc : Bool) (k v d : Nat) : Bool :=
  checkCallResult (call inc d) k v d (if inc then v+1 else v)
    (if inc then v+1 == 2^k else v == 0)

#guard testCall true 0 0 1
#guard testCall false 0 0 3
#guard testCall true 4 15 1
#guard testCall true 4 7 3
#guard testCall false 3 2 2
#guard testCall false 3 0 1

private def checkAllocationResult (w : List Bool) (R : Routine) (c j d : Nat)
    (flag : Nat → Bool) (bit : Nat → Bool) : Bool := Id.run do
  let last := j+d+1
  let m := (build c last).chain R.runOn
  let k := c*((if w.isEmpty then 0 else w.length.log2+1)+1)
  let p := offset c j w
  let limit := offset c (last+1) w
  let mut y := m.initial w
  let mut high := 0
  let mut old := 0
  for _ in [:30*w.length+10*limit*limit] do
    if m.halt y.control then break
    if y.control.val >= states c last && old == 0 then old := high+1
    let (z,b) := m.tick y
    if b.isSome then return false
    high := max high z.head
    y := z
  return m.halt y.control && y.control == Transducer.rightLabel (states c last) (R.exit (flag k)) &&
    y.head == offset c last w && y.input.val == w.length+1 && high+1 == old && old <= limit &&
    (List.range (limit+1)).all fun x =>
      if p < x && x <= p+k then y.tape x == .input (bit (x-p-1))
      else y.tape x == bank c w (last+1) x

private def checkAllocated (w : List Bool) (inc : Bool) (c j d : Nat) : Bool :=
  checkAllocationResult w (call inc (d+1)) c j d (fun k => !inc || k == 0)
    (fun bit => inc && bit == 0)

#guard checkAllocated [] true 0 0 0
#guard checkAllocated [true,false] true 2 1 1
#guard checkAllocated [false] false 1 0 2

end AccessRegression

-- Conditional access and overflow.
#print axioms ATL.Complexity.RegisterBranch.Control.test_sim
#print axioms ATL.Complexity.RegisterBranch.Control.arm_sim
#print axioms ATL.Complexity.RegisterBranch.Control.handoff
#print axioms ATL.Complexity.RegisterBranch.Control.finish
#print axioms ATL.Complexity.RegisterBranch.Exec.branching
#print axioms ATL.Complexity.RegisterBranch.Exec.run
#print axioms ATL.Complexity.RegisterBranch.pure_exec
#print axioms ATL.Complexity.RegisterBranch.carry_iff
#print axioms ATL.Complexity.RegisterBranch.conditional
#print axioms ATL.Complexity.RegisterBranch.effect_valid
#print axioms ATL.Complexity.RegisterBranch.effect_other
#print axioms ATL.Complexity.RegisterBranch.effect_target
#print axioms ATL.Complexity.RegisterBranch.result_value
#print axioms ATL.Complexity.RegisterBranch.Exec.chain_run
#print axioms ATL.Complexity.RegisterBranch.allocated

section BranchRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter
open ATL.Complexity.RegisterBranch

-- Use a third slot as the home marker and compare with integer arithmetic.
private def checkGuard (k x y : Nat) (reverse : Bool) : Bool := Id.run do
  let a := if reverse then 1 else 0
  let j := if reverse then 0 else 1
  let R := guarded (2-a) (2-j)
  let pos : Transducer.Position [true,false] := 2
  let p := 3+a*(k+2)
  let q := 3+j*(k+2)
  let home := 3+2*(k+2)
  let t := layout p ((List.range k).map x.testBit)
    (layout q ((List.range k).map y.testBit)
      (layout home (List.replicate k true) (fun _ => .input true)))
  let mut z := cell pos R.runOn.start home t
  for _ in [:16*(k+3)] do
    if R.runOn.halt z.control then break
    let (u,b) := R.runOn.tick z
    unless u.head >= 3 && u.head <= home && u.input == pos && b.isNone do return false
    z := u
  let answer := if x == 0 then y+1 else y
  let overflow := answer == 2^k
  return R.runOn.halt z.control && z.head == home && R.readFlag z.control == overflow &&
    (List.range (home+k+3)).all fun l =>
      if q < l && l <= q+k then z.tape l == .input (answer.testBit (l-q-1))
      else z.tape l == t l

#guard checkGuard 0 0 0 false
#guard checkGuard 3 0 7 true
#guard checkGuard 3 0 3 false
#guard checkGuard 3 1 7 false
#guard checkGuard 3 7 0 true

private def checkBlank (w : List Bool) (c a j h : Nat) : Bool := Id.run do
  let R := guarded (h-a) (h-j)
  let m := (build c h).chain R.runOn
  let k := widthAt c w
  let lim := offset c (h+1) w
  let mut y := m.initial w
  let mut high := 0
  let mut old := 0
  for _ in [:30*w.length+10*lim*lim] do
    if m.halt y.control then break
    if y.control.val >= states c h && old == 0 then old := high+1
    let (z,b) := m.tick y
    if b.isSome then return false
    high := max high z.head
    y := z
  return m.halt y.control && y.control == Transducer.rightLabel (states c h) (R.exit (k == 0)) &&
    y.head == offset c h w && y.input.val == w.length+1 && high+1 == old && old <= lim &&
    (List.range (lim+1)).all fun l =>
      if k > 0 && l == offset c j w + 1 then y.tape l == .input true
      else y.tape l == bank c w (h+1) l

#guard checkBlank [] 0 0 1 2
#guard checkBlank [true,false] 2 2 0 3
#guard checkBlank [false] 1 0 2 4

end BranchRegression

-- Terminating iteration and exact body counts.
#print axioms ATL.Complexity.RegisterMove.local_body
#print axioms ATL.Complexity.RegisterLoop.simulation
#print axioms ATL.Complexity.RegisterLoop.Trace.execution
#print axioms ATL.Complexity.RegisterLoop.ranked
#print axioms ATL.Complexity.RegisterLoop.overwrite
#print axioms ATL.Complexity.RegisterLoop.zero_digits
#print axioms ATL.Complexity.RegisterLoop.reset_trace
#print axioms ATL.Complexity.RegisterLoop.reset_exec
#print axioms ATL.Complexity.RegisterLoop.cleared_valid
#print axioms ATL.Complexity.RegisterLoop.cleared_target
#print axioms ATL.Complexity.RegisterLoop.cleared_other
#print axioms ATL.Complexity.RegisterLoop.allocated_cycle

section LoopRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter
open ATL.Complexity.RegisterLoop

-- Count visits to the body entry independently of the clock.
private def checkCycle (k v d : Nat) : Bool := Id.run do
  let R := reset d
  let m := R.runOn
  let p := 3
  let home := p+(d+1)*(k+2)
  let pos : Transducer.Position [true,false] := 2
  let mut t : Tape := fun _ => .input true
  for a in [:d+2] do
    let x := if a == 0 then v else a+1
    t := layout (p+a*(k+2)) ((List.range k).map x.testBit) t
  let mut y := cell pos m.start home t
  let mut visits := 0
  for _ in [:2^k*(2*(d+2)*(k+3)+2)] do
    if m.halt y.control then break
    if y.control == m.start then visits := visits+1
    let (z,b) := m.tick y
    unless z.head >= p && z.head <= home && z.input == pos && b.isNone do return false
    y := z
  return m.halt y.control && y.head == home && R.readFlag y.control && visits == 2^k-v &&
    (List.range (home+k+3)).all fun x =>
      if p < x && x <= p+k then y.tape x == .input false
      else y.tape x == t x

#guard checkCycle 0 0 0
#guard checkCycle 3 7 1
#guard checkCycle 3 0 0
#guard checkCycle 4 9 2

private def checkAllocatedCycle (w : List Bool) (c j d : Nat) : Bool := Id.run do
  let last := j+d+1
  let R := reset d
  let m := (build c last).chain R.runOn
  let k := widthAt c w
  let lim := offset c (last+1) w
  let mut y := m.initial w
  let mut high := 0
  let mut old := 0
  for _ in [:30*w.length+10*lim*lim+2^k*(2*(d+2)*(k+3)+2)] do
    if m.halt y.control then break
    if y.control.val >= states c last && old == 0 then old := high+1
    let (z,b) := m.tick y
    if b.isSome then return false
    high := max high z.head
    y := z
  return m.halt y.control && y.control == Transducer.rightLabel (states c last) (R.exit true) &&
    y.head == offset c last w && y.input.val == w.length+1 && high+1 == old && old <= lim &&
    (List.range (lim+1)).all (fun x => y.tape x == bank c w (last+1) x)

#guard checkAllocatedCycle [] 0 0 0
#guard checkAllocatedCycle [true,false] 1 1 1

end LoopRegression

-- Fixed-width decrement and borrow.
#print axioms ATL.Complexity.Decrement.length_inv
#print axioms ATL.Complexity.Decrement.length_pred
#print axioms ATL.Complexity.Decrement.complement
#print axioms ATL.Complexity.Decrement.borrow_iff
#print axioms ATL.Complexity.Decrement.arithmetic
#print axioms ATL.Complexity.Decrement.positive
#print axioms ATL.Complexity.Decrement.underflow
#print axioms ATL.Complexity.Decrement.flip_twice
#print axioms ATL.Complexity.Decrement.mirror_twice
#print axioms ATL.Complexity.Decrement.mirror_layout
#print axioms ATL.Complexity.Decrement.mirror_stores
#print axioms ATL.Complexity.Decrement.mirror_valid
#print axioms ATL.Complexity.Decrement.tick_dual
#print axioms ATL.Complexity.Decrement.silent_dual
#print axioms ATL.Complexity.Decrement.inv_twice
#print axioms ATL.Complexity.Decrement.local_segment
#print axioms ATL.Complexity.Decrement.remote_exec
#print axioms ATL.Complexity.Decrement.target
#print axioms ATL.Complexity.Decrement.valid_after
#print axioms ATL.Complexity.Decrement.other
#print axioms ATL.Complexity.Decrement.pred_inc
#print axioms ATL.Complexity.Decrement.inc_pred
#print axioms ATL.Complexity.Decrement.borrow_after_inc
#print axioms ATL.Complexity.Decrement.round_trip
#print axioms ATL.Complexity.Decrement.allocated

section DecrementRegression
open ATL.Complexity ATL.Complexity.RegisterAccess ATL.Complexity.Decrement

private def checkDecrement (restore : Bool) (k v d : Nat) : Bool :=
  if restore then
    checkCallResult (RegisterBranch.Control.branch (call true d) (fun _ => dec d))
      k v d v (v+1 == 2^k)
  else
    checkCallResult (dec d) k v d ((v+2^k-1)%2^k) (v == 0)

private def checkUnderflow (w : List Bool) (c j d : Nat) : Bool :=
  checkAllocationResult w (dec (d+1)) c j d (fun _ => true) (fun _ => true)

#guard checkDecrement false 0 0 0
#guard checkDecrement false 4 0 1
#guard checkDecrement false 4 8 3
#guard checkDecrement false 4 1 0
#guard checkDecrement true 4 15 2
#guard checkDecrement true 4 7 3
#guard checkUnderflow [] 0 0 0
#guard checkUnderflow [true,false] 2 1 1
#guard checkUnderflow [false] 1 0 2

end DecrementRegression

-- Counted transfer and exact addition under the capacity bound.
#print axioms ATL.Complexity.RegisterBranch.slot_call
#print axioms ATL.Complexity.Transfer.outside_write
#print axioms ATL.Complexity.Transfer.Data.advance
#print axioms ATL.Complexity.Transfer.Data.frame
#print axioms ATL.Complexity.Transfer.test_source
#print axioms ATL.Complexity.Transfer.stop_zero
#print axioms ATL.Complexity.Transfer.move_positive
#print axioms ATL.Complexity.Transfer.one_step
#print axioms ATL.Complexity.Transfer.inv_safe
#print axioms ATL.Complexity.Transfer.progress
#print axioms ATL.Complexity.Transfer.counted
#print axioms ATL.Complexity.Transfer.modular
#print axioms ATL.Complexity.Transfer.exact_sum
#print axioms ATL.Complexity.Transfer.chain_sum
#print axioms ATL.Complexity.Transfer.Unchanged.other
#print axioms ATL.Complexity.Transfer.zeros
#print axioms ATL.Complexity.Transfer.allocated_unit

section TransferRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter

-- Compare both physical orders with modular addition and count zero tests.
private def checkTransfer (k x y : Nat) (reverse : Bool) : Bool := Id.run do
  let a := if reverse then 1 else 0
  let j := if reverse then 0 else 1
  let R := Transfer.program (2-a) (2-j)
  let pos : Transducer.Position [true,false] := 2
  let p := 3+a*(k+2)
  let q := 3+j*(k+2)
  let home := 3+2*(k+2)
  let t := layout p ((List.range k).map x.testBit)
    (layout q ((List.range k).map y.testBit)
      (layout home (List.replicate k true) (fun _ => .input true)))
  let mut z := cell pos R.runOn.start home t
  let mut count := 0
  for _ in [:24*(k+3)*(x+1)] do
    if R.runOn.halt z.control then break
    if z.control == R.runOn.start then count := count+1
    let (u,b) := R.runOn.tick z
    unless u.head >= 3 && u.head <= home && u.input == pos && b.isNone do return false
    z := u
  let sum := (x+y) % 2^k
  return R.runOn.halt z.control && z.head == home && R.readFlag z.control && count == x+1 &&
    (List.range (home+k+3)).all fun l =>
      if p < l && l <= p+k then z.tape l == .input false
      else if q < l && l <= q+k then z.tape l == .input (sum.testBit (l-q-1))
      else z.tape l == t l

#guard checkTransfer 0 0 0 false
#guard checkTransfer 3 0 7 true
#guard checkTransfer 3 4 3 false
#guard checkTransfer 3 5 7 true
#guard checkTransfer 2 3 1 false

private def checkUnit (w : List Bool) (c : Nat) : Bool := Id.run do
  let first := (build c 2).chain (RegisterAccess.call true 2).runOn
  let m := first.chain (Transfer.program 2 1).runOn
  let lim := offset c 3 w
  let mut z := m.initial w
  let mut high := 0
  let mut before := 0
  for _ in [:30*w.length+10*lim*lim] do
    if m.halt z.control then break
    if z.control.val >= states c 2 + (RegisterAccess.call true 2).n && before == 0 then
      before := high+1
    let (u,b) := m.tick z
    if b.isSome then return false
    high := max high u.head
    z := u
  return m.halt z.control && z.head == offset c 2 w && z.input.val == w.length+1 &&
    high+1 == before && before <= lim && (List.range (lim+1)).all fun l =>
      if l == offset c 1 w + 1 then z.tape l == .input true
      else z.tape l == bank c w 3 l

#guard checkUnit [] 1
#guard checkUnit [true,false] 2

end TransferRegression

-- Source-preserving addition and copying.
#print axioms ATL.Complexity.PreservingAdd.unique_bits
#print axioms ATL.Complexity.PreservingAdd.after_move
#print axioms ATL.Complexity.PreservingAdd.advance
#print axioms ATL.Complexity.PreservingAdd.step_frame
#print axioms ATL.Complexity.PreservingAdd.advance_exec
#print axioms ATL.Complexity.PreservingAdd.progress
#print axioms ATL.Complexity.PreservingAdd.first_phase
#print axioms ATL.Complexity.PreservingAdd.final_frame
#print axioms ATL.Complexity.PreservingAdd.modular_sum
#print axioms ATL.Complexity.PreservingAdd.exact_sum
#print axioms ATL.Complexity.PreservingAdd.copy
#print axioms ATL.Complexity.PreservingAdd.chain_sum
#print axioms ATL.Complexity.PreservingAdd.allocated_copy

section PreservingAddRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter

-- Source, destination and temporary slot are a permutation of 0, 1, 2.
private def checkAdd (k x y a j b : Nat) : Bool := Id.run do
  let R := PreservingAdd.program (3-a) (3-j) (3-b)
  let pos : Transducer.Position [true,false] := 2
  let p := 3+a*(k+2)
  let q := 3+j*(k+2)
  let tmp := 3+b*(k+2)
  let home := 3+3*(k+2)
  let t := layout p ((List.range k).map x.testBit)
    (layout q ((List.range k).map y.testBit)
      (layout tmp (List.replicate k false)
        (layout home (List.replicate k true) (fun _ => .input true))))
  let mut z := cell pos R.runOn.start home t
  for _ in [:64*(k+3)*(x+1)] do
    if R.runOn.halt z.control then break
    let (u,f) := R.runOn.tick z
    unless u.head >= 3 && u.head <= home && u.input == pos && f.isNone do return false
    z := u
  let sum := (x+y) % 2^k
  return R.runOn.halt z.control && z.head == home && R.readFlag z.control &&
    (List.range (home+k+3)).all fun l =>
      if q < l && l <= q+k then z.tape l == .input (sum.testBit (l-q-1))
      else z.tape l == t l

#guard checkAdd 0 0 0 0 1 2
#guard checkAdd 3 0 7 2 0 1
#guard checkAdd 3 7 0 1 0 2
#guard checkAdd 3 3 4 0 2 1
#guard checkAdd 3 5 7 2 1 0

private def checkCopy (w : List Bool) (c : Nat) : Bool := Id.run do
  let first := (build c 3).chain (RegisterAccess.call true 3).runOn
  let m := first.chain (PreservingAdd.program 3 2 1).runOn
  let lim := offset c 4 w
  let mut z := m.initial w
  let mut high := 0
  let mut before := 0
  for _ in [:30*w.length+10*lim*lim] do
    if m.halt z.control then break
    if z.control.val >= states c 3 + (RegisterAccess.call true 3).n && before == 0 then
      before := high+1
    let (u,b) := m.tick z
    if b.isSome then return false
    high := max high u.head
    z := u
  return m.halt z.control && z.head == offset c 3 w && z.input.val == w.length+1 &&
    high+1 == before && before <= lim && (List.range (lim+1)).all fun l =>
      if widthAt c w > 0 && (l == offset c 0 w + 1 || l == offset c 1 w + 1) then
        z.tape l == .input true
      else z.tape l == bank c w 4 l

#guard checkCopy [] 0
#guard checkCopy [false,true] 2

end PreservingAddRegression

-- Counted multiplication with an accumulator.
#print axioms ATL.Complexity.Multiply.decrement_state
#print axioms ATL.Complexity.Multiply.test
#print axioms ATL.Complexity.Multiply.stop_zero
#print axioms ATL.Complexity.Multiply.positive_step
#print axioms ATL.Complexity.Multiply.progress
#print axioms ATL.Complexity.Multiply.no_wrap
#print axioms ATL.Complexity.Multiply.counted
#print axioms ATL.Complexity.Multiply.modular
#print axioms ATL.Complexity.Multiply.exact_accumulate
#print axioms ATL.Complexity.Multiply.exact_product
#print axioms ATL.Complexity.Multiply.chain_accumulate
#print axioms ATL.Complexity.Multiply.allocated_unit

section MultiplyRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter

-- The four operands occupy a permutation of the slots before the home marker.
private def checkProduct (k x y z a j l b : Nat) : Bool := Id.run do
  let R := Multiply.program (4-a) (4-j) (4-l) (4-b)
  let pos : Transducer.Position [true,false] := 2
  let slot := fun r => 2+r*(k+2)
  let home := slot 4
  let bits := fun (v : Nat) => (List.range k).map v.testBit
  let t := layout (slot a) (bits x) (layout (slot j) (bits y)
    (layout (slot l) (bits z) (layout (slot b) (bits 0)
      (layout home (List.replicate k true) (fun _ => .input true)))))
  let mut u := cell pos R.runOn.start home t
  let mut count := 0
  for _ in [:128*(k+3)*(x+1)*(y+1)] do
    if R.runOn.halt u.control then break
    if u.control == R.runOn.start then count := count+1
    let (v,f) := R.runOn.tick u
    unless v.head >= 2 && v.head <= home && v.input == pos && f.isNone do return false
    u := v
  let result := (z+x*y) % 2^k
  return R.runOn.halt u.control && u.head == home && R.readFlag u.control && count == x+1 &&
    (List.range (home+k+3)).all fun p =>
      if slot a < p && p <= slot a+k then u.tape p == .input false
      else if slot l < p && p <= slot l+k then u.tape p == .input (result.testBit (p-slot l-1))
      else u.tape p == t p

#guard checkProduct 0 0 0 0 0 1 2 3
#guard checkProduct 3 0 7 5 1 0 3 2
#guard checkProduct 2 3 0 1 2 3 1 0
#guard checkProduct 3 2 3 1 3 1 0 2
#guard checkProduct 2 3 3 3 0 2 3 1

private def checkProductUnit (w : List Bool) (c : Nat) : Bool := Id.run do
  let A := (build c 4).chain (RegisterAccess.call true 4).runOn
  let B := A.chain (RegisterAccess.call true 3).runOn
  let m := B.chain (Multiply.program 4 3 2 1).runOn
  let lim := offset c 5 w
  let mut z := m.initial w
  let mut high := 0
  let mut before := 0
  for _ in [:30*w.length+20*lim*lim] do
    if m.halt z.control then break
    if z.control.val >= states c 4 + (RegisterAccess.call true 4).n +
        (RegisterAccess.call true 3).n && before == 0 then before := high+1
    let (u,f) := m.tick z
    if f.isSome then return false
    high := max high u.head
    z := u
  return m.halt z.control && z.head == offset c 4 w && z.input.val == w.length+1 &&
    high+1 == before && before <= lim && (List.range (lim+1)).all fun p =>
      if p == offset c 1 w + 1 || p == offset c 2 w + 1 then z.tape p == .input true
      else z.tape p == bank c w 5 p

#guard checkProductUnit [] 1
#guard checkProductUnit [true,false] 2

end MultiplyRegression

-- Compute the polynomial clock base from marked input.
#print axioms ATL.Complexity.RegisterBranch.CursorExec.run
#print axioms ATL.Complexity.RegisterBranch.CursorExec.chain_run
#print axioms ATL.Complexity.ClockBase.Scan.simulation
#print axioms ATL.Complexity.ClockBase.Scan.invoke
#print axioms ATL.Complexity.ClockBase.Scan.check
#print axioms ATL.Complexity.ClockBase.scan
#print axioms ATL.Complexity.ClockBase.Prepared.other
#print axioms ATL.Complexity.ClockBase.Prepared.length_cells
#print axioms ATL.Complexity.ClockBase.loaded
#print axioms ATL.Complexity.ClockBase.capacity
#print axioms ATL.Complexity.ClockBase.stream_base

section ClockBaseRegression
open ATL.Complexity ATL.Complexity.Adjacent

-- Check the complete backward scan, including both markers.
private def checkBase (w : List Bool) (c j h : Nat) : Bool := Id.run do
  let m := ClockBase.machine c j h
  let R := ClockBase.loader (h-j)
  let lim := offset c (h+1) w
  let width := widthAt c w
  let p := offset c j w
  let mut z := m.initial w
  let mut high := 0
  let mut old := 0
  let mut count := 0
  for _ in [:30*w.length+10*lim*lim+10*(w.length+2)*lim] do
    if m.halt z.control then break
    if z.control.val >= states c h then
      if old == 0 then old := high+1
      unless p <= z.head && z.head <= offset c h w do return false
      if z.control == Transducer.rightLabel (states c h) R.runOn.start then
        unless z.input.val+count == w.length+1 do return false
        count := count+1
    let (u,f) := m.tick z
    if f.isSome then return false
    high := max high u.head
    z := u
  return m.halt z.control && z.control == Transducer.rightLabel (states c h) (R.exit true) &&
    z.head == offset c h w && z.input.val == 0 && high+1 == old && old <= lim &&
    count == w.length+2 && (List.range (lim+1)).all fun x =>
      if p < x && x <= p+width then z.tape x == .input ((w.length+2).testBit (x-p-1))
      else z.tape x == bank c w (h+1) x

#guard checkBase [] 2 0 1
#guard checkBase [false] 1 1 2
#guard checkBase [true,false] 2 0 3
#guard checkBase [true,true,false,true,false,false] 2 1 3

-- A one-bit empty-input slot cannot hold two. The carry exit reports failure.
#guard ((ClockBase.machine 1 0 1).run [] 200).control ==
  Transducer.rightLabel (states 1 1) ((ClockBase.loader 1).exit false)

end ClockBaseRegression

-- Exact time budget in the five-slot bank.
#print axioms ATL.Complexity.ClockPower.positions
#print axioms ATL.Complexity.ClockPower.unit_power
#print axioms ATL.Complexity.ClockPower.next_power
#print axioms ATL.Complexity.ClockPower.powers
#print axioms ATL.Complexity.ClockPower.stream_power

section ClockPowerRegression
open ATL.Complexity ATL.Complexity.Adjacent

-- Compare all allocated cells against a direct power and parity oracle.
private def checkPower (w : List Bool) (c k : Nat) : Bool := Id.run do
  let m := ClockPower.machine c k
  let lim := offset c 5 w
  let width := widthAt c w
  let base := w.length+2
  let p := offset c 0 w
  let q := offset c (1+k%2) w
  let mut z := m.initial w
  let mut high := 0
  let mut old := 0
  for _ in [:200000] do
    if m.halt z.control then break
    if z.control.val >= states c 4 then
      if old == 0 then old := high+1
      unless p <= z.head && z.head <= offset c 4 w do return false
    let (u,f) := m.tick z
    if f.isSome then return false
    high := max high u.head
    z := u
  return m.halt z.control && z.head == offset c 4 w && z.input.val == 0 &&
    high+1 == old && old <= lim && (List.range (lim+1)).all fun x =>
      if p < x && x <= p+width then z.tape x == .input (base.testBit (x-p-1))
      else if q < x && x <= q+width then z.tape x == .input ((base^k).testBit (x-q-1))
      else z.tape x == bank c w 5 x

#guard checkPower [] 2 0
#guard checkPower [] 2 1
#guard checkPower [] 3 2
#guard checkPower [true] 2 2

end ClockPowerRegression

-- Exact game deadline from the polynomial budget.
#print axioms ATL.Complexity.BinaryCounter.same
#print axioms ATL.Complexity.BinaryCounter.marker
#print axioms ATL.Complexity.BinaryCounter.overwrite
#print axioms ATL.Complexity.ClockRound.seen_iff
#print axioms ATL.Complexity.ClockRound.fill_zero
#print axioms ATL.Complexity.ClockRound.fill_positive
#print axioms ATL.Complexity.ClockRound.segment
#print axioms ATL.Complexity.ClockRound.valid_round
#print axioms ATL.Complexity.ClockRound.access
#print axioms ATL.Complexity.ClockRound.remote
#print axioms ATL.Complexity.ClockRound.subtract
#print axioms ATL.Complexity.ClockRound.normalize_run
#print axioms ATL.Complexity.ClockRound.convert
#print axioms ATL.Complexity.ClockRound.stream_deadline

section ClockRoundRegression
open ATL.Complexity ATL.Complexity.Adjacent

-- Compare all allocated cells against the least all-ones bound.
private def checkDeadline (w : List Bool) (c k : Nat) : Bool := Id.run do
  let m := ClockRound.machine c k
  let lim := offset c 5 w
  let width := widthAt c w
  let base := w.length+2
  let d := max 1 (max w.length (base^k))
  let mut h := 1
  for _ in [:width] do
    if h < d then h := 2*h+1
  if h < d then return false
  let left := if k == 0 then h else base
  let right := if k == 0 then 1 else h
  let p := offset c 0 w
  let q := offset c (1+k%2) w
  let mut z := m.initial w
  let mut high := 0
  let mut old := 0
  for _ in [:200000] do
    if m.halt z.control then break
    if z.control.val >= states c 4 then
      if old == 0 then old := high+1
      unless p <= z.head && z.head <= offset c 4 w do return false
    let (u,f) := m.tick z
    if f.isSome then return false
    high := max high u.head
    z := u
  return m.halt z.control && z.head == offset c 4 w && z.input.val == 0 &&
    high+1 == old && old <= lim && (List.range (lim+1)).all fun x =>
      if p < x && x <= p+width then z.tape x == .input (left.testBit (x-p-1))
      else if q < x && x <= q+width then z.tape x == .input (right.testBit (x-q-1))
      else z.tape x == bank c w 5 x

#guard checkDeadline [] 2 0
#guard checkDeadline [] 2 1
#guard checkDeadline [] 3 2
#guard checkDeadline [true,false] 2 0
#guard checkDeadline [false,true] 2 1

end ClockRoundRegression

-- Three outcomes for indexed input reads.
#print axioms ATL.Complexity.InputLookup.Scan.decoded
#print axioms ATL.Complexity.InputLookup.Scan.simulation
#print axioms ATL.Complexity.InputLookup.Scan.invoke
#print axioms ATL.Complexity.InputLookup.Scan.back
#print axioms ATL.Complexity.InputLookup.Scan.sample
#print axioms ATL.Complexity.InputLookup.Scan.index
#print axioms ATL.Complexity.InputLookup.Scan.advance_index
#print axioms ATL.Complexity.InputLookup.lookup
#print axioms ATL.Complexity.InputLookup.chain_lookup
#print axioms ATL.Complexity.InputLookup.requested

section LookupRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter

-- Install a nonzero sentinel outside the selected register.
private def checkLookup (w : List Bool) (x j : Nat) : Bool := Id.run do
  let c := 3
  let width := widthAt c w
  if x >= 2^width || j == 0 || j >= 4 then return false
  let expected := layout (offset c 0 w) (List.replicate width true) (bank c w 5)
  let t := layout (offset c j w) ((List.range width).map x.testBit) expected
  let m := InputLookup.machine (4-j)
  let home := offset c 4 w
  let mut z := { m.initial w with head := home, tape := t }
  for _ in [:100*(x+1)*(home+1)+2*w.length] do
    if m.halt z.control then break
    unless offset c j w <= z.head && z.head <= home do return false
    let (u,f) := m.tick z
    if f.isSome then return false
    z := u
  return m.halt z.control && z.input.val == 0 && z.head == home &&
    InputLookup.decode z.control.val == w[x]? &&
    (List.range (offset c 5 w + 1)).all fun i => z.tape i == expected i

#guard checkLookup [] 0 3
#guard checkLookup [] 7 3
#guard checkLookup [false,true] 0 3
#guard checkLookup [false,true] 1 3
#guard checkLookup [true,false] 2 3
#guard checkLookup [false,true] 5 1

end LookupRegression

-- Probe dispatch and silent row continuations.
#print axioms ATL.Complexity.ProbeDispatch.Branch.scan_sim
#print axioms ATL.Complexity.ProbeDispatch.Branch.arm_sim
#print axioms ATL.Complexity.ProbeDispatch.Branch.live
#print axioms ATL.Complexity.ProbeDispatch.Branch.handoff
#print axioms ATL.Complexity.ProbeDispatch.Branch.finish
#print axioms ATL.Complexity.ProbeDispatch.Branch.execute
#print axioms ATL.Complexity.ProbeDispatch.Entry.clock
#print axioms ATL.Complexity.ProbeDispatch.select
#print axioms ATL.Complexity.ProbeDispatch.chain_probe
#print axioms ATL.Complexity.ProbeDispatch.claim_gate
#print axioms ATL.Complexity.ProbeDispatch.bypass

section DispatchRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter
open ATL.Complexity.RegisterAccess ATL.Complexity.RegisterBranch

-- Distinguish the three continuations by their exit flag and tape effect.
private def actions : Option Bool → Routine
  | none => pureFlag false
  | some false => pureFlag true
  | some true => call true 3

private def checkDispatch (w : List Bool) (x time : Nat) (skip := false) : Bool := Id.run do
  let c := 3
  let width := widthAt c w
  if x >= 2^width || time >= 2^width then return false
  let write := fun j (v : Nat) t => layout (offset c j w) ((List.range width).map v.testBit) t
  let common := write 2 time (write 0 (2^width-1) (bank c w 5))
  let t := write 3 x common
  let gate := if skip then pureFlag false else call false 2
  let R := ProbeDispatch.program gate actions
  let home := offset c 4 w
  let mut z := { R.runOn.initial w with head := home, tape := t }
  let read := !skip && time == 0
  let answer := if read then w[x]? else none
  let expected := write 1 (if answer == some true then 1 else 0) (if read then common else t)
  for _ in [:100*(x+2)*(home+1)+2*w.length] do
    if R.runOn.halt z.control then break
    unless offset c 0 w <= z.head && z.head <= home do return false
    if !read && z.input.val != 0 then return false
    let (u,f) := R.runOn.tick z
    if f.isSome then return false
    z := u
  return R.runOn.halt z.control && z.input.val == 0 && z.head == home &&
    z.control == R.exit (answer == some false) &&
    (List.range (offset c 5 w + 1)).all fun i => z.tape i == expected i

#guard checkDispatch [] 0 0
#guard checkDispatch [false,true] 0 0
#guard checkDispatch [false,true] 1 0
#guard checkDispatch [true] 3 0
#guard checkDispatch [true,false] 1 1
#guard checkDispatch [true,true] 1 0 true

end DispatchRegression

-- Read the claim address and restore the original tape.
#print axioms ATL.Complexity.PreservingAdd.agree_digits
#print axioms ATL.Complexity.ClaimAddress.positions
#print axioms ATL.Complexity.ClaimAddress.restore
#print axioms ATL.Complexity.ClaimAddress.copy_lookup
#print axioms ATL.Complexity.ClaimAddress.execute
#print axioms ATL.Complexity.ClaimAddress.chain_claim
#print axioms ATL.Complexity.ClaimAddress.capacity

section AddressRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter
open ATL.Complexity.RegisterAccess ATL.Complexity.RegisterBranch

private def addressActions : Option Bool → Routine
  | none => pureFlag false
  | some false => pureFlag true
  | some true => call true 1

-- The layout oracle uses ordinary parity. Slot 3 starts clear.
private def checkAddress (w : List Bool) (x time k : Nat) : Bool := Id.run do
  let c := 3
  let width := widthAt c w
  let d := ClaimGame.Stream.deadline k w.length
  if d >= 2^width || x >= 2^width || time > d then return false
  let write := fun j (v : Nat) t => layout (offset c j w) ((List.range width).map v.testBit) t
  let clock := if k == 0 then 0 else 1+k%2
  let timer := if k == 0 then 1 else 0
  let addr := 3-clock-timer
  let t := write addr x (write timer time (write clock d (bank c w 5)))
  let R := ClaimAddress.program k addressActions
  let home := offset c 4 w
  let mut z := { R.runOn.initial w with head := home, tape := t }
  let answer := if time == 0 then w[x]? else none
  let expected := if answer == some true then write 3 1 t else t
  for _ in [:100*(x+2)*(home+1)+2*w.length] do
    if R.runOn.halt z.control then break
    unless offset c 0 w <= z.head && z.head <= home do return false
    if time != 0 && z.input.val != 0 then return false
    let (u,f) := R.runOn.tick z
    if f.isSome then return false
    z := u
  return R.runOn.halt z.control && z.input.val == 0 && z.head == home &&
    z.control == R.exit (answer == some false) &&
    (List.range (offset c 5 w + 1)).all fun i => z.tape i == expected i

#guard checkAddress [] 0 0 0
#guard checkAddress [false,true] 0 0 1
#guard checkAddress [false,true] 1 0 2
#guard checkAddress [true] 2 0 0
#guard checkAddress [true,false] 1 1 1
#guard checkAddress [true,true] 1 2 2

end AddressRegression

-- Claim counters and a first-cell predicate from blank tape.
#print axioms ATL.Complexity.ClaimInit.countdown
#print axioms ATL.Complexity.ClaimInit.inherited
#print axioms ATL.Complexity.ClaimInit.after_deadline
#print axioms ATL.Complexity.ClaimInit.clear
#print axioms ATL.Complexity.ClaimInit.first_claim
#print axioms ATL.Complexity.ClaimInit.first_probe

section ClaimInitRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.RegisterBranch

-- Run allocation, the deadline, initialization and a first-cell predicate.
private def checkInitial (w : List Bool) (c k : Nat) (wanted : Option Bool) : Bool := Id.run do
  let R := ClaimAddress.program k (fun b => pureFlag (b == wanted))
  let m := (ClaimInit.machine c k).chain R.runOn
  let lim := offset c 5 w
  let width := widthAt c w
  let d := max 1 (max w.length ((w.length+2)^k))
  let mut h := 1
  for _ in [:width] do
    if h < d then h := 2*h+1
  if h >= 2^width then return false
  let p := offset c (if k == 0 then 0 else 1+k%2) w
  let mut z := m.initial w
  let mut high := 0
  let mut old := 0
  for _ in [:200000] do
    if m.halt z.control then break
    if z.control.val >= states c 4 then
      if old == 0 then old := high+1
      unless offset c 0 w <= z.head && z.head <= offset c 4 w do return false
    let (u,f) := m.tick z
    if f.isSome then return false
    high := max high u.head
    z := u
  let label := R.exit (w[0]? == wanted)
  return m.halt z.control && z.head == offset c 4 w && z.input.val == 0 &&
    z.control.val == ClockPower.states c k + (ClockRound.program k).n +
      (ClaimInit.clearTime k).n + label.val &&
    high+1 == old && old <= lim && (List.range (lim+1)).all fun x =>
      if p < x && x <= p+width then z.tape x == .input (h.testBit (x-p-1))
      else z.tape x == bank c w 5 x

#guard checkInitial [] 2 0 none
#guard checkInitial [] 3 2 (some false)
#guard checkInitial [false,true] 2 0 (some false)
#guard checkInitial [true,false] 2 1 (some true)
#guard checkInitial [true] 2 2 none

end ClaimInitRegression

-- Advances through the address and time sentinels.
#print axioms ATL.Complexity.ClaimAdvance.claim_number
#print axioms ATL.Complexity.ClaimAdvance.placement
#print axioms ATL.Complexity.ClaimAdvance.digits_at
#print axioms ATL.Complexity.ClaimAdvance.replace
#print axioms ATL.Complexity.ClaimAdvance.fits_next
#print axioms ATL.Complexity.ClaimAdvance.advance
#print axioms ATL.Complexity.ClaimAdvance.chain_advance
#print axioms ATL.Complexity.ClaimAdvance.reset_address
#print axioms ATL.Complexity.ClaimAdvance.rollover
#print axioms ATL.Complexity.ClaimAdvance.end_slice

section AdvanceRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter
open ATL.Complexity.RegisterAccess ATL.Complexity.RegisterBranch

-- Independent layout by parity. Mode 2 runs both calls at the slice boundary.
private def checkAdvance (w : List Bool) (k time addr mode : Nat) : Bool := Id.run do
  let c := 6
  let width := widthAt c w
  let h := ClaimGame.Stream.deadline k w.length
  let limit := 4*(h+1)
  if time > h || addr >= limit || limit >= 2^width then return false
  if mode == 2 && addr+1 != limit then return false
  let clock := if k == 0 then 0 else 1+k%2
  let timer := if k == 0 then 1 else 0
  let index := 3-clock-timer
  let write := fun j (v : Nat) t => layout (offset c j w) ((List.range width).map v.testBit) t
  let tape := fun i j => write index j (write timer i (write clock h (bank c w 5)))
  let expected := match mode with
    | 0 => tape time (addr+1)
    | 1 => tape (time+1) addr
    | _ => tape (time+1) 0
  let R := match mode with
    | 0 => ClaimAdvance.program k .address
    | 1 => ClaimAdvance.program k .time
    | _ => Control.branch (ClaimAdvance.program k .address) (fun _ => ClaimAdvance.nextSlice k)
  let home := offset c 4 w
  let cursor : Transducer.Position w := ⟨w.length+1,by omega⟩
  let mut z := { R.runOn.initial w with head := home, input := cursor, tape := tape time addr }
  for _ in [:20*(limit+2)*(home+1)] do
    if R.runOn.halt z.control then break
    unless offset c 0 w <= z.head && z.head <= home && z.input == cursor do return false
    let (u,f) := R.runOn.tick z
    if f.isSome then return false
    z := u
  return R.runOn.halt z.control && z.control == R.exit false && z.input == cursor &&
    z.head == home && (List.range (offset c 5 w + 1)).all fun i => z.tape i == expected i

#guard checkAdvance [] 0 1 7 0
#guard checkAdvance [] 0 1 7 2
#guard checkAdvance [false] 1 3 12 1
#guard checkAdvance [true] 2 8 63 0
#guard checkAdvance [true,false] 2 31 0 1

end AdvanceRegression

-- Exact time boundary and the end-of-slice flag.
#print axioms ATL.Complexity.TimeBoundary.subtract_trace
#print axioms ATL.Complexity.TimeBoundary.equal_run
#print axioms ATL.Complexity.TimeBoundary.successor_run
#print axioms ATL.Complexity.TimeBoundary.time_test
#print axioms ATL.Complexity.TimeBoundary.chain_test
#print axioms ATL.Complexity.TimeBoundary.finish_slice

section TimeBoundaryRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter

-- Compare the complete bank with an independent layout by exponent parity.
private def checkTime (w : List Bool) (k time : Nat) (roll : Bool) : Bool := Id.run do
  let c := 6
  let width := widthAt c w
  let h := ClaimGame.Stream.deadline k w.length
  let limit := 4*(h+1)
  if limit >= 2^width || (roll && time > h) || time >= 2^width then return false
  let clock := if k == 0 then 0 else 1+k%2
  let timer := if k == 0 then 1 else 0
  let index := 3-clock-timer
  let write := fun j (v : Nat) t => layout (offset c j w) ((List.range width).map v.testBit) t
  let tape := fun i j => write index j (write timer i (write clock h (bank c w 5)))
  let t := tape time (if roll then limit else limit-1)
  let expected := if roll then tape (time+1) 0 else t
  let R := if roll then TimeBoundary.finishSlice k else TimeBoundary.program k
  let home := offset c 4 w
  let cursor : Transducer.Position w := ⟨w.length+1,by omega⟩
  let mut z := { R.runOn.initial w with head := home, input := cursor, tape := t }
  for _ in [:50*(limit+2)*(home+1)] do
    if R.runOn.halt z.control then break
    unless offset c 0 w <= z.head && z.head <= home && z.input == cursor do return false
    let (u,f) := R.runOn.tick z
    if f.isSome then return false
    z := u
  let answer := if roll then time == h else time == h+1
  return R.runOn.halt z.control && z.control == R.exit answer && z.input == cursor &&
    z.head == home && (List.range (offset c 5 w + 1)).all fun i => z.tape i == expected i

#guard checkTime [] 0 0 false
#guard checkTime [] 0 1 false
#guard checkTime [] 0 2 false
#guard checkTime [] 1 4 false
#guard checkTime [] 2 8 false
#guard checkTime [] 0 1 true

end TimeBoundaryRegression

-- Scaled equality and automatic claim counter advancement.
#print axioms ATL.Complexity.TimeBoundary.shift_eq
#print axioms ATL.Complexity.TimeBoundary.reference_run
#print axioms ATL.Complexity.TimeBoundary.unit_run
#print axioms ATL.Complexity.AddressBoundary.scaled_run
#print axioms ATL.Complexity.AddressBoundary.address_test
#print axioms ATL.Complexity.AddressBoundary.chain_test
#print axioms ATL.Complexity.AddressBoundary.next_pair
#print axioms ATL.Complexity.AddressBoundary.consecutive
#print axioms ATL.Complexity.AddressBoundary.chain_pair

section AddressBoundaryRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter

-- Direct comparison or one complete step after the last cell at an address.
private def checkBoundary (w : List Bool) (k time addr : Nat) (advance : Bool) : Bool := Id.run do
  let c := 6
  let width := widthAt c w
  let h := ClaimGame.Stream.deadline k w.length
  let limit := 4*(h+1)
  if limit >= 2^width || time > h || addr >= 2^width || (advance && addr >= limit) then return false
  let clock := if k == 0 then 0 else 1+k%2
  let timer := if k == 0 then 1 else 0
  let index := 3-clock-timer
  let write := fun j (v : Nat) t => layout (offset c j w) ((List.range width).map v.testBit) t
  let tape := fun i j => write index j (write timer i (write clock h (bank c w 5)))
  let t := tape time addr
  let next := limit*time+addr+1
  let expected := if advance then tape (next/limit) (next%limit) else t
  let R := if advance then AddressBoundary.nextPair k else AddressBoundary.program k
  let home := offset c 4 w
  let cursor : Transducer.Position w := ⟨w.length+1,by omega⟩
  let mut z := { R.runOn.initial w with head := home, input := cursor, tape := t }
  for _ in [:100*(limit+2)*(home+1)] do
    if R.runOn.halt z.control then break
    unless offset c 0 w <= z.head && z.head <= home && z.input == cursor do return false
    let (u,f) := R.runOn.tick z
    if f.isSome then return false
    z := u
  let answer := if advance then next == limit*(h+1) else addr == limit
  return R.runOn.halt z.control && z.control == R.exit answer && z.input == cursor &&
    z.head == home && (List.range (offset c 5 w + 1)).all fun i => z.tape i == expected i

#guard checkBoundary [] 0 0 8 false
#guard checkBoundary [] 0 1 0 false
#guard checkBoundary [] 0 0 7 true
#guard checkBoundary [] 0 1 7 true

end AddressBoundaryRegression

-- Complete silent traversal of claim time and address pairs.
#print axioms ATL.Complexity.PairTraversal.width_pos
#print axioms ATL.Complexity.PairTraversal.count_pos
#print axioms ATL.Complexity.PairTraversal.coords_index
#print axioms ATL.Complexity.PairTraversal.index_coords
#print axioms ATL.Complexity.PairTraversal.valid
#print axioms ATL.Complexity.PairTraversal.terminal
#print axioms ATL.Complexity.PairTraversal.exactly_once
#print axioms ATL.Complexity.PairTraversal.step_coords
#print axioms ATL.Complexity.PairTraversal.prefix_walk
#print axioms ATL.Complexity.PairTraversal.Walk.trace
#print axioms ATL.Complexity.PairTraversal.Walk.final
#print axioms ATL.Complexity.PairTraversal.stored_unique
#print axioms ATL.Complexity.PairTraversal.ready_unique
#print axioms ATL.Complexity.PairTraversal.Walk.visits
#print axioms ATL.Complexity.PairTraversal.complete

section PairTraversalRegression
open ATL.Complexity.PairTraversal

-- Compare the quotient/remainder order to nested time and address loops.
private def checkPairs (h : Nat) : Bool :=
  let expected := (List.range (h+1)).flatMap fun i =>
    (List.range (4*(h+1))).map fun j => (i,j)
  (List.range (count h)).map (coords h) == expected &&
    coords h (count h) == (h+1,0)

#guard checkPairs 0
#guard checkPairs 1
#guard checkPairs 3
#guard checkPairs 7
#guard checkPairs 31

end PairTraversalRegression

-- Claim rows in increasing global state order.
#print axioms ATL.Complexity.ClaimRows.decoded
#print axioms ATL.Complexity.ClaimRows.number
#print axioms ATL.Complexity.ClaimRows.block_size
#print axioms ATL.Complexity.ClaimRows.positive
#print axioms ATL.Complexity.ClaimRows.interval
#print axioms ATL.Complexity.ClaimRows.length
#print axioms ATL.Complexity.ClaimRows.no_duplicates
#print axioms ATL.Complexity.ClaimRows.ordered
#print axioms ATL.Complexity.ClaimRows.encode
#print axioms ATL.Complexity.ClaimRows.decode
#print axioms ATL.Complexity.ClaimRows.endpoints
#print axioms ATL.Complexity.ClaimRows.claim_iff
#print axioms ATL.Complexity.ClaimRows.nested_visit
#print axioms ATL.Complexity.ClaimRows.probe_eq
#print axioms ATL.Complexity.ClaimRows.writeBlock_eq
#print axioms ATL.Complexity.ClaimRows.dispatch

namespace ClaimRowsRegression
open ATL.Complexity ATL.Complexity.ClaimGame ATL.Complexity.ClaimGame.Stream

-- Filter the full decoder independently of the nested enumeration.
private def checkOrder (n a h : Nat) : Bool :=
  let ids := (List.finRange (stateCount n a h)).filter fun i =>
    match (states n a h).decode i with
    | .claim .. => true
    | _ => false
  ClaimRows.indices n a h == ids

#guard checkOrder 0 0 0
#guard checkOrder 1 0 1
#guard checkOrder 2 1 0
#guard (ClaimRows.indices 1 0 1).map Fin.val == List.range' 3 96

private def source : Machine 1 0 :=
  ⟨0,fun _ => some true,fun _ s => ⟨0,s,.stay⟩⟩

private def checkBits (h : Nat) (w : List Bool) : Bool :=
  let emit := fun (acc : Array Bool) (b : Bool) => acc.push b
  let direct := visit (claims 1 0 h) (fun acc p =>
    row emit source (source.circle h w) acc (ClaimRows.globalId p)) #[]
  ClaimRows.writeBlock source emit h w #[] == direct

#guard checkBits 0 []
#guard checkBits 1 [false,true]

end ClaimRowsRegression

-- Ordered challenge rows and the complete abstract row traversal.
#print axioms ATL.Complexity.ClaimRows.consecutive_map
#print axioms ATL.Complexity.ClaimRows.blocks
#print axioms ATL.Complexity.ClaimRows.nodup_ids
#print axioms ATL.Complexity.ClaimRows.same_ids
#print axioms ATL.Complexity.ChallengeRows.challenge_number
#print axioms ATL.Complexity.ChallengeRows.decoded
#print axioms ATL.Complexity.ChallengeRows.number
#print axioms ATL.Complexity.ChallengeRows.block_size
#print axioms ATL.Complexity.ChallengeRows.interval
#print axioms ATL.Complexity.ChallengeRows.length
#print axioms ATL.Complexity.ChallengeRows.no_duplicates
#print axioms ATL.Complexity.ChallengeRows.ordered
#print axioms ATL.Complexity.ChallengeRows.encode
#print axioms ATL.Complexity.ChallengeRows.decode
#print axioms ATL.Complexity.ChallengeRows.nested_visit
#print axioms ATL.Complexity.ChallengeRows.ends_at_state_count
#print axioms ATL.Complexity.ChallengeRows.empty
#print axioms ATL.Complexity.ChallengeRows.endpoints
#print axioms ATL.Complexity.ChallengeRows.challenge_iff
#print axioms ATL.Complexity.ChallengeRows.no_request
#print axioms ATL.Complexity.ChallengeRows.premise_order
#print axioms ATL.Complexity.ChallengeRows.emitRow_eq
#print axioms ATL.Complexity.ChallengeRows.writeBlock_eq
#print axioms ATL.Complexity.ChallengeRows.writeBlock_zero
#print axioms ATL.Complexity.ChallengeRows.all_indices
#print axioms ATL.Complexity.ChallengeRows.writeRows_eq

namespace ChallengeRowsRegression
open ATL.Complexity ATL.Complexity.ClaimGame ATL.Complexity.ClaimGame.Stream

private def checkOrder (n a h : Nat) : Bool :=
  let ids := List.finRange (stateCount n a h)
  let challengesOnly := ids.filter fun i =>
    match (states n a h).decode i with
    | .challenge .. => true
    | _ => false
  let c := ChallengeRows.indices n a h
  c == challengesOnly &&
    ChallengeRows.initial n a h ++ ClaimRows.indices n a h ++ c == ids &&
    c.all fun i => (request ((states n a h).decode i)).isNone

#guard checkOrder 0 0 0
#guard checkOrder 1 0 1
#guard checkOrder 0 1 2
#guard (ChallengeRows.indices 1 0 1).map Fin.val == List.range' 99 1728

private def source : Machine 1 0 :=
  ⟨0,fun _ => some true,fun _ s => ⟨0,s,.stay⟩⟩

private def checkBits (h : Nat) (w : List Bool) : Bool :=
  let emit := fun (acc : Array Bool) (b : Bool) => acc.push b
  let direct := visit (stateCount 1 0 h) (row emit source (source.circle h w)) #[true]
  ChallengeRows.writeRows source emit h w #[true] == direct

#guard ChallengeRows.writeBlock 1 0 0 (fun k _ => k+1) 7 == 7
#guard checkBits 0 []
#guard checkBits 1 [false,true]

end ChallengeRowsRegression

-- Actual fixed-word output, including the two leading headers.
#print axioms ATL.Complexity.FixedOutput.one_tick
#print axioms ATL.Complexity.FixedOutput.progress
#print axioms ATL.Complexity.FixedOutput.standalone
#print axioms ATL.Complexity.FixedOutput.handoff
#print axioms ATL.Complexity.FixedOutput.chain_prefix
#print axioms ATL.Complexity.FixedOutput.chain_word
#print axioms ATL.Complexity.FixedOutput.header_bits
#print axioms ATL.Complexity.FixedOutput.header_fold
#print axioms ATL.Complexity.FixedOutput.split_stream
#print axioms ATL.Complexity.FixedOutput.stream_prefix
#print axioms ATL.Complexity.FixedOutput.first_headers
#print axioms ATL.Complexity.FixedOutput.append_payload

namespace FixedOutputRegression
open ATL.Complexity ATL.Complexity.FixedOutput ATL.Complexity.ClaimGame.Stream

-- A first tick emits a bit, writes a mark and moves both heads.
private def marked : Transducer 2 1 where
  start := 0
  halt q := q == 1
  transition _ _ _ := ⟨1,.right,.work 0,.right,some false⟩

private def checkWord (xs w : List Bool) : Bool :=
  let m := marked.chain (FixedOutput.machine 1 xs)
  (List.range (xs.length+1)).all fun j =>
    let z := m.run w (1+j)
    m.halt z.control == (j == xs.length) &&
    m.output w (1+j) == false :: xs.take j && m.space w (1+j) == 2 &&
    z.input.val == 1 && z.head == 1 && z.tape 0 == .work 0 && z.tape 1 == .blank

#guard checkWord [] []
#guard checkWord [false] [true]
#guard checkWord [true] []
#guard checkWord headers [false,true]
#guard checkWord payload [true,false]
#guard (FixedOutput.machine 0 headers).output [] 5 == [true,true,false,true,false]
#guard ((FixedOutput.machine 0 [true]).chain (FixedOutput.machine 0 [])).output [] 1 == [true]

end FixedOutputRegression

-- Header length supplied on the work tape.
#print axioms ATL.Complexity.UnaryOutput.simulation
#print axioms ATL.Complexity.UnaryOutput.emit_tick
#print axioms ATL.Complexity.UnaryOutput.body_sim
#print axioms ATL.Complexity.UnaryOutput.body_run
#print axioms ATL.Complexity.UnaryOutput.trace_output
#print axioms ATL.Complexity.UnaryOutput.chain_trace
#print axioms ATL.Complexity.UnaryOutput.header_run
#print axioms ATL.Complexity.UnaryOutput.clear_frame
#print axioms ATL.Complexity.UnaryOutput.state_prefix
#print axioms ATL.Complexity.UnaryOutput.state_header

namespace UnaryOutputRegression
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter

-- Keep a sentinel in slot zero and start on the right input marker.
private def checkUnary (w : List Bool) (x j : Nat) : Bool := Id.run do
  let c := 3
  let width := widthAt c w
  if x >= 2^width || j == 0 || j >= 4 then return false
  let expected := layout (offset c 0 w) (List.replicate width true) (bank c w 5)
  let t := layout (offset c j w) ((List.range width).map x.testBit) expected
  let m := UnaryOutput.machine (4-j)
  let home := offset c 4 w
  let cursor : Transducer.Position w := ⟨w.length+1,by omega⟩
  let mut z := { m.initial w with head := home, input := cursor, tape := t }
  let mut bits := #[]
  for _ in [:50*(x+1)*(home+1)] do
    if m.halt z.control then break
    unless offset c j w <= z.head && z.head <= home && z.input == cursor do return false
    let (u,f) := m.tick z
    if let some bit := f then bits := bits.push bit
    z := u
  return m.halt z.control && z.input == cursor && z.head == home &&
    bits.toList == List.replicate x true ++ [false] &&
    (List.range (offset c 5 w + 1)).all fun i => z.tape i == expected i

-- A genuine preceding computation loads the marked length, then emits
-- a nonempty prefix. The test value here is the marked length.
private def checkLinked (w : List Bool) : Bool := Id.run do
  let p := (ClockBase.machine 2 3 4).chain (FixedOutput.machine 1 FixedOutput.headers)
  let m := p.chain (UnaryOutput.machine 1)
  let mut z := m.initial w
  let mut bits := #[]
  let mut high := 0
  let mut before := 0
  for _ in [:100000] do
    if m.halt z.control then break
    if bits.size == 5 && before == 0 then before := high+1
    let (u,f) := m.tick z
    if let some bit := f then bits := bits.push bit
    high := max high u.head
    z := u
  return m.halt z.control && z.input.val == 0 && z.head == offset 2 4 w &&
    before == high+1 && bits.toList == FixedOutput.headers ++ ATL.Encoding.putHeader (w.length+2) [] &&
    (List.range (offset 2 5 w + 1)).all fun i => z.tape i == bank 2 w 5 i

#guard checkUnary [] 0 3
#guard checkUnary [] 1 1
#guard checkUnary [] 7 2
#guard checkUnary [true] 8 3
#guard checkLinked []
#guard checkLinked [false,true]

end UnaryOutputRegression
#print axioms ATL.Complexity.StateCount.count_eq
#print axioms ATL.Complexity.StateCount.bounds
#print axioms ATL.Complexity.StateCount.affine_run
#print axioms ATL.Complexity.StateCount.placement
#print axioms ATL.Complexity.StateCount.load
#print axioms ATL.Complexity.StateCount.first_three

namespace StateCountRegression
open ATL.Complexity ClaimGame StateCount

#guard factor 0 0 0 == 12
#guard stateCount 0 0 0 == 15
#guard factor 1 0 2 == 1800
#guard stateCount 1 0 2 == 5403
#guard stateCount 2 1 1 == 14019

end StateCountRegression
#print axioms ATL.Complexity.RootIndex.significant_cons
#print axioms ATL.Complexity.RootIndex.left
#print axioms ATL.Complexity.RootIndex.right
#print axioms ATL.Complexity.RootIndex.sweep
#print axioms ATL.Complexity.RootIndex.Path.run
#print axioms ATL.Complexity.RootIndex.chain_scan
#print axioms ATL.Complexity.RootIndex.zero_bits
#print axioms ATL.Complexity.RootIndex.zero_index
#print axioms ATL.Complexity.RootIndex.root_prefix
#print axioms ATL.Complexity.RootIndex.predecessor
#print axioms ATL.Complexity.RootIndex.before_rows

namespace RootIndexRegression
open ATL.Complexity ATL.Complexity.BinaryCounter ATL.Complexity.RootIndex

-- Scan a padded predecessor with a nonblank sentinel beyond home.
def check (q width : Nat) : Bool := Id.run do
  let home := width+2
  let old := put (fun _ => .blank) (home+1) (.input true)
  let t := layout 0 ((List.range width).map (q-1).testBit) old
  let cleared := layout 0 (List.replicate width false) old
  let mut z : Transducer.Internal 5 1 [true] := { scan.initial [true] with tape := t, head := home, input := 2 }
  let mut out := #[]
  for _ in [:2*width+4] do
    if scan.halt z.control || z.head > home then return false
    let (u,f) := scan.tick z
    if let some bit := f then out := out.push bit
    z := u
  return scan.halt z.control && z.head == home && z.input.val == 2 &&
    out.toList == List.replicate (ATL.Encoding.indexWidth q) false &&
    (List.range (home+2)).all fun j => z.tape j == cleared j

#guard check 2 1
#guard check 7 6
#guard check 8 6
#guard check 9 6
#guard check 256 8
#guard check 257 12

end RootIndexRegression
#print axioms ATL.Complexity.RootRow.count_eq
#print axioms ATL.Complexity.RootRow.fields_length
#print axioms ATL.Complexity.RootRow.row_split
#print axioms ATL.Complexity.RootRow.table_split
#print axioms ATL.Complexity.RootRow.split_stream
#print axioms ATL.Complexity.RootRow.prefix_eq
#print axioms ATL.Complexity.RootRow.load
#print axioms ATL.Complexity.RootRow.count_run
#print axioms ATL.Complexity.RootRow.before_successors

namespace RootRowRegression
open ATL.Complexity ClaimGame RootRow

#guard rootCount 1 0 0 == 12
#guard rootCount 1 0 1 == 24
#guard rootCount 2 1 1 == 64
#guard fields 1 0 1 == [false] ++ List.replicate 24 true ++ [false,true,false]
#guard fields 2 1 3 == [false] ++ List.replicate 128 true ++ [false,true,false]
#guard (fields 1 0 7).length == 100

end RootRowRegression
#print axioms ATL.Complexity.RootSuccessors.move_number
#print axioms ATL.Complexity.RootSuccessors.ordered
#print axioms ATL.Complexity.RootSuccessors.endpoints
#print axioms ATL.Complexity.RootSuccessors.target_eq
#print axioms ATL.Complexity.RootSuccessors.destination_number
#print axioms ATL.Complexity.RootSuccessors.bits_eq
#print axioms ATL.Complexity.RootSuccessors.field_length
#print axioms ATL.Complexity.RootSuccessors.bits_length
#print axioms ATL.Complexity.RootSuccessors.visit_eq_bits
#print axioms ATL.Complexity.RootSuccessors.after_root

namespace RootSuccessorRegression
open ATL.Complexity ClaimGame RootSuccessors

private def sample : Machine 3 1 where
  start := 0
  answer q := if q = 0 then some true else if q = 1 then some false else none
  transition q b := ⟨q,b,.stay⟩

private def dest (i : Circular.Index 1) (s : Fin 4) (q : Fin 3) :=
  (destination sample i s q).val

#guard dest 0 0 0 == 132
#guard dest 0 0 1 == 2
#guard dest 0 0 2 == 2
#guard dest 0 1 0 == 136
#guard dest 1 0 0 == 148
#guard dest 7 3 0 == 256
#guard (movesInOrder 3 1 1).map Fin.val == List.range 96
#guard (bits sample 1).length == 96 * 16

end RootSuccessorRegression
#print axioms ATL.Complexity.RootIndex.result_eq
#print axioms ATL.Complexity.DigitScan.left
#print axioms ATL.Complexity.DigitScan.right
#print axioms ATL.Complexity.DigitScan.sweep
#print axioms ATL.Complexity.DigitScan.Path.run
#print axioms ATL.Complexity.DigitScan.chain_scan
#print axioms ATL.Complexity.PaddedIndex.marked_bounds
#print axioms ATL.Complexity.PaddedIndex.extra_digit
#print axioms ATL.Complexity.PaddedIndex.capacity
#print axioms ATL.Complexity.PaddedIndex.index_value
#print axioms ATL.Complexity.PaddedIndex.representation
#print axioms ATL.Complexity.PaddedIndex.stored_form
#print axioms ATL.Complexity.PaddedIndex.skip_padding
#print axioms ATL.Complexity.PaddedIndex.copy_digits
#print axioms ATL.Complexity.PaddedIndex.result_eq
#print axioms ATL.Complexity.PaddedIndex.append_index
#print axioms ATL.Complexity.PaddedIndex.from_scratch_slot

namespace PaddedIndexRegression
open ATL.Complexity ATL.Complexity.BinaryCounter ATL.Complexity.PaddedIndex

-- Build the tape from the number, independently of the expected output.
def check (q v padding : Nat) : Bool := Id.run do
  if h : v < q then
    let x : Fin q := ⟨v,h⟩
    let width := ATL.Encoding.indexWidth q + 1 + padding
    let home := width+2
    let old := put (fun _ => .blank) (home+1) (.input true)
    let t := layout 0 ((List.range width).map (marked x).testBit) old
    let cleared := layout 0 (List.replicate width false) old
    let mut z : Transducer.Internal 5 1 [true] :=
      { scan.initial [true] with tape := t, head := home, input := 2 }
    let mut out := #[]
    for _ in [:2*width+4] do
      if scan.halt z.control || z.head > home then return false
      let (u,f) := scan.tick z
      if let some bit := f then out := out.push bit
      z := u
    return scan.halt z.control && z.head == home && z.input.val == 2 &&
      out.toList == ATL.Encoding.putIndex x [] &&
      (List.range (home+2)).all fun j => z.tape j == cleared j
  else return false

#guard check 1 0 0
#guard check 2 1 3
#guard check 7 6 0
#guard check 8 0 4
#guard check 8 7 0
#guard check 9 2 3
#guard check 9 8 0
#guard check 256 255 0
#guard check 257 256 5

end PaddedIndexRegression
#print axioms ATL.Complexity.IndexMarker.marked_fit
#print axioms ATL.Complexity.IndexMarker.marker_fit
#print axioms ATL.Complexity.IndexMarker.bump_run
#print axioms ATL.Complexity.IndexMarker.load
#print axioms ATL.Complexity.IndexMarker.chain_load
#print axioms ATL.Complexity.IndexMarker.before_target

namespace IndexMarkerRegression
open ATL.Complexity Adjacent BinaryCounter IndexMarker

-- Start with Q minus one in the scratch slot and the cursor on the right marker.
def check (q pad : Nat) : Bool := Id.run do
  let d := ATL.Encoding.indexWidth q
  let c := d+1+pad
  let w : List Bool := []
  let home := offset c 4 w
  let old := layout (offset c 0 w) (List.replicate c true) (bank c w 5)
  let setSlot := fun (x : Nat) => layout (offset c 3 w) ((List.range c).map x.testBit) old
  let expected := setSlot (2^d)
  let m := bump.runOn
  let mut z : Transducer.Internal bump.n 1 [] :=
    { m.initial [] with tape := setSlot (q-1), head := home, input := 1 }
  for _ in [:50*(home+1)] do
    if m.halt z.control then break
    if z.head > home || z.input.val != 1 then return false
    let (u,f) := m.tick z
    if f.isSome then return false
    z := u
  return m.halt z.control && z.head == home && z.input.val == 1 &&
    (List.range (offset c 5 w + 1)).all fun j => z.tape j == expected j

#guard check 2 0
#guard check 7 3
#guard check 8 0
#guard check 9 2
#guard check 255 1
#guard check 256 0
#guard check 257 4

end IndexMarkerRegression

#print axioms ATL.Complexity.StateCount.affine_at
#print axioms ATL.Complexity.RootTarget.zero_slot
#print axioms ATL.Complexity.RootTarget.frame
#print axioms ATL.Complexity.RootTarget.recover
#print axioms ATL.Complexity.RootTarget.add_run
#print axioms ATL.Complexity.RootTarget.lose
#print axioms ATL.Complexity.RootTarget.append
#print axioms ATL.Complexity.RootTarget.split_zero
#print axioms ATL.Complexity.RootTarget.first_bits
#print axioms ATL.Complexity.RootTarget.prefix_of_split
#print axioms ATL.Complexity.RootTarget.first_prefix
#print axioms ATL.Complexity.RootTarget.first_field
#print axioms ATL.Complexity.RootTarget.first_lose
#print axioms ATL.Complexity.RootChoice.scale_eq
#print axioms ATL.Complexity.RootChoice.scale_fit
#print axioms ATL.Complexity.RootChoice.product_run
#print axioms ATL.Complexity.RootChoice.accepting
#print axioms ATL.Complexity.RootChoice.writes
#print axioms ATL.Complexity.RootChoice.first
#print axioms ATL.Complexity.RootBatch.single
#print axioms ATL.Complexity.RootBatch.sequence_run
#print axioms ATL.Complexity.RootBatch.schedule_eq
#print axioms ATL.Complexity.RootBatch.fields_eq
#print axioms ATL.Complexity.RootBatch.length_fixed
#print axioms ATL.Complexity.RootBatch.fields_length
#print axioms ATL.Complexity.RootBatch.exact_prefix
#print axioms ATL.Complexity.RootBatch.ordered_prefix
#print axioms ATL.Complexity.RootBatch.eight_groups
#print axioms ATL.Complexity.OutputLoop.silent
#print axioms ATL.Complexity.OutputLoop.Segment.transfer
#print axioms ATL.Complexity.OutputLoop.Segment.realize
#print axioms ATL.Complexity.OutputLoop.quiet
#print axioms ATL.Complexity.OutputLoop.branch
#print axioms ATL.Complexity.OutputLoop.redirect
#print axioms ATL.Complexity.OutputLoop.last
#print axioms ATL.Complexity.OutputLoop.more
#print axioms ATL.Complexity.OutputLoop.chain_run
#print axioms ATL.Complexity.OutputLoop.Segment.widen
#print axioms ATL.Complexity.OutputLoop.farther
#print axioms ATL.Complexity.LiveTarget.scan_segment
#print axioms ATL.Complexity.LiveTarget.emit_index
#print axioms ATL.Complexity.LiveTarget.split_value
#print axioms ATL.Complexity.LiveTarget.series_run
#print axioms ATL.Complexity.LiveTarget.prepared
#print axioms ATL.Complexity.LiveTarget.finish_run
#print axioms ATL.Complexity.LiveTarget.field_run
#print axioms ATL.Complexity.LiveTarget.group_run
#print axioms ATL.Complexity.RootLoop.ready_below
#print axioms ATL.Complexity.RootLoop.replace
#print axioms ATL.Complexity.RootLoop.test_run
#print axioms ATL.Complexity.RootLoop.step
#print axioms ATL.Complexity.RootLoop.suffix_run
#print axioms ATL.Complexity.RootLoop.clearing
#print axioms ATL.Complexity.RootLoop.run
#print axioms ATL.Complexity.RootLoop.start_run
#print axioms ATL.Complexity.RootComplete.init_bound
#print axioms ATL.Complexity.RootComplete.extended
#print axioms ATL.Complexity.RootComplete.allocate
#print axioms ATL.Complexity.RootComplete.space_bound
#print axioms ATL.Complexity.RootComplete.after_row
#print axioms ATL.Complexity.RootComplete.prefix_lengths
#print axioms ATL.Complexity.RootComplete.logSpace_prefix

namespace RootEmissionRegression
open ATL.Complexity Adjacent BinaryCounter ClaimGame

private def sample (answer : Option Bool) : Machine 2 0 where
  start := 1
  answer q := if q == 0 then answer else some true
  transition q b := ⟨q,b,.stay⟩

-- The initial machine control is deliberately different from the first move's control.
#guard (RootTarget.firstTarget (sample none) 1).val == 2
#guard (RootTarget.firstTarget (sample (some false)) 1).val == 2
#guard (RootTarget.firstTarget (sample (some true)) 1).val == 76
#guard (RootTarget.firstTarget (sample (some true)) 0).val == 4
#guard RootChoice.lowPart (a := 0) 7 (2 : Fin 3) (1 : Fin 2) == 74
#guard (RootBatch.schedule (sample none) 0 0).isEmpty
#guard (RootBatch.initialMoves 2 0 1 8).length == 48
#guard (RootBatch.initialMoves 2 0 1 9).length == 48
#guard (List.finRange 8).flatMap (LiveTarget.groupBits (H := 1) (sample none)) ==
  RootSuccessors.bits (sample none) 1

-- The first increment sets bit zero. The second must carry into bit one.
-- Inspect the entire bank, a sentinel beyond it, the input cursor and every head bound.
private def checkLose (d padding : Nat) : Bool := Id.run do
  let c := d + 1 + padding
  let w : List Bool := []
  let home := offset c 4 w
  let stop := offset c 5 w
  let old := put (bank c w 5) stop (.input true)
  let t := layout (offset c 3 w) ((List.range c).map (2^d : Nat).testBit) old
  let m := (RootTarget.add 0 2).runOn.chain PaddedIndex.scan
  let mut z : Transducer.Internal ((RootTarget.add 0 2).n + 5) 1 [] := { m.initial w with tape := t, head := home, input := 1 }
  let mut out := #[]
  for _ in [:100*(home+1)] do
    if m.halt z.control then break
    if z.head > home || z.input.val != 1 then return false
    let (u,f) := m.tick z
    if let some bit := f then out := out.push bit
    z := u
  return m.halt z.control && z.head == home && z.input.val == 1 &&
    out.toList == List.replicate (d-2) false ++ [true,false] &&
    (List.range (stop+1)).all fun j => z.tape j == old j

#guard checkLose 2 0
#guard checkLose 3 2
#guard checkLose 4 0
#guard checkLose 11 0
#guard checkLose 16 5

end RootEmissionRegression

#print axioms ATL.Complexity.SinkRows.number
#print axioms ATL.Complexity.SinkRows.canonical
#print axioms ATL.Complexity.SinkRows.row_length
#print axioms ATL.Complexity.SinkRows.split_stream
#print axioms ATL.Complexity.SinkRows.exact_prefix
#print axioms ATL.Complexity.SinkRows.index_run
#print axioms ATL.Complexity.SinkRows.append_row
#print axioms ATL.Complexity.SinkRows.before_claims
#print axioms ATL.Complexity.SinkRows.logSpace_prefix

namespace SinkRegression
open ATL.Complexity Adjacent BinaryCounter RegisterBranch SinkRows

#guard row 1 0 0 true == [true,true,false,true,false,false,false,false,false,true]
#guard row 1 0 0 false == [false,true,false,true,false,false,false,false,true,false]
#guard endCut 1 0 1 == 2168

-- Start just after marker preparation. Preserve the outer slot and a sentinel.
private def check (win : Bool) (pad : Nat) : Bool := Id.run do
  let c := 12 + pad
  let home := offset c 5 []
  let stop := offset c 6 []
  let old := put (bank c [] 6) stop (.input true)
  let t := layout (offset c 3 []) ((List.range c).map (2048 : Nat).testBit) old
  let R := (Control.branch (RootTarget.add 0 (if win then 1 else 2))
    (fun _ => LiveTarget.scanner)).farther
  let m := (FixedOutput.machine 1 (header win)).chain R.runOn
  let mut z : Transducer.Internal ((header win).length+1+R.n) 1 [] :=
    { m.initial [] with head := home, tape := t }
  let mut out := #[]
  for _ in [:1000] do
    if m.halt z.control then break
    if z.head > home || z.input.val != 0 then return false
    let (u,f) := m.tick z
    if let some bit := f then out := out.push bit
    z := u
  return m.halt z.control && z.head == home && z.input.val == 0 &&
    out.toList == [win,true,false,true,false] ++ List.replicate 9 false ++ [!win,win] &&
    (List.range (stop+1)).all fun j => z.tape j == old j

#guard check true 0
#guard check false 0
#guard check true 5
#guard check false 5

end SinkRegression

#print axioms ATL.Complexity.FirstClaim.first_number
#print axioms ATL.Complexity.FirstClaim.order
#print axioms ATL.Complexity.FirstClaim.mismatch
#print axioms ATL.Complexity.FirstClaim.canonical
#print axioms ATL.Complexity.FirstClaim.first_row
#print axioms ATL.Complexity.FirstClaim.row_length
#print axioms ATL.Complexity.FirstClaim.split
#print axioms ATL.Complexity.FirstClaim.append_row
#print axioms ATL.Complexity.FirstClaim.after_first
#print axioms ATL.Complexity.FirstClaim.logSpace_prefix

namespace FirstClaimRegression
open ATL.Complexity ClaimGame ClaimGame.Stream FirstClaim

private def sample : Machine 1 0 where
  start := 0
  answer _ := some true
  transition q b := ⟨q,b,.stay⟩

private def emitted (w : List Bool) (x : Cell 1 0) :=
  ((input sample (sample.circle 1 w)).rows
    ((states 1 0 1).encode (.claim 0 (origin 1) x))).bits

#guard (first 1 0 0).val == 3
#guard emitted [] ⟨.blank,none⟩ == row 1 0 1 false
#guard emitted [false] ⟨.blank,none⟩ == row 1 0 1 false
#guard emitted [true] ⟨.blank,none⟩ == row 1 0 1 false
#guard emitted [] ⟨.blank,some 0⟩ == row 1 0 1 true
#guard emitted [true] ⟨.blank,some 0⟩ == row 1 0 1 false
#guard emitted [true] ⟨.input true,some 0⟩ == row 1 0 1 true
#guard targets 1 0 1 false == (List.replicate 216 (List.replicate 9 false ++ [true,false])).flatten
#guard size 1 0 1 == 2596
#guard cut 1 0 1 == 4764

end FirstClaimRegression

#print axioms ATL.Complexity.ChallengeBlock.canonical
#print axioms ATL.Complexity.ChallengeBlock.run
#print axioms ATL.Complexity.ChallengeBlock.complete
#print axioms ATL.Complexity.ChallengeBlock.writer
#print axioms ATL.Complexity.ChallengeBlock.hard
#print axioms ATL.Complexity.ClaimBlock.number
#print axioms ATL.Complexity.ClaimBlock.later_interval
#print axioms ATL.Complexity.ClaimBlock.ordered
#print axioms ATL.Complexity.ClaimBlock.canonical
#print axioms ATL.Complexity.ClaimBlock.split
#print axioms ATL.Complexity.ClaimBlock.length
#print axioms ATL.Complexity.ClaimBlock.run
#print axioms ATL.Complexity.ClaimBlock.after_claims
#print axioms ATL.Complexity.ClaimBlock.logSpace_prefix
#print axioms ATL.Complexity.LiveProbe.bit_run
#print axioms ATL.Complexity.LiveProbe.fixed
#print axioms ATL.Complexity.LiveProbe.dispatch
#print axioms ATL.Complexity.LiveProbe.read_address
#print axioms ATL.Complexity.LiveProbe.probe_run
#print axioms ATL.Complexity.LiveProbe.inspect_run
#print axioms ATL.Complexity.LiveTarget.indexed_run
#print axioms ATL.Complexity.PairLimit.positive
#print axioms ATL.Complexity.PairLimit.fits_count
#print axioms ATL.Complexity.PairLimit.load
#print axioms ATL.Complexity.PairLimit.check
#print axioms ATL.Complexity.PairLimit.boundary
#print axioms ATL.Complexity.PairRotate.room
#print axioms ATL.Complexity.PairRotate.residue
#print axioms ATL.Complexity.PairRotate.left_run
#print axioms ATL.Complexity.PairRotate.right_run
#print axioms ATL.Complexity.PairShift.Effect.thenDo
#print axioms ATL.Complexity.PairShift.same
#print axioms ATL.Complexity.PairShift.down
#print axioms ATL.Complexity.PairShift.plus
#print axioms ATL.Complexity.PairShift.minus
#print axioms ATL.Complexity.PositiveTarget.base_eq
#print axioms ATL.Complexity.PositiveTarget.load
#print axioms ATL.Complexity.PositiveTarget.marked_eq
#print axioms ATL.Complexity.PositiveTarget.challenge_run
#print axioms ATL.Complexity.PositiveTarget.field_run
#print axioms ATL.Complexity.PositiveTarget.target_eq
#print axioms ATL.Complexity.PositiveTarget.canonical
#print axioms ATL.Complexity.PositiveTarget.row_run
#print axioms ATL.Complexity.PositiveTarget.length
#print axioms ATL.Complexity.PremiseWriter.number
#print axioms ATL.Complexity.PremiseWriter.center_run
#print axioms ATL.Complexity.PremiseWriter.visit_run
#print axioms ATL.Complexity.PremiseWriter.run
#print axioms ATL.Complexity.PremiseWriter.canonical
#print axioms ATL.Complexity.Residue.advance
#print axioms ATL.Complexity.Residue.trace
#print axioms ATL.Complexity.Residue.run
#print axioms ATL.Complexity.RootChoice.scaled_eq
#print axioms ATL.Complexity.RootChoice.scaled_run
#print axioms ATL.Complexity.RootLoop.width_boundary
#print axioms ATL.Complexity.RootLoop.step_with
#print axioms ATL.Complexity.RootLoop.suffix_run_with
#print axioms ATL.Complexity.RootLoop.run_with
#print axioms ATL.Complexity.RootTarget.clock_add_run
#print axioms ATL.Complexity.SecondClaim.number
#print axioms ATL.Complexity.SecondClaim.order
#print axioms ATL.Complexity.SecondClaim.matches_iff
#print axioms ATL.Complexity.SecondClaim.row_eq
#print axioms ATL.Complexity.SecondClaim.test_run
#print axioms ATL.Complexity.SecondClaim.split
#print axioms ATL.Complexity.SecondClaim.run
#print axioms ATL.Complexity.SecondClaim.after_second
#print axioms ATL.Complexity.SecondClaim.logSpace_prefix
#print axioms ATL.Complexity.SeedBlock.interval
#print axioms ATL.Complexity.SeedBlock.ordered
#print axioms ATL.Complexity.SeedBlock.split_ids
#print axioms ATL.Complexity.SeedBlock.canonical
#print axioms ATL.Complexity.SeedBlock.split
#print axioms ATL.Complexity.SeedBlock.length
#print axioms ATL.Complexity.SeedBlock.run
#print axioms ATL.Complexity.SeedBlock.after_zero
#print axioms ATL.Complexity.SeedBlock.logSpace_prefix
#print axioms ATL.Complexity.SeedRows.seed_eq
#print axioms ATL.Complexity.SeedRows.hit_iff
#print axioms ATL.Complexity.SeedRows.unique_hit
#print axioms ATL.Complexity.SeedRows.one_run
#print axioms ATL.Complexity.SeedRows.emit_run
#print axioms ATL.Complexity.SeedRows.run
#print axioms ATL.Complexity.SeedRows.length
#print axioms ATL.Complexity.SinkRows.index_at

namespace WriterRegression
open ATL.Complexity ClaimGame ClaimGame.Stream
private def sample (s : Fin 2) : Machine 2 0 where
  start := s
  answer _ := none
  transition q b := ⟨q,b,.stay⟩

#guard SecondClaim.answer (sample 0) none
#guard !SecondClaim.answer (sample 1) none
#guard !SecondClaim.answer (sample 0) (some true)
#guard !SecondClaim.answer (sample 0) (some false)
#guard SeedBlock.cut 1 0 1 == 126776
#guard ClaimBlock.cut 1 0 1 == 251384
#guard PairRotate.pair (1 : Fin 3) (Circular.left 0) == 31
#guard PairRotate.pair (1 : Fin 3) (Circular.right 15) == 16
#guard PairRotate.pair (0 : Fin 1) (Circular.left 0) == 7
#guard PairRotate.pair (0 : Fin 1) (Circular.right 7) == 0
end WriterRegression

-- MC-006. Word validation, stored truth vectors and indexed successor reads.
#print axioms ATL.Encoding.GameBounds.sum_mono
#print axioms ATL.Encoding.GameBounds.one_le_sum
#print axioms ATL.Encoding.GameBounds.product_eq
#print axioms ATL.Encoding.GameBounds.count_eq
#print axioms ATL.Encoding.GameBounds.row_le
#print axioms ATL.Encoding.GameBounds.state_le
#print axioms ATL.Encoding.GameBounds.joint
#print axioms ATL.Encoding.GameBounds.decoded
#print axioms ATL.Encoding.GameBounds.local_entries
#print axioms ATL.Encoding.Skip.drop_exact
#print axioms ATL.Encoding.Skip.many_add
#print axioms ATL.Encoding.Skip.many_mul
#print axioms ATL.Encoding.Skip.transport
#print axioms ATL.Encoding.Skip.seq
#print axioms ATL.Encoding.Skip.table
#print axioms ATL.Encoding.MenuScan.sound
#print axioms ATL.Encoding.MenuScan.complete
#print axioms ATL.Encoding.MenuScan.bound
#print axioms ATL.Encoding.MenuScan.multiply_le
#print axioms ATL.Encoding.RowScan.mask_iff
#print axioms ATL.Encoding.RowScan.successors_iff
#print axioms ATL.Encoding.RowScan.exact_row
#print axioms ATL.Encoding.RowScan.rows
#print axioms ATL.Encoding.TreeScan.fields
#print axioms ATL.Encoding.TreeScan.progress
#print axioms ATL.Encoding.TreeScan.prepend
#print axioms ATL.Encoding.TreeScan.peel
#print axioms ATL.Encoding.TreeScan.decreases
#print axioms ATL.Encoding.TreeScan.correct
#print axioms ATL.Encoding.TreeScan.valid_iff
#print axioms ATL.Encoding.GameScan.valid_iff
#print axioms ATL.Encoding.GameScan.agrees
#print axioms ATL.Encoding.GameScan.bounded
#print axioms ATL.Encoding.GameScan.guarded_eq
#print axioms ATL.Encoding.ScanCost.total
#print axioms ATL.Encoding.ScanCost.compose
#print axioms ATL.Encoding.ScanCost.erase
#print axioms ATL.Encoding.ScanCost.success_bound
#print axioms ATL.Encoding.ScanCost.reject_bound
#print axioms ATL.Encoding.ScanCost.charge
#print axioms ATL.Encoding.ScanCost.header_bound
#print axioms ATL.Encoding.ScanCost.dest_bound
#print axioms ATL.Encoding.ScanCost.indices_bound
#print axioms ATL.Encoding.ScanCost.indices_eq
#print axioms ATL.Encoding.RowCost.menus_bound
#print axioms ATL.Encoding.RowCost.menus_eq
#print axioms ATL.Encoding.RowCost.successors_eq
#print axioms ATL.Encoding.RowCost.row_bound
#print axioms ATL.Encoding.RowCost.row_eq
#print axioms ATL.Encoding.RowCost.rows_bound
#print axioms ATL.Encoding.RowCost.rows_eq
#print axioms ATL.Encoding.GameCost.syntax_bound
#print axioms ATL.Encoding.GameCost.syntax_eq
#print axioms ATL.Encoding.GameCost.bounded
#print axioms ATL.Encoding.GameCost.answer_step
#print axioms ATL.Encoding.GameCost.agrees
#print axioms ATL.Encoding.GameCost.validation
#print axioms ATL.Encoding.GameCost.valid_bound
#print axioms ATL.Encoding.RegionPass.sweep_bound
#print axioms ATL.Encoding.RegionPass.look
#print axioms ATL.Encoding.RegionPass.next_correct
#print axioms ATL.Encoding.RegionPass.safety_correct
#print axioms ATL.Encoding.RegionPass.reach_correct
#print axioms ATL.Encoding.RegionPass.safety_cost
#print axioms ATL.Encoding.RegionPass.reach_cost
#print axioms ATL.Encoding.RegionEval.correct
#print axioms ATL.Encoding.RegionEval.semantic
#print axioms ATL.Encoding.RegionEval.same
#print axioms ATL.Encoding.RegionEval.accounting
#print axioms ATL.Encoding.RegionEval.rounds_le
#print axioms ATL.Encoding.RegionEval.probes_le
#print axioms ATL.Encoding.Instructions.read_put
#print axioms ATL.Encoding.Instructions.code_length
#print axioms ATL.Encoding.Instructions.same_bits
#print axioms ATL.Encoding.Instructions.collect_step
#print axioms ATL.Encoding.Instructions.collect_code
#print axioms ATL.Encoding.Instructions.load_tree
#print axioms ATL.Encoding.RegionStack.run_append
#print axioms ATL.Encoding.RegionStack.compiled
#print axioms ATL.Encoding.RegionStack.execute_tree
#print axioms ATL.Encoding.RegionStack.growth
#print axioms ATL.Encoding.RegionStack.size
#print axioms ATL.Encoding.RegionStack.prefix_safe
#print axioms ATL.Encoding.StackBounds.safety_mono
#print axioms ATL.Encoding.StackBounds.reach_mono
#print axioms ATL.Encoding.StackBounds.step_mono
#print axioms ATL.Encoding.StackBounds.run_mono
#print axioms ATL.Encoding.StackBounds.limits
#print axioms ATL.Encoding.WordEval.frame_encode
#print axioms ATL.Encoding.WordEval.same_safety
#print axioms ATL.Encoding.WordEval.same_reach
#print axioms ATL.Encoding.WordEval.same_step
#print axioms ATL.Encoding.WordEval.same_run
#print axioms ATL.Encoding.WordEval.body_encode
#print axioms ATL.Encoding.WordEval.measured
#print axioms ATL.Encoding.WordEval.correct
#print axioms ATL.Encoding.WordBounds.square
#print axioms ATL.Encoding.WordBounds.cube
#print axioms ATL.Encoding.WordBounds.result
#print axioms ATL.Encoding.WordBounds.boundaries
#print axioms ATL.Encoding.WordBounds.all_words
#print axioms ATL.Encoding.ProfileRank.below
#print axioms ATL.Encoding.ProfileRank.length_fixed
#print axioms ATL.Encoding.ProfileRank.split_fin
#print axioms ATL.Encoding.ProfileRank.position
#print axioms ATL.Encoding.ProfileRank.at_rank
#print axioms ATL.Encoding.ProfileRank.injective
#print axioms ATL.Encoding.ProfileRank.accumulated
#print axioms ATL.Encoding.ProfileRank.from_zero
#print axioms ATL.Encoding.ProfileRank.next_bound
#print axioms ATL.Encoding.FlatTable.in_range
#print axioms ATL.Encoding.FlatTable.lookup_eq
#print axioms ATL.Encoding.FlatTable.row_eq
#print axioms ATL.Encoding.FlatEval.directory_eq
#print axioms ATL.Encoding.FlatEval.readFrame_encode
#print axioms ATL.Encoding.FlatEval.same_measure
#print axioms ATL.Encoding.FlatEval.correct
#print axioms ATL.Encoding.FlatEval.cost
#print axioms ATL.Encoding.WordAddress.split
#print axioms ATL.Encoding.WordAddress.range
#print axioms ATL.Encoding.WordAddress.read
#print axioms ATL.Encoding.ProbeBudget.single
#print axioms ATL.Encoding.ProbeBudget.sequence
#print axioms ATL.Encoding.ProbeBudget.budget
#print axioms ATL.Encoding.ProfileCost.erase
#print axioms ATL.Encoding.ProfileCost.bound
#print axioms ATL.Encoding.ProfileCost.side_le
#print axioms ATL.Encoding.ProfileCost.same
#print axioms ATL.Encoding.ProfileCost.sweep
#print axioms ATL.Encoding.SweepSchedule.length
#print axioms ATL.Encoding.SweepSchedule.batch
#print axioms ATL.Encoding.SweepSchedule.total
#print axioms ATL.Encoding.SweepSchedule.word

namespace WordCostRegression
open ATL.Encoding

private def bits (s : String) : Word := s.toList.map (· == '1')
private def one := bits "10101001100"
private def atom := bits "0000"
private def yes := one ++ atom
private def notP := bits "001" ++ atom
private def untilP := bits "1011"
private def game := bits "11010110001101110000111110101"
private def force := game ++ bits "011100000"
private def fail := game ++ bits "011010000"

#guard GameScan.valid yes
#guard FlatEval.compute yes == (8, some ⟨true,1,0,0⟩)
#guard FlatEval.check (one ++ untilP ++ notP ++ atom)
#guard !FlatEval.check (one ++ untilP ++ atom ++ notP)
#guard FlatEval.compute (one ++ bits "1000" ++ atom) == (9,some ⟨true,2,1,1⟩)
#guard FlatEval.check force
#guard !FlatEval.check fail
#guard (FlatEval.compute fail).2.isSome
#guard (!GameScan.valid (yes ++ [false])) && (!GameScan.valid (yes ++ [true]))
#guard (List.range yes.length).all (fun n => (FlatEval.compute (yes.take n)).2.isNone)
#guard [bits "101010111000000",bits "101010011010000",one ++ bits "0001",
    one ++ bits "110",one ++ bits "111",one ++ untilP ++ atom].all
      (fun w => !GameScan.valid w && (FlatEval.compute w).2.isNone)
#guard (MenuScan.scan 0 0 []).isNone
#guard MenuScan.scan 0 1 [] == some (1,[])
#guard MenuScan.scan 3 6 (bits "10110111001") == some (6,[false,true])
#guard (MenuScan.scan 3 5 (bits "10110111001")).isNone
#guard (RowScan.row 64 1 1 ([false] ++ (List.replicate 64 (bits "110")).flatten ++
  bits "0000")).isNone
#guard (TreeScan.valid 1 1 (bits "010" ++ atom ++ atom))
#guard !TreeScan.valid 1 1 (bits "010" ++ atom)
#guard (GameCost.scan []).2 == 1

end WordCostRegression

-- MC-006. One-tape first halt and handoff to the first game row.
#print axioms ATL.Complexity.TickPath.step
#print axioms ATL.Complexity.TickPath.join
#print axioms ATL.Complexity.TickPath.at_time
#print axioms ATL.Complexity.TickPath.halt
#print axioms ATL.Complexity.TickPath.from_run
#print axioms ATL.Complexity.TickPath.first_iff
#print axioms ATL.Complexity.DecisionLink.first
#print axioms ATL.Complexity.DecisionLink.second
#print axioms ATL.Complexity.DecisionLink.answer
#print axioms ATL.Complexity.DecisionLink.transfer
#print axioms ATL.Complexity.DecisionLink.dispatch
#print axioms ATL.Complexity.DecisionLink.initial
#print axioms ATL.Complexity.DecisionSeq.stopped
#print axioms ATL.Complexity.DecisionSeq.embed
#print axioms ATL.Complexity.DecisionSeq.pass
#print axioms ATL.Complexity.DecisionSeq.fail
#print axioms ATL.Complexity.InputCursor.start
#print axioms ATL.Complexity.InputCursor.empty
#print axioms ATL.Complexity.InputCursor.head
#print axioms ATL.Complexity.InputCursor.tail
#print axioms ATL.Complexity.InputCursor.skip
#print axioms ATL.Complexity.InputCursor.unchanged
#print axioms ATL.Complexity.UnaryHeader.ones
#print axioms ATL.Complexity.UnaryHeader.terminated
#print axioms ATL.Complexity.UnaryHeader.success
#print axioms ATL.Complexity.UnaryHeader.exhausted
#print axioms ATL.Complexity.UnaryHeader.failure
#print axioms ATL.Complexity.HeaderSequence.success
#print axioms ATL.Complexity.HeaderSequence.failure
#print axioms ATL.Complexity.HeaderSequence.complete
#print axioms ATL.Complexity.HeaderSequence.linear
#print axioms ATL.Complexity.GameHeaders.length
#print axioms ATL.Complexity.GameHeaders.read_bits
#print axioms ATL.Complexity.GameHeaders.exact_read
#print axioms ATL.Complexity.GameHeaders.on_game
#print axioms ATL.Complexity.GameHeaders.rejects
#print axioms ATL.Complexity.GameHeaders.advance
#print axioms ATL.Complexity.GameHeaders.linked
#print axioms ATL.Complexity.GameHeaders.early
#print axioms ATL.Complexity.AfterHeaders.decide_within
#print axioms ATL.Complexity.AfterHeaders.polynomial
#print axioms ATL.Complexity.TapeView.input
#print axioms ATL.Complexity.TapeView.read
#print axioms ATL.Complexity.TapeView.write
#print axioms ATL.Complexity.TapeView.right
#print axioms ATL.Complexity.TapeView.left
#print axioms ATL.Complexity.TapeView.stay
#print axioms ATL.Complexity.TapeView.end_blank
#print axioms ATL.Complexity.TapeSweep.back
#print axioms ATL.Complexity.TapeSweep.reverse
#print axioms ATL.Complexity.TapeSweep.forward
#print axioms ATL.Complexity.TapeSweep.pad
#print axioms ATL.Complexity.WidthControl.size
#print axioms ATL.Complexity.WidthControl.quotient
#print axioms ATL.Complexity.WidthControl.active
#print axioms ATL.Complexity.WidthControl.digit
#print axioms ATL.Complexity.WidthControl.finish
#print axioms ATL.Complexity.WidthPass.digits
#print axioms ATL.Complexity.WidthPass.outward
#print axioms ATL.Complexity.WidthPass.seek_live
#print axioms ATL.Complexity.WidthPass.turn_live
#print axioms ATL.Complexity.WidthPass.across
#print axioms ATL.Complexity.WidthPass.mark
#print axioms ATL.Complexity.WidthPass.missing
#print axioms ATL.Complexity.WidthReturn.bank_eq
#print axioms ATL.Complexity.WidthReturn.again
#print axioms ATL.Complexity.WidthReturn.clean
#print axioms ATL.Complexity.WidthReturn.cross
#print axioms ATL.Complexity.WidthReturn.untag
#print axioms ATL.Complexity.WidthReturn.restore_count
#print axioms ATL.Complexity.WidthLoop.last
#print axioms ATL.Complexity.WidthLoop.more
#print axioms ATL.Complexity.WidthLoop.single
#print axioms ATL.Complexity.WidthLoop.cycle
#print axioms ATL.Complexity.WidthLoop.final_round
#print axioms ATL.Complexity.WidthLoop.success
#print axioms ATL.Complexity.WidthLoop.failure
#print axioms ATL.Complexity.WidthEntry.enter
#print axioms ATL.Complexity.WidthEntry.plain_mass
#print axioms ATL.Complexity.WidthEntry.width
#print axioms ATL.Complexity.WidthEntry.header
#print axioms ATL.Complexity.WidthEntry.left_cells
#print axioms ATL.Complexity.WidthEntry.finish_view
#print axioms ATL.Complexity.WidthEntry.initial_view
#print axioms ATL.Complexity.WidthCheck.prepare
#print axioms ATL.Complexity.WidthCheck.enough
#print axioms ATL.Complexity.WidthCheck.prepare_short
#print axioms ATL.Complexity.WidthCheck.short
#print axioms ATL.Complexity.WidthCheck.on_fields
#print axioms ATL.Complexity.WidthCheck.on_bad
#print axioms ATL.Complexity.WidthCheck.first_halt
#print axioms ATL.Complexity.WidthCheck.quadratic
#print axioms ATL.Complexity.WidthCheck.inP
#print axioms ATL.Complexity.WidthCheck.necessary
#print axioms ATL.Complexity.WidthCheck.rejection
#print axioms ATL.Complexity.IndexOrder.emit
#print axioms ATL.Complexity.IndexOrder.index
#print axioms ATL.Complexity.IndexOrder.snoc
#print axioms ATL.Complexity.IndexOrder.snoc_induction
#print axioms ATL.Complexity.IndexOrder.unique
#print axioms ATL.Complexity.IndexOrder.valid
#print axioms ATL.Complexity.IndexOrder.smaller
#print axioms ATL.Complexity.CompareControl.cmd
#print axioms ATL.Complexity.CompareControl.live
#print axioms ATL.Complexity.CompareControl.exit
#print axioms ATL.Complexity.CompareControl.mode_live
#print axioms ATL.Complexity.CompareControl.digit_cmd
#print axioms ATL.Complexity.CompareControl.end_cmd
#print axioms ATL.Complexity.ComparePass.begin_pass
#print axioms ATL.Complexity.ComparePass.digits
#print axioms ATL.Complexity.ComparePass.halve_pass
#print axioms ATL.Complexity.ComparePass.pop_bit
#print axioms ATL.Complexity.CompareLoop.back_again
#print axioms ATL.Complexity.CompareLoop.restored
#print axioms ATL.Complexity.CompareLoop.loop
#print axioms ATL.Complexity.StartIndex.enter_compare
#print axioms ATL.Complexity.StartIndex.restore_view
#print axioms ATL.Complexity.StartIndex.tested
#print axioms ATL.Complexity.StartIndex.full_field
#print axioms ATL.Complexity.GamePrefix.on_headers
#print axioms ATL.Complexity.GamePrefix.parsed
#print axioms ATL.Complexity.GamePrefix.exact_parse
#print axioms ATL.Complexity.GamePrefix.word_length
#print axioms ATL.Complexity.GamePrefix.success
#print axioms ATL.Complexity.GamePrefix.failure
#print axioms ATL.Complexity.RowHandoff.quadratic
#print axioms ATL.Complexity.RowHandoff.complete
#print axioms ATL.Complexity.RowHandoff.prefix_inP
#print axioms ATL.Complexity.RowHandoff.encoded
#print axioms ATL.Complexity.RowHandoff.reject
#print axioms ATL.Complexity.RowHandoff.composed
#print axioms ATL.Complexity.RowHandoff.polynomial

namespace PrefixRegression
open ATL.Complexity ATL.Encoding

private def bits (s : String) : Word := s.toList.map (· == '1')

-- Unary zero, empty and missing terminator.
#guard (UnaryHeader.scan 0).observe [] 1 == some false
#guard (UnaryHeader.scan 0).observe [false] 1 == some false
#guard (UnaryHeader.scan 0).observe [true,true] 2 == none
#guard (UnaryHeader.scan 0).observe [true,true] 3 == some false
#guard (UnaryHeader.scan 0).observe [true,false] 1 == none
#guard (UnaryHeader.scan 0).observe [true,false] 2 == some true
#guard (HeaderSequence.machine 0 0).observe [] 0 == some true
#guard (GameHeaders.machine 3).observe (bits "101010") 5 == none
#guard (GameHeaders.machine 3).observe (bits "101010") 6 == some true

private def three := bits "10101110"
#guard GamePrefix.parse (three ++ bits "10101") == some (bits "101")
#guard GamePrefix.parse (three ++ bits "11") == none
#guard WidthCheck.check (three ++ bits "11")
#guard !WidthCheck.check (three ++ bits "1")
#guard GamePrefix.machine.observe (three ++ bits "11") 180 == some false
#guard GamePrefix.machine.observe (three ++ bits "10") 180 == some true
#guard GamePrefix.machine.observe (bits "1010101") 100 == some false
#guard GamePrefix.machine.observe (bits "1010100") 100 == some true
#guard !modelCheck (bits "1010100")
#guard GamePrefix.parse (bits "10101111011") == some []
#guard GamePrefix.parse (bits "1010111110100") == some []
#guard GamePrefix.parse (bits "1010111110101") == none

end PrefixRegression

-- MC-006. Directory, streaming table and guarded tape calls.
#print axioms ATL.Complexity.TapeShift.commute
#print axioms ATL.Complexity.TapeShift.translate
#print axioms ATL.Complexity.TapeShift.unpad
#print axioms ATL.Complexity.TapeShift.cursor
#print axioms ATL.Complexity.CountControl.units_succ
#print axioms ATL.Complexity.CountControl.units_rev
#print axioms ATL.Complexity.CountControl.used_succ
#print axioms ATL.Complexity.CountControl.units_add
#print axioms ATL.Complexity.CountControl.extend
#print axioms ATL.Complexity.CountRewind.raw_back
#print axioms ATL.Complexity.CountRewind.used_back
#print axioms ATL.Complexity.CountRewind.rewind
#print axioms ATL.Complexity.CountRewind.select
#print axioms ATL.Complexity.CountDebit.seek
#print axioms ATL.Complexity.CountDebit.turn
#print axioms ATL.Complexity.CountDebit.reset
#print axioms ATL.Complexity.CountDebit.debit
#print axioms ATL.Complexity.CountReturn.restore
#print axioms ATL.Complexity.CountReturn.back_to_tag
#print axioms ATL.Complexity.CountReturn.sweep
#print axioms ATL.Complexity.CountReturn.cycle
#print axioms ATL.Complexity.CountItem.nonempty
#print axioms ATL.Complexity.CountItem.mark_bit
#print axioms ATL.Complexity.CountItem.scan_ones
#print axioms ATL.Complexity.CountItem.success
#print axioms ATL.Complexity.CountItem.unterminated
#print axioms ATL.Complexity.CountItem.failure
#print axioms ATL.Complexity.CountLoop.advance
#print axioms ATL.Complexity.CountLoop.consumed
#print axioms ATL.Complexity.CountLoop.rejected
#print axioms ATL.Complexity.TapeReader.success
#print axioms ATL.Complexity.TapeReader.mono
#print axioms ATL.Complexity.TapeReader.chain
#print axioms ATL.Complexity.TapeReader.first_halt
#print axioms ATL.Complexity.CountReader.layout
#print axioms ATL.Complexity.CountReader.reads
#print axioms ATL.Complexity.CountReader.bounded
#print axioms ATL.Complexity.CountReader.quadratic
#print axioms ATL.Complexity.RowFields.menus_iff
#print axioms ATL.Complexity.RowFields.mask_eq
#print axioms ATL.Complexity.RowFields.mask
#print axioms ATL.Complexity.RowFields.directory
#print axioms ATL.Complexity.RowFields.fields_iff
#print axioms ATL.Complexity.RowFields.reads
#print axioms ATL.Complexity.DirectoryPrefix.on_prefix
#print axioms ATL.Complexity.DirectoryPrefix.fails
#print axioms ATL.Complexity.DirectoryPrefix.exact_parse
#print axioms ATL.Complexity.DirectoryPrefix.initial_read
#print axioms ATL.Complexity.DirectoryPrefix.fields
#print axioms ATL.Complexity.DirectoryPrefix.reads
#print axioms ATL.Complexity.TableHandoff.complete
#print axioms ATL.Complexity.TableHandoff.prefix_inP
#print axioms ATL.Complexity.TableHandoff.encoded
#print axioms ATL.Complexity.TableHandoff.capacity
#print axioms ATL.Complexity.TableHandoff.reject
#print axioms ATL.Complexity.MenuCarry.clear
#print axioms ATL.Complexity.MenuCarry.advance
#print axioms ATL.Complexity.MenuCarry.cross
#print axioms ATL.Complexity.MenuSweep.propagate
#print axioms ATL.Complexity.MenuSweep.size
#print axioms ATL.Complexity.MenuSweep.sweep
#print axioms ATL.Complexity.MenuSweep.call
#print axioms ATL.Complexity.MenuOrdinal.reset_spec
#print axioms ATL.Complexity.MenuOrdinal.below
#print axioms ATL.Complexity.MenuOrdinal.advance
#print axioms ATL.Complexity.MenuOrdinal.stable
#print axioms ATL.Complexity.MenuLayout.snoc
#print axioms ATL.Complexity.MenuLayout.layout
#print axioms ATL.Complexity.MenuLayout.bound
#print axioms ATL.Complexity.MenuLayout.profile
#print axioms ATL.Complexity.MenuStream.consumed
#print axioms ATL.Complexity.MenuStream.more
#print axioms ATL.Complexity.MenuStream.last
#print axioms ATL.Complexity.MenuStream.scan_eq
#print axioms ATL.Complexity.MenuStream.exact_table
#print axioms ATL.Complexity.MenuStream.agrees
#print axioms ATL.Complexity.DecisionCycle.checker
#print axioms ATL.Complexity.DecisionCycle.counter
#print axioms ATL.Complexity.DecisionCycle.handoff
#print axioms ATL.Complexity.DecisionCycle.reject
#print axioms ATL.Complexity.DecisionCycle.done
#print axioms ATL.Complexity.DecisionCycle.again
#print axioms ATL.Complexity.MenuCall.start
#print axioms ATL.Complexity.MenuCall.finish
#print axioms ATL.Complexity.MenuCall.step
#print axioms ATL.Complexity.TableCycle.run
#print axioms ATL.Complexity.TableCycle.table
#print axioms ATL.Complexity.BitSlot.split_window
#print axioms ATL.Complexity.BitSlot.seek
#print axioms ATL.Complexity.BitSlot.accept
#print axioms ATL.Complexity.BitSlot.reject
#print axioms ATL.Complexity.BitTable.bit
#print axioms ATL.Complexity.BitTable.endpos
#print axioms ATL.Complexity.BitTable.field
#print axioms ATL.Complexity.BitTable.table
#print axioms ATL.Complexity.BitRestore.path
#print axioms ATL.Complexity.BitRestore.restore
#print axioms ATL.Complexity.GuardedTable.quadratic
#print axioms ATL.Complexity.GuardedTable.complete
#print axioms ATL.Complexity.DirectoryDecision.successor
#print axioms ATL.Complexity.DirectoryDecision.composed
#print axioms ATL.Complexity.DirectoryDecision.polynomial

-- Exact end, missing valuation, illegal menu, missing terminator, trailing bits.
#guard ATL.Complexity.DirectoryPrefix.parse [true,false,true,false,true,false,false,false,true,false] == some []
#guard ATL.Complexity.DirectoryPrefix.parse [true,false,true,false,true,false,false] == none
#guard ATL.Complexity.DirectoryPrefix.parse [true,false,true,false,true,false,false,true,false] == none
#guard ATL.Complexity.DirectoryPrefix.parse [true,false,true,false,true,false,false,true,true] == none
#guard ATL.Complexity.DirectoryPrefix.parse [true,false,true,false,true,false,false,true,true,false,true] == some [true]

-- Units, cascaded carries, exhaustion and a truncated or out-of-range last field.
#guard ATL.Complexity.MenuSweep.inc [(0,0),(2,0),(0,1)] == some [(0,0),(0,2),(1,0)]
#guard ATL.Complexity.MenuSweep.inc [(0,0),(2,0),(1,0)] == none
#guard ATL.Complexity.MenuStream.scan 3 3 [(0,1)] [true,false,false,true,true] == some [true]
#guard ATL.Complexity.MenuStream.scan 3 3 [(0,1)] [true,false,false] == none
#guard ATL.Complexity.MenuStream.scan 3 3 [(0,1)] [true,false,true,true] == none
#guard ATL.Complexity.MenuStream.scan 1 2 [(0,0)] [true] == none
#guard ATL.Complexity.MenuStream.scan 2 2 [(0,0)] [true] == some []

-- MC-006. Frame preparation, arbitrary-width field and complete row.
#print axioms ATL.Complexity.TapeInsert.shift
#print axioms ATL.Complexity.TapeInsert.path
#print axioms ATL.Complexity.TapeDelete.pull
#print axioms ATL.Complexity.TapeDelete.path
#print axioms ATL.Complexity.TapeSplice.pad
#print axioms ATL.Complexity.TapeSplice.insert
#print axioms ATL.Complexity.TapeSplice.delete
#print axioms ATL.Complexity.TapeSplice.original
#print axioms ATL.Complexity.TapeSplice.roundtrip
#print axioms ATL.Complexity.MenuPadding.single
#print axioms ATL.Complexity.MenuPadding.pair
#print axioms ATL.Complexity.MenuPadding.padded
#print axioms ATL.Complexity.MenuSearch.ones
#print axioms ATL.Complexity.MenuSearch.menu
#print axioms ATL.Complexity.MenuSearch.directory
#print axioms ATL.Complexity.MenuSearch.turn
#print axioms ATL.Complexity.MenuSearch.path
#print axioms ATL.Complexity.FrameEntry.left
#print axioms ATL.Complexity.FrameEntry.layout
#print axioms ATL.Complexity.FrameEntry.lengths
#print axioms ATL.Complexity.FrameEntry.enter
#print axioms ATL.Complexity.MenuFrame.quadratic
#print axioms ATL.Complexity.MenuFrame.reader
#print axioms ATL.Complexity.MenuFrame.reject
#print axioms ATL.Complexity.MenuFrame.accept
#print axioms ATL.Complexity.VisitErase.data
#print axioms ATL.Complexity.VisitErase.recover
#print axioms ATL.Complexity.VisitErase.live
#print axioms ATL.Complexity.VisitErase.cmd
#print axioms ATL.Complexity.VisitErase.forward
#print axioms ATL.Complexity.VisitErase.pull
#print axioms ATL.Complexity.VisitErase.path
#print axioms ATL.Complexity.VisitErase.call
#print axioms ATL.Complexity.GuardRemoval.backOne
#print axioms ATL.Complexity.GuardRemoval.guard
#print axioms ATL.Complexity.GuardRemoval.spare
#print axioms ATL.Complexity.GuardRemoval.triple
#print axioms ATL.Complexity.VisitRestore.visited
#print axioms ATL.Complexity.VisitRestore.path
#print axioms ATL.Complexity.VisitRestore.restore
#print axioms ATL.Complexity.FrameExit.bound
#print axioms ATL.Complexity.FrameExit.layout
#print axioms ATL.Complexity.FrameExit.exit
#print axioms ATL.Complexity.FrameExit.nonempty
#print axioms ATL.Complexity.TableRead.reject
#print axioms ATL.Complexity.TableRead.bounded
#print axioms ATL.Complexity.TableRead.read
#print axioms ATL.Complexity.RowReader.agrees
#print axioms ATL.Complexity.RowReader.menu
#print axioms ATL.Complexity.RowReader.reads
#print axioms ATL.Complexity.BitRows.fields
#print axioms ATL.Complexity.BitRows.quadratic
#print axioms ATL.Complexity.BitRows.reads
#print axioms ATL.Complexity.BitDispatch.first
#print axioms ATL.Complexity.BitDispatch.second
#print axioms ATL.Complexity.BitDispatch.zero
#print axioms ATL.Complexity.BitDispatch.one
#print axioms ATL.Complexity.BitDispatch.blank
#print axioms ATL.Complexity.HeaderBranch.reject
#print axioms ATL.Complexity.HeaderBranch.lift
#print axioms ATL.Complexity.HeaderBranch.choice
#print axioms ATL.Complexity.SmallRows.rowSpec
#print axioms ATL.Complexity.SmallRows.spec
#print axioms ATL.Complexity.SmallRows.patterns
#print axioms ATL.Complexity.SmallPrefix.on_headers
#print axioms ATL.Complexity.SmallPrefix.bad
#print axioms ATL.Complexity.SmallPrefix.reads
#print axioms ATL.Complexity.SmallPrefix.complete
#print axioms ATL.Complexity.SmallExact.exact_body
#print axioms ATL.Complexity.SmallExact.exact_parse
#print axioms ATL.Complexity.SmallExact.encoded
#print axioms ATL.Complexity.SmallExact.prefix_inP
#print axioms ATL.Complexity.GapTape.decode_visible
#print axioms ATL.Complexity.GapTape.decode_hidden
#print axioms ATL.Complexity.GapTape.at_addr
#print axioms ATL.Complexity.GapTape.inside
#print axioms ATL.Complexity.GapTape.outside
#print axioms ATL.Complexity.GapTape.update
#print axioms ATL.Complexity.GapControl.answer
#print axioms ATL.Complexity.GapControl.live
#print axioms ATL.Complexity.GapControl.transition
#print axioms ATL.Complexity.GapControl.arrive
#print axioms ATL.Complexity.GapControl.travel
#print axioms ATL.Complexity.GapMotion.forward
#print axioms ATL.Complexity.GapMotion.backward
#print axioms ATL.Complexity.GapMotion.move
#print axioms ATL.Complexity.GapSimulation.tick
#print axioms ATL.Complexity.GapSimulation.path
#print axioms ATL.Complexity.GapSimulation.call
#print axioms ATL.Complexity.GapIndex.cubic
#print axioms ATL.Complexity.GapIndex.valid
#print axioms ATL.Complexity.GapIndex.invalid
#print axioms ATL.Complexity.FieldGap.expanded
#print axioms ATL.Complexity.FieldGap.split
#print axioms ATL.Complexity.FieldGap.size
#print axioms ATL.Complexity.FieldPrep.rewind
#print axioms ATL.Complexity.FieldPrep.unary
#print axioms ATL.Complexity.FieldPrep.skip
#print axioms ATL.Complexity.FieldPrep.cover
#print axioms ATL.Complexity.FieldPrep.visits
#print axioms ATL.Complexity.FieldEntry.pad
#print axioms ATL.Complexity.FieldEntry.shift
#print axioms ATL.Complexity.FieldEntry.unpad
#print axioms ATL.Complexity.FieldEntry.path
#print axioms ATL.Complexity.FieldEntry.enter
#print axioms ATL.Complexity.FieldReturn.five
#print axioms ATL.Complexity.FieldReturn.recover
#print axioms ATL.Complexity.FieldReturn.cross
#print axioms ATL.Complexity.FieldReturn.mark
#print axioms ATL.Complexity.FieldExit.switch
#print axioms ATL.Complexity.FieldExit.path
#print axioms ATL.Complexity.FieldExit.last
#print axioms ATL.Complexity.FieldExit.prev_eq
#print axioms ATL.Complexity.FieldExit.exit
#print axioms ATL.Complexity.WideField.allowance
#print axioms ATL.Complexity.WideField.scan_bound
#print axioms ATL.Complexity.WideField.valid
#print axioms ATL.Complexity.WideField.invalid
#print axioms ATL.Complexity.AlphabetLift.tick
#print axioms ATL.Complexity.AlphabetLift.path
#print axioms ATL.Complexity.AlphabetLift.call
#print axioms ATL.Complexity.AlphabetLift.initial
#print axioms ATL.Complexity.AlphabetLift.window
#print axioms ATL.Complexity.WideLayout.safe
#print axioms ATL.Complexity.WideLayout.marksSafe
#print axioms ATL.Complexity.WideLayout.unpack
#print axioms ATL.Complexity.WideLayout.window
#print axioms ATL.Complexity.WideLayout.addresses
#print axioms ATL.Complexity.WideLayout.length
#print axioms ATL.Complexity.WideCycle.run
#print axioms ATL.Complexity.WideTable.lead
#print axioms ATL.Complexity.WideTable.read
#print axioms ATL.Complexity.WideTable.menu
#print axioms ATL.Complexity.WideRow.lift
#print axioms ATL.Complexity.WideRow.quartic
#print axioms ATL.Complexity.WideRow.reads
#print axioms ATL.Complexity.WidePrefix.bad
#print axioms ATL.Complexity.WidePrefix.on_prefix
#print axioms ATL.Complexity.WidePrefix.reads
#print axioms ATL.Complexity.WidePrefix.complete
#print axioms ATL.Complexity.WideHandoff.exact_parse
#print axioms ATL.Complexity.WideHandoff.encoded
#print axioms ATL.Complexity.WideHandoff.reject

-- One player, one atom, one state. Empty suffix, invalid successor and shortage.
#guard ATL.Complexity.WidePrefix.parse [true,false,true,false,true,false,false,true,true,false,false] == some []
#guard ATL.Complexity.WidePrefix.parse [true,false,true,false,true,false,false,true,true,false,true] == none
#guard ATL.Complexity.WidePrefix.parse [true,false,true,false,true,false,false,true,true,false] == none
-- Three states, start 2. Compare final codes 10 and 11.
#guard ATL.Complexity.WidePrefix.parse [true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,true] == some [true]
#guard ATL.Complexity.WidePrefix.parse [true,false,true,false,true,true,true,false,true,false,true,true,false,true,true] == none
#guard ATL.Complexity.SmallPrefix.parse [true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,true] == none
#guard ATL.Complexity.SmallPrefix.parse [true,false,true,false,true,false,false,true,true,false,false,true] == some [true]
#guard ATL.Complexity.SmallPrefix.parse [true,false,true,false,true,true,false,true,true,true,false,false] == none

-- Nondependent finite control selection agrees with Fin.cases.
#print axioms ATL.Complexity.ControlCase.zero
#print axioms ATL.Complexity.ControlCase.succ
#print axioms ATL.Complexity.ControlCase.agrees

-- MC-006. Uniform validation and instruction indexing.
#print axioms ATL.Complexity.RowBank.layout
#print axioms ATL.Complexity.RowBank.shifted
#print axioms ATL.Complexity.RowBank.compatible
#print axioms ATL.Complexity.BankView.units_succ
#print axioms ATL.Complexity.BankView.blanks_succ
#print axioms ATL.Complexity.BankView.occupied
#print axioms ATL.Complexity.BankView.padded
#print axioms ATL.Complexity.BankView.cursor
#print axioms ATL.Complexity.BankCopy.retreat
#print axioms ATL.Complexity.BankCopy.returnPath
#print axioms ATL.Complexity.BankCopy.round
#print axioms ATL.Complexity.BankFill.home
#print axioms ATL.Complexity.BankFill.advance
#print axioms ATL.Complexity.BankFill.loop
#print axioms ATL.Complexity.BankSelect.unary
#print axioms ATL.Complexity.BankSelect.players
#print axioms ATL.Complexity.BankSelect.atoms
#print axioms ATL.Complexity.BankSelect.states
#print axioms ATL.Complexity.BankSelect.quadratic
#print axioms ATL.Complexity.BankSelect.path
#print axioms ATL.Complexity.BankStart.empty
#print axioms ATL.Complexity.BankStart.copy
#print axioms ATL.Complexity.BankStart.states
#print axioms ATL.Complexity.BankPop.rewind
#print axioms ATL.Complexity.BankPop.test
#print axioms ATL.Complexity.BankPop.outward
#print axioms ATL.Complexity.BankPop.pop
#print axioms ATL.Complexity.RowIteration.one
#print axioms ATL.Complexity.RowIteration.run
#print axioms ATL.Complexity.RowBlock.bound
#print axioms ATL.Complexity.RowBlock.reads
#print axioms ATL.Complexity.GameData.bad
#print axioms ATL.Complexity.GameData.on_prefix
#print axioms ATL.Complexity.GameData.reads
#print axioms ATL.Complexity.GameData.complete
#print axioms ATL.Complexity.QueryHandoff.exact_parse
#print axioms ATL.Complexity.QueryHandoff.encoded
#print axioms ATL.Complexity.QueryHandoff.reject
#print axioms ATL.Complexity.QueryHandoff.valid
#print axioms ATL.Complexity.AtomMark.safe
#print axioms ATL.Complexity.AtomMark.raw_eq
#print axioms ATL.Complexity.AtomMark.layout
#print axioms ATL.Complexity.AtomMark.pos_eq
#print axioms ATL.Complexity.AtomMark.enter
#print axioms ATL.Complexity.AtomMark.start
#print axioms ATL.Complexity.AtomMark.restore
#print axioms ATL.Complexity.AtomReader.bound
#print axioms ATL.Complexity.AtomReader.size
#print axioms ATL.Complexity.AtomReader.reads
#print axioms ATL.Complexity.BankPush.rewind
#print axioms ATL.Complexity.BankPush.outward
#print axioms ATL.Complexity.BankPush.push
#print axioms ATL.Complexity.BankPush.children
#print axioms ATL.Complexity.TokenCall.payload
#print axioms ATL.Complexity.TokenBranch.peek
#print axioms ATL.Complexity.TokenBranch.reject
#print axioms ATL.Complexity.TokenBranch.choice
#print axioms ATL.Complexity.TokenLeaf.atom
#print axioms ATL.Complexity.TokenLeaf.bool
#print axioms ATL.Complexity.TokenLeaf.mask
#print axioms ATL.Complexity.TokenMachine.agrees
#print axioms ATL.Complexity.TokenMachine.spec
#print axioms ATL.Complexity.TreeCycle.check
#print axioms ATL.Complexity.TreeCycle.split
#print axioms ATL.Complexity.TreeCycle.iterate
#print axioms ATL.Complexity.TreeReader.step_bound
#print axioms ATL.Complexity.TreeReader.bound
#print axioms ATL.Complexity.TreeReader.finish
#print axioms ATL.Complexity.TreeReader.reads
#print axioms ATL.Complexity.AuxHeader.path
#print axioms ATL.Complexity.AuxHeader.enter
#print axioms ATL.Complexity.AuxErase.path
#print axioms ATL.Complexity.AuxErase.erase
#print axioms ATL.Complexity.QueryReader.bound
#print axioms ATL.Complexity.QueryReader.augmented
#print axioms ATL.Complexity.QueryReader.reads
#print axioms ATL.Complexity.WordValidator.budget
#print axioms ATL.Complexity.WordValidator.tail
#print axioms ATL.Complexity.WordValidator.call
#print axioms ATL.Complexity.WordValidator.complete
#print axioms ATL.Complexity.WordValidator.decides
#print axioms ATL.Complexity.WordValidator.polynomial
#print axioms ATL.Complexity.WordValidator.inP
#print axioms ATL.Complexity.CanonicalDecision.enlarge
#print axioms ATL.Complexity.CanonicalDecision.compose
#print axioms ATL.Complexity.CanonicalDecision.polynomial_image
#print axioms ATL.Complexity.CanonicalDecision.restricted
#print axioms ATL.Complexity.CanonicalDecision.membership_iff
#print axioms ATL.Complexity.EvalContract.summary
#print axioms ATL.Complexity.EvalContract.correct
#print axioms ATL.Complexity.EvalContract.same
#print axioms ATL.Complexity.EvalContract.membership_iff
#print axioms ATL.Complexity.BitTrack.unpack
#print axioms ATL.Complexity.BitTrack.tick
#print axioms ATL.Complexity.BitTrack.path
#print axioms ATL.Complexity.BitTrack.call
#print axioms ATL.Complexity.BitTrack.write
#print axioms ATL.Complexity.OpPositions.token_put
#print axioms ATL.Complexity.OpPositions.append
#print axioms ATL.Complexity.OpPositions.width
#print axioms ATL.Complexity.OpPositions.marked
#print axioms ATL.Complexity.OpPositions.ordered
#print axioms ATL.Complexity.OpPositions.decode
#print axioms ATL.Complexity.IndexLoop.nil_of_empty
#print axioms ATL.Complexity.IndexLoop.loop
#print axioms ATL.Complexity.IndexPass.encoded
#print axioms ATL.Complexity.IndexPass.enter
#print axioms ATL.Complexity.ProgramIndex.split
#print axioms ATL.Complexity.ProgramIndex.budget
#print axioms ATL.Complexity.ProgramIndex.call
#print axioms ATL.Complexity.ProgramIndex.loaded
#print axioms ATL.Complexity.ProgramMarks.offset
#print axioms ATL.Complexity.ProgramMarks.marked_iff
#print axioms ATL.Complexity.ProgramMarks.unchanged
#print axioms ATL.Complexity.ProgramMarks.complete

-- A complete one-state game with a true or false query and malformed variants.
#guard ATL.Encoding.GameScan.valid [true,false,true,false,true,false,false,true,true,false,false,false,false,false,false]
#guard ATL.Encoding.GameScan.valid [true,false,true,false,true,false,false,false,true,false,false,false,false,false,false]
#guard !ATL.Encoding.modelCheck [true,false,true,false,true,false,false,false,true,false,false,false,false,false,false]
#guard !ATL.Encoding.GameScan.valid [true,false,true,false,true,false,false,true,true,false,false]
#guard !ATL.Encoding.GameScan.valid [true,false,true,false,true,false,false,true,true,false,false,false,false,false,false,true]
#guard !ATL.Encoding.TreeScan.valid 1 1 [true,true,false]
#guard !ATL.Encoding.TreeScan.valid 1 1 [true,true,true]
#guard !ATL.Encoding.TreeScan.valid 1 3 [false,false,false,true,true]
#guard ATL.Encoding.TreeScan.valid 1 3 [false,false,false,true,false]
#guard !ATL.Encoding.TreeScan.valid 2 1 [false,true,true,false]
#guard ATL.Encoding.TreeScan.valid 1 1 [false,true,false,false,false,false,false,false,false,false,false]

#print axioms ATL.Complexity.PreviousMark.move
#print axioms ATL.Complexity.PreviousMark.sweep
#print axioms ATL.Complexity.PreviousMark.seek

#print axioms ATL.Complexity.RemainingMarks.frame
#print axioms ATL.Complexity.RemainingMarks.done
#print axioms ATL.Complexity.RemainingMarks.step
#print axioms ATL.Complexity.RemainingMarks.initial

#print axioms ATL.Complexity.ReverseRoute.trace
#print axioms ATL.Complexity.ReverseRoute.realize
#print axioms ATL.Complexity.ReverseRoute.size
#print axioms ATL.Complexity.ReverseRoute.program

#print axioms ATL.Complexity.IndexedCall.prepared
#print axioms ATL.Complexity.IndexedCall.complete

#print axioms ATL.Complexity.MarkedLoop.iterate
#print axioms ATL.Complexity.MarkedLoop.execute

#print axioms ATL.Complexity.RegionTape.outside
#print axioms ATL.Complexity.RegionTape.append
#print axioms ATL.Complexity.RegionTape.length
#print axioms ATL.Complexity.RegionTape.keep
#print axioms ATL.Complexity.RegionTape.push
#print axioms ATL.Complexity.RegionTape.vacant
#print axioms ATL.Complexity.RegionTape.footprint

#print axioms ATL.Complexity.LocatedOps.snoc
#print axioms ATL.Complexity.LocatedOps.reversed
#print axioms ATL.Complexity.LocatedOps.program
#print axioms ATL.Complexity.LocatedOps.nonempty

#print axioms ATL.Complexity.StackDriver.simulate
#print axioms ATL.Complexity.StackDriver.compiled

#print axioms ATL.Complexity.StackCriterion.correct
#print axioms ATL.Complexity.StackCriterion.budget
#print axioms ATL.Complexity.StackCriterion.sufficient

#print axioms ATL.Complexity.CellSweep.left
#print axioms ATL.Complexity.CellSweep.right
#print axioms ATL.Complexity.CellSweep.changeCell
#print axioms ATL.Complexity.CellSweep.through
#print axioms ATL.Complexity.CellSweep.dense
#print axioms ATL.Complexity.CellSweep.occupied

#print axioms ATL.Complexity.StackTravel.indexed
#print axioms ATL.Complexity.StackTravel.delimiter
#print axioms ATL.Complexity.StackTravel.top
#print axioms ATL.Complexity.StackTravel.back

#print axioms ATL.Complexity.StackMap.commute
#print axioms ATL.Complexity.StackMap.update
#print axioms ATL.Complexity.StackMap.call

#print axioms ATL.Complexity.StackNeg.split
#print axioms ATL.Complexity.StackNeg.rewriteTop
#print axioms ATL.Complexity.StackNeg.call

#print axioms ATL.Complexity.ReturnMark.clearPark
#print axioms ATL.Complexity.ReturnMark.valid
#print axioms ATL.Complexity.ReturnMark.safe
#print axioms ATL.Complexity.ReturnMark.marked
#print axioms ATL.Complexity.ReturnMark.commute
#print axioms ATL.Complexity.ReturnMark.restore

#print axioms ATL.Complexity.StackTrip.outbound
#print axioms ATL.Complexity.StackTrip.inboundCell
#print axioms ATL.Complexity.StackTrip.inbound
#print axioms ATL.Complexity.StackTrip.roundTrip

#print axioms ATL.Complexity.MarkedNeg.cursor
#print axioms ATL.Complexity.MarkedNeg.bit
#print axioms ATL.Complexity.MarkedNeg.exactTime
#print axioms ATL.Complexity.MarkedNeg.handles

#print axioms ATL.Complexity.MarkedBit.leftEmbed
#print axioms ATL.Complexity.MarkedBit.rightEmbed
#print axioms ATL.Complexity.MarkedBit.zero
#print axioms ATL.Complexity.MarkedBit.one
#print axioms ATL.Complexity.MarkedBit.back

#print axioms ATL.Complexity.OperatorSwitch.dispatch
#print axioms ATL.Complexity.OperatorSwitch.handler
#print axioms ATL.Complexity.OperatorSwitch.negation

#print axioms ATL.Complexity.StripCursor.cons
#print axioms ATL.Complexity.StripCursor.before
#print axioms ATL.Complexity.StripCursor.point
#print axioms ATL.Complexity.StripCursor.replace
#print axioms ATL.Complexity.StripCursor.erase
#print axioms ATL.Complexity.StripCursor.range
#print axioms ATL.Complexity.StripCursor.forward
#print axioms ATL.Complexity.StripCursor.backward

#print axioms ATL.Complexity.PairSweep.remove
#print axioms ATL.Complexity.PairSweep.across

#print axioms ATL.Complexity.PairRound.gapLength
#print axioms ATL.Complexity.PairRound.writePair
#print axioms ATL.Complexity.PairRound.returnLeft
#print axioms ATL.Complexity.PairRound.round

#print axioms ATL.Complexity.PairFinish.clean
#print axioms ATL.Complexity.PairFinish.finish
#print axioms ATL.Complexity.PairFinish.loop

#print axioms ATL.Complexity.StackDisj.vector
#print axioms ATL.Complexity.StackDisj.merge
#print axioms ATL.Complexity.StackDisj.call
#print axioms ATL.Complexity.StackDisj.handles

#print axioms ATL.Complexity.BooleanCore.mono
#print axioms ATL.Complexity.BooleanCore.localSteps
#print axioms ATL.Complexity.BooleanCore.bound
#print axioms ATL.Complexity.BooleanCore.sufficient

#print axioms ATL.Complexity.StackPush.call
#print axioms ATL.Complexity.StackPush.partialDense
#print axioms ATL.Complexity.StackPush.partialSize

#print axioms ATL.Complexity.CopyLabel.selected
#print axioms ATL.Complexity.CopyLabel.copy

#print axioms ATL.Complexity.LabelAddress.row
#print axioms ATL.Complexity.LabelAddress.value
#print axioms ATL.Complexity.LabelAddress.source

#print axioms ATL.Complexity.AtomCopies.schedule
#print axioms ATL.Complexity.AtomCopies.vector
#print axioms ATL.Complexity.AtomCopies.assemble

#print axioms ATL.Complexity.AtomRegister.outside
#print axioms ATL.Complexity.AtomRegister.commute
#print axioms ATL.Complexity.AtomRegister.inside
#print axioms ATL.Complexity.AtomRegister.identity
#print axioms ATL.Complexity.AtomRegister.lowValue

#print axioms ATL.Complexity.LabelControl.decode
#print axioms ATL.Complexity.LabelControl.live
#print axioms ATL.Complexity.LabelControl.go
#print axioms ATL.Complexity.LabelControl.alter
#print axioms ATL.Complexity.LabelControl.scan

#print axioms ATL.Complexity.LabelBorrow.tail
#print axioms ATL.Complexity.LabelBorrow.change
#print axioms ATL.Complexity.LabelBorrow.debit

#print axioms ATL.Complexity.LabelRestore.clean
#print axioms ATL.Complexity.LabelRestore.reset

#print axioms ATL.Complexity.LabelShuttle.out
#print axioms ATL.Complexity.LabelShuttle.back

#print axioms ATL.Complexity.LabelCycle.installed
#print axioms ATL.Complexity.LabelCycle.round

#print axioms ATL.Complexity.LabelLookup.exactCost
#print axioms ATL.Complexity.LabelLookup.iterate
#print axioms ATL.Complexity.LabelLookup.call

#print axioms ATL.Complexity.TagSpan.limits
#print axioms ATL.Complexity.TagSpan.indexed

#print axioms ATL.Complexity.AtomSite.size
#print axioms ATL.Complexity.AtomSite.number
#print axioms ATL.Complexity.AtomSite.span
#print axioms ATL.Complexity.AtomSite.ordinary
#print axioms ATL.Complexity.AtomSite.plain
#print axioms ATL.Complexity.AtomSite.tag
#print axioms ATL.Complexity.AtomSite.digitAt
#print axioms ATL.Complexity.AtomSite.endAt

#print axioms ATL.Complexity.RowLookup.before
#print axioms ATL.Complexity.RowLookup.freeData
#print axioms ATL.Complexity.RowLookup.labels
#print axioms ATL.Complexity.RowLookup.seek
#print axioms ATL.Complexity.RowLookup.bound

#print axioms ATL.Complexity.StackTrip.blank
#print axioms ATL.Complexity.StackTrip.undo
#print axioms ATL.Complexity.StackTrip.depart
#print axioms ATL.Complexity.StackTrip.arrive
#print axioms ATL.Complexity.StackTrip.safePrefix
#print axioms ATL.Complexity.CopyLabel.fromBit
#print axioms ATL.Complexity.CopyLabel.framed

#print axioms ATL.Complexity.RowSample.safe
#print axioms ATL.Complexity.RowSample.call
#print axioms ATL.Complexity.RowSample.bound

#print axioms ATL.Complexity.PrefixTrack.unpack
#print axioms ATL.Complexity.PrefixTrack.tick
#print axioms ATL.Complexity.PrefixTrack.path
#print axioms ATL.Complexity.PrefixTrack.call

#print axioms ATL.Complexity.StoredWidth.leftContext
#print axioms ATL.Complexity.StoredWidth.finish
#print axioms ATL.Complexity.StoredWidth.enough

#print axioms ATL.Complexity.PrefixCursor.represent
#print axioms ATL.Complexity.PrefixCursor.advance

#print axioms ATL.Complexity.FencedPrefix.project
#print axioms ATL.Complexity.FencedPrefix.packed
#print axioms ATL.Complexity.FencedPrefix.indexed
#print axioms ATL.Complexity.FencedPrefix.stored
#print axioms ATL.Complexity.FencedPrefix.valid
#print axioms ATL.Complexity.FencedPrefix.fits
#print axioms ATL.Complexity.FencedPrefix.enter

#print axioms ATL.Complexity.TagEntry.clear
#print axioms ATL.Complexity.TagEntry.install
#print axioms ATL.Complexity.TagEntry.rewind

#print axioms ATL.Complexity.TagExit.restore
#print axioms ATL.Complexity.TagExit.resume

#print axioms ATL.Complexity.FirstAtom.cross
#print axioms ATL.Complexity.FirstAtom.start
#print axioms ATL.Complexity.FirstAtom.sample
#print axioms ATL.Complexity.FirstAtom.singleton

#print axioms ATL.Complexity.ReadoutPrefix.lengths
#print axioms ATL.Complexity.ReadoutPrefix.front
#print axioms ATL.Complexity.ReadoutPrefix.cap
#print axioms ATL.Complexity.ReadoutPrefix.good
#print axioms ATL.Complexity.ReadoutPrefix.fits
#print axioms ATL.Complexity.ReadoutPrefix.call

#print axioms ATL.Complexity.ReadoutCut.rewind
#print axioms ATL.Complexity.ReadoutCut.applyCut
#print axioms ATL.Complexity.ReadoutCut.dataAt
#print axioms ATL.Complexity.ReadoutCut.atStart
#print axioms ATL.Complexity.ReadoutCut.headers

#print axioms ATL.Complexity.StartRegister.position
#print axioms ATL.Complexity.StartRegister.room
#print axioms ATL.Complexity.StartRegister.safe
#print axioms ATL.Complexity.StartRegister.install
#print axioms ATL.Complexity.StartRegister.beginAt
#print axioms ATL.Complexity.StartRegister.endAt
#print axioms ATL.Complexity.StartRegister.digits

#print axioms ATL.Complexity.TruthLookup.originEq
#print axioms ATL.Complexity.TruthLookup.bit
#print axioms ATL.Complexity.TruthLookup.separator
#print axioms ATL.Complexity.TruthLookup.labels
#print axioms ATL.Complexity.TruthLookup.clear
#print axioms ATL.Complexity.TruthLookup.call

#print axioms ATL.Complexity.RegionAnswer.decideBit
#print axioms ATL.Complexity.RegionAnswer.setup
#print axioms ATL.Complexity.RegionAnswer.lookupBound
#print axioms ATL.Complexity.RegionAnswer.complete
#print axioms ATL.Complexity.RegionAnswer.quadratic
#print axioms ATL.Complexity.RegionAnswer.readout

#print axioms ATL.Complexity.ExecutionCriterion.sufficient

#print axioms ATL.Complexity.RowNavigation.sample
#print axioms ATL.Complexity.RowNavigation.order
#print axioms ATL.Complexity.RowNavigation.peel

#print axioms ATL.Complexity.SampleLoop.rows
#print axioms ATL.Complexity.SampleLoop.allRows

#print axioms ATL.Complexity.AtomCriterion.handles
#print axioms ATL.Complexity.AtomCriterion.poly
#print axioms ATL.Complexity.AtomCriterion.polynomial

#print axioms ATL.Complexity.NavigationCriterion.sufficient

#print axioms ATL.Complexity.RowTrack.unpack
#print axioms ATL.Complexity.RowTrack.tick
#print axioms ATL.Complexity.RowTrack.path
#print axioms ATL.Complexity.RowTrack.call
#print axioms ATL.Complexity.RowTrack.write
#print axioms ATL.Complexity.RowTrack.initial

#print axioms ATL.Complexity.RowOffsets.mem
#print axioms ATL.Complexity.RowOffsets.data_eq
#print axioms ATL.Complexity.RowOffsets.earlier_eq
#print axioms ATL.Complexity.RowOffsets.location
#print axioms ATL.Complexity.RowOffsets.marked

#print axioms ATL.Complexity.RowOrder.mono
#print axioms ATL.Complexity.RowOrder.atRow
#print axioms ATL.Complexity.RowOrder.endRows
#print axioms ATL.Complexity.RowOrder.step
#print axioms ATL.Complexity.RowOrder.inside
#print axioms ATL.Complexity.RowOrder.strict
#print axioms ATL.Complexity.RowOrder.between
#print axioms ATL.Complexity.RowOrder.upper

#print axioms ATL.Complexity.StampRow.call
#print axioms ATL.Complexity.StampRow.one

#print axioms ATL.Complexity.StampLoop.run

#print axioms ATL.Complexity.StampedData.split
#print axioms ATL.Complexity.StampedData.lead
#print axioms ATL.Complexity.StampedData.prefixCall
#print axioms ATL.Complexity.StampedData.body

#print axioms ATL.Complexity.DualIndex.bound
#print axioms ATL.Complexity.DualIndex.call
#print axioms ATL.Complexity.DualIndex.rows
#print axioms ATL.Complexity.DualIndex.program
#print axioms ATL.Complexity.DualIndex.root

#print axioms ATL.Complexity.RowMotion.left
#print axioms ATL.Complexity.RowMotion.right
#print axioms ATL.Complexity.RowMotion.step
#print axioms ATL.Complexity.RowMotion.flip

#print axioms ATL.Complexity.RowSeek.dataCell
#print axioms ATL.Complexity.RowSeek.sweep
#print axioms ATL.Complexity.RowSeek.hit

#print axioms ATL.Complexity.RowEnds.miss
#print axioms ATL.Complexity.RowEnds.scan
#print axioms ATL.Complexity.RowEnds.reach

#print axioms ATL.Complexity.RowPrevious.locate
#print axioms ATL.Complexity.RowPrevious.prev
#print axioms ATL.Complexity.RowPrevious.done

#print axioms ATL.Complexity.RowLinks.original
#print axioms ATL.Complexity.RowLinks.good
#print axioms ATL.Complexity.RowLinks.bound
#print axioms ATL.Complexity.RowLinks.indexed

#print axioms ATL.Complexity.IndexedRows.rows
#print axioms ATL.Complexity.IndexedRows.allRows

#print axioms ATL.Complexity.IndexedAtom.lift
#print axioms ATL.Complexity.IndexedAtom.atom
#print axioms ATL.Complexity.IndexedAtom.mono
#print axioms ATL.Complexity.IndexedAtom.cubic

#print axioms ATL.Complexity.IndexedBit.leftEmbed
#print axioms ATL.Complexity.IndexedBit.rightEmbed
#print axioms ATL.Complexity.IndexedBit.zero
#print axioms ATL.Complexity.IndexedBit.one
#print axioms ATL.Complexity.IndexedBit.back

#print axioms ATL.Complexity.IndexedSwitch.dispatch
#print axioms ATL.Complexity.IndexedSwitch.handler

#print axioms ATL.Complexity.IndexedLoop.iterate
#print axioms ATL.Complexity.IndexedLoop.compiled

#print axioms ATL.Complexity.IndexedDecision.semantic
#print axioms ATL.Complexity.IndexedDecision.canonical
#print axioms ATL.Complexity.IndexedDecision.total

#print axioms ATL.Complexity.IndexedBudget.bound
#print axioms ATL.Complexity.IndexedBudget.time
#print axioms ATL.Complexity.IndexedBudget.membership

#print axioms ATL.Complexity.StrategicCases.limit
#print axioms ATL.Complexity.StrategicCases.steps
#print axioms ATL.Complexity.StrategicCases.unrestricted
#print axioms ATL.Complexity.StrategicCases.sufficient

#print axioms ATL.Complexity.BooleanDecision.syntax_iff
#print axioms ATL.Complexity.BooleanDecision.correct
#print axioms ATL.Complexity.BooleanDecision.cases_ok
#print axioms ATL.Complexity.BooleanDecision.steps_ok
#print axioms ATL.Complexity.BooleanDecision.decides
#print axioms ATL.Complexity.BooleanDecision.sextic
#print axioms ATL.Complexity.BooleanDecision.bounded
#print axioms ATL.Complexity.BooleanDecision.membership

#print axioms ATL.Complexity.RankAgreement.onto
#print axioms ATL.Complexity.RankAgreement.size
#print axioms ATL.Complexity.RankAgreement.bounded
#print axioms ATL.Complexity.RankAgreement.digit
#print axioms ATL.Complexity.RankAgreement.peel
#print axioms ATL.Complexity.RankAgreement.correct

#print axioms ATL.Complexity.RankPredecessor.wins_iff
#print axioms ATL.Complexity.RankPredecessor.search_iff
#print axioms ATL.Complexity.RankPredecessor.hit_eq
#print axioms ATL.Complexity.RankPredecessor.predecessor
#print axioms ATL.Complexity.RankPredecessor.bit

#print axioms ATL.Complexity.DigitAgreement.shape
#print axioms ATL.Complexity.DigitAgreement.fold
#print axioms ATL.Complexity.DigitAgreement.correct

#print axioms ATL.Complexity.CounterFold.exactRange
#print axioms ATL.Complexity.CounterFold.complete
#print axioms ATL.Complexity.CounterFold.any
#print axioms ATL.Complexity.CounterFold.all

#print axioms ATL.Complexity.CounterSearch.inner
#print axioms ATL.Complexity.CounterSearch.outer
#print axioms ATL.Complexity.CounterSearch.correct

#print axioms ATL.Complexity.CounterRegions.exactPass
#print axioms ATL.Complexity.CounterRegions.exactNext
#print axioms ATL.Complexity.CounterRegions.exactSafe
#print axioms ATL.Complexity.CounterRegions.exactUntil
#print axioms ATL.Complexity.CounterRegions.stack

#print axioms ATL.Complexity.CounterVisits.ranks
#print axioms ATL.Complexity.CounterVisits.trace
#print axioms ATL.Complexity.CounterVisits.exact
#print axioms ATL.Complexity.CounterVisits.physical

#print axioms ATL.Complexity.CounterPairs.count
#print axioms ATL.Complexity.CounterPairs.ordered
#print axioms ATL.Complexity.CounterPairs.schedule
#print axioms ATL.Complexity.CounterPairs.sweep

#print axioms ATL.Complexity.CounterCriterion.next
#print axioms ATL.Complexity.CounterCriterion.always
#print axioms ATL.Complexity.CounterCriterion.reach
#print axioms ATL.Complexity.CounterCriterion.sufficient

#print axioms ATL.Complexity.UnaryAgreement.split
#print axioms ATL.Complexity.UnaryAgreement.width
#print axioms ATL.Complexity.UnaryAgreement.alphabet
#print axioms ATL.Complexity.UnaryAgreement.count
#print axioms ATL.Complexity.UnaryAgreement.same
#print axioms ATL.Complexity.UnaryAgreement.masked

#print axioms ATL.Complexity.PairCell.limit
#print axioms ATL.Complexity.PairCell.back
#print axioms ATL.Complexity.PairCell.unpack

#print axioms ATL.Complexity.MaskControl.empty
#print axioms ATL.Complexity.MaskControl.append
#print axioms ATL.Complexity.MaskControl.cell
#print axioms ATL.Complexity.MaskControl.delimiter
#print axioms ATL.Complexity.MaskControl.unit

#print axioms ATL.Complexity.LeftWindow.append
#print axioms ATL.Complexity.LeftWindow.framed
#print axioms ATL.Complexity.LeftWindow.menu

#print axioms ATL.Complexity.MaskDigit.unitsScan
#print axioms ATL.Complexity.MaskDigit.digitScan

#print axioms ATL.Complexity.MaskStream.stable
#print axioms ATL.Complexity.MaskStream.fixed
#print axioms ATL.Complexity.MaskStream.run

#print axioms ATL.Complexity.MaskRound.finish
#print axioms ATL.Complexity.MaskRound.window
#print axioms ATL.Complexity.MaskRound.compare

#print axioms ATL.Complexity.PairLift.inverse
#print axioms ATL.Complexity.PairLift.tick
#print axioms ATL.Complexity.PairLift.path
#print axioms ATL.Complexity.PairLift.call

#print axioms ATL.Complexity.PairAdvance.returnHead
#print axioms ATL.Complexity.PairAdvance.candidate
#print axioms ATL.Complexity.PairAdvance.reply

#print axioms ATL.Complexity.FoldState.inverse
#print axioms ATL.Complexity.FoldState.unpack
#print axioms ATL.Complexity.FoldState.body
#print axioms ATL.Complexity.FoldState.counter

#print axioms ATL.Complexity.FoldCall.handoff
#print axioms ATL.Complexity.FoldCall.done
#print axioms ATL.Complexity.FoldCall.again

#print axioms ATL.Complexity.FoldExecution.conjunction
#print axioms ATL.Complexity.FoldExecution.disjunction
#print axioms ATL.Complexity.FoldExecution.iterate
#print axioms ATL.Complexity.FoldExecution.run

#print axioms ATL.Complexity.WheelControl.seek
#print axioms ATL.Complexity.WheelControl.cross

#print axioms ATL.Complexity.WheelRead.read
#print axioms ATL.Complexity.WheelRead.call

#print axioms ATL.Complexity.WheelIndex.start
#print axioms ATL.Complexity.WheelIndex.cursor
#print axioms ATL.Complexity.WheelIndex.call

#print axioms ATL.Complexity.BooleanLink.embed
#print axioms ATL.Complexity.BooleanLink.result
#print axioms ATL.Complexity.BooleanLink.call

#print axioms ATL.Complexity.SearchTape.compare
#print axioms ATL.Complexity.SearchTape.visit
#print axioms ATL.Complexity.SearchTape.reply
#print axioms ATL.Complexity.SearchTape.candidate

#print axioms ATL.Complexity.SearchMachine.replies
#print axioms ATL.Complexity.SearchMachine.candidates
#print axioms ATL.Complexity.SearchMachine.search

#print axioms ATL.Complexity.SearchBounds.limit
#print axioms ATL.Complexity.SearchBounds.fits
#print axioms ATL.Complexity.SearchBounds.prepared
#print axioms ATL.Complexity.SearchBounds.scheduled

#print axioms ATL.Complexity.PairMotion.left
#print axioms ATL.Complexity.PairMotion.right
#print axioms ATL.Complexity.PairMotion.descend
#print axioms ATL.Complexity.PairMotion.ascend

#print axioms ATL.Complexity.MenuGeometry.member
#print axioms ATL.Complexity.MenuGeometry.binary
#print axioms ATL.Complexity.MenuGeometry.same
#print axioms ATL.Complexity.MenuGeometry.gap
#print axioms ATL.Complexity.MenuGeometry.length

#print axioms ATL.Complexity.PaintCell.projection
#print axioms ATL.Complexity.PaintCell.write

#print axioms ATL.Complexity.PaintRound.call

#print axioms ATL.Complexity.PaintLink.embed
#print axioms ATL.Complexity.PaintLink.result
#print axioms ATL.Complexity.PaintLink.call
#print axioms ATL.Complexity.PaintLink.lift

#print axioms ATL.Complexity.PaintBoard.ready
#print axioms ATL.Complexity.PaintBoard.size
#print axioms ATL.Complexity.PaintBoard.full
#print axioms ATL.Complexity.PaintBoard.binary
#print axioms ATL.Complexity.PaintBoard.equal
#print axioms ATL.Complexity.PaintBoard.first
#print axioms ATL.Complexity.PaintBoard.step

#print axioms ATL.Complexity.PaintLoop.run
#print axioms ATL.Complexity.PaintLoop.fullPass

#print axioms ATL.Complexity.MaskStencil.congruent
#print axioms ATL.Complexity.MaskStencil.covers
#print axioms ATL.Complexity.MaskStencil.clean
#print axioms ATL.Complexity.MaskStencil.support

#print axioms ATL.Complexity.MaskPass.run
#print axioms ATL.Complexity.MaskPass.untouched
#print axioms ATL.Complexity.MaskPass.install
#print axioms ATL.Complexity.MaskPass.erase

#print axioms ATL.Complexity.RowQuery.size
#print axioms ATL.Complexity.RowQuery.entered
#print axioms ATL.Complexity.RowQuery.call
#print axioms ATL.Complexity.RowQuery.maskCost
#print axioms ATL.Complexity.RowQuery.bound

#print axioms ATL.Complexity.MenuClone.projection
#print axioms ATL.Complexity.MenuClone.step
#print axioms ATL.Complexity.MenuClone.down

#print axioms ATL.Complexity.CloneCall.call

#print axioms ATL.Complexity.FrameQuery.copy
#print axioms ATL.Complexity.FrameQuery.search
#print axioms ATL.Complexity.FrameQuery.bound

#print axioms ATL.Complexity.FrameLayout.erase
#print axioms ATL.Complexity.FrameLayout.original
#print axioms ATL.Complexity.FrameLayout.rawInput

#print axioms ATL.Complexity.GameQuery.length
#print axioms ATL.Complexity.GameQuery.stream
#print axioms ATL.Complexity.GameQuery.maskOrder
#print axioms ATL.Complexity.GameQuery.call
#print axioms ATL.Complexity.GameQuery.semantic

#print axioms ATL.Complexity.HitField.bit
#print axioms ATL.Complexity.HitField.clear
#print axioms ATL.Complexity.HitField.digits

#print axioms ATL.Complexity.HitCall.call
#print axioms ATL.Complexity.HitCall.bound

#print axioms ATL.Complexity.HitSchedule.addressEq
#print axioms ATL.Complexity.HitSchedule.field
#print axioms ATL.Complexity.HitSchedule.each

#print axioms ATL.Complexity.FieldMotion.left
#print axioms ATL.Complexity.FieldMotion.right
#print axioms ATL.Complexity.FieldMotion.descend
#print axioms ATL.Complexity.FieldMotion.ascend

#print axioms ATL.Complexity.FieldCell.limit
#print axioms ATL.Complexity.FieldCell.back
#print axioms ATL.Complexity.FieldCell.small
#print axioms ATL.Complexity.FieldCell.unpack

#print axioms ATL.Complexity.FieldLift.tick
#print axioms ATL.Complexity.FieldLift.path
#print axioms ATL.Complexity.FieldLift.call
#print axioms ATL.Complexity.FieldLift.write

#print axioms ATL.Complexity.FieldBoundary.atSite
#print axioms ATL.Complexity.FieldBoundary.outside
#print axioms ATL.Complexity.FieldBoundary.undo
#print axioms ATL.Complexity.FieldBoundary.raw

#print axioms ATL.Complexity.FieldPlan.width
#print axioms ATL.Complexity.FieldPlan.sep
#print axioms ATL.Complexity.FieldPlan.tagHalf
#print axioms ATL.Complexity.FieldPlan.leftUndo
#print axioms ATL.Complexity.FieldPlan.rightUndo
#print axioms ATL.Complexity.FieldPlan.away
#print axioms ATL.Complexity.FieldPlan.plain
#print axioms ATL.Complexity.FieldPlan.dense
#print axioms ATL.Complexity.FieldPlan.vacant

#print axioms ATL.Complexity.FenceEntry.outward
#print axioms ATL.Complexity.FenceEntry.inward

#print axioms ATL.Complexity.FenceLookup.seek
#print axioms ATL.Complexity.FenceLookup.enter
#print axioms ATL.Complexity.FenceLookup.call

#print axioms ATL.Complexity.FenceExit.toLeft
#print axioms ATL.Complexity.FenceExit.toRight
#print axioms ATL.Complexity.FenceExit.call

#print axioms ATL.Complexity.SuccessorStep.call
#print axioms ATL.Complexity.SuccessorStep.bound
#print axioms ATL.Complexity.SuccessorStep.encoded

#print axioms ATL.Complexity.FieldDirectory.stride
#print axioms ATL.Complexity.FieldDirectory.strict
#print axioms ATL.Complexity.FieldDirectory.room
#print axioms ATL.Complexity.FieldDirectory.range
#print axioms ATL.Complexity.FieldDirectory.first
#print axioms ATL.Complexity.FieldDirectory.atStart
#print axioms ATL.Complexity.FieldDirectory.endTag
#print axioms ATL.Complexity.FieldDirectory.next
#print axioms ATL.Complexity.FieldDirectory.inside

#print axioms ATL.Complexity.HitPrefix.window
#print axioms ATL.Complexity.HitPrefix.full
#print axioms ATL.Complexity.HitPrefix.vacant
#print axioms ATL.Complexity.HitPrefix.update
#print axioms ATL.Complexity.HitPrefix.elsewhere

#print axioms ATL.Complexity.AppendCursor.view
#print axioms ATL.Complexity.AppendCursor.seek

#print axioms ATL.Complexity.AppendHit.write
#print axioms ATL.Complexity.AppendHit.release
#print axioms ATL.Complexity.AppendHit.call

#print axioms ATL.Complexity.StreamLoop.iterate
#print axioms ATL.Complexity.StreamLoop.rewind
#print axioms ATL.Complexity.StreamLoop.run

#print axioms ATL.Complexity.GameStream.size
#print axioms ATL.Complexity.GameStream.endBound
#print axioms ATL.Complexity.GameStream.step
#print axioms ATL.Complexity.GameStream.call

#print axioms ATL.Complexity.StrideTape.beyond
#print axioms ATL.Complexity.StrideTape.terminal
#print axioms ATL.Complexity.StrideTape.outside
#print axioms ATL.Complexity.StrideTape.lastTag
#print axioms ATL.Complexity.StrideTape.initial
#print axioms ATL.Complexity.StrideTape.advance

#print axioms ATL.Complexity.StrideControl.pin
#print axioms ATL.Complexity.StrideControl.seek
#print axioms ATL.Complexity.StrideControl.reach

#print axioms ATL.Complexity.StrideClock.elsewhere
#print axioms ATL.Complexity.StrideClock.grow
#print axioms ATL.Complexity.StrideClock.shrink
#print axioms ATL.Complexity.StrideClock.clear
#print axioms ATL.Complexity.StrideClock.wrap

#print axioms ATL.Complexity.StrideBack.returnTo
#print axioms ATL.Complexity.StrideBack.stamp

#print axioms ATL.Complexity.StrideStep.reindex
#print axioms ATL.Complexity.StrideStep.call
#print axioms ATL.Complexity.StrideStep.cap

#print axioms ATL.Complexity.StrideLoop.progress
#print axioms ATL.Complexity.StrideLoop.run
#print axioms ATL.Complexity.StrideLoop.full

#print axioms ATL.Complexity.StrideHandoff.finalStage
#print axioms ATL.Complexity.StrideHandoff.clock
#print axioms ATL.Complexity.StrideHandoff.call

#print axioms ATL.Complexity.StrideCleanup.erase
#print axioms ATL.Complexity.StrideCleanup.descend
#print axioms ATL.Complexity.StrideCleanup.call

#print axioms ATL.Complexity.CompactStream.same
#print axioms ATL.Complexity.CompactStream.budget
#print axioms ATL.Complexity.CompactStream.call
#print axioms ATL.Complexity.CompactStream.output

#print axioms ATL.Complexity.DistanceTape.shrink
#print axioms ATL.Complexity.DistanceTape.move

#print axioms ATL.Complexity.DistanceMove.shift
#print axioms ATL.Complexity.DistanceMove.travel
#print axioms ATL.Complexity.DistanceMove.call

#print axioms ATL.Complexity.DistanceLoop.run
#print axioms ATL.Complexity.DistanceLoop.reach

#print axioms ATL.Complexity.DistanceStream.room
#print axioms ATL.Complexity.DistanceStream.tagStart
#print axioms ATL.Complexity.DistanceStream.bridge
#print axioms ATL.Complexity.DistanceStream.setup
#print axioms ATL.Complexity.DistanceStream.call

#print axioms ATL.Complexity.DistanceErase.unused
#print axioms ATL.Complexity.DistanceErase.same
#print axioms ATL.Complexity.DistanceErase.erase
#print axioms ATL.Complexity.DistanceErase.call

#print axioms ATL.Complexity.SuccessorStream.call
#print axioms ATL.Complexity.SuccessorStream.data
#print axioms ATL.Complexity.SuccessorStream.bit
#print axioms ATL.Complexity.SuccessorStream.outside

#print axioms ATL.Complexity.ResponseShift.stage_one
#print axioms ATL.Complexity.ResponseShift.stage_next
#print axioms ATL.Complexity.ResponseShift.start_step
#print axioms ATL.Complexity.ResponseShift.carry_step
#print axioms ATL.Complexity.ResponseShift.carry_last
#print axioms ATL.Complexity.ResponseShift.carry_path
#print axioms ATL.Complexity.ResponseShift.shifted
#print axioms ATL.Complexity.ResponseShift.return_path
#print axioms ATL.Complexity.ResponseShift.halt
#print axioms ATL.Complexity.ResponseShift.call
#print axioms ATL.Complexity.ResponseShift.data
#print axioms ATL.Complexity.ResponseShift.clean
#print axioms ATL.Complexity.ResponseShift.stop
#print axioms ATL.Complexity.ResponseShift.bit
#print axioms ATL.Complexity.ResponseShift.terminator
#print axioms ATL.Complexity.ResponseShift.outside
#print axioms ATL.Complexity.ResponseShift.projected_stop
#print axioms ATL.Complexity.ResponseShift.projected_bit
#print axioms ATL.Complexity.ResponseShift.projected_terminator
#print axioms ATL.Complexity.ResponseShift.last_le_finish
#print axioms ATL.Complexity.ResponseShift.last_eq_finish_of_one_bit
#print axioms ATL.Complexity.ResponseShift.stream_call
#print axioms ATL.Complexity.ResponseShift.stream_bit
#print axioms ATL.Complexity.ResponseShift.stream_data
#print axioms ATL.Complexity.ResponseShift.stream_terminator
#print axioms ATL.Complexity.ResponseShift.stream_projected_stop
#print axioms ATL.Complexity.ResponseShift.stream_projected_bit
#print axioms ATL.Complexity.ResponseShift.stream_projected_terminator
#print axioms ATL.Complexity.ResponseShift.prepared

#print axioms ATL.Complexity.StreamTransfer.exactBits
#print axioms ATL.Complexity.StreamTransfer.complete
#print axioms ATL.Complexity.StreamTransfer.frame
#print axioms ATL.Complexity.StreamTransfer.query

#print axioms ATL.Complexity.TrackProduct.limit
#print axioms ATL.Complexity.TrackProduct.back
#print axioms ATL.Complexity.TrackProduct.unpack
#print axioms ATL.Complexity.TrackProduct.twice
#print axioms ATL.Complexity.TrackProduct.clean
#print axioms ATL.Complexity.TrackProduct.tick
#print axioms ATL.Complexity.TrackProduct.path
#print axioms ATL.Complexity.TrackProduct.call
#print axioms ATL.Complexity.MenuWindow.down
#print axioms ATL.Complexity.MenuWindow.up
#print axioms ATL.Complexity.MenuWindow.call
#print axioms ATL.Complexity.WindowAddress.directory
#print axioms ATL.Complexity.WindowAddress.before
#print axioms ATL.Complexity.WindowAddress.locate
#print axioms ATL.Complexity.WindowAddress.data
#print axioms ATL.Complexity.StripView.eq
#print axioms ATL.Complexity.QueryView.candidate
#print axioms ATL.Complexity.QueryView.replies
#print axioms ATL.Complexity.QueryView.response
#print axioms ATL.Complexity.QueryView.frame
#print axioms ATL.Complexity.QueryTransport.query
#print axioms ATL.Complexity.QueryTransport.window
#print axioms ATL.Complexity.QueryTransport.start
#print axioms ATL.Complexity.QueryTransport.local_call
#print axioms ATL.Complexity.QueryTransport.call
#print axioms ATL.Complexity.QueryTransport.semantic
#print axioms ATL.Complexity.TransportMotion.left
#print axioms ATL.Complexity.TransportMotion.right
#print axioms ATL.Complexity.TransportMotion.descend
#print axioms ATL.Complexity.TransportMotion.ascend
#print axioms ATL.Complexity.TransportMotion.write
#print axioms ATL.Complexity.MaskShuttle.atStop
#print axioms ATL.Complexity.MaskShuttle.past
#print axioms ATL.Complexity.MaskShuttle.miss
#print axioms ATL.Complexity.MaskShuttle.full
#print axioms ATL.Complexity.MaskShuttle.vacant
#print axioms ATL.Complexity.MaskShuttle.extend
#print axioms ATL.Complexity.MaskShuttle.rest
#print axioms ATL.Complexity.MaskTrip.seek
#print axioms ATL.Complexity.MaskTrip.pickup
#print axioms ATL.Complexity.MaskTrip.carry
#print axioms ATL.Complexity.MaskTrip.append
#print axioms ATL.Complexity.MaskTrip.back
#print axioms ATL.Complexity.MaskCopy.round
#print axioms ATL.Complexity.MaskCopy.loop
#print axioms ATL.Complexity.MaskCopy.finish
#print axioms ATL.Complexity.MaskCopy.call
#print axioms ATL.Complexity.StripErase.down
#print axioms ATL.Complexity.StripErase.call
#print axioms ATL.Complexity.QueryCleanup.mark
#print axioms ATL.Complexity.QueryCleanup.used
#print axioms ATL.Complexity.QueryCleanup.clear
#print axioms ATL.Complexity.QueryCleanup.stable
#print axioms ATL.Complexity.QueryCleanup.call
#print axioms ATL.Complexity.MaskSite.strategic
#print axioms ATL.Complexity.MaskSite.bounds
#print axioms ATL.Complexity.MaskSite.bits
#print axioms ATL.Complexity.MaskSite.budget
#print axioms ATL.Complexity.InstructionQuery.load
#print axioms ATL.Complexity.InstructionQuery.call
#print axioms ATL.Complexity.InstructionQuery.semantic
#print axioms ATL.Complexity.MaskBoundary.interval
#print axioms ATL.Complexity.MaskBoundary.gap
#print axioms ATL.Complexity.MaskBoundary.detected
#print axioms ATL.Complexity.PinEntry.enter
#print axioms ATL.Complexity.PinEntry.scan
#print axioms ATL.Complexity.PinEntry.rewind
#print axioms ATL.Complexity.IndexedQuery.load
#print axioms ATL.Complexity.IndexedQuery.call
#print axioms ATL.Complexity.IndexedQuery.semantic
#print axioms ATL.Complexity.IndexedQuery.stack
#print axioms ATL.Complexity.WordStage.data
#print axioms ATL.Complexity.WordStage.start
#print axioms ATL.Complexity.WordStage.left
#print axioms ATL.Complexity.WordStage.sweep
#print axioms ATL.Complexity.WordStage.finish
#print axioms ATL.Complexity.WordStage.ready
#print axioms ATL.Complexity.WordStage.call
#print axioms ATL.Complexity.StagedPredecessor.vacant
#print axioms ATL.Complexity.StagedPredecessor.call
#print axioms ATL.Complexity.StagedPredecessor.semantic
#print axioms ATL.Complexity.StagedPredecessor.nextBit

#print axioms ATL.Complexity.ReportSource.atIndex
#print axioms ATL.Complexity.ReportSource.size
#print axioms ATL.Complexity.ReportSource.gap
#print axioms ATL.Complexity.ReportSource.bit
#print axioms ATL.Complexity.ReportSource.separator
#print axioms ATL.Complexity.ReportSource.vacant
#print axioms ATL.Complexity.ReportSource.delimiter
#print axioms ATL.Complexity.ReportSource.dense
#print axioms ATL.Complexity.ReportShuttle.source
#print axioms ATL.Complexity.ReportShuttle.flag
#print axioms ATL.Complexity.ReportShuttle.mark
#print axioms ATL.Complexity.ReportShuttle.value
#print axioms ATL.Complexity.ReportShuttle.target
#print axioms ATL.Complexity.ReportShuttle.finished
#print axioms ATL.Complexity.ReportEntry.change
#print axioms ATL.Complexity.ReportEntry.descendStack
#print axioms ATL.Complexity.ReportEntry.bottom
#print axioms ATL.Complexity.ReportEntry.turn
#print axioms ATL.Complexity.ReportTrip.pickup
#print axioms ATL.Complexity.ReportTrip.travel
#print axioms ATL.Complexity.ReportTrip.seek
#print axioms ATL.Complexity.ReportTrip.deposit
#print axioms ATL.Complexity.ReportTrip.back
#print axioms ATL.Complexity.ReportLoop.sum
#print axioms ATL.Complexity.ReportLoop.step
#print axioms ATL.Complexity.ReportLoop.loop
#print axioms ATL.Complexity.ReportLoop.leave
#print axioms ATL.Complexity.ReportLoop.call
#print axioms ATL.Complexity.StackReport.empty
#print axioms ATL.Complexity.StackReport.exactTime
#print axioms ATL.Complexity.StackReport.bound
#print axioms ATL.Complexity.StackReport.call
#print axioms ATL.Complexity.BoundaryBoard.projections
#print axioms ATL.Complexity.BoundaryBoard.data
#print axioms ATL.Complexity.BoundaryBoard.cursor
#print axioms ATL.Complexity.BoundaryBoard.edge
#print axioms ATL.Complexity.BoundaryBoard.writeAt
#print axioms ATL.Complexity.BoundarySeek.toZero
#print axioms ATL.Complexity.BoundarySeek.field
#print axioms ATL.Complexity.BoundarySeek.three
#print axioms ATL.Complexity.BoundaryPositions.first
#print axioms ATL.Complexity.BoundaryPositions.address
#print axioms ATL.Complexity.BoundaryPositions.endEq
#print axioms ATL.Complexity.BoundaryPositions.order
#print axioms ATL.Complexity.BoundaryPositions.rowAt
#print axioms ATL.Complexity.BoundaryPositions.before
#print axioms ATL.Complexity.BoundaryPositions.last
#print axioms ATL.Complexity.BoundaryPositions.interior
#print axioms ATL.Complexity.BoundaryWalk.run
#print axioms ATL.Complexity.BoundaryWalk.finish
#print axioms ATL.Complexity.BoundaryWalk.pins
#print axioms ATL.Complexity.BoundaryCall.headers
#print axioms ATL.Complexity.BoundaryCall.table
#print axioms ATL.Complexity.BoundaryCall.ready
#print axioms ATL.Complexity.BoundaryCall.call
#print axioms ATL.Complexity.DirectoryCursor.readAt
#print axioms ATL.Complexity.DirectoryCursor.clear
#print axioms ATL.Complexity.DirectoryCursor.enter
#print axioms ATL.Complexity.DirectoryRound.place
#print axioms ATL.Complexity.DirectoryRound.unary
#print axioms ATL.Complexity.DirectoryRound.cross
#print axioms ATL.Complexity.DirectoryLoop.done
#print axioms ATL.Complexity.DirectoryLoop.loop
#print axioms ATL.Complexity.DirectoryBridge.setMark
#print axioms ATL.Complexity.DirectoryBridge.call
#print axioms ATL.Complexity.DirectoryFields.labelBits
#print axioms ATL.Complexity.DirectoryFields.menuBits
#print axioms ATL.Complexity.DirectoryFields.labelSize
#print axioms ATL.Complexity.DirectoryFields.menuSize
#print axioms ATL.Complexity.DirectoryFields.menuValid
#print axioms ATL.Complexity.DirectoryFields.labelStart
#print axioms ATL.Complexity.DirectoryFields.menuStart
#print axioms ATL.Complexity.DirectoryFields.head
#print axioms ATL.Complexity.DirectoryFields.guardPos
#print axioms ATL.Complexity.DirectoryFields.afterLabels
#print axioms ATL.Complexity.DirectoryFields.afterMenus
#print axioms ATL.Complexity.DirectoryCall.labelCall
#print axioms ATL.Complexity.DirectoryCall.menuCall
#print axioms ATL.Complexity.DirectoryCall.call
#print axioms ATL.Complexity.ReportQuery.call
#print axioms ATL.Complexity.WorkReset.data
#print axioms ATL.Complexity.WorkReset.dense
#print axioms ATL.Complexity.WorkReset.outside
#print axioms ATL.Complexity.WorkReset.down
#print axioms ATL.Complexity.WorkReset.call
#print axioms ATL.Complexity.ReturnPins.selected
#print axioms ATL.Complexity.ReturnPins.same
#print axioms ATL.Complexity.ReturnPins.restore
#print axioms ATL.Complexity.ReturnPins.beginCall
#print axioms ATL.Complexity.ReturnPins.endCall
#print axioms ATL.Complexity.RestoringQuery.call
#print axioms ATL.Complexity.RestoringQuery.semantic
#print axioms ATL.Complexity.RestoringQuery.nextBit
#print axioms ATL.Complexity.RowSelect.pin
#print axioms ATL.Complexity.RowSelect.back
#print axioms ATL.Complexity.RowSelect.remove
#print axioms ATL.Complexity.RowSelect.scan
#print axioms ATL.Complexity.RowTraversal.reach
#print axioms ATL.Complexity.RowTraversal.last
#print axioms ATL.Complexity.RowTraversal.previous
#print axioms ATL.Complexity.RowTraversal.done

#print axioms ATL.Complexity.RegionBuffer.empty
#print axioms ATL.Complexity.RegionBuffer.value
#print axioms ATL.Complexity.RegionBuffer.next
#print axioms ATL.Complexity.RegionBuffer.free
#print axioms ATL.Complexity.RegionBuffer.unmarked
#print axioms ATL.Complexity.RegionBuffer.nonnegative
#print axioms ATL.Complexity.RegionBuffer.filled
#print axioms ATL.Complexity.RegionBuffer.selected
#print axioms ATL.Complexity.RegionBuffer.clean
#print axioms ATL.Complexity.BufferTrip.reach
#print axioms ATL.Complexity.BufferTrip.back
#print axioms ATL.Complexity.RegionPrepend.turn
#print axioms ATL.Complexity.RegionPrepend.place
#print axioms ATL.Complexity.RegionPrepend.call
#print axioms ATL.Complexity.RegionRound.retain
#print axioms ATL.Complexity.RegionRound.cost
#print axioms ATL.Complexity.RegionRound.writeBit
#print axioms ATL.Complexity.RegionRound.run
#print axioms ATL.Complexity.RegionSweep.call
#print axioms ATL.Complexity.RegionSweep.next
#print axioms ATL.Complexity.RegionSwap.origin
#print axioms ATL.Complexity.RegionSwap.outside
#print axioms ATL.Complexity.RegionSwap.same
#print axioms ATL.Complexity.RegionSwap.before
#print axioms ATL.Complexity.RegionSwap.after
#print axioms ATL.Complexity.RegionSwap.replaceAt
#print axioms ATL.Complexity.RegionCommit.step
#print axioms ATL.Complexity.RegionCommit.sweep
#print axioms ATL.Complexity.RegionCommit.writeAll
#print axioms ATL.Complexity.RegionCommit.call
#print axioms ATL.Complexity.RegionNext.call
#print axioms ATL.Complexity.RegionNext.quartic
#print axioms ATL.Complexity.RegionNext.handles
#print axioms ATL.Complexity.RegionLift.call
#print axioms ATL.Complexity.RegionLift.layout
#print axioms ATL.Complexity.RegionLift.point
#print axioms ATL.Complexity.RegionLift.notBlank
#print axioms ATL.Complexity.RegionBoot.start
#print axioms ATL.Complexity.RegionBoot.finish
#print axioms ATL.Complexity.RegionBoot.forward
#print axioms ATL.Complexity.RegionBoot.call
#print axioms ATL.Complexity.RegionDriver.iterate
#print axioms ATL.Complexity.RegionDriver.compiled
#print axioms ATL.Complexity.RegionDecision.canonical
#print axioms ATL.Complexity.RegionDecision.total
#print axioms ATL.Complexity.RegionBranch.lowEmbed
#print axioms ATL.Complexity.RegionBranch.highEmbed
#print axioms ATL.Complexity.RegionBranch.leftCall
#print axioms ATL.Complexity.RegionBranch.rightCall
#print axioms ATL.Complexity.RegionDispatch.classify
#print axioms ATL.Complexity.RegionDispatch.old
#print axioms ATL.Complexity.RegionDispatch.hit
#print axioms ATL.Complexity.RegionDispatch.miss
#print axioms ATL.Complexity.RegionTime.bound
#print axioms ATL.Complexity.RegionTime.membership
#print axioms ATL.Complexity.NextDecision.syntax_iff
#print axioms ATL.Complexity.NextDecision.correct
#print axioms ATL.Complexity.NextDecision.nextStep
#print axioms ATL.Complexity.NextDecision.steps
#print axioms ATL.Complexity.NextDecision.decides
#print axioms ATL.Complexity.NextDecision.sextic
#print axioms ATL.Complexity.NextDecision.membership
#print axioms ATL.Complexity.FrozenTrack.fields
#print axioms ATL.Complexity.FrozenTrack.liftCall
#print axioms ATL.Complexity.FrozenTrack.enter
#print axioms ATL.Complexity.FrozenTrack.leave
#print axioms ATL.Complexity.FrozenTrack.src
#print axioms ATL.Complexity.FrozenSweep.run
#print axioms ATL.Complexity.FrozenSweep.call
#print axioms ATL.Complexity.FrozenSweep.framed
#print axioms ATL.Complexity.FrozenMap.origin
#print axioms ATL.Complexity.FrozenMap.atBit
#print axioms ATL.Complexity.FrozenMap.call
#print axioms ATL.Complexity.FrozenGate.always
#print axioms ATL.Complexity.FrozenGate.untilEq
#print axioms ATL.Complexity.FrozenGate.call
#print axioms ATL.Complexity.FrozenClock.atIndex
#print axioms ATL.Complexity.FrozenClock.spend
#print axioms ATL.Complexity.FrozenClock.call
#print axioms ATL.Complexity.FrozenLoop.run
#print axioms ATL.Complexity.FrozenLoop.call
#print axioms ATL.Complexity.FrozenFinish.clean
#print axioms ATL.Complexity.FrozenFinish.loop
#print axioms ATL.Complexity.FrozenFinish.bound
#print axioms ATL.Complexity.FrozenFinish.safetyCall
#print axioms ATL.Complexity.FrozenFinish.untilCall
#print axioms ATL.Complexity.FrozenFinish.quintic

#print axioms ATL.Complexity.GuardProjection.vector
#print axioms ATL.Complexity.GuardProjection.merge
#print axioms ATL.Complexity.GuardProjection.call
#print axioms ATL.Complexity.GuardProjection.indexed
#print axioms ATL.Complexity.TargetFrame.offset
#print axioms ATL.Complexity.TargetFrame.suffix
#print axioms ATL.Complexity.TargetFrame.cross
#print axioms ATL.Complexity.TargetSave.sweep
#print axioms ATL.Complexity.TargetSave.call
#print axioms ATL.Complexity.UntilPrepare.align
#print axioms ATL.Complexity.UntilPrepare.call
#print axioms ATL.Complexity.UntilPrepare.quadratic
#print axioms ATL.Complexity.UntilMachine.call
#print axioms ATL.Complexity.FullBoot.point
#print axioms ATL.Complexity.FullBoot.notBlank
#print axioms ATL.Complexity.FullBoot.preserve
#print axioms ATL.Complexity.FullBoot.start
#print axioms ATL.Complexity.FullBoot.finish
#print axioms ATL.Complexity.FullBoot.forward
#print axioms ATL.Complexity.FullBoot.call
#print axioms ATL.Complexity.FullDriver.iterate
#print axioms ATL.Complexity.FullDriver.compiled
#print axioms ATL.Complexity.FullDispatch.old
#print axioms ATL.Complexity.FullDispatch.safety
#print axioms ATL.Complexity.FullDispatch.reachStep
#print axioms ATL.Complexity.FullDispatch.hit
#print axioms ATL.Complexity.FullDispatch.miss
#print axioms ATL.Complexity.FullDispatch.steps
#print axioms ATL.Complexity.FullDecision.canonical
#print axioms ATL.Complexity.FullDecision.total
#print axioms ATL.Complexity.FullDecision.sextic
#print axioms ATL.Complexity.FullDecision.decides
#print axioms ATL.Complexity.FullDecision.membership
#print axioms ATL.Complexity.ExplicitComplete.same
#print axioms ATL.Complexity.ExplicitComplete.membership
#print axioms ATL.Complexity.ExplicitComplete.hard
#print axioms ATL.Complexity.ExplicitComplete.complete
#print axioms ATL.Complexity.ExplicitComplete.reduction
#print axioms ATL.Complexity.ProfileInverse.index
#print axioms ATL.Complexity.ProfileInverse.digits
#print axioms ATL.Complexity.ProfileInverse.inverse
#print axioms ATL.Complexity.ProfileInverse.row
#print axioms ATL.Complexity.ProposalRank.agree
#print axioms ATL.Complexity.ProposalRank.empty
#print axioms ATL.Complexity.ProposalRank.full
#print axioms ATL.Complexity.ProposalRank.product
#print axioms ATL.Complexity.ProposalRank.bounded
#print axioms ATL.Complexity.ProposalFiber.left
#print axioms ATL.Complexity.ProposalFiber.right
#print axioms ATL.Complexity.ProposalFiber.join
#print axioms ATL.Complexity.ProposalFiber.split
#print axioms ATL.Complexity.ProposalFiber.recover
#print axioms ATL.Complexity.ProposalFiber.mem
#print axioms ATL.Complexity.ProposalFiber.distinct
#print axioms ATL.Complexity.ProposalFiber.size
#print axioms ATL.Complexity.ProposalBlocks.sum
#print axioms ATL.Complexity.ProposalBlocks.bound
#print axioms ATL.Complexity.ProposalBlocks.get
#print axioms ATL.Complexity.ProposalBlocks.put
#print axioms ATL.Complexity.ProposalMove.row
#print axioms ATL.Complexity.ProposalMove.encode
#print axioms ATL.Complexity.ProposalMove.decode
#print axioms ATL.Complexity.ProposalMove.exact
#print axioms ATL.Complexity.DenseArena.decode
#print axioms ATL.Complexity.DenseArena.encode
#print axioms ATL.Complexity.DenseArena.pending
#print axioms ATL.Complexity.DenseArena.states
#print axioms ATL.Complexity.DenseArena.proposals
#print axioms ATL.Complexity.DenseArena.size
#print axioms ATL.Complexity.DenseEdges.proposal_eq
#print axioms ATL.Complexity.DenseEdges.exact
#print axioms ATL.Complexity.DenseEdges.length
#print axioms ATL.Complexity.DenseEdges.adjacent
#print axioms ATL.Complexity.DenseEdges.forward
#print axioms ATL.Complexity.DenseEdges.reverse
#print axioms ATL.Complexity.DenseEdges.relabel
#print axioms ATL.Complexity.ActiveMenus.positive
#print axioms ATL.Complexity.ActiveMenus.sparse
#print axioms ATL.Complexity.ActiveMenus.size
#print axioms ATL.Complexity.ActiveMenus.entries_eq
#print axioms ATL.Complexity.ActiveMenus.address
#print axioms ATL.Complexity.RankStream.fold
#print axioms ATL.Complexity.RankStream.measured
#print axioms ATL.Complexity.RankStream.linear
#print axioms ATL.Complexity.RankPeak.childBound
#print axioms ATL.Complexity.RankPeak.peak
#print axioms ATL.Complexity.RankOrder.shift
#print axioms ATL.Complexity.RankOrder.extend
#print axioms ATL.Complexity.RankOrder.forced
#print axioms ATL.Complexity.RankOrder.order
#print axioms ATL.Complexity.ProposalStream.widthBound
#print axioms ATL.Complexity.ProposalStream.blocks
#print axioms ATL.Complexity.ProposalStream.origin
#print axioms ATL.Complexity.ProposalStream.proposals
#print axioms ATL.Complexity.ProposalStream.order
#print axioms ATL.Complexity.ProposalStream.length
#print axioms ATL.Complexity.ProposalStream.work
#print axioms ATL.Complexity.ProposalStream.peak
#print axioms ATL.Complexity.SparseArena.volume_eq
#print axioms ATL.Complexity.SparseArena.measure
#print axioms ATL.Complexity.SparseArena.bounds
#print axioms ATL.Complexity.SparseOffsets.transport
#print axioms ATL.Complexity.SparseOffsets.blocks
#print axioms ATL.Complexity.SparseOffsets.paired
#print axioms ATL.Complexity.SparseEdges.address
#print axioms ATL.Complexity.SparseEdges.stream
#print axioms ATL.Complexity.SparseEdges.pair
#print axioms ATL.Complexity.SparseEdges.exact
#print axioms ATL.Complexity.SparseEdges.length
#print axioms ATL.Complexity.SparseEdges.inRange
#print axioms ATL.Complexity.WorklistMap.reverse
#print axioms ATL.Complexity.WorklistMap.closed
#print axioms ATL.Complexity.WorklistMap.adjacent
#print axioms ATL.Complexity.WorklistMap.maps
#print axioms ATL.Complexity.WorklistMap.iso
#print axioms ATL.Complexity.SparseGraph.restore
#print axioms ATL.Complexity.SparseGraph.exact
#print axioms ATL.Complexity.SparseSolve.atState
#print axioms ATL.Complexity.SparseSolve.work
#print axioms ATL.Complexity.SparseTemporal.transfer
#print axioms ATL.Complexity.SparseTemporal.reachEq
#print axioms ATL.Complexity.SparseTemporal.safetyEq
#print axioms ATL.Complexity.SparseTemporal.always
#print axioms ATL.Complexity.SparseTemporal.untilCorrect
#print axioms ATL.Complexity.SparseNext.adj
#print axioms ATL.Complexity.SparseNext.original
#print axioms ATL.Complexity.SparseNext.pendingEdge
#print axioms ATL.Complexity.SparseNext.correct
#print axioms ATL.Complexity.SparseEval.correct
#print axioms ATL.Complexity.SparseEval.semantic
#print axioms ATL.Complexity.SparseEval.agree
#print axioms ATL.Complexity.OutgoingWork.swap
#print axioms ATL.Complexity.OutgoingWork.length
#print axioms ATL.Complexity.OutgoingWork.bound
#print axioms ATL.Complexity.OutgoingWork.nextBound
#print axioms ATL.Complexity.SparseWork.arenaBound
#print axioms ATL.Complexity.SparseWork.temporalBound
#print axioms ATL.Complexity.SparseWork.bound

#print axioms ATL.Attractor.Indexed.left_mark
#print axioms ATL.Complexity.SharedTable.active
#print axioms ATL.Complexity.SharedTable.labels
#print axioms ATL.Complexity.SharedTable.targets
#print axioms ATL.Complexity.SharedTable.length
#print axioms ATL.Complexity.SharedTable.cell
#print axioms ATL.Complexity.GuardedRead.zip
#print axioms ATL.Complexity.GuardedRead.aligned
#print axioms ATL.Complexity.GuardedRead.stopped
#print axioms ATL.Complexity.SharedArena.rows
#print axioms ATL.Complexity.SharedArena.stopped
#print axioms ATL.Complexity.SharedArena.plain
#print axioms ATL.Complexity.SharedGraph.fits
#print axioms ATL.Complexity.SharedGraph.next_eq
#print axioms ATL.Complexity.SharedGraph.solve_eq
#print axioms ATL.Complexity.SharedEval.agree
#print axioms ATL.Complexity.SharedEval.semantic
#print axioms ATL.Complexity.IndexMemory.limit
#print axioms ATL.Complexity.IndexMemory.preserve
#print axioms ATL.Complexity.IndexMemory.grow
#print axioms ATL.Complexity.IndexMemory.insert
#print axioms ATL.Complexity.IndexBuild.zero
#print axioms ATL.Complexity.IndexBuild.empty
#print axioms ATL.Complexity.IndexBuild.outgoing
#print axioms ATL.Complexity.IndexBuild.incoming
#print axioms ATL.Complexity.IndexBuild.correct
#print axioms ATL.Complexity.WordPath.join
#print axioms ATL.Complexity.WordPath.result
#print axioms ATL.Complexity.WordPath.first
#print axioms ATL.Complexity.WordPath.stops
#print axioms ATL.Complexity.IndexRun.reset
#print axioms ATL.Complexity.IndexRun.one
#print axioms ATL.Complexity.IndexRun.finish
#print axioms ATL.Complexity.EndpointBanks.suffix
#print axioms ATL.Complexity.EndpointBanks.canonical
#print axioms ATL.Complexity.IndexPasses.passes
#print axioms ATL.Complexity.IndexPasses.complete
#print axioms ATL.Complexity.IndexScan.follow
#print axioms ATL.Complexity.IndexScan.row
#print axioms ATL.Complexity.PendingStack.keep
#print axioms ATL.Complexity.PendingStack.above
#print axioms ATL.Complexity.PendingStack.order
#print axioms ATL.Complexity.PendingStack.marks
#print axioms ATL.Complexity.PendingStack.counts
#print axioms ATL.Complexity.CounterDelivery.path
#print axioms ATL.Complexity.CounterMirror.positive
#print axioms ATL.Complexity.CounterMirror.ready
#print axioms ATL.Complexity.CounterMirror.update
#print axioms ATL.Complexity.CounterBoot.cell
#print axioms ATL.Complexity.CounterBoot.stack
#print axioms ATL.Complexity.CounterBoot.reset
#print axioms ATL.Complexity.CounterBoot.startState
#print axioms ATL.Complexity.CounterStep.reserve
#print axioms ATL.Complexity.CounterStep.pop
#print axioms ATL.Complexity.CounterStep.skip
#print axioms ATL.Complexity.CounterStep.expand
#print axioms ATL.Complexity.CounterTrace.next
#print axioms ATL.Complexity.CounterTrace.same
#print axioms ATL.Complexity.CounterTrace.trace
#print axioms ATL.Complexity.CounterSolve.solveAll
#print axioms ATL.Complexity.CounterSolve.stable
#print axioms ATL.Complexity.CounterSolve.after
#print axioms ATL.Complexity.CounterSolve.executable
#print axioms ATL.Complexity.WordSolve.layout
#print axioms ATL.Complexity.WordSolve.marks
#print axioms ATL.Complexity.WordSolve.path
#print axioms ATL.Complexity.WordRegion.suffix
#print axioms ATL.Complexity.WordRegion.forget
#print axioms ATL.Complexity.WordRegion.holds
#print axioms ATL.Complexity.WordRegion.agree
#print axioms ATL.Complexity.WordFold.path
#print axioms ATL.Complexity.WordFold.row
#print axioms ATL.Complexity.WordFold.value
#print axioms ATL.Complexity.WordNext.correct
#print axioms ATL.Complexity.WordNext.agree
#print axioms ATL.Complexity.WordEval.refinement
#print axioms ATL.Complexity.WordEval.agree
#print axioms ATL.Complexity.WordEval.semantic
#print axioms ATL.Complexity.GraphBudget.distinct
#print axioms ATL.Complexity.GraphBudget.scanBound
#print axioms ATL.Complexity.GraphBudget.nextBound
#print axioms ATL.Complexity.GraphBudget.forward
#print axioms ATL.Complexity.TableBudget.size
#print axioms ATL.Complexity.TableBudget.bounds
#print axioms ATL.Complexity.DirectoryScan.same
#print axioms ATL.Complexity.DirectoryScan.row
#print axioms ATL.Complexity.DirectoryScan.eq
#print axioms ATL.Complexity.DirectoryScan.tests
#print axioms ATL.Complexity.DirectoryScan.semantic
#print axioms ATL.Complexity.SharedSchedule.order
#print axioms ATL.Complexity.SharedSchedule.length
#print axioms ATL.Complexity.SharedSchedule.compiled
#print axioms ATL.Complexity.SharedSchedule.prefix_safe
#print axioms ATL.Complexity.SharedSchedule.agreement
#print axioms ATL.Complexity.SharedCosts.instruction
#print axioms ATL.Complexity.SharedCosts.program
#print axioms ATL.Complexity.SharedCosts.accounted
#print axioms ATL.Complexity.SharedCosts.coversNext

#print axioms ATL.Complexity.EndpointSlice.read
#print axioms ATL.Complexity.EndpointSlice.cons
#print axioms ATL.Complexity.EndpointSlice.append
#print axioms ATL.Complexity.EndpointSlice.bounded
#print axioms ATL.Complexity.EndpointPair.chain
#print axioms ATL.Complexity.EndpointPair.prepend
#print axioms ATL.Complexity.EndpointPair.slices
#print axioms ATL.Complexity.EndpointPair.full
#print axioms ATL.Complexity.EndpointLeaf.append
#print axioms ATL.Complexity.EndpointLeaf.counts
#print axioms ATL.Complexity.EndpointLeaf.writes
#print axioms ATL.Complexity.EndpointLeaf.length
#print axioms ATL.Complexity.PrefixMachine.linear
#print axioms ATL.Complexity.PrefixTrace.loop
#print axioms ATL.Complexity.PrefixTrace.walk
#print axioms ATL.Complexity.PrefixWidth.path
#print axioms ATL.Complexity.PrefixWidth.correct
#print axioms ATL.Complexity.PrefixRow.path
#print axioms ATL.Complexity.PrefixRow.correct
#print axioms ATL.Complexity.EndpointDirectory.fits
#print axioms ATL.Complexity.EndpointDirectory.volume_eq
#print axioms ATL.Complexity.EndpointDirectory.valid
#print axioms ATL.Complexity.EndpointMachine.widths
#print axioms ATL.Complexity.EndpointMachine.walks
#print axioms ATL.Complexity.EndpointStep.bound
#print axioms ATL.Complexity.EndpointStep.row
#print axioms ATL.Complexity.EndpointRows.lengths
#print axioms ATL.Complexity.EndpointRows.total
#print axioms ATL.Complexity.EndpointRows.rows
#print axioms ATL.Complexity.EndpointWriter.path
#print axioms ATL.Complexity.EndpointWriter.result
#print axioms ATL.Complexity.EndpointWriter.outside
#print axioms ATL.Complexity.EndpointWriter.holds
#print axioms ATL.Complexity.EndpointRegion.count
#print axioms ATL.Complexity.EndpointRegion.next_eq
#print axioms ATL.Complexity.EndpointRegion.solve_eq
#print axioms ATL.Complexity.EndpointSchedule.instruction
#print axioms ATL.Complexity.EndpointSchedule.program
#print axioms ATL.Complexity.EndpointSchedule.agreement
#print axioms ATL.Complexity.DenseMachine.digits
#print axioms ATL.Complexity.DenseTrace.single
#print axioms ATL.Complexity.DenseTrace.rows
#print axioms ATL.Complexity.DenseSetup.radix
#print axioms ATL.Complexity.DenseSetup.dirs
#print axioms ATL.Complexity.DenseSetup.total
#print axioms ATL.Complexity.DenseSetup.path
#print axioms ATL.Complexity.DenseSetup.correct
#print axioms ATL.Complexity.DenseSetup.agreement
#print axioms ATL.Complexity.RegionBank.path
#print axioms ATL.Complexity.RegionStack.height
#print axioms ATL.Complexity.RegionStack.preserve
#print axioms ATL.Complexity.RegionStack.pushed
#print axioms ATL.Complexity.RegionInstruction.one
#print axioms ATL.Complexity.RegionInstruction.neg
#print axioms ATL.Complexity.RegionInstruction.sound
#print axioms ATL.Complexity.RegionProgram.live
#print axioms ATL.Complexity.RegionProgram.path
#print axioms ATL.Complexity.RegionRoot.length
#print axioms ATL.Complexity.RegionRoot.path
#print axioms ATL.Complexity.RegionRoot.agree
#print axioms ATL.Complexity.RegionRoot.semantic
#print axioms ATL.Complexity.RegionAddress.child
#print axioms ATL.Complexity.RegionAddress.store
#print axioms ATL.Complexity.RegionHistory.write
#print axioms ATL.Complexity.RegionHistory.preserved
#print axioms ATL.Complexity.RegionHistory.initial
#print axioms ATL.Complexity.RegionCharge.single
#print axioms ATL.Complexity.RegionCharge.bill
#print axioms ATL.Complexity.RegionCharge.accounted

#print axioms ATL.Complexity.WordISA.update
#print axioms ATL.Complexity.WordISA.registers
#print axioms ATL.Complexity.NextCode.halt
#print axioms ATL.Complexity.IndexSimulation.single
#print axioms ATL.Complexity.IndexLift.path
#print axioms ATL.Complexity.IndexLift.forward
#print axioms ATL.Complexity.NextOperand.trans
#print axioms ATL.Complexity.NextOperand.bit
#print axioms ATL.Complexity.NextOperand.load
#print axioms ATL.Complexity.NextOperand.combine
#print axioms ATL.Complexity.FoldSimulation.single
#print axioms ATL.Complexity.FoldLift.path
#print axioms ATL.Complexity.FoldLift.row
#print axioms ATL.Complexity.NextPass.start
#print axioms ATL.Complexity.NextPass.stable
#print axioms ATL.Complexity.NextPass.test
#print axioms ATL.Complexity.NextPass.check
#print axioms ATL.Complexity.NextPass.store
#print axioms ATL.Complexity.NextRow.size
#print axioms ATL.Complexity.NextRow.keep
#print axioms ATL.Complexity.NextRow.run
#print axioms ATL.Complexity.NextSweep.sweep
#print axioms ATL.Complexity.NextPassBound.run
#print axioms ATL.Complexity.NextPassBound.sources_order
#print axioms ATL.Complexity.NextVectors.read
#print axioms ATL.Complexity.NextVectors.output
#print axioms ATL.Complexity.NextVectors.both
#print axioms ATL.Complexity.NextCall.one
#print axioms ATL.Complexity.NextCall.earlier
#print axioms ATL.Complexity.NextCall.pass
#print axioms ATL.Complexity.NextCall.entry
#print axioms ATL.Complexity.NextCall.leave
#print axioms ATL.Complexity.NextExecution.path
#print axioms ATL.Complexity.NextExecution.complete
#print axioms ATL.Complexity.NextResult.exactBits
#print axioms ATL.Complexity.NextResult.exactStack
#print axioms ATL.Complexity.NextResult.reference
#print axioms ATL.Complexity.NextInterface.ready
#print axioms ATL.Complexity.NextInterface.cost
#print axioms ATL.Complexity.NextInterface.call
#print axioms ATL.Complexity.NextDispatch.dispatch
#print axioms ATL.Complexity.PathEmbedding.liftPath
#print axioms ATL.Complexity.NextScheduler.emit
#print axioms ATL.Complexity.NextScheduler.cpu
#print axioms ATL.Complexity.NextTransfer.transfer
#print axioms ATL.Complexity.NextExpansion.single
#print axioms ATL.Complexity.NextExpansion.path
#print axioms ATL.Complexity.NextRoot.path
#print axioms ATL.Complexity.NextRoot.agree
#print axioms ATL.Complexity.NextRoot.semantic
#print axioms ATL.Complexity.RootCopy.single
#print axioms ATL.Complexity.RootCopy.start
#print axioms ATL.Complexity.RootProjection.loop
#print axioms ATL.Complexity.RootProjection.path
#print axioms ATL.Complexity.NextDriver.setup
#print axioms ATL.Complexity.NextDriver.schedule
#print axioms ATL.Complexity.NextDriver.projection
#print axioms ATL.Complexity.NextDriverPath.path
#print axioms ATL.Complexity.NextAnswer.first
#print axioms ATL.Complexity.NextAnswer.agree
#print axioms ATL.Complexity.NextAnswer.semantic

#print axioms ATL.Complexity.IndexReturn.early
#print axioms ATL.Complexity.IndexReturn.short
#print axioms ATL.Complexity.IndexReturn.path
#print axioms ATL.Complexity.DualPass.embed
#print axioms ATL.Complexity.DualPass.direction
#print axioms ATL.Complexity.DualLayout.path
#print axioms ATL.Complexity.DualLayout.correct
#print axioms ATL.Complexity.WorkCode.restore
#print axioms ATL.Complexity.WorkSeed.init
#print axioms ATL.Complexity.WorkSeed.send
#print axioms ATL.Complexity.WorkSeed.mark
#print axioms ATL.Complexity.WorkChoice.take
#print axioms ATL.Complexity.WorkChoice.criterion
#print axioms ATL.Complexity.WorkTarget.dispatch
#print axioms ATL.Complexity.WorkTarget.original
#print axioms ATL.Complexity.WorkDecision.decideRow
#print axioms ATL.Complexity.WorkDecision.fresh
#print axioms ATL.Complexity.WorkPop.pop
#print axioms ATL.Complexity.WorkSimulation.single
#print axioms ATL.Complexity.WorkSimulation.path
#print axioms ATL.Complexity.WorkCanonical.step
#print axioms ATL.Complexity.WorkCanonical.final
#print axioms ATL.Complexity.WorkFinish.path
#print axioms ATL.Complexity.WorkFinish.complete
#print axioms ATL.Complexity.TemporalPorts.one
#print axioms ATL.Complexity.TemporalPorts.child
#print axioms ATL.Complexity.TemporalPorts.entry
#print axioms ATL.Complexity.TemporalCopy.flipStep
#print axioms ATL.Complexity.TemporalCopy.single
#print axioms ATL.Complexity.TemporalCopy.loop
#print axioms ATL.Complexity.TemporalStore.path
#print axioms ATL.Complexity.TemporalCPU.entry
#print axioms ATL.Complexity.TemporalCPU.index
#print axioms ATL.Complexity.TemporalCPU.counter
#print axioms ATL.Complexity.TemporalCPU.copy
#print axioms ATL.Complexity.TemporalPath.path
#print axioms ATL.Complexity.TemporalReference.agree
#print axioms ATL.Complexity.TemporalReference.call
#print axioms ATL.Complexity.TemporalInterface.valid
#print axioms ATL.Complexity.TemporalInterface.canonical
#print axioms ATL.Complexity.TemporalDispatch.dispatch
#print axioms ATL.Complexity.StrategicJob.fits
#print axioms ATL.Complexity.BooleanCode.earlier
#print axioms ATL.Complexity.BooleanEntry.address
#print axioms ATL.Complexity.BooleanEntry.path
#print axioms ATL.Complexity.BooleanPoint.cell
#print axioms ATL.Complexity.BooleanPoint.point
#print axioms ATL.Complexity.BooleanRow.stable
#print axioms ATL.Complexity.BooleanRow.single
#print axioms ATL.Complexity.BooleanRow.loop
#print axioms ATL.Complexity.BooleanReturn.path
#print axioms ATL.Complexity.BooleanDispatch.call
#print axioms ATL.Complexity.StrategicScheduler.emit
#print axioms ATL.Complexity.StrategicScheduler.call
#print axioms ATL.Complexity.StrategicScheduler.point
#print axioms ATL.Complexity.StrategicTransfer.job
#print axioms ATL.Complexity.StrategicTransfer.transfer
#print axioms ATL.Complexity.StrategicExpansion.single
#print axioms ATL.Complexity.StrategicExpansion.path
#print axioms ATL.Complexity.StrategicRoot.path
#print axioms ATL.Complexity.EvalPipeline.setup
#print axioms ATL.Complexity.EvalPipeline.schedule
#print axioms ATL.Complexity.EvalPipeline.projection
#print axioms ATL.Complexity.StrategicPath.path
#print axioms ATL.Complexity.StrategicAnswer.first
#print axioms ATL.Complexity.StrategicAnswer.agree
#print axioms ATL.Complexity.StrategicAnswer.semantic

#print axioms ATL.Complexity.WalkCode.frame
#print axioms ATL.Complexity.WalkLeaf.fetch
#print axioms ATL.Complexity.WalkLeaf.leaf
#print axioms ATL.Complexity.WalkLeaf.slots
#print axioms ATL.Complexity.WalkReturn.enter
#print axioms ATL.Complexity.WalkReturn.ascend
#print axioms ATL.Complexity.WalkBranch.child
#print axioms ATL.Complexity.WalkTrace.loop
#print axioms ATL.Complexity.WalkTrace.single
#print axioms ATL.Complexity.WalkTrace.path
#print axioms ATL.Complexity.WidthCode.single
#print axioms ATL.Complexity.WidthCode.path
#print axioms ATL.Complexity.GuardCode.path
#print axioms ATL.Complexity.RowExit.path
#print axioms ATL.Complexity.RowCalls.read
#print axioms ATL.Complexity.RowCalls.width
#print axioms ATL.Complexity.RowCalls.walk
#print axioms ATL.Complexity.RowCalls.exit
#print axioms ATL.Complexity.RowPrograms.width
#print axioms ATL.Complexity.RowPrograms.walk
#print axioms ATL.Complexity.RowStep.path
#print axioms ATL.Complexity.RowTrace.rows
#print axioms ATL.Complexity.RowTrace.path
#print axioms ATL.Complexity.IndexedScheduler.emit
#print axioms ATL.Complexity.IndexedScheduler.call
#print axioms ATL.Complexity.IndexedScheduler.point
#print axioms ATL.Complexity.IndexedTransfer.transfer
#print axioms ATL.Complexity.IndexedExpansion.single
#print axioms ATL.Complexity.IndexedExpansion.path
#print axioms ATL.Complexity.IndexedRoot.path
#print axioms ATL.Complexity.IndexedPath.path
#print axioms ATL.Complexity.IndexedAnswer.first
#print axioms ATL.Complexity.IndexedAnswer.agree
#print axioms ATL.Complexity.IndexedAnswer.semantic
#print axioms ATL.Complexity.WalkTraffic.one
#print axioms ATL.Complexity.WalkTraffic.totals
#print axioms ATL.Complexity.RowTraffic.exactTransfers
#print axioms ATL.Complexity.IndexedBounds.upper
#print axioms ATL.Complexity.IndexedBounds.interval
#print axioms ATL.Complexity.IndexedBounds.fixed

#print axioms ATL.Complexity.MenuBanks.push
#print axioms ATL.Complexity.MenuBanks.live
#print axioms ATL.Complexity.MenuBanks.outside
#print axioms ATL.Complexity.MenuCode.empty
#print axioms ATL.Complexity.MenuStep.digit
#print axioms ATL.Complexity.MenuStep.exit
#print axioms ATL.Complexity.MenuRow.digits
#print axioms ATL.Complexity.MenuRow.path
#print axioms ATL.Complexity.MenuRow.bounds
#print axioms ATL.Complexity.MenuController.call
#print axioms ATL.Complexity.MenuController.empty
#print axioms ATL.Complexity.MenuController.publish
#print axioms ATL.Complexity.MenuTrace.single
#print axioms ATL.Complexity.MenuTrace.rows
#print axioms ATL.Complexity.MenuTrace.bounds
#print axioms ATL.Complexity.MenuSetup.bounds
#print axioms ATL.Complexity.MenuSetup.path
#print axioms ATL.Complexity.MenuSetup.correct
#print axioms ATL.Complexity.MenuSetup.row
#print axioms ATL.Complexity.MenuSetup.outside
#print axioms ATL.Complexity.MenuPorts.ready
#print axioms ATL.Complexity.MenuPorts.live
#print axioms ATL.Complexity.MenuPorts.arguments
#print axioms ATL.Complexity.MenuPorts.agree
#print axioms ATL.Complexity.MenuReader.same
#print axioms ATL.Complexity.MenuSchedule.dispatch_eq
#print axioms ATL.Complexity.MenuSchedule.same
#print axioms ATL.Complexity.MenuPipeline.setup
#print axioms ATL.Complexity.MenuPipeline.schedule
#print axioms ATL.Complexity.MenuPipeline.projection
#print axioms ATL.Complexity.MenuComparison.coupled
#print axioms ATL.Complexity.MenuVolume.sum
#print axioms ATL.Complexity.MenuVolume.exactTime
#print axioms ATL.Complexity.MenuVolume.capacity
#print axioms ATL.Complexity.MenuVolume.bound
#print axioms ATL.Complexity.MenuClock.of_path
#print axioms ATL.Complexity.MenuClock.difference
#print axioms ATL.Complexity.MenuClock.interval
#print axioms ATL.Complexity.MenuClock.upper
#print axioms ATL.Complexity.MenuAnswer.agree
#print axioms ATL.Complexity.MenuAnswer.semantic
#print axioms ATL.Complexity.MenuAnswer.fixed
#print axioms ATL.Complexity.MenuForced.one
#print axioms ATL.Complexity.MenuForced.length
#print axioms ATL.Complexity.MenuForced.profiles
#print axioms ATL.Complexity.MenuForced.noActive
#print axioms ATL.Complexity.MenuSeparation.early
#print axioms ATL.Complexity.MenuSeparation.timeout
#print axioms ATL.Complexity.MenuSeparation.exceeds
#print axioms ATL.Complexity.MenuSize.menu
#print axioms ATL.Complexity.MenuSize.row
#print axioms ATL.Complexity.MenuSize.dense
#print axioms ATL.Complexity.MenuSize.combined
#print axioms ATL.Complexity.MenuSize.clock
#print axioms ATL.Complexity.MenuSize.semantic
#print axioms ATL.Complexity.MenuCache.built
#print axioms ATL.Complexity.MenuCache.reusable
#print axioms ATL.Complexity.MenuQuery.path
#print axioms ATL.Complexity.MenuQuery.upper
#print axioms ATL.Complexity.MenuReuse.agree
#print axioms ATL.Complexity.MenuReuse.semantic
#print axioms ATL.Complexity.MenuReuse.all
#print axioms ATL.Complexity.MenuMeter.measure
#print axioms ATL.Complexity.MenuMeter.setup
#print axioms ATL.Complexity.MenuMeter.query
#print axioms ATL.Complexity.MenuBatch.calls
#print axioms ATL.Complexity.MenuBatch.shared
#print axioms ATL.Complexity.MenuTraffic.step
#print axioms ATL.Complexity.MenuTraffic.totals
#print axioms ATL.Complexity.MenuTraffic.exactTransfers

#print axioms ATL.Complexity.PrefixImage.address
#print axioms ATL.Complexity.PrefixImage.order
#print axioms ATL.Complexity.PrefixImage.matches_code
#print axioms ATL.Complexity.PrefixImage.bind
#print axioms ATL.Complexity.MaskWords.path
#print axioms ATL.Complexity.MaskWords.full
#print axioms ATL.Complexity.MaskWords.correct
#print axioms ATL.Complexity.PrefixStore.limits
#print axioms ATL.Complexity.PrefixStore.path
#print axioms ATL.Complexity.PrefixStore.size
#print axioms ATL.Complexity.PrefixAppend.unchanged
#print axioms ATL.Complexity.PrefixAppend.tail
#print axioms ATL.Complexity.PrefixAppend.current
#print axioms ATL.Complexity.PrefixAppend.length
#print axioms ATL.Complexity.PrefixAppend.outside
#print axioms ATL.Complexity.PrefixAppend.live
#print axioms ATL.Complexity.PrefixBuilder.store
#print axioms ATL.Complexity.PrefixBuilder.copy
#print axioms ATL.Complexity.PrefixBuildTrace.single
#print axioms ATL.Complexity.PrefixBuildTrace.path
#print axioms ATL.Complexity.PrefixCompile.upper
#print axioms ATL.Complexity.PrefixCompile.complete
#print axioms ATL.Complexity.PrefixCompile.loaded
#print axioms ATL.Complexity.PrefixUntil.order
#print axioms ATL.Complexity.PrefixUntil.operands
#print axioms ATL.Complexity.PrefixFetch.terminal
#print axioms ATL.Complexity.PrefixFetch.live
#print axioms ATL.Complexity.FetchControl.decoded
#print axioms ATL.Complexity.FetchMachine.call
#print axioms ATL.Complexity.FetchStep.legal
#print axioms ATL.Complexity.FetchStep.fetch
#print axioms ATL.Complexity.FetchTrace.dispatch
#print axioms ATL.Complexity.FetchTrace.step
#print axioms ATL.Complexity.FetchTrace.path
#print axioms ATL.Complexity.FetchDriver.setup
#print axioms ATL.Complexity.FetchDriver.schedule
#print axioms ATL.Complexity.FetchDriver.projection
#print axioms ATL.Complexity.FetchQuery.coupled
#print axioms ATL.Complexity.FetchAnswer.upper
#print axioms ATL.Complexity.FetchAnswer.extra
#print axioms ATL.Complexity.FetchAnswer.agree
#print axioms ATL.Complexity.FetchAnswer.semantic
#print axioms ATL.Complexity.FetchDense.path
#print axioms ATL.Complexity.FetchDense.upper
#print axioms ATL.Complexity.FetchDense.semantic
#print axioms ATL.Complexity.TreeStream.expose
#print axioms ATL.Complexity.TreeStream.depth
#print axioms ATL.Complexity.TreeStream.single
#print axioms ATL.Complexity.TreeStream.nextDepth
#print axioms ATL.Complexity.TreeBuilder.tick_eq
#print axioms ATL.Complexity.TreeBuilder.legal_eq
#print axioms ATL.Complexity.TreeBuilder.halt_eq
#print axioms ATL.Complexity.TreeCompile.lift
#print axioms ATL.Complexity.TreeCompile.path
#print axioms ATL.Complexity.TreeCompile.ready
#print axioms ATL.Complexity.TreeCompile.enough
#print axioms ATL.Complexity.TreeCost.bits
#print axioms ATL.Complexity.TreeCost.payload
#print axioms ATL.Complexity.TreeCost.upper
#print axioms ATL.Complexity.TreeDriver.compiler
#print axioms ATL.Complexity.TreeDriver.evaluation
#print axioms ATL.Complexity.TreePath.suffix
#print axioms ATL.Complexity.TreePath.path
#print axioms ATL.Complexity.TreeAnswer.agree
#print axioms ATL.Complexity.TreeAnswer.semantic
#print axioms ATL.Complexity.TreeAnswer.denseAnswer
#print axioms ATL.Complexity.TreeAnswer.all
#print axioms ATL.Complexity.TreeSeparation.timeout
#print axioms ATL.Complexity.TreeSeparation.noneInChain
#print axioms ATL.Complexity.TreeSeparation.exceeds
#print axioms ATL.Complexity.MaskTraffic.step
#print axioms ATL.Complexity.MaskTraffic.totals
#print axioms ATL.Complexity.MaskTraffic.exactTransfers
#print axioms ATL.Complexity.TreeMeasured.difference
#print axioms ATL.Complexity.TreeMeasured.sizeClock

#print axioms ATL.Complexity.LabelBank.range
#print axioms ATL.Complexity.LabelBank.inverse
#print axioms ATL.Complexity.LabelBank.injective
#print axioms ATL.Complexity.LabelBank.viewed
#print axioms ATL.Complexity.LabelBank.outside
#print axioms ATL.Complexity.LabelStep.point
#print axioms ATL.Complexity.LabelLoop.lift
#print axioms ATL.Complexity.LabelLoop.iterate
#print axioms ATL.Complexity.LabelReturn.detail
#print axioms ATL.Complexity.LabelReturn.path
#print axioms ATL.Complexity.LabelCall.call
#print axioms ATL.Complexity.LabelSchedule.cap
#print axioms ATL.Complexity.LabelSchedule.call
#print axioms ATL.Complexity.LabelPhase.dispatch
#print axioms ATL.Complexity.LabelPhase.mono
#print axioms ATL.Complexity.LabelPhase.ordered
#print axioms ATL.Complexity.LabelPhase.body
#print axioms ATL.Complexity.LabelFetch.call
#print axioms ATL.Complexity.LabelFetch.decoded
#print axioms ATL.Complexity.LabelFetch.fetch
#print axioms ATL.Complexity.LabelFetch.exit
#print axioms ATL.Complexity.LabelAtom.prior
#print axioms ATL.Complexity.LabelAtom.current
#print axioms ATL.Complexity.LabelBody.same
#print axioms ATL.Complexity.LabelBody.tail
#print axioms ATL.Complexity.LabelExpansion.single
#print axioms ATL.Complexity.LabelCount.split
#print axioms ATL.Complexity.LabelCount.total
#print axioms ATL.Complexity.LabelCount.path
#print axioms ATL.Complexity.LabelDriver.setup
#print axioms ATL.Complexity.LabelDriver.schedule
#print axioms ATL.Complexity.LabelDriver.projection
#print axioms ATL.Complexity.LabelRoot.paired
#print axioms ATL.Complexity.LabelQuery.paired
#print axioms ATL.Complexity.LabelQuery.difference
#print axioms ATL.Complexity.LabelTree.compiler
#print axioms ATL.Complexity.LabelTree.evaluation
#print axioms ATL.Complexity.LabelSuffix.paths
#print axioms ATL.Complexity.LabelTime.paired
#print axioms ATL.Complexity.LabelTime.difference
#print axioms ATL.Complexity.LabelAnswer.agree
#print axioms ATL.Complexity.LabelAnswer.semantic
#print axioms ATL.Complexity.LabelAnswer.denseAnswer
#print axioms ATL.Complexity.LabelAnswer.all
#print axioms ATL.Complexity.LabelTraffic.step
#print axioms ATL.Complexity.LabelTraffic.total
#print axioms ATL.Complexity.LabelTraffic.loads
#print axioms ATL.Complexity.LabelPackRow.update
#print axioms ATL.Complexity.LabelPackRow.loop
#print axioms ATL.Complexity.LabelPack.call
#print axioms ATL.Complexity.LabelPack.single
#print axioms ATL.Complexity.LabelConvert.rows
#print axioms ATL.Complexity.LabelConvert.path
#print axioms ATL.Complexity.LabelConvert.exactTime
#print axioms ATL.Complexity.LabelConvert.result
#print axioms ATL.Complexity.LabelConvert.correct
#print axioms ATL.Complexity.LabelBoot.conversion
#print axioms ATL.Complexity.LabelBoot.evaluation
#print axioms ATL.Complexity.LabelBootPath.paired
#print axioms ATL.Complexity.LabelBootPath.difference
#print axioms ATL.Complexity.LabelBootAnswer.semantic
#print axioms ATL.Complexity.LabelBootAnswer.denseAnswer

#print axioms ATL.Complexity.TreeFrontier.opening
#print axioms ATL.Complexity.TreeFrontier.step
#print axioms ATL.Complexity.TreeFrontier.many
#print axioms ATL.Complexity.TreeFrontier.bound
#print axioms ATL.Complexity.TreeFrontierSharp.size
#print axioms ATL.Complexity.TreeFrontierSharp.descend
#print axioms ATL.Complexity.TreeFrontierSharp.sharp

#print axioms ATL.Complexity.ActiveRows.same
#print axioms ATL.Complexity.ActiveReplay.dispatchEq
#print axioms ATL.Complexity.ActiveReplay.step
#print axioms ATL.Complexity.ActiveMachine.projection
#print axioms ATL.Complexity.ActiveMachine.evaluation
#print axioms ATL.Complexity.ATLBound.region
#print axioms ATL.Complexity.ATLBound.certify
#print axioms ATL.Complexity.ATLBound.extend
#print axioms ATL.Complexity.ATLBound.answer
#print axioms ATL.Complexity.ActiveBound.solve
#print axioms ATL.Complexity.ActiveBound.linear
#print axioms ATL.Complexity.ActiveAnswer.correct
#print axioms ATL.Complexity.ActiveAnswer.available
#print axioms ATL.Complexity.DenseBound.solve
#print axioms ATL.Complexity.DenseBound.setup
#print axioms ATL.Complexity.DenseLinear.absorb
#print axioms ATL.Complexity.DenseLinear.linear
#print axioms ATL.Complexity.DenseLinear.uniform
#print axioms ATL.Complexity.DenseAlphabet.early
#print axioms ATL.Complexity.DenseAlphabet.size
#print axioms ATL.Complexity.DenseAlphabet.profiles
#print axioms ATL.Complexity.DenseAlphabet.exceeds
#print axioms ATL.Complexity.ActiveSize.row
#print axioms ATL.Complexity.ActiveSize.count
#print axioms ATL.Complexity.ActiveSize.capacity
#print axioms ATL.Complexity.ActiveInput.overlay
#print axioms ATL.Complexity.ActiveInput.cache
#print axioms ATL.Complexity.ActiveInput.size
#print axioms ATL.Complexity.ActiveInput.existsInput
#print axioms ATL.Complexity.IndexedMeter.upper
#print axioms ATL.Complexity.IndexedMeter.sandwich
#print axioms ATL.Complexity.IndexedMeter.unit
#print axioms ATL.Complexity.IndexedMeter.charged
#print axioms ATL.Complexity.IndexedTime.measure
#print axioms ATL.Complexity.IndexedTime.product
#print axioms ATL.Complexity.IndexedTime.result
#print axioms ATL.Complexity.ModelChecking.linear
#print axioms ATL.Complexity.ModelChecking.satisfies
#print axioms ATL.Complexity.ModelChecking.executable
#print axioms ATL.Complexity.ModelCheckingDense.linear
#print axioms ATL.Complexity.ModelCheckingDense.uniform
#print axioms ATL.Complexity.ModelCheckingDense.satisfies
#print axioms ATL.Complexity.FinitePorts.exactValue
#print axioms ATL.Complexity.FinitePorts.agrees
#print axioms ATL.Complexity.FinitePorts.frame
#print axioms ATL.Complexity.FinitePorts.project
#print axioms ATL.Complexity.FinitePorts.store
#print axioms ATL.Complexity.FinitePorts.load
#print axioms ATL.Complexity.FiniteInstruction.single
#print axioms ATL.Complexity.FiniteInstruction.trace
#print axioms ATL.Complexity.FiniteInstruction.bounded
#print axioms ATL.Complexity.IndexedWidth.square
#print axioms ATL.Complexity.IndexedWidth.fits
#print axioms ATL.Complexity.IndexedWidth.indexed
#print axioms ATL.Complexity.FormulaLength.payload
#print axioms ATL.Complexity.FormulaLength.padded
#print axioms ATL.Complexity.FormulaLength.linear
#print axioms ATL.Complexity.AHK52.modelChecking_linear
#print axioms ATL.Complexity.AHK52.dense
#print axioms ATL.Complexity.AHK52.classification
#print axioms ATL.Complexity.SATInput.parse_iff
#print axioms ATL.Complexity.SATInput.rejected
#print axioms ATL.Complexity.SATInput.transfer
#print axioms ATL.Complexity.SATInput.slots_le
#print axioms ATL.Complexity.SATInput.payload
#print axioms ATL.Complexity.SATInput.size
#print axioms ATL.Complexity.SATMatching.requests_le
#print axioms ATL.Complexity.SATMatching.profiles
#print axioms ATL.Complexity.SATMatching.round_le
#print axioms ATL.Complexity.SATMatching.cost_le
#print axioms ATL.Complexity.SATMatching.encoded
#print axioms ATL.Complexity.SATMatching.requests_nodup
#print axioms ATL.Complexity.SATMatching.requested_iff
#print axioms ATL.Complexity.SATMatching.cache_keys
#print axioms ATL.Complexity.SATMatching.consult_spec
#print axioms ATL.Complexity.SATMatching.sweep_eq
#print axioms ATL.Complexity.SATMatching.stationary
#print axioms ATL.Complexity.SATMatching.deletion
#print axioms ATL.Complexity.SATMatching.execute_eq
#print axioms ATL.Complexity.SATMatching.from_types
#print axioms ATL.Complexity.SATMatching.run_cost
#print axioms ATL.Complexity.SATMatching.run_spec
#print axioms ATL.Complexity.SATHeaders.read_iff
#print axioms ATL.Complexity.SATHeaders.word
#print axioms ATL.Complexity.SATHeaders.reject
#print axioms ATL.Complexity.SATHeaders.advance
#print axioms ATL.Complexity.SATPrefix.cells
#print axioms ATL.Complexity.SATPrefix.window
#print axioms ATL.Complexity.SATPrefix.write
#print axioms ATL.Complexity.SATValidation.agrees
#print axioms ATL.Complexity.SATValidation.tree
#print axioms ATL.Complexity.SATValidation.run
#print axioms ATL.Complexity.SATValidation.budget_le
#print axioms ATL.Complexity.SATValidation.validates
#print axioms ATL.Complexity.SATValidation.compose
#print axioms ATL.Complexity.SATValidation.transfer
#print axioms ATL.Complexity.SATIndex.reset
#print axioms ATL.Complexity.SATIndex.split
#print axioms ATL.Complexity.SATIndex.time
#print axioms ATL.Complexity.SATIndex.index
#print axioms ATL.Complexity.SATMarks.marked_iff
#print axioms ATL.Complexity.SATMarks.contents
#print axioms ATL.Complexity.SATMarks.unchanged
#print axioms ATL.Complexity.SATMarks.loaded
#print axioms ATL.Complexity.SATMarks.size
#print axioms ATL.Complexity.SATMarks.pending
#print axioms ATL.Complexity.SATMarks.traverse
#print axioms ATL.Complexity.SATPrepare.run
#print axioms ATL.Complexity.SATPrepare.complete
#print axioms ATL.Complexity.SATPrepare.compose
#print axioms ATL.TypeElimination.closure_preorder
#print axioms ATL.Complexity.SATIntervals.occurrences
#print axioms ATL.Complexity.SATIntervals.preorder_at
#print axioms ATL.Complexity.SATIntervals.payload_inj
#print axioms ATL.Complexity.SATIntervals.exact_slice
#print axioms ATL.Complexity.SATIntervals.marked
#print axioms ATL.Complexity.SATIntervals.compare
#print axioms ATL.Complexity.SATClosure.emit_eq
#print axioms ATL.Complexity.SATClosure.slices
#print axioms ATL.Complexity.SATClosure.generate_eq
#print axioms ATL.Complexity.SATClosure.deduplicate
#print axioms ATL.Complexity.SATClosure.closure_eq
#print axioms ATL.Complexity.SATReadback.marks
#print axioms ATL.Complexity.SATReadback.original
#print axioms ATL.Complexity.SATReadback.entries_eq
#print axioms ATL.Complexity.SATReadback.prepared
#print axioms ATL.Complexity.SATReadback.volume
#print axioms ATL.Complexity.SATPending.peelOp
#print axioms ATL.Complexity.SATPending.count
#print axioms ATL.Complexity.SATPending.first_zero
#print axioms ATL.Complexity.SATBoundary.after
#print axioms ATL.Complexity.SATBoundary.endpoint
#print axioms ATL.Complexity.SATScan.loop
#print axioms ATL.Complexity.SATScan.subtree
#print axioms ATL.Complexity.SATEnd.call
#print axioms ATL.Complexity.SATEnd.prepared
#print axioms ATL.Complexity.SATPins.roundtrip
#print axioms ATL.Complexity.SATPins.flag
#print axioms ATL.Complexity.SATPins.data
#print axioms ATL.Complexity.SATPins.change
#print axioms ATL.Complexity.SATSeek.find
#print axioms ATL.Complexity.SATPair.test
#print axioms ATL.Complexity.SATPair.cell
#print axioms ATL.Complexity.SATPair.compare
#print axioms ATL.Complexity.SATPair.shift
#print axioms ATL.Complexity.SATPair.finish
#print axioms ATL.Complexity.SATPair.step
#print axioms ATL.Complexity.SATEqual.cons
#print axioms ATL.Complexity.SATEqual.head
#print axioms ATL.Complexity.SATEqual.loop
#print axioms ATL.Complexity.SATClear.remove
#print axioms ATL.Complexity.SATClear.clear
#print axioms ATL.Complexity.SATClear.compare
#print axioms ATL.Complexity.SATLocate.bounds
#print axioms ATL.Complexity.SATLocate.one
#print axioms ATL.Complexity.SATLocate.both
#print axioms ATL.Complexity.SATCompare.time
#print axioms ATL.Complexity.SATCompare.call
#print axioms ATL.Complexity.SATCompare.prepared
#print axioms ATL.Complexity.SATTracks.switch
#print axioms ATL.Complexity.SATTracks.working
#print axioms ATL.Complexity.SATTracks.keeping
#print axioms ATL.Complexity.SATTrial.put
#print axioms ATL.Complexity.SATTrial.select
#print axioms ATL.Complexity.SATTrial.trial
#print axioms ATL.Complexity.SATEarlier.inspect
#print axioms ATL.Complexity.SATEarlier.previous
#print axioms ATL.Complexity.SATEarlier.search
#print axioms ATL.Complexity.SATFresh.pending
#print axioms ATL.Complexity.SATFresh.first_iff
#print axioms ATL.Complexity.SATFresh.returnTo
#print axioms ATL.Complexity.SATFresh.call
#print axioms ATL.Complexity.SATFlags.write
#print axioms ATL.Complexity.SATFlags.node
#print axioms ATL.Complexity.SATFlags.move
#print axioms ATL.Complexity.SATFlags.sweep
#print axioms ATL.Complexity.SATPhysical.twice
#print axioms ATL.Complexity.SATPhysical.initialTape
#print axioms ATL.Complexity.SATPhysical.tick
#print axioms ATL.Complexity.SATPhysical.path
#print axioms ATL.Complexity.SATPhysical.call
#print axioms ATL.Complexity.SATDistinct.prepareCall
#print axioms ATL.Complexity.SATDistinct.run
#print axioms ATL.Complexity.SATDistinct.flags
#print axioms ATL.Complexity.SATDistinct.complete
#print axioms ATL.Complexity.SATRepresentatives.earliest
#print axioms ATL.Complexity.SATRepresentatives.expand_once
#print axioms ATL.Complexity.SATRepresentatives.restore
#print axioms ATL.Complexity.SATRepresentatives.keys
#print axioms ATL.Complexity.SATRepresentatives.recover_eq
#print axioms ATL.Complexity.SATClassify.earlier_bound
#print axioms ATL.Complexity.SATClassify.node_bound
#print axioms ATL.Complexity.SATClassify.bound
#print axioms ATL.Complexity.SATClassify.complete
#print axioms ATL.Complexity.SATClassify.compose
#print axioms ATL.Complexity.SATVirtual.emit
#print axioms ATL.Complexity.SATVirtual.ordered
#print axioms ATL.Complexity.SATVirtual.closure
#print axioms ATL.Complexity.SATVirtual.member
#print axioms ATL.Complexity.SATVirtual.count
#print axioms ATL.Complexity.SATRetain.mapped
#print axioms ATL.Complexity.SATRetain.stable
#print axioms ATL.Complexity.SATRetain.first
#print axioms ATL.Complexity.SATRetain.ordered
#print axioms ATL.Complexity.SATRetain.unique
#print axioms ATL.Complexity.SATRetain.size
#print axioms ATL.Complexity.SATSite.atMark
#print axioms ATL.Complexity.SATSite.At.word
#print axioms ATL.Complexity.SATSite.At.bounds
#print axioms ATL.Complexity.SATSite.child
#print axioms ATL.Complexity.SATSite.negChild
#print axioms ATL.Complexity.SATSite.nextChild
#print axioms ATL.Complexity.SATSite.temporal
#print axioms ATL.Complexity.SATRoute.walk
#print axioms ATL.Complexity.SATRoute.onData_call
#print axioms ATL.Complexity.SATRoute.start
#print axioms ATL.Complexity.SATRoute.Hits.child
#print axioms ATL.Complexity.SATRoute.Hits.endpoint
#print axioms ATL.Complexity.SATWindow.place
#print axioms ATL.Complexity.SATWindow.compare
#print axioms ATL.Complexity.SATWindow.bodies
#print axioms ATL.Complexity.SATLiteral.read
#print axioms ATL.Complexity.SATLiteral.check
#print axioms ATL.Complexity.SATLiteral.shift
#print axioms ATL.Complexity.SATLiteral.tag
#print axioms ATL.Complexity.SATMask.part
#print axioms ATL.Complexity.SATMask.wide
#print axioms ATL.Complexity.SATMask.compare
#print axioms ATL.Complexity.SATMask.split
#print axioms ATL.Complexity.SATGuard.raise
#print axioms ATL.Complexity.SATGuard.both
#print axioms ATL.Complexity.SATGuard.reject
#print axioms ATL.Complexity.SATGuard.miss
#print axioms ATL.Complexity.SATGuard.neg
#print axioms ATL.Complexity.SATGuard.next
#print axioms ATL.Complexity.SATDispatch.same
#print axioms ATL.Complexity.SATDispatch.negative
#print axioms ATL.Complexity.SATDispatch.continuation
#print axioms ATL.Complexity.SATDispatch.nested
#print axioms ATL.Complexity.SATDispatch.dispatch
#print axioms ATL.Complexity.SATEntryTest.clock
#print axioms ATL.Complexity.SATEntryTest.clean
#print axioms ATL.Complexity.SATEntryTest.site
#print axioms ATL.Complexity.SATEntryTest.call
#print axioms ATL.Complexity.SATVariant.flip
#print axioms ATL.Complexity.SATVariant.prefixTest
#print axioms ATL.Complexity.SATVariant.legal
#print axioms ATL.Complexity.SATGroupTest.one
#print axioms ATL.Complexity.SATGroupTest.inspect
#print axioms ATL.Complexity.SATGroupTest.different_iff
#print axioms ATL.Complexity.SATVisit.compare
#print axioms ATL.Complexity.SATVisit.flag
#print axioms ATL.Complexity.SATVisit.test
#print axioms ATL.Complexity.SATVisit.inspect
#print axioms ATL.Complexity.SATPrior.previous
#print axioms ATL.Complexity.SATPrior.search
#print axioms ATL.Complexity.SATPrior.close
#print axioms ATL.Complexity.SATPrior.call
#print axioms ATL.Complexity.SATStable.addresses_eq
#print axioms ATL.Complexity.SATStable.member_iff
#print axioms ATL.Complexity.SATStable.fresh_iff
#print axioms ATL.Complexity.SATStable.order
#print axioms ATL.Complexity.SATStable.filter_eq
#print axioms ATL.Complexity.SATStable.retained
#print axioms ATL.Complexity.SATKeep.flag
#print axioms ATL.Complexity.SATKeep.check
#print axioms ATL.Complexity.SATKeep.call
#print axioms ATL.Complexity.SATStamp.write
#print axioms ATL.Complexity.SATStamp.single
#print axioms ATL.Complexity.SATStamp.four
#print axioms ATL.Complexity.SATStamp.read
#print axioms ATL.Complexity.SATMarkSweep.travel
#print axioms ATL.Complexity.SATMarkSweep.move
#print axioms ATL.Complexity.SATMarkSweep.sweep
#print axioms ATL.Complexity.SATMarkSweep.call
#print axioms ATL.Complexity.SATLayout.classified
#print axioms ATL.Complexity.SATLayout.twice
#print axioms ATL.Complexity.SATLayout.initialTape
#print axioms ATL.Complexity.SATLayout.tick
#print axioms ATL.Complexity.SATLayout.path
#print axioms ATL.Complexity.SATLayout.call
#print axioms ATL.Complexity.SATReadRows.written
#print axioms ATL.Complexity.SATReadRows.bit
#print axioms ATL.Complexity.SATReadRows.local_order
#print axioms ATL.Complexity.SATReadRows.at_index
#print axioms ATL.Complexity.SATReadRows.collect
#print axioms ATL.Complexity.SATReadRows.ordered
#print axioms ATL.Complexity.SATReadRows.closure
#print axioms ATL.Complexity.SATCompileRows.visit_bound
#print axioms ATL.Complexity.SATCompileRows.row_bound
#print axioms ATL.Complexity.SATCompileRows.bound
#print axioms ATL.Complexity.SATCompileRows.run
#print axioms ATL.Complexity.SATCompileRows.complete
#print axioms ATL.Complexity.SATRowInterface.restore
#print axioms ATL.Complexity.SATRowInterface.expands
#print axioms ATL.Complexity.SATRowInterface.compose
#print axioms ATL.Complexity.SATChoices.width
#print axioms ATL.Complexity.SATChoices.count
#print axioms ATL.Complexity.SATChoices.unique
#print axioms ATL.Complexity.SATChoices.ordered
#print axioms ATL.Complexity.SATChoices.transfer
#print axioms ATL.Complexity.SATChoices.table
#print axioms ATL.Complexity.SATChoices.size
#print axioms ATL.Complexity.SATMaskCounter.sweep
#print axioms ATL.Complexity.SATMaskCounter.call
#print axioms ATL.Complexity.SATMaskTrace.append
#print axioms ATL.Complexity.SATMaskTrace.lift
#print axioms ATL.Complexity.SATMaskTrace.full
#print axioms ATL.Complexity.SATMaskTrace.first
#print axioms ATL.Complexity.SATMaskLoop.run
#print axioms ATL.Complexity.SATMaskLoop.enumerate
#print axioms ATL.Complexity.SATMaskLoop.cycle
#print axioms ATL.Complexity.SATObligation.arity
#print axioms ATL.Complexity.SATObligation.decoded
#print axioms ATL.Complexity.SATObligation.trailing
#print axioms ATL.Complexity.SATObligation.local_iff
#print axioms ATL.Complexity.SATRowScan.member
#print axioms ATL.Complexity.SATRowScan.result
#print axioms ATL.Complexity.SATRowScan.consistent
#print axioms ATL.Complexity.SATRowScan.per_rule
#print axioms ATL.Complexity.SATRowScan.per_row
#print axioms ATL.Complexity.SATCandidateTable.filtered
#print axioms ATL.Complexity.SATCandidateTable.subsets_map
#print axioms ATL.Complexity.SATCandidateTable.exact_rows
#print axioms ATL.Complexity.SATCandidateTable.narrow
#print axioms ATL.Complexity.SATCandidateTable.comparisons
#print axioms ATL.Complexity.SATCandidateTable.total
#print axioms ATL.Complexity.SATChunk.split
#print axioms ATL.Complexity.SATChunk.width
#print axioms ATL.Complexity.SATChunk.inverse
#print axioms ATL.Complexity.SATChunk.clear
#print axioms ATL.Complexity.SATCanvas.limit
#print axioms ATL.Complexity.SATCanvas.before
#print axioms ATL.Complexity.SATCanvas.overwrite
#print axioms ATL.Complexity.SATCanvas.clean
#print axioms ATL.Complexity.SATCanvas.recover
#print axioms ATL.Complexity.SATSpan.size_eq
#print axioms ATL.Complexity.SATSpan.contents
#print axioms ATL.Complexity.SATSpan.left
#print axioms ATL.Complexity.SATSpan.span
#print axioms ATL.Complexity.SATSpan.empty
#print axioms ATL.Complexity.SATSpan.capacity
#print axioms ATL.Complexity.SATSparseCarry.update
#print axioms ATL.Complexity.SATSparseCarry.sweep
#print axioms ATL.Complexity.SATTableCounter.initial
#print axioms ATL.Complexity.SATTableCounter.mask
#print axioms ATL.Complexity.SATTableCounter.call
#print axioms ATL.Complexity.SATTableLoop.run
#print axioms ATL.Complexity.SATTableLoop.enumerate
#print axioms ATL.Complexity.SATTableLoop.cycle
#print axioms ATL.Complexity.SATCounterLayout.twice
#print axioms ATL.Complexity.SATCounterLayout.initialTape
#print axioms ATL.Complexity.SATCounterLayout.tick
#print axioms ATL.Complexity.SATCounterLayout.path
#print axioms ATL.Complexity.SATCounterLayout.call
#print axioms ATL.Complexity.SATEnumerate.capacity
#print axioms ATL.Complexity.SATEnumerate.run
#print axioms ATL.Complexity.SATEnumerate.complete
#print axioms ATL.Complexity.SATMaskTypes.projection
#print axioms ATL.Complexity.SATMaskTypes.selected
#print axioms ATL.Complexity.SATMaskTypes.enumeration
#print axioms ATL.Complexity.SATMaskTypes.exact_types
#print axioms ATL.Complexity.SATMaskTypes.cost
#print axioms ATL.Complexity.SATPacked.split
#print axioms ATL.Complexity.SATPacked.local_eq
#print axioms ATL.Complexity.SATPacked.collect
#print axioms ATL.Complexity.SATPacked.chosen
#print axioms ATL.Complexity.SATPacked.legal
#print axioms ATL.Complexity.SATQueryTape.clean
#print axioms ATL.Complexity.SATQueryTape.call
#print axioms ATL.Complexity.SATQueryTape.read
#print axioms ATL.Complexity.SATQueryTape.test
#print axioms ATL.Complexity.SATQueryCell.compare
#print axioms ATL.Complexity.SATQueryCell.single
#print axioms ATL.Complexity.SATQueryLogic.Tests.raise
#print axioms ATL.Complexity.SATQueryLogic.Tests.seq
#print axioms ATL.Complexity.SATQueryLogic.Tests.combine
#print axioms ATL.Complexity.SATQueryLogic.constant
#print axioms ATL.Complexity.SATQueryLogic.Tests.invert
#print axioms ATL.Complexity.SATQueryGroup.spec
#print axioms ATL.Complexity.SATQueryGroup.inspect
#print axioms ATL.Complexity.SATQueryGroup.end_blank
#print axioms ATL.Complexity.SATQueryMotion.back
#print axioms ATL.Complexity.SATQueryMotion.reset
#print axioms ATL.Complexity.SATQueryMotion.advance
#print axioms ATL.Complexity.SATQueryMotion.done
#print axioms ATL.Complexity.SATQuerySweep.scan
#print axioms ATL.Complexity.SATQuerySweep.absent_iff
#print axioms ATL.Complexity.SATQuerySweep.call
#print axioms ATL.Complexity.SATMembership.bound
#print axioms ATL.Complexity.SATMembership.call
#print axioms ATL.Complexity.SATMembership.selected
#print axioms ATL.Complexity.SATMembership.complete
#print axioms ATL.Complexity.SATSibling.following
#print axioms ATL.Complexity.SATSibling.pair
#print axioms ATL.Complexity.SATLocalRead.query
#print axioms ATL.Complexity.SATLocalRead.header
#print axioms ATL.Complexity.SATLocalRead.child
#print axioms ATL.Complexity.SATLocalBranch.skip
#print axioms ATL.Complexity.SATLocalBranch.take
#print axioms ATL.Complexity.SATLocalBranch.branch
#print axioms ATL.Complexity.SATLocalCases.pair
#print axioms ATL.Complexity.SATLocalCases.temporal
#print axioms ATL.Complexity.SATLocalCases.run
#print axioms ATL.Complexity.SATLocalNode.decoded
#print axioms ATL.Complexity.SATLocalNode.call
#print axioms ATL.Complexity.SATLocalSweep.restore
#print axioms ATL.Complexity.SATLocalSweep.previous
#print axioms ATL.Complexity.SATLocalSweep.sweep
#print axioms ATL.Complexity.SATLocalSweep.call
#print axioms ATL.Complexity.SATLocalFilter.agree
#print axioms ATL.Complexity.SATLocalFilter.call
#print axioms ATL.Complexity.SATLocalFilter.bound
#print axioms ATL.Complexity.SATTypeBits.nil
#print axioms ATL.Complexity.SATTypeBits.get
#print axioms ATL.Complexity.SATTypeBits.endCell
#print axioms ATL.Complexity.SATTypeBits.snoc
#print axioms ATL.Complexity.SATTypeBits.before
#print axioms ATL.Complexity.SATTypeBits.write
#print axioms ATL.Complexity.SATTypeWriter.occupied
#print axioms ATL.Complexity.SATTypeWriter.outward
#print axioms ATL.Complexity.SATTypeWriter.append
#print axioms ATL.Complexity.SATTypeWriter.inward
#print axioms ATL.Complexity.SATTypeWriter.call
#print axioms ATL.Complexity.SATTypeLoop.node
#print axioms ATL.Complexity.SATTypeLoop.run
#print axioms ATL.Complexity.SATTypeLoop.enumerate
#print axioms ATL.Complexity.SATTypeRead.length
#print axioms ATL.Complexity.SATTypeRead.reads
#print axioms ATL.Complexity.SATTypeRead.filter_eq
#print axioms ATL.Complexity.SATTypeRead.exact_masks
#print axioms ATL.Complexity.SATTypeRead.exact_types
#print axioms ATL.Complexity.SATBuildTypes.bound
#print axioms ATL.Complexity.SATBuildTypes.run
#print axioms ATL.Complexity.SATBuildTypes.complete
#print axioms ATL.Complexity.SATBuildTypes.compose
#print axioms ATL.TypeElimination.rounds_survivors
#print axioms ATL.Complexity.SATScatter.length
#print axioms ATL.Complexity.SATScatter.compose
#print axioms ATL.Complexity.SATScatter.address
#print axioms ATL.Complexity.SATScatter.slot
#print axioms ATL.Complexity.SATScatter.no_revival
#print axioms ATL.Complexity.SATLive.all_rows
#print axioms ATL.Complexity.SATLive.size
#print axioms ATL.Complexity.SATLive.initial
#print axioms ATL.Complexity.SATLive.live_row
#print axioms ATL.Complexity.SATLive.fits
#print axioms ATL.Complexity.SATLive.round
#print axioms ATL.Complexity.SATLive.dead
#print axioms ATL.Complexity.SATIteration.agreement
#print axioms ATL.Complexity.SATIteration.width
#print axioms ATL.Complexity.SATIteration.stable
#print axioms ATL.Complexity.SATIteration.decision
#print axioms ATL.Complexity.SATSnapshot.unpack
#print axioms ATL.Complexity.SATSnapshot.empty
#print axioms ATL.Complexity.SATSnapshot.atCell
#print axioms ATL.Complexity.SATSnapshot.snapshot
#print axioms ATL.Complexity.SATSnapshot.processed
#print axioms ATL.Complexity.SATSnapshot.cursor
#print axioms ATL.Complexity.SATSnapshot.append
#print axioms ATL.Complexity.SATCommitCells.full
#print axioms ATL.Complexity.SATCommitCells.done
#print axioms ATL.Complexity.SATCommitCells.current
#print axioms ATL.Complexity.SATCommitCells.step
#print axioms ATL.Complexity.SATBankTape.read
#print axioms ATL.Complexity.SATBankTape.write
#print axioms ATL.Complexity.SATBankTape.edit
#print axioms ATL.Complexity.SATBankTape.head
#print axioms ATL.Complexity.SATBankTape.prior
#print axioms ATL.Complexity.SATBankTape.cursor
#print axioms ATL.Complexity.SATBankCursor.outward
#print axioms ATL.Complexity.SATBankCursor.inward
#print axioms ATL.Complexity.SATBankCursor.excursion
#print axioms ATL.Complexity.SATBankCursor.probe
#print axioms ATL.Complexity.SATBankCursor.record
#print axioms ATL.Complexity.SATBankCommit.outward
#print axioms ATL.Complexity.SATBankCommit.install
#print axioms ATL.Complexity.SATBankCommit.inward
#print axioms ATL.Complexity.SATBankCommit.call
#print axioms ATL.Complexity.SATBankVisit.call
#print axioms ATL.Complexity.SATBankRound.run
#print axioms ATL.Complexity.SATBankRound.call
#print axioms ATL.Complexity.SATLiveIndex.index
#print axioms ATL.Complexity.SATLiveIndex.member
#print axioms ATL.Complexity.SATLiveIndex.round
#print axioms ATL.Complexity.SATBankLoop.decrease
#print axioms ATL.Complexity.SATBankLoop.invariant
#print axioms ATL.Complexity.SATBankLoop.fixed
#print axioms ATL.Complexity.SATBankLoop.iterate
#print axioms ATL.Complexity.SATBankLoop.call
#print axioms ATL.Complexity.SATRootSlot.first
#print axioms ATL.Complexity.SATRootSlot.root
#print axioms ATL.Complexity.SATRootSlot.changed
#print axioms ATL.Complexity.SATRootSlot.accepts
#print axioms ATL.Complexity.SATRootSlot.length
#print axioms ATL.Complexity.SATRootSlot.address
#print axioms ATL.Complexity.SATRootSlot.dead
#print axioms ATL.Complexity.SATRootProbe.seek
#print axioms ATL.Complexity.SATRootProbe.call
#print axioms ATL.Complexity.SATPruneMachine.acceptance
#print axioms ATL.Complexity.SATPruneMachine.solve_call
#print axioms ATL.Complexity.SATPruneMachine.monotone
#print axioms ATL.Complexity.SATPruneMachine.compose
#print axioms ATL.Complexity.SATPruneBound.clock
#print axioms ATL.Complexity.SATPruneBound.sufficient
#print axioms ATL.Complexity.SATLiveChecks.membership
#print axioms ATL.Complexity.SATLiveChecks.combine
#print axioms ATL.Complexity.SATVoteSlots.fields
#print axioms ATL.Complexity.SATVoteSlots.flip
#print axioms ATL.Complexity.SATVoteSlots.unique
#print axioms ATL.Complexity.SATVoteSlots.ordered
#print axioms ATL.Complexity.SATVoteSlots.compiled
#print axioms ATL.Complexity.SATVoteDigits.decode
#print axioms ATL.Complexity.SATVoteDigits.read
#print axioms ATL.Complexity.SATVoteDigits.complete
#print axioms ATL.Complexity.SATVoteDigits.distinct
#print axioms ATL.Complexity.SATVoteDigits.sum
#print axioms ATL.Complexity.SATVoteDigits.bound
#print axioms ATL.Complexity.SATVoteDecode.lookup
#print axioms ATL.Complexity.SATVoteDecode.coal
#print axioms ATL.Complexity.SATVoteDecode.signed
#print axioms ATL.Complexity.SATVoteGuard.pos
#print axioms ATL.Complexity.SATVoteGuard.mask
#print axioms ATL.Complexity.SATVoteGuard.neg
#print axioms ATL.Complexity.SATVoteMatch.member
#print axioms ATL.Complexity.SATVoteMatch.entry
#print axioms ATL.Complexity.SATVoteMatch.exact_match
#print axioms ATL.Complexity.SATVoteSearch.exists_child
#print axioms ATL.Complexity.SATVoteSearch.agrees
#print axioms ATL.Complexity.SATVoteTape.header
#print axioms ATL.Complexity.SATVoteTape.old_bits
#print axioms ATL.Complexity.SATVoteTape.live
#print axioms ATL.Complexity.SATVoteTape.correct
#print axioms ATL.Complexity.SATVoteOrder.fold_value
#print axioms ATL.Complexity.SATVoteOrder.order
#print axioms ATL.Complexity.SATVoteOrder.ids
#print axioms ATL.Complexity.SATVoteOrder.trim
#print axioms ATL.Complexity.SATVoteOrder.overhead
#print axioms ATL.Complexity.SATVoteCounter.fold
#print axioms ATL.Complexity.SATVoteCounter.run
#print axioms ATL.Complexity.SATVoteCounter.all_fold
#print axioms ATL.Complexity.SATVoteCounter.profiles
#print axioms ATL.Complexity.SATVoteWork.result
#print axioms ATL.Complexity.SATVoteWork.agrees
#print axioms ATL.Complexity.SATVoteWork.constant_sum
#print axioms ATL.Complexity.SATVoteWork.charge
#print axioms ATL.Complexity.SATVoteWork.exact_count
#print axioms ATL.Complexity.SATVoteBound.readback
#print axioms ATL.Complexity.SATVoteBound.live_count
#print axioms ATL.Complexity.SATVoteBound.cost
#print axioms ATL.Complexity.SATVoteBound.budget
#print axioms ATL.Complexity.SATChildView.untouched
#print axioms ATL.Complexity.SATChildView.restore
#print axioms ATL.Complexity.SATChildView.initial
#print axioms ATL.Complexity.SATChildView.blank
#print axioms ATL.Complexity.SATChildRestore.shrink
#print axioms ATL.Complexity.SATChildRestore.outward
#print axioms ATL.Complexity.SATChildRestore.install
#print axioms ATL.Complexity.SATChildRestore.inward
#print axioms ATL.Complexity.SATChildRestore.call
#print axioms ATL.Complexity.SATChildVisit.call
#print axioms ATL.Complexity.SATChildSweep.run
#print axioms ATL.Complexity.SATChildSweep.call
#print axioms ATL.Complexity.SATChildAny.changed
#print axioms ATL.Complexity.SATChildAny.call
#print axioms ATL.Complexity.SATChildSearch.any_row
#print axioms ATL.Complexity.SATChildSearch.dense
#print axioms ATL.Complexity.SATChildSearch.decision
#print axioms ATL.Complexity.SATChildSearch.profile
#print axioms ATL.Complexity.SATChildSearch.no_slots
#print axioms ATL.Complexity.SATChildQueries.parent
#print axioms ATL.Complexity.SATChildQueries.compare
#print axioms ATL.Complexity.SATChildQueries.roots
#print axioms ATL.Complexity.SATChildConcrete.probe
#print axioms ATL.Complexity.SATChildConcrete.root_scan
#print axioms ATL.Complexity.SATChildConcrete.trivial_next
#print axioms ATL.Complexity.SATChildConcrete.shortcut
#print axioms ATL.Complexity.SATChildClock.single
#print axioms ATL.Complexity.SATChildClock.all_scans
#print axioms ATL.Complexity.SATChildClock.per_profile
#print axioms ATL.Complexity.SATPairLayout.tick
#print axioms ATL.Complexity.SATPairLayout.path
#print axioms ATL.Complexity.SATPairLayout.call
#print axioms ATL.Complexity.SATPairLayout.swap
#print axioms ATL.Complexity.SATPairLayout.twice
#print axioms ATL.Complexity.SATPairLayout.orient
#print axioms ATL.Complexity.SATPairRound.call
#print axioms ATL.Complexity.SATPairRound.round
#print axioms ATL.Complexity.SATPairLoop.iterate
#print axioms ATL.Complexity.SATPairLoop.call
#print axioms ATL.Complexity.SATPairInput.inverse
#print axioms ATL.Complexity.SATPairInput.input
#print axioms ATL.Complexity.SATPairInput.output
#print axioms ATL.Complexity.SATPairInput.build
#print axioms ATL.Complexity.SATPairDecision.acceptance
#print axioms ATL.Complexity.SATPairDecision.solve_call
#print axioms ATL.Complexity.SATPairDecision.onWord
#print axioms ATL.Complexity.SATPairDecision.compose
#print axioms ATL.Complexity.SATPairDecision.sufficient
#print axioms ATL.Complexity.SATPairChecks.combine
#print axioms ATL.Complexity.SATPairChecks.sufficient
#print axioms ATL.Complexity.SATPairFragment.forced
#print axioms ATL.Complexity.SATPairFragment.vacuous
#print axioms ATL.Complexity.SATPairFragment.next_scan
#print axioms ATL.Complexity.SATPairFragment.checks
#print axioms ATL.Complexity.SATPairFragment.decision
#print axioms ATL.Complexity.SATSlotSite.marked
#print axioms ATL.Complexity.SATSlotSite.retained
#print axioms ATL.Complexity.SATSlotSite.legal
#print axioms ATL.Complexity.SATSlotSite.tag
#print axioms ATL.Complexity.SATSlotSite.site
#print axioms ATL.Complexity.SATSlotCoverage.present
#print axioms ATL.Complexity.SATSlotCoverage.cover
#print axioms ATL.Complexity.SATSlotCoverage.unique
#print axioms ATL.Complexity.SATSlotRule.entry
#print axioms ATL.Complexity.SATSlotRule.agreement
#print axioms ATL.Complexity.SATSlotLogic.Runs.raise
#print axioms ATL.Complexity.SATSlotLogic.Runs.combine
#print axioms ATL.Complexity.SATSlotLogic.Runs.invert
#print axioms ATL.Complexity.SATSlotLogic.guard
#print axioms ATL.Complexity.SATSlotLogic.left
#print axioms ATL.Complexity.SATSlotLogic.right
#print axioms ATL.Complexity.SATSlotRead.retained_bit
#print axioms ATL.Complexity.SATSlotRead.detect
#print axioms ATL.Complexity.SATSlotRead.request
#print axioms ATL.Complexity.SATSlotRead.result
#print axioms ATL.Complexity.SATSlotNode.call
#print axioms ATL.Complexity.SATSlotSweep.previous
#print axioms ATL.Complexity.SATSlotSweep.sweep
#print axioms ATL.Complexity.SATSlotSweep.call
#print axioms ATL.Complexity.SATSlotMatch.bound
#print axioms ATL.Complexity.SATSlotMatch.call
#print axioms ATL.Complexity.SATSlotScan.typed
#print axioms ATL.Complexity.SATSlotScan.call
#print axioms ATL.Complexity.SATSingleVote.strongest
#print axioms ATL.Complexity.SATSingleVote.guards
#print axioms ATL.Complexity.SATSingleVote.weaker
#print axioms ATL.Complexity.SATSingleVote.equivalent
#print axioms ATL.Complexity.SATSingleNext.ready
#print axioms ATL.Complexity.SATSingleNext.call
#print axioms ATL.Complexity.SATSingleNext.clock
#print axioms ATL.Complexity.SATSingleDecision.checks
#print axioms ATL.Complexity.SATSingleDecision.decision
#print axioms ATL.Complexity.SATSingleDecision.exponential
#print axioms ATL.Complexity.SATRankOrder.distinct
#print axioms ATL.Complexity.SATRankOrder.ordered
#print axioms ATL.Complexity.SATRankOrder.exclusive
#print axioms ATL.Complexity.SATRankOrder.split
#print axioms ATL.Complexity.SATRankIndex.one
#print axioms ATL.Complexity.SATRankIndex.width
#print axioms ATL.Complexity.SATRankIndex.succ
#print axioms ATL.Complexity.SATRankIndex.total
#print axioms ATL.Complexity.SATRankIndex.lookup
#print axioms ATL.Complexity.SATRankIndex.index
#print axioms ATL.Complexity.SATRankIndex.count
#print axioms ATL.Complexity.SATRankPrefix.marked_hit
#print axioms ATL.Complexity.SATRankPrefix.pending
#print axioms ATL.Complexity.SATRankPrefix.gap
#print axioms ATL.Complexity.SATRankPrefix.count
#print axioms ATL.Complexity.SATRankPrevious.detect_both
#print axioms ATL.Complexity.SATRankPrevious.seek
#print axioms ATL.Complexity.SATRankPrevious.call
#print axioms ATL.Complexity.SATRankCompare.call
#print axioms ATL.Complexity.SATRankReturn.advance
#print axioms ATL.Complexity.SATRankReturn.pin
#print axioms ATL.Complexity.SATRankReturn.return_call
#print axioms ATL.Complexity.SATRankReturn.call
#print axioms ATL.Complexity.SATRankGuard.call
#print axioms ATL.Complexity.SATRankGuard.index
#print axioms ATL.Complexity.SATRankGuard.monotone
#print axioms ATL.Complexity.SATRankGuard.bound
#print axioms ATL.Complexity.SATCommonVotes.low_unique
#print axioms ATL.Complexity.SATCommonVotes.high_unique
#print axioms ATL.Complexity.SATCommonVotes.realize
#print axioms ATL.Complexity.SATCommonVotes.dominate
#print axioms ATL.Complexity.SATCommonPairs.weaken
#print axioms ATL.Complexity.SATCommonPairs.extract
#print axioms ATL.Complexity.SATCommonPairs.exact_pair
#print axioms ATL.Complexity.SATCommonPairs.all_pairs
#print axioms ATL.Complexity.SATCommonGuard.correct
#print axioms ATL.Complexity.SATCommonGuard.ready
#print axioms ATL.Complexity.SATCommonGuard.call
#print axioms ATL.Complexity.SATCommonNext.run
#print axioms ATL.Complexity.SATCommonNext.matrix_call
#print axioms ATL.Complexity.SATCommonNext.call
#print axioms ATL.Complexity.SATCommonClock.visitor
#print axioms ATL.Complexity.SATCommonClock.scan
#print axioms ATL.Complexity.SATCommonClock.clock
#print axioms ATL.Complexity.SATCommonDecision.checks
#print axioms ATL.Complexity.SATCommonDecision.decision
#print axioms ATL.Complexity.SATCommonDecision.exponential
#print axioms ATL.Complexity.SATRegisterPins.read
#print axioms ATL.Complexity.SATRegisterPins.move
#print axioms ATL.Complexity.SATRegisterPins.step
#print axioms ATL.Complexity.SATRegisterPins.close
#print axioms ATL.Complexity.SATRegisterTape.lift_call
#print axioms ATL.Complexity.SATRegisterTape.begin_call
#print axioms ATL.Complexity.SATRegisterTape.next
#print axioms ATL.Complexity.SATRegisterTape.cleanup
#print axioms ATL.Complexity.SATRegisterLoop.fits
#print axioms ATL.Complexity.SATRegisterLoop.run
#print axioms ATL.Complexity.SATRegisterLoop.count
#print axioms ATL.Complexity.SATRegisterEqual.call
#print axioms ATL.Complexity.SATRegisterEqual.index
#print axioms ATL.Complexity.SATRegisterEqual.bound
#print axioms ATL.Complexity.SATRegisterWrite.commit
#print axioms ATL.Complexity.SATRegisterWrite.write_rank
#print axioms ATL.Complexity.SATRegisterWrite.clear
#print axioms ATL.Complexity.SATRegisterFind.run
#print axioms ATL.Complexity.SATRegisterFind.call
#print axioms ATL.Complexity.SATRegisterAddress.capacity
#print axioms ATL.Complexity.SATRegisterAddress.found
#print axioms ATL.Complexity.SATRegisterAddress.absent
#print axioms ATL.Complexity.SATRegisterAddress.owner
#print axioms ATL.Complexity.SATRegisterCursor.start
#print axioms ATL.Complexity.SATRegisterCursor.increment
#print axioms ATL.Complexity.SATRegisterCursor.clear
#print axioms ATL.Complexity.SATRegisterCursor.probe
#print axioms ATL.Complexity.SATRegisterCursor.finish
#print axioms ATL.Complexity.SATRegisterVisit.adapt
#print axioms ATL.Complexity.SATRegisterVisit.visit
#print axioms ATL.Complexity.SATRegisterAll.run
#print axioms ATL.Complexity.SATRegisterAll.call
#print axioms ATL.Complexity.SATRegisterOffset.different
#print axioms ATL.Complexity.SATRegisterOffset.offset
#print axioms ATL.Complexity.SATRegisterBit.read
#print axioms ATL.Complexity.SATRegisterBit.clear
#print axioms ATL.Complexity.SATRegisterBit.query_call
#print axioms ATL.Complexity.SATRegisterBit.call
#print axioms ATL.Complexity.SATRegisterOwner.inside
#print axioms ATL.Complexity.SATRegisterOwner.bit
#print axioms ATL.Complexity.SATRegisterOwner.call
#print axioms ATL.Complexity.SATPlayerBoundary.probe
#print axioms ATL.Complexity.SATPlayerBoundary.end_lt
#print axioms ATL.Complexity.SATPlayerBoundary.call
#print axioms ATL.Complexity.SATPlayerCursor.begin_call
#print axioms ATL.Complexity.SATPlayerCursor.next
#print axioms ATL.Complexity.SATPlayerAll.run
#print axioms ATL.Complexity.SATPlayerAll.call
#print axioms ATL.Complexity.SATRegisterTeams.grand_call
#print axioms ATL.Complexity.SATRegisterTeams.vacant_call
#print axioms ATL.Complexity.SATRegisterTeams.one
#print axioms ATL.Complexity.SATRegisterTeams.call
#print axioms ATL.Complexity.SATRegisterTeams.spec
#print axioms ATL.Complexity.SATRegisterClock.grow
#print axioms ATL.Complexity.SATRegisterClock.scale
#print axioms ATL.Complexity.SATRegisterClock.locate
#print axioms ATL.Complexity.SATRegisterClock.bit
#print axioms ATL.Complexity.SATRegisterClock.players
#print axioms ATL.Complexity.SATRegisterClock.slots
#print axioms ATL.Complexity.SATRegisterClock.teams
#print axioms ATL.Complexity.SATLastSlot.search
#print axioms ATL.Complexity.SATLastSlot.found
#print axioms ATL.Complexity.SATLastSlot.exists_call
#print axioms ATL.Complexity.SATLastBit.call
#print axioms ATL.Complexity.SATSameTeam.one
#print axioms ATL.Complexity.SATSameTeam.call
#print axioms ATL.Complexity.SATSameTeam.spec
#print axioms ATL.Complexity.SATCommonCheck.spec
#print axioms ATL.Complexity.SATCommonCheck.call
#print axioms ATL.Complexity.SATCommonCheck.row
#print axioms ATL.Complexity.SATCommonCheckClock.seek
#print axioms ATL.Complexity.SATCommonCheckClock.visit
#print axioms ATL.Complexity.SATCommonCheckClock.equal
#print axioms ATL.Complexity.SATCommonCheckClock.bound
#print axioms ATL.Complexity.SATSlotCount.call
#print axioms ATL.Complexity.SATSlotCount.row
#print axioms ATL.Complexity.SATBoundedPairs.single
#print axioms ATL.Complexity.SATBoundedPairs.choose
#print axioms ATL.Complexity.SATBoundedPairs.call
#print axioms ATL.Complexity.SATBoundedPairs.nextTest
#print axioms ATL.Complexity.SATBoundedClock.poly
#print axioms ATL.Complexity.SATBoundedClock.count
#print axioms ATL.Complexity.SATBoundedClock.bound
#print axioms ATL.Complexity.SATBoundedDecision.decision
#print axioms ATL.Complexity.SATBoundedDecision.exponential
#print axioms ATL.Complexity.SATMatrixTape.initial
#print axioms ATL.Complexity.SATMatrixTape.working
#print axioms ATL.Complexity.SATMatrixTape.saved
#print axioms ATL.Complexity.SATMatrixLogic.Runs.raise
#print axioms ATL.Complexity.SATMatrixLogic.Runs.combine
#print axioms ATL.Complexity.SATMatrixLogic.Runs.invert
#print axioms ATL.Complexity.SATMatrixLogic.guard
#print axioms ATL.Complexity.SATMatrixLogic.rows
#print axioms ATL.Complexity.SATMatrixLogic.onIndex
#print axioms ATL.Complexity.SATMatrixLogic.orient
#print axioms ATL.Complexity.SATMatrixLogic.compare_call
#print axioms ATL.Complexity.SATMatrixNode.call
#print axioms ATL.Complexity.SATMatrixSweep.previous
#print axioms ATL.Complexity.SATMatrixSweep.sweep
#print axioms ATL.Complexity.SATMatrixSweep.call
#print axioms ATL.Complexity.SATMatrixMatch.call
#print axioms ATL.Complexity.SATMatrixVisit.call
#print axioms ATL.Complexity.SATMatrixChildren.run
#print axioms ATL.Complexity.SATMatrixChildren.call
#print axioms ATL.Complexity.SATMatrixAny.call
#print axioms ATL.Complexity.SATMatrixScan.call
#print axioms ATL.Complexity.SATMatrixPair.ready
#print axioms ATL.Complexity.SATMatrixPair.call
#print axioms ATL.Complexity.SATMatrixCursor.start
#print axioms ATL.Complexity.SATMatrixCursor.release
#print axioms ATL.Complexity.SATMatrixCursor.advance
#print axioms ATL.Complexity.SATMatrixCursor.test
#print axioms ATL.Complexity.SATMatrixAll.run
#print axioms ATL.Complexity.SATMatrixAll.call
#print axioms ATL.Complexity.SATMatrixNext.first
#print axioms ATL.Complexity.SATMatrixNext.second
#print axioms ATL.Complexity.SATMatrixNext.run
#print axioms ATL.Complexity.SATMatrixNext.call
#print axioms ATL.Complexity.SATMatrixLayout.packed
#print axioms ATL.Complexity.SATMatrixLayout.involution
#print axioms ATL.Complexity.SATMatrixLayout.pack
#print axioms ATL.Complexity.SATMatrixLayout.inverse
#print axioms ATL.Complexity.SATMatrixLayout.twice
#print axioms ATL.Complexity.SATMatrixLayout.permute
#print axioms ATL.Complexity.SATMatrixLayout.convert
#print axioms ATL.Complexity.SATMatrixLayout.row
#print axioms ATL.Complexity.SATMatrixRound.call
#print axioms ATL.Complexity.SATMatrixRound.round
#print axioms ATL.Complexity.SATMatrixLoop.iterate
#print axioms ATL.Complexity.SATMatrixLoop.call
#print axioms ATL.Complexity.SATMatrixInput.inverse
#print axioms ATL.Complexity.SATMatrixInput.input
#print axioms ATL.Complexity.SATMatrixInput.build
#print axioms ATL.Complexity.SATMatrixDecision.acceptance
#print axioms ATL.Complexity.SATMatrixDecision.solve_call
#print axioms ATL.Complexity.SATMatrixDecision.onWord
#print axioms ATL.Complexity.SATMatrixClock.visitor
#print axioms ATL.Complexity.SATMatrixClock.scan
#print axioms ATL.Complexity.SATMatrixClock.overhead
#print axioms ATL.Complexity.SATMatrixClock.loop
#print axioms ATL.Complexity.SATMatrixClock.bound
#print axioms ATL.Complexity.SATUniformCommon.checks
#print axioms ATL.Complexity.SATUniformCommon.decision
#print axioms ATL.Complexity.SATUniformCommon.exponential
#print axioms ATL.Complexity.SATProfileStrip.length
#print axioms ATL.Complexity.SATProfileStrip.fits
#print axioms ATL.Complexity.SATProfileStrip.size
#print axioms ATL.Complexity.SATProfileStrip.width
#print axioms ATL.Complexity.SATProfileStrip.zero
#print axioms ATL.Complexity.SATProfileStrip.profile
#print axioms ATL.Complexity.SATProfileStep.split
#print axioms ATL.Complexity.SATProfileStep.next
#print axioms ATL.Complexity.SATProfileStep.wrap
#print axioms ATL.Complexity.SATProfileCarry.erase
#print axioms ATL.Complexity.SATProfileCarry.restore
#print axioms ATL.Complexity.SATProfileCarry.moveBack
#print axioms ATL.Complexity.SATProfileCounter.partialField
#print axioms ATL.Complexity.SATProfileCounter.sweep
#print axioms ATL.Complexity.SATProfileCounter.call
#print axioms ATL.Complexity.SATProfileReset.internal
#print axioms ATL.Complexity.SATProfileReset.layout
#print axioms ATL.Complexity.SATProfileReset.sweep
#print axioms ATL.Complexity.SATProfileReset.call
#print axioms ATL.Complexity.SATProfileAddress.drop
#print axioms ATL.Complexity.SATProfileAddress.lookup
#print axioms ATL.Complexity.SATProfileAddress.marker
#print axioms ATL.Complexity.SATProfileAddress.cell
#print axioms ATL.Complexity.SATProfileRead.travel
#print axioms ATL.Complexity.SATProfileRead.read
#print axioms ATL.Complexity.SATProfileRead.restore
#print axioms ATL.Complexity.SATProfileAppend.pad
#print axioms ATL.Complexity.SATProfileAppend.sweep
#print axioms ATL.Complexity.SATProfileAppend.call
#print axioms ATL.Complexity.SATProfileRepeat.run
#print axioms ATL.Complexity.SATProfileRepeat.call
#print axioms ATL.Complexity.SATProfileField.append
#print axioms ATL.Complexity.SATProfileField.write
#print axioms ATL.Complexity.SATProfileBuild.length
#print axioms ATL.Complexity.SATProfileBuild.dense
#print axioms ATL.Complexity.SATProfileBuild.shape
#print axioms ATL.Complexity.SATProfileBuild.call
#print axioms ATL.Complexity.SATProfileErase.sweep
#print axioms ATL.Complexity.SATProfileErase.empty
#print axioms ATL.Complexity.SATProfileErase.call
#print axioms ATL.Complexity.SATProfileWorkspace.prepare
#print axioms ATL.Complexity.SATProfileWorkspace.digits
#print axioms ATL.Complexity.SATProfileWorkspace.advance
#print axioms ATL.Complexity.SATProfileWorkspace.wrap
#print axioms ATL.Complexity.SATProfileWorkspace.release
#print axioms ATL.Complexity.SATProfileLoop.suffix
#print axioms ATL.Complexity.SATProfileLoop.call
#print axioms ATL.Complexity.SATProfileNext.read
#print axioms ATL.Complexity.SATProfileNext.signed
#print axioms ATL.Complexity.SATProfileNext.call
#print axioms ATL.Complexity.SATProfileClock.build
#print axioms ATL.Complexity.SATProfileClock.space
#print axioms ATL.Complexity.SATProfileClock.total
#print axioms ATL.Complexity.SATProfileCover.keep
#print axioms ATL.Complexity.SATProfileCover.unique
#print axioms ATL.Complexity.SATProfileCover.legal
#print axioms ATL.Complexity.SATProfileDirect.onto
#print axioms ATL.Complexity.SATProfileDirect.weaken
#print axioms ATL.Complexity.SATProfileDirect.all_signed
#print axioms ATL.Complexity.SATProfileDirect.all_digits
#print axioms ATL.Complexity.SATProfileGuard.decode
#print axioms ATL.Complexity.SATProfileGuard.correct
#print axioms ATL.Complexity.SATProfileSearch.one
#print axioms ATL.Complexity.SATProfileSearch.agrees
#print axioms ATL.Complexity.SATProfileSearch.call
#print axioms ATL.Complexity.SATSizeProbe.prefixBit
#print axioms ATL.Complexity.SATSizeProbe.fits
#print axioms ATL.Complexity.SATSizeProbe.call
#print axioms ATL.Complexity.SATSizeTrack.change
#print axioms ATL.Complexity.SATSizeTrack.unit
#print axioms ATL.Complexity.SATSizeTrack.step
#print axioms ATL.Complexity.SATSizeTrack.begin_call
#print axioms ATL.Complexity.SATSizeTrack.finish
#print axioms ATL.Complexity.SATSizeLayout.source
#print axioms ATL.Complexity.SATSizeLayout.jump
#print axioms ATL.Complexity.SATSizeLayout.rewind
#print axioms ATL.Complexity.SATSizeLayout.update
#print axioms ATL.Complexity.SATSizeLoop.advance
#print axioms ATL.Complexity.SATSizeLoop.run
#print axioms ATL.Complexity.SATSizeArgument.limit
#print axioms ATL.Complexity.SATSizeArgument.call
#print axioms ATL.Complexity.SATSizeArgument.clear
#print axioms ATL.Complexity.SATSizePrepare.empty
#print axioms ATL.Complexity.SATSizePrepare.build
#print axioms ATL.Complexity.SATSizePrepare.clear
#print axioms ATL.Complexity.SATSizeNext.call
#print axioms ATL.Complexity.SATSizeNext.nextTest
#print axioms ATL.Complexity.SATSizeClock.argument
#print axioms ATL.Complexity.SATSizeClock.setup
#print axioms ATL.Complexity.SATSizeClock.bound
#print axioms ATL.Complexity.SATDigitPointer.travel
#print axioms ATL.Complexity.SATDigitPointer.inside
#print axioms ATL.Complexity.SATDigitPointer.seek
#print axioms ATL.Complexity.SATDigitPointer.back
#print axioms ATL.Complexity.SATDigitPointer.erase
#print axioms ATL.Complexity.SATDigitLayout.init
#print axioms ATL.Complexity.SATDigitLayout.onScratch
#print axioms ATL.Complexity.SATDigitOffset.append
#print axioms ATL.Complexity.SATDigitOffset.count
#print axioms ATL.Complexity.SATDigitOffset.rank
#print axioms ATL.Complexity.SATDigitOffset.call
#print axioms ATL.Complexity.SATDigitAddress.run
#print axioms ATL.Complexity.SATDigitAddress.call
#print axioms ATL.Complexity.SATDigitCompare.one
#print axioms ATL.Complexity.SATDigitCompare.before
#print axioms ATL.Complexity.SATDigitCompare.after
#print axioms ATL.Complexity.SATDigitCompare.call
#print axioms ATL.Complexity.SATDigitQuery.call
#print axioms ATL.Complexity.SATDigitZero.read
#print axioms ATL.Complexity.SATDigitZero.call
#print axioms ATL.Complexity.SATDigitVote.low_spec
#print axioms ATL.Complexity.SATDigitVote.pos_spec
#print axioms ATL.Complexity.SATDigitVote.neg_spec
#print axioms ATL.Complexity.SATDigitVote.sign_call
#print axioms ATL.Complexity.SATDigitVote.positive_call
#print axioms ATL.Complexity.SATDigitVote.negative_call
#print axioms ATL.Complexity.SATDigitClock.shift
#print axioms ATL.Complexity.SATDigitClock.shifts
#print axioms ATL.Complexity.SATDigitClock.query
#print axioms ATL.Complexity.SATDigitClock.bound
#print axioms ATL.Complexity.SATGuardIndex.form
#print axioms ATL.Complexity.SATGuardIndex.seek
#print axioms ATL.Complexity.SATGuardIndex.back
#print axioms ATL.Complexity.SATGuardIndex.step
#print axioms ATL.Complexity.SATGuardIndex.advance
#print axioms ATL.Complexity.SATGuardIndex.clear
#print axioms ATL.Complexity.SATGuardTape.index_call
#print axioms ATL.Complexity.SATGuardTape.advance
#print axioms ATL.Complexity.SATGuardTape.clear
#print axioms ATL.Complexity.SATGuardTape.data
#print axioms ATL.Complexity.SATGuardLogic.both
#print axioms ATL.Complexity.SATGuardLogic.flip
#print axioms ATL.Complexity.SATGuardLogic.guard
#print axioms ATL.Complexity.SATGuardLogic.raise
#print axioms ATL.Complexity.SATGuardLogic.read
#print axioms ATL.Complexity.SATGuardLogic.test
#print axioms ATL.Complexity.SATGuardLogic.owns
#print axioms ATL.Complexity.SATGuardLoop.run
#print axioms ATL.Complexity.SATGuardLoop.call
#print axioms ATL.Complexity.SATGuardRule.every
#print axioms ATL.Complexity.SATGuardRule.positive_iff
#print axioms ATL.Complexity.SATGuardRule.first
#print axioms ATL.Complexity.SATGuardRule.same
#print axioms ATL.Complexity.SATGuardRule.negative_iff
#print axioms ATL.Complexity.SATGuardMachine.always
#print axioms ATL.Complexity.SATGuardMachine.members
#print axioms ATL.Complexity.SATGuardMachine.grand_call
#print axioms ATL.Complexity.SATGuardMachine.local_calls
#print axioms ATL.Complexity.SATGuardMachine.positive_call
#print axioms ATL.Complexity.SATGuardMachine.negative_call
#print axioms ATL.Complexity.SATGuardContract.bound
#print axioms ATL.Complexity.SATGuardContract.call
#print axioms ATL.Complexity.SATGuardContract.semantic
#print axioms ATL.Complexity.SATAdapterMask.align
#print axioms ATL.Complexity.SATAdapterMask.shift
#print axioms ATL.Complexity.SATAdapterMask.around
#print axioms ATL.Complexity.SATAdapterMask.add
#print axioms ATL.Complexity.SATAdapterMask.clear
#print axioms ATL.Complexity.SATAdapterTracks.mask
#print axioms ATL.Complexity.SATAdapterTracks.onArgs
#print axioms ATL.Complexity.SATAdapterTracks.rank
#print axioms ATL.Complexity.SATAdapterTracks.wide
#print axioms ATL.Complexity.SATAdapterTracks.count
#print axioms ATL.Complexity.SATAdapterBoot.start
#print axioms ATL.Complexity.SATAdapterBoot.init
#print axioms ATL.Complexity.SATAdapterBoot.erase
#print axioms ATL.Complexity.SATAdapterTape.source
#print axioms ATL.Complexity.SATAdapterTape.side
#print axioms ATL.Complexity.SATAdapterTape.home
#print axioms ATL.Complexity.SATAdapterTape.around
#print axioms ATL.Complexity.SATAdapterCount.run
#print axioms ATL.Complexity.SATAdapterCount.call
#print axioms ATL.Complexity.SATAdapterRanks.call
#print axioms ATL.Complexity.SATAdapterOwner.emit
#print axioms ATL.Complexity.SATAdapterOwner.run
#print axioms ATL.Complexity.SATAdapterOwner.call
#print axioms ATL.Complexity.SATAdapterGuard.release
#print axioms ATL.Complexity.SATAdapterGuard.call
#print axioms ATL.Complexity.SATAdapterGuard.active
#print axioms ATL.Complexity.SATAdapterCodec.tick
#print axioms ATL.Complexity.SATAdapterCodec.path
#print axioms ATL.Complexity.SATAdapterCodec.call
#print axioms ATL.Complexity.SATAdapterCodec.shrink
#print axioms ATL.Complexity.SATAdapterView.packed
#print axioms ATL.Complexity.SATAdapterView.board
#print axioms ATL.Complexity.SATAdapterBridge.size_board
#print axioms ATL.Complexity.SATAdapterBridge.guard_board
#print axioms ATL.Complexity.SATAdapterBridge.blank
#print axioms ATL.Complexity.SATAdapterBridge.output
#print axioms ATL.Complexity.SATAdapterPorts.implements
#print axioms ATL.Complexity.SATAdapterPorts.ready
#print axioms ATL.Complexity.SATAdapterScan.positive
#print axioms ATL.Complexity.SATAdapterScan.call
#print axioms ATL.Complexity.SATAdapterVisit.promote_call
#print axioms ATL.Complexity.SATAdapterVisit.call
#print axioms ATL.Complexity.SATAdapterLoop.suffix
#print axioms ATL.Complexity.SATAdapterLoop.call
#print axioms ATL.Complexity.SATAdapterNext.clean
#print axioms ATL.Complexity.SATAdapterNext.call
#print axioms ATL.Complexity.SATAdapterClock.guard
#print axioms ATL.Complexity.SATAdapterClock.matchCost
#print axioms ATL.Complexity.SATAdapterClock.scan
#print axioms ATL.Complexity.SATAdapterClock.bound
#print axioms ATL.Complexity.SATAdapterDecision.checks
#print axioms ATL.Complexity.SATAdapterDecision.decision
#print axioms ATL.Complexity.SATAdapterDecision.exponential
#print axioms ATL.Complexity.SATWitnessTrigger.missing
#print axioms ATL.Complexity.SATWitnessTrigger.decoded
#print axioms ATL.Complexity.SATWitnessDirections.member
#print axioms ATL.Complexity.SATWitnessDirections.covers
#print axioms ATL.Complexity.SATWitnessDirections.empty
#print axioms ATL.Complexity.SATWitnessDirections.exists_iff
#print axioms ATL.Complexity.SATWitnessChildren.one
#print axioms ATL.Complexity.SATWitnessChildren.nonempty
#print axioms ATL.Complexity.SATWitnessChildren.every
#print axioms ATL.Complexity.SATWitnessLayers.sizes
#print axioms ATL.Complexity.SATWitnessLayers.grow
#print axioms ATL.Complexity.SATWitnessLayers.layer
#print axioms ATL.Complexity.SATWitnessLayers.correct
#print axioms ATL.Complexity.SATWitnessBank.filter_pick
#print axioms ATL.Complexity.SATWitnessBank.restrict
#print axioms ATL.Complexity.SATWitnessBank.live
#print axioms ATL.Complexity.SATWitnessBank.lookup
#print axioms ATL.Complexity.SATWitnessScan.call
#print axioms ATL.Complexity.SATWitnessPort.atSlot
#print axioms ATL.Complexity.SATWitnessPort.guard
#print axioms ATL.Complexity.SATWitnessPending.retained
#print axioms ATL.Complexity.SATWitnessPending.triggered
#print axioms ATL.Complexity.SATWitnessPending.filter
#print axioms ATL.Complexity.SATWitnessPass.noGoal
#print axioms ATL.Complexity.SATWitnessPass.agrees
#print axioms ATL.Complexity.SATWitnessPass.witnesses
#print axioms ATL.Complexity.SATWitnessPass.passes
#print axioms ATL.Complexity.SATWitnessClock.width
#print axioms ATL.Complexity.SATWitnessClock.count
#print axioms ATL.Complexity.SATWitnessClock.bound
#print axioms ATL.Complexity.SATDirectionMark.put
#print axioms ATL.Complexity.SATDirectionMark.clear
#print axioms ATL.Complexity.SATDirectionMark.find
#print axioms ATL.Complexity.SATDirectionTape.left
#print axioms ATL.Complexity.SATDirectionTape.right
#print axioms ATL.Complexity.SATDirectionTape.advance
#print axioms ATL.Complexity.SATDirectionTape.rewind
#print axioms ATL.Complexity.SATDirectionChoice.first
#print axioms ATL.Complexity.SATDirectionChoice.second
#print axioms ATL.Complexity.SATDirectionChoice.no
#print axioms ATL.Complexity.SATDirectionChoice.yes
#print axioms ATL.Complexity.SATDirectionVisit.direction
#print axioms ATL.Complexity.SATDirectionVisit.negate
#print axioms ATL.Complexity.SATDirectionVisit.route
#print axioms ATL.Complexity.SATDirectionProfile.clean
#print axioms ATL.Complexity.SATDirectionProfile.call
#print axioms ATL.Complexity.SATDirectionLoop.suffix
#print axioms ATL.Complexity.SATDirectionLoop.call
#print axioms ATL.Complexity.SATDirectionAll.call
#print axioms ATL.Complexity.SATDirectionCompare.check
#print axioms ATL.Complexity.SATDirectionLocate.run
#print axioms ATL.Complexity.SATDirectionSource.clear
#print axioms ATL.Complexity.SATDirectionSource.call
#print axioms ATL.Complexity.SATDirectionTarget.legal
#print axioms ATL.Complexity.SATDirectionTarget.index
#print axioms ATL.Complexity.SATDirectionRun.call
#print axioms ATL.Complexity.SATDirectionRule.inside
#print axioms ATL.Complexity.SATDirectionRule.pending
#print axioms ATL.Complexity.SATDirectionRule.update
#print axioms ATL.Complexity.SATDirectionLabels.member
#print axioms ATL.Complexity.SATDirectionLabels.call
#print axioms ATL.Complexity.SATDirectionCell.lift
#print axioms ATL.Complexity.SATDirectionCell.call
#print axioms ATL.Complexity.SATDirectionClock.localCost
#print axioms ATL.Complexity.SATDirectionClock.locate
#print axioms ATL.Complexity.SATDirectionClock.visit
#print axioms ATL.Complexity.SATDirectionClock.bound
#print axioms ATL.Complexity.SATDirectionLayer.call
#print axioms ATL.Complexity.SATDirectionLayer.table
#print axioms ATL.Complexity.SATLayerWrite.outward
#print axioms ATL.Complexity.SATLayerWrite.inward
#print axioms ATL.Complexity.SATLayerWrite.call
#print axioms ATL.Complexity.SATLayerTape.reversed
#print axioms ATL.Complexity.SATLayerTape.plain
#print axioms ATL.Complexity.SATLayerTape.live
#print axioms ATL.Complexity.SATLayerTape.pin
#print axioms ATL.Complexity.SATLayerTape.active
#print axioms ATL.Complexity.SATLayerTape.working
#print axioms ATL.Complexity.SATLayerCell.length
#print axioms ATL.Complexity.SATLayerCell.start
#print axioms ATL.Complexity.SATLayerCell.seek
#print axioms ATL.Complexity.SATLayerCell.call
#print axioms ATL.Complexity.SATLayerVisit.append
#print axioms ATL.Complexity.SATLayerVisit.call
#print axioms ATL.Complexity.SATLayerSweep.one
#print axioms ATL.Complexity.SATLayerSweep.carry
#print axioms ATL.Complexity.SATLayerSweep.run
#print axioms ATL.Complexity.SATLayerRound.initial
#print axioms ATL.Complexity.SATLayerRound.commit
#print axioms ATL.Complexity.SATLayerRound.call
#print axioms ATL.Complexity.SATLayerStable.advance
#print axioms ATL.Complexity.SATLayerStable.fixed
#print axioms ATL.Complexity.SATLayerStable.extend
#print axioms ATL.Complexity.SATLayerStable.stable
#print axioms ATL.Complexity.SATLayerLoop.iterate
#print axioms ATL.Complexity.SATLayerLoop.call
#print axioms ATL.Complexity.SATLayerReset.full
#print axioms ATL.Complexity.SATLayerReset.change
#print axioms ATL.Complexity.SATLayerReset.outward
#print axioms ATL.Complexity.SATLayerReset.inward
#print axioms ATL.Complexity.SATLayerReset.call
#print axioms ATL.Complexity.SATLayerResult.run
#print axioms ATL.Complexity.SATLayerResult.marked
#print axioms ATL.Complexity.SATLayerResult.bit
#print axioms ATL.Complexity.SATLayerRead.outward
#print axioms ATL.Complexity.SATLayerRead.inward
#print axioms ATL.Complexity.SATLayerRead.probe
#print axioms ATL.Complexity.SATLayerAnswer.read
#print axioms ATL.Complexity.SATLayerAnswer.call
#print axioms ATL.Complexity.SATLayerBoundary.zero
#print axioms ATL.Complexity.SATLayerBoundary.enter
#print axioms ATL.Complexity.SATLayerBoundary.leave
#print axioms ATL.Complexity.SATLayerCheck.call
#print axioms ATL.Complexity.SATLayerSeed.ink
#print axioms ATL.Complexity.SATLayerSeed.clear
#print axioms ATL.Complexity.SATLayerSeed.initial
#print axioms ATL.Complexity.SATLayerInterface.packed
#print axioms ATL.Complexity.SATLayerInterface.inverse
#print axioms ATL.Complexity.SATLayerInterface.reset
#print axioms ATL.Complexity.SATLayerInterface.call
#print axioms ATL.Complexity.SATLayerClock.bound
#print axioms ATL.Complexity.SATLayerClock.witness
#print axioms ATL.Complexity.SATFullView.call
#print axioms ATL.Complexity.SATFullView.blank
#print axioms ATL.Complexity.SATFullView.nextTest
#print axioms ATL.Complexity.SATFullClaims.source
#print axioms ATL.Complexity.SATFullClaims.agree
#print axioms ATL.Complexity.SATFullGuard.call
#print axioms ATL.Complexity.SATFullNode.call
#print axioms ATL.Complexity.SATFullSweep.promote
#print axioms ATL.Complexity.SATFullSweep.sweep
#print axioms ATL.Complexity.SATFullSweep.call
#print axioms ATL.Complexity.SATFullRow.call
#print axioms ATL.Complexity.SATFullRow.bound
#print axioms ATL.Complexity.SATFullVisit.call
#print axioms ATL.Complexity.SATFullRound.run
#print axioms ATL.Complexity.SATFullRound.call
#print axioms ATL.Complexity.SATFullLoop.iterate
#print axioms ATL.Complexity.SATFullLoop.call
#print axioms ATL.Complexity.SATFullInput.inverse
#print axioms ATL.Complexity.SATFullInput.input
#print axioms ATL.Complexity.SATFullInput.output
#print axioms ATL.Complexity.SATFullInput.build
#print axioms ATL.Complexity.SATFullDecision.solve_call
#print axioms ATL.Complexity.SATFullDecision.decision
#print axioms ATL.Complexity.SATFullDecision.exponential
#print axioms ATL.Complexity.SATFullDecision.membership
#print axioms ATL.Complexity.HardBits.lower_succ
#print axioms ATL.Complexity.HardBits.increment
#print axioms ATL.Complexity.HardBits.decrement
#print axioms ATL.Complexity.HardBits.unique
#print axioms ATL.Complexity.HardAddress.fits
#print axioms ATL.Complexity.HardAddress.correct
#print axioms ATL.Complexity.HardAddress.represent
#print axioms ATL.Complexity.HardLogic.atom
#print axioms ATL.Complexity.HardLogic.neg
#print axioms ATL.Complexity.HardLogic.conj
#print axioms ATL.Complexity.HardLogic.implies
#print axioms ATL.Complexity.HardLogic.truth
#print axioms ATL.Complexity.HardLogic.all_iff
#print axioms ATL.Complexity.HardLogic.any_iff
#print axioms ATL.Complexity.HardLogic.path
#print axioms ATL.Complexity.HardLogic.ax_iff
#print axioms ATL.Complexity.HardLogic.ex_iff
#print axioms ATL.Complexity.HardField.exists_value
#print axioms ATL.Complexity.HardField.same
#print axioms ATL.Complexity.HardField.literal_iff
#print axioms ATL.Complexity.HardField.equals_iff
#print axioms ATL.Complexity.HardField.uniform_iff
#print axioms ATL.Complexity.HardField.change_iff
#print axioms ATL.Complexity.HardStep.force_iff
#print axioms ATL.Complexity.HardStep.rule_iff
#print axioms ATL.Complexity.HardStep.clock_iff
#print axioms ATL.Complexity.HardStep.move_iff
#print axioms ATL.Complexity.HardNames.covers
#print axioms ATL.Complexity.HardNames.length
#print axioms ATL.Complexity.HardTriple.one_iff
#print axioms ATL.Complexity.HardTriple.local_iff
#print axioms ATL.Complexity.HardSeed.outside
#print axioms ATL.Complexity.HardSeed.correct
#print axioms ATL.Complexity.HardRules.accept_iff
#print axioms ATL.Complexity.HardRules.movement_iff
#print axioms ATL.Complexity.HardRules.now
#print axioms ATL.Complexity.HardRules.later
#print axioms ATL.Complexity.HardSound.claim
#print axioms ATL.Complexity.HardSound.report
#print axioms ATL.Complexity.HardGraph.time
#print axioms ATL.Complexity.HardGraph.place
#print axioms ATL.Complexity.HardGraph.tag
#print axioms ATL.Complexity.HardGraph.cell
#print axioms ATL.Complexity.HardChildren.prior
#print axioms ATL.Complexity.HardChildren.clock
#print axioms ATL.Complexity.HardChildren.moves
#print axioms ATL.Complexity.HardChildren.child
#print axioms ATL.Complexity.HardChildren.localRule
#print axioms ATL.Complexity.HardComplete.valid
#print axioms ATL.Complexity.HardComplete.model
#print axioms ATL.Complexity.HardReduction.correct
#print axioms ATL.Complexity.HardReduction.transfer
#print axioms ATL.Complexity.HardReduction.semantic
#print axioms ATL.Complexity.HardFragment.fold
#print axioms ATL.Complexity.HardFragment.lit
#print axioms ATL.Complexity.HardFragment.movement_small
#print axioms ATL.Complexity.HardFragment.fragment
#print axioms ATL.Complexity.HardFold.conjunction
#print axioms ATL.Complexity.HardFold.disjunction
#print axioms ATL.Complexity.HardFold.scale
#print axioms ATL.Complexity.HardFold.all_bound
#print axioms ATL.Complexity.HardFold.any_bound
#print axioms ATL.Complexity.HardFieldCost.lit
#print axioms ATL.Complexity.HardFieldCost.levels
#print axioms ATL.Complexity.HardFieldCost.eqBits
#print axioms ATL.Complexity.HardFieldCost.changed
#print axioms ATL.Complexity.HardFieldCost.forced
#print axioms ATL.Complexity.HardFieldCost.clock
#print axioms ATL.Complexity.HardFieldCost.move
#print axioms ATL.Complexity.HardClauseCost.length
#print axioms ATL.Complexity.HardClauseCost.familyBits
#print axioms ATL.Complexity.HardClauseCost.table
#print axioms ATL.Complexity.HardClauseCost.unique
#print axioms ATL.Complexity.HardClauseCost.finalCell
#print axioms ATL.Complexity.HardClauseCost.offsets
#print axioms ATL.Complexity.HardPayload.pair
#print axioms ATL.Complexity.HardPayload.arrow
#print axioms ATL.Complexity.HardPayload.initial
#print axioms ATL.Complexity.HardPayload.bound
#print axioms ATL.Complexity.HardWord.parses
#print axioms ATL.Complexity.HardWord.correct
#print axioms ATL.Complexity.HardWord.exactLength
#print axioms ATL.Complexity.HardWord.size
#print axioms ATL.Complexity.HardPolynomial.dimensionBound
#print axioms ATL.Complexity.HardPolynomial.length
#print axioms ATL.Complexity.HardPolynomial.translation
#print axioms ATL.Complexity.HardWriter.ofSpace
#print axioms ATL.Complexity.HardWriter.necessary
#print axioms ATL.Complexity.HardWriter.hard_of_writer
#print axioms ATL.Complexity.HardWriter.complete_of_writer
#print axioms ATL.Complexity.HardPrefix.symbol
#print axioms ATL.Complexity.HardPrefix.negative
#print axioms ATL.Complexity.HardPrefix.choice
#print axioms ATL.Complexity.HardPrefix.nextAll
#print axioms ATL.Complexity.HardPrefix.alwaysAll
#print axioms ATL.Complexity.HardLoop.conjunction
#print axioms ATL.Complexity.HardLoop.implies
#print axioms ATL.Complexity.HardLoop.tautology
#print axioms ATL.Complexity.HardLoop.existsNext
#print axioms ATL.Complexity.HardLoop.allList
#print axioms ATL.Complexity.HardLoop.anyList
#print axioms ATL.Complexity.HardLoop.increasing
#print axioms ATL.Complexity.HardLoop.allRange
#print axioms ATL.Complexity.HardLoop.anyRange
#print axioms ATL.Complexity.HardEmitField.literal_ok
#print axioms ATL.Complexity.HardEmitField.fill_ok
#print axioms ATL.Complexity.HardEmitField.match_ok
#print axioms ATL.Complexity.HardEmitField.deadline
#print axioms ATL.Complexity.HardEmitField.change_ok
#print axioms ATL.Complexity.HardEmitStep.force_ok
#print axioms ATL.Complexity.HardEmitStep.tick_ok
#print axioms ATL.Complexity.HardEmitStep.shift_ok
#print axioms ATL.Complexity.HardEmitStep.offsets_ok
#print axioms ATL.Complexity.HardEmitTable.request_ok
#print axioms ATL.Complexity.HardEmitTable.group_ok
#print axioms ATL.Complexity.HardEmitTable.table_ok
#print axioms ATL.Complexity.HardEmitTable.unique_ok
#print axioms ATL.Complexity.HardEmitTable.accept_ok
#print axioms ATL.Complexity.HardEmitSeed.consume_eq
#print axioms ATL.Complexity.HardEmitSeed.entry_ok
#print axioms ATL.Complexity.HardEmitSeed.rows_ok
#print axioms ATL.Complexity.HardEmitSeed.seed_ok
#print axioms ATL.Complexity.HardStream.rules_ok
#print axioms ATL.Complexity.HardStream.body_ok
#print axioms ATL.Complexity.HardStream.header
#print axioms ATL.Complexity.HardStream.exactStream
#print axioms ATL.Complexity.HardCollect.reversed
#print axioms ATL.Complexity.HardCollect.counted
#print axioms ATL.Complexity.HardCollect.word
#print axioms ATL.Complexity.HardCollect.length
#print axioms ATL.Complexity.HardCollect.bound
#print axioms ATL.Complexity.HardCollect.correct
#print axioms ATL.Complexity.HardAccumulator.sources
#print axioms ATL.Complexity.HardAccumulator.positions
#print axioms ATL.Complexity.HardAccumulator.advance
#print axioms ATL.Complexity.HardDouble.capacity
#print axioms ATL.Complexity.HardDouble.load
#print axioms ATL.Complexity.HardHeader.ones
#print axioms ATL.Complexity.HardHeader.split
#print axioms ATL.Complexity.HardHeader.target
#print axioms ATL.Complexity.HardHeader.restore
#print axioms ATL.Complexity.HardHeaderMachine.prepared
#print axioms ATL.Complexity.HardHeaderMachine.space
#print axioms ATL.Complexity.HardHeaderMachine.timed
#print axioms ATL.Complexity.HardHeaderMachine.initialSegment
#print axioms ATL.Complexity.RootComplete.allocateAt
#print axioms ATL.Complexity.HardAtomSpace.time
#print axioms ATL.Complexity.HardAtomSpace.place
#print axioms ATL.Complexity.HardAtomSpace.tag
#print axioms ATL.Complexity.HardAtomSpace.cellId
#print axioms ATL.Complexity.HardAtomSpace.marked
#print axioms ATL.Complexity.HardAtomSpace.reserve
#print axioms ATL.Complexity.HardAtomBank.prepared
#print axioms ATL.Complexity.HardAtomBank.valid
#print axioms ATL.Complexity.HardAtomBank.frame
#print axioms ATL.Complexity.HardAtomBank.recover
#print axioms ATL.Complexity.HardAtomBank.affine
#print axioms ATL.Complexity.HardAtomMarker.shift_run
#print axioms ATL.Complexity.HardAtomMarker.marker_run
#print axioms ATL.Complexity.HardAtomPrint.one_run
#print axioms ATL.Complexity.HardAtomPrint.seq_run
#print axioms ATL.Complexity.HardAtomPrint.literal_run
#print axioms ATL.Complexity.HardAtomPrint.scan
#print axioms ATL.Complexity.HardAtom.prepared
#print axioms ATL.Complexity.HardAtom.run
#print axioms ATL.Complexity.HardAtom.time_run
#print axioms ATL.Complexity.HardAtom.place_run
#print axioms ATL.Complexity.HardAtom.tag_run
#print axioms ATL.Complexity.HardAtom.cell_run
#print axioms ATL.Complexity.HardFirstAtom.conjunction
#print axioms ATL.Complexity.HardFirstAtom.first
#print axioms ATL.Complexity.HardFirstAtom.split
#print axioms ATL.Complexity.HardFirstMachine.extend
#print axioms ATL.Complexity.HardFirstMachine.prepared
#print axioms ATL.Complexity.HardFirstMachine.length
#print axioms ATL.Complexity.HardFirstMachine.space
#print axioms ATL.Complexity.HardLiveAtom.addition
#print axioms ATL.Complexity.HardLiveAtom.run
#print axioms ATL.Complexity.HardLiveAtom.time_run
#print axioms ATL.Complexity.HardLiveAtom.place_run
#print axioms ATL.Complexity.HardLimit.compare_run
#print axioms ATL.Complexity.HardLimit.check
#print axioms ATL.Complexity.HardRange.below
#print axioms ATL.Complexity.HardRange.replace
#print axioms ATL.Complexity.HardRange.advance
#print axioms ATL.Complexity.HardRange.suffix
#print axioms ATL.Complexity.HardRange.run
#print axioms ATL.Complexity.HardDeadline.part_run
#print axioms ATL.Complexity.HardDeadline.finish_run
#print axioms ATL.Complexity.HardDeadline.run
#print axioms ATL.Complexity.HardDeadlineWord.atom
#print axioms ATL.Complexity.HardDeadlineWord.allBits
#print axioms ATL.Complexity.HardDeadlineWord.split
#print axioms ATL.Complexity.HardPayloadStart.fresh
#print axioms ATL.Complexity.HardPayloadStart.extended
#print axioms ATL.Complexity.HardPayloadStart.cleared
#print axioms ATL.Complexity.HardPayloadStart.prepared
#print axioms ATL.Complexity.HardDeadlineMachine.append
#print axioms ATL.Complexity.HardDeadlineMachine.prepared
#print axioms ATL.Complexity.HardDeadlineMachine.space
#print axioms ATL.Complexity.HardDeadlineMachine.timed
#print axioms ATL.Complexity.HardCompose.negative
#print axioms ATL.Complexity.HardCompose.choice
#print axioms ATL.Complexity.HardCompose.conjunction
#print axioms ATL.Complexity.HardCompose.implies
#print axioms ATL.Complexity.HardCompose.existsNext
#print axioms ATL.Complexity.HardCompose.allList
#print axioms ATL.Complexity.HardCompose.anyList
#print axioms ATL.Complexity.HardStatic.tag_ok
#print axioms ATL.Complexity.HardStatic.cell_ok
#print axioms ATL.Complexity.HardStatic.test_ok
#print axioms ATL.Complexity.HardStatic.accept_ok
#print axioms ATL.Complexity.HardStatic.unique_ok
#print axioms ATL.Complexity.HardStaticRule.request_ok
#print axioms ATL.Complexity.HardStaticRule.group_ok
#print axioms ATL.Complexity.HardStaticRule.table_ok
#print axioms ATL.Complexity.HardFoldMachine.put
#print axioms ATL.Complexity.HardFoldMachine.fields
#print axioms ATL.Complexity.HardFoldMachine.run
#print axioms ATL.Complexity.HardFoldMachine.zero_run
#print axioms ATL.Complexity.HardGuard.pair_bits
#print axioms ATL.Complexity.HardGuard.ag_bits
#print axioms ATL.Complexity.HardGuard.arrow_bits
#print axioms ATL.Complexity.HardGuard.split
#print axioms ATL.Complexity.HardGuardMachine.run
#print axioms ATL.Complexity.HardGuardMachine.prepared
#print axioms ATL.Complexity.HardGuardMachine.space
#print axioms ATL.Complexity.HardGuardMachine.timed
#print axioms ATL.Complexity.HardHalf.length
#print axioms ATL.Complexity.HardHalf.value_eq
#print axioms ATL.Complexity.HardHalf.low
#print axioms ATL.Complexity.HardHalf.quotient
#print axioms ATL.Complexity.HardHalf.segment
#print axioms ATL.Complexity.HardHalf.run
#print axioms ATL.Complexity.HardRowBank.keep
#print axioms ATL.Complexity.HardRowBank.write
#print axioms ATL.Complexity.HardRowBank.upper
#print axioms ATL.Complexity.HardRowBank.copyState
#print axioms ATL.Complexity.HardRowBank.pop
#print axioms ATL.Complexity.HardRowBank.lower
#print axioms ATL.Complexity.HardRowCopy.run
#print axioms ATL.Complexity.HardRowCopy.agree
#print axioms ATL.Complexity.HardRowCopy.restored
#print axioms ATL.Complexity.HardRowCopy.clear
#print axioms ATL.Complexity.HardAddressStep.field_run
#print axioms ATL.Complexity.HardAddressStep.emit
#print axioms ATL.Complexity.HardAddressStep.increment
#print axioms ATL.Complexity.HardAddressLoop.shift
#print axioms ATL.Complexity.HardAddressLoop.exhausted
#print axioms ATL.Complexity.HardAddressLoop.step
#print axioms ATL.Complexity.HardAddressLoop.suffix
#print axioms ATL.Complexity.HardAddressWord.fit
#print axioms ATL.Complexity.HardAddressWord.loop_run
#print axioms ATL.Complexity.HardAddressWord.run
#print axioms ATL.Complexity.HardRowProbe.run
#print axioms ATL.Complexity.HardRowProbe.inspect_run
#print axioms ATL.Complexity.HardRowLoop.advance
#print axioms ATL.Complexity.HardRowLoop.suffix
#print axioms ATL.Complexity.HardRowLoop.run
#print axioms ATL.Complexity.HardSeedPrint.symbol_ok
#print axioms ATL.Complexity.HardSeedPrint.start_ok
#print axioms ATL.Complexity.HardSeedPrint.all_ok
#print axioms ATL.Complexity.HardSeedPrint.run
#print axioms ATL.Complexity.HardRowStart.extendValid
#print axioms ATL.Complexity.HardRowStart.ready
#print axioms ATL.Complexity.HardRowStart.allocate
#print axioms ATL.Complexity.HardSeedMachine.split
#print axioms ATL.Complexity.HardSeedMachine.append
#print axioms ATL.Complexity.HardSeedMachine.prepared
#print axioms ATL.Complexity.HardMirror.load
#print axioms ATL.Complexity.HardMirror.run
#print axioms ATL.Complexity.HardMirror.equal_run
#print axioms ATL.Complexity.HardCounter.info
#print axioms ATL.Complexity.HardCounter.update
#print axioms ATL.Complexity.HardCounter.increment
#print axioms ATL.Complexity.HardCounter.reset
#print axioms ATL.Complexity.HardNested.suffix
#print axioms ATL.Complexity.HardNested.run
#print axioms ATL.Complexity.HardBitField.fit
#print axioms ATL.Complexity.HardBitField.fixed_ok
#print axioms ATL.Complexity.HardBitField.indexed
#print axioms ATL.Complexity.HardBitField.inner_ok
#print axioms ATL.Complexity.HardBitField.outer_ok
#print axioms ATL.Complexity.HardBitField.check
#print axioms ATL.Complexity.HardCarry.fold_ok
#print axioms ATL.Complexity.HardCarry.uniform_ok
#print axioms ATL.Complexity.HardCarry.change_ok
#print axioms ATL.Complexity.HardUpdate.next_ok
#print axioms ATL.Complexity.HardUpdate.force_ok
#print axioms ATL.Complexity.HardUpdate.run
#print axioms ATL.Complexity.HardTemporal.clock_ok
#print axioms ATL.Complexity.HardTemporal.move_ok
#print axioms ATL.Complexity.HardTemporal.movement_ok
#print axioms ATL.Complexity.HardTemporal.table_ok
#print axioms ATL.Complexity.HardFullWriter.suffix
#print axioms ATL.Complexity.HardFullWriter.complete
#print axioms ATL.Complexity.HardFullWriter.space_bound
#print axioms ATL.Complexity.HardFullWriter.writer
#print axioms ATL.Complexity.HardFullWriter.timed
#print axioms ATL.Complexity.SerialHardness.included
#print axioms ATL.Complexity.SerialHardness.canonical
#print axioms ATL.Complexity.SerialHardness.target_iff
#print axioms ATL.Complexity.SerialHardness.reduction
#print axioms ATL.Complexity.SerialHardness.hard
#print axioms ATL.Complexity.SuppliedComplete.reduction
#print axioms ATL.Complexity.SuppliedComplete.onePlayer
#print axioms ATL.Complexity.SuppliedComplete.hard
#print axioms ATL.Complexity.SuppliedComplete.complete
#print axioms ATL.Complexity.SuppliedComplete.executable
#print axioms ATL.Complexity.SuppliedComplete.pipeline
#print axioms ATL.Complexity.FixedGuard.test
#print axioms ATL.Complexity.FixedGuard.rewind
#print axioms ATL.Complexity.FixedGuard.success
#print axioms ATL.Complexity.FixedReject.failure
#print axioms ATL.Complexity.FixedReject.header
#print axioms ATL.Complexity.FixedReject.guard
#print axioms ATL.Complexity.FixedDecision.call
#print axioms ATL.Complexity.FixedDecision.decision
#print axioms ATL.Complexity.FixedDecision.clock
#print axioms ATL.Complexity.FixedDecision.membership
#print axioms ATL.Complexity.FixedMask.one
#print axioms ATL.Complexity.FixedMask.empty
#print axioms ATL.Complexity.FixedMask.rename
#print axioms ATL.Complexity.FixedMask.transfer
#print axioms ATL.Complexity.FixedMask.correct
#print axioms ATL.Complexity.FixedWire.ax_bits
#print axioms ATL.Complexity.FixedWire.ag_bits
#print axioms ATL.Complexity.FixedWire.alt_bits
#print axioms ATL.Complexity.FixedWire.inv_bits
#print axioms ATL.Complexity.FixedWire.pair_bits
#print axioms ATL.Complexity.FixedWire.arrow_bits
#print axioms ATL.Complexity.FixedWire.plain
#print axioms ATL.Complexity.FixedWire.fold
#print axioms ATL.Complexity.FixedWire.lit
#print axioms ATL.Complexity.FixedCompose.lift
#print axioms ATL.Complexity.FixedCompose.atom
#print axioms ATL.Complexity.FixedCompose.negative
#print axioms ATL.Complexity.FixedCompose.choice
#print axioms ATL.Complexity.FixedCompose.conjunction
#print axioms ATL.Complexity.FixedCompose.implies
#print axioms ATL.Complexity.FixedCompose.existsNext
#print axioms ATL.Complexity.FixedCompose.allList
#print axioms ATL.Complexity.FixedCompose.anyList
#print axioms ATL.Complexity.FixedTable.request_ok
#print axioms ATL.Complexity.FixedTable.group_ok
#print axioms ATL.Complexity.FixedTable.table_ok
#print axioms ATL.Complexity.FixedFold.fields
#print axioms ATL.Complexity.FixedFold.fold_ok
#print axioms ATL.Complexity.FixedUpdate.next_ok
#print axioms ATL.Complexity.FixedUpdate.force_ok
#print axioms ATL.Complexity.FixedUpdate.run
#print axioms ATL.Complexity.FixedTemporal.clock_ok
#print axioms ATL.Complexity.FixedTemporal.move_ok
#print axioms ATL.Complexity.FixedTemporal.movement_ok
#print axioms ATL.Complexity.FixedTemporal.table_ok
#print axioms ATL.Complexity.FixedHeader.split
#print axioms ATL.Complexity.FixedHeader.restore
#print axioms ATL.Complexity.FixedStart.fresh
#print axioms ATL.Complexity.FixedStart.prepared
#print axioms ATL.Complexity.FixedStart.ready
#print axioms ATL.Complexity.FixedBlock.header
#print axioms ATL.Complexity.FixedBlock.split
#print axioms ATL.Complexity.FixedRows.run
#print axioms ATL.Complexity.FixedRows.prepared
#print axioms ATL.Complexity.FixedRows.ready
#print axioms ATL.Complexity.FixedWriter.suffix
#print axioms ATL.Complexity.FixedWriter.complete
#print axioms ATL.Complexity.FixedWriter.writer
#print axioms ATL.Complexity.FixedWriter.timed
#print axioms ATL.Complexity.FixedComplete.reduction
#print axioms ATL.Complexity.FixedComplete.hard
#print axioms ATL.Complexity.FixedComplete.complete
#print axioms ATL.Complexity.FixedComplete.pipeline
#print axioms ATL.Complexity.ValidHeader.skip
#print axioms ATL.Complexity.ValidHeader.missing
#print axioms ATL.Complexity.ValidInsert.carry
#print axioms ATL.Complexity.ValidInsert.run
#print axioms ATL.Complexity.ValidTag.located
#print axioms ATL.Complexity.ValidTag.one
#print axioms ATL.Complexity.ValidTag.run
#print axioms ATL.Complexity.ValidTag.absent
#print axioms ATL.Complexity.ValidSyntax.headers
#print axioms ATL.Complexity.ValidSyntax.remove
#print axioms ATL.Complexity.ValidSyntax.transfer
#print axioms ATL.Complexity.ValidUnsat.flip
#print axioms ATL.Complexity.ValidUnsat.rejected
#print axioms ATL.Complexity.ValidUnsat.accepted
#print axioms ATL.Complexity.ValidUnsat.decision
#print axioms ATL.Complexity.ValidUnsat.exponential
#print axioms ATL.Complexity.ValidClock.bound
#print axioms ATL.Complexity.ValidDecision.mismatch
#print axioms ATL.Complexity.ValidDecision.missing
#print axioms ATL.Complexity.ValidDecision.decision
#print axioms ATL.Complexity.ValidDecision.membership
#print axioms ATL.Complexity.ValidTarget.negated
#print axioms ATL.Complexity.ValidTarget.correct
#print axioms ATL.Complexity.ValidTarget.split
#print axioms ATL.Complexity.ValidWriter.prepared
#print axioms ATL.Complexity.ValidWriter.complete
#print axioms ATL.Complexity.ValidWriter.writer
#print axioms ATL.Complexity.ValidComplete.reduction
#print axioms ATL.Complexity.ValidComplete.hard
#print axioms ATL.Complexity.ValidComplete.complete
#print axioms ATL.Complexity.ValidComplete.pipeline
#print axioms ATL.Complexity.GeneralHard.correct
#print axioms ATL.Complexity.GeneralHard.reduction
#print axioms ATL.Complexity.GeneralHard.hard
#print axioms ATL.Complexity.TightPad.full
#print axioms ATL.Complexity.TightPad.same
#print axioms ATL.Complexity.TightPad.tight
#print axioms ATL.Complexity.TightPad.split
#print axioms ATL.Complexity.TightTarget.correct
#print axioms ATL.Complexity.TightTarget.split
#print axioms ATL.Complexity.TightWriter.emit
#print axioms ATL.Complexity.TightWriter.prepared
#print axioms ATL.Complexity.TightWriter.complete
#print axioms ATL.Complexity.TightWriter.writer
#print axioms ATL.Complexity.TightHard.reduction
#print axioms ATL.Complexity.TightHard.hard
#print axioms ATL.Complexity.TightHard.both
#print axioms ATL.Complexity.FreshCode.cells
#print axioms ATL.Complexity.FreshCode.size
#print axioms ATL.Complexity.FreshCode.degree
#print axioms ATL.Complexity.FreshCode.tree
#print axioms ATL.Complexity.FreshCode.reflect
#print axioms ATL.Complexity.FreshInsert.run
#print axioms ATL.Complexity.FreshBranch.choice
#print axioms ATL.Complexity.FreshAtom.index_ok
#print axioms ATL.Complexity.FreshAtom.plain
#print axioms ATL.Complexity.FreshAtom.reject
#print axioms ATL.Complexity.FreshMask.agree
#print axioms ATL.Complexity.FreshMask.mask
#print axioms ATL.Complexity.FreshToken.agrees
#print axioms ATL.Complexity.FreshToken.spec
#print axioms ATL.Complexity.FreshStream.broken
#print axioms ATL.Complexity.FreshStream.earlier
#print axioms ATL.Complexity.FreshStream.excludes
#print axioms ATL.Complexity.FreshStream.unique
#print axioms ATL.Complexity.FreshStream.canonical
#print axioms ATL.Complexity.FreshStep.test
#print axioms ATL.Complexity.FreshStep.budget
#print axioms ATL.Complexity.FreshStep.advance
#print axioms ATL.Complexity.FreshLoop.scan
#print axioms ATL.Complexity.FreshSyntax.body
#print axioms ATL.Complexity.FreshSyntax.bad
#print axioms ATL.Complexity.FreshSyntax.transfer
#print axioms ATL.Complexity.FreshSyntax.length
#print axioms ATL.Complexity.FreshReset.shift
#print axioms ATL.Complexity.FreshReset.erase
#print axioms ATL.Complexity.FreshReset.reset
#print axioms ATL.Complexity.FreshPayload.front_eq
#print axioms ATL.Complexity.FreshPayload.data
#print axioms ATL.Complexity.FreshPayload.run
#print axioms ATL.Complexity.FreshPrepare.reject
#print axioms ATL.Complexity.FreshPrepare.run
#print axioms ATL.Complexity.FreshClock.setup
#print axioms ATL.Complexity.FreshClock.bound
#print axioms ATL.Complexity.GeneralDecision.decision
#print axioms ATL.Complexity.GeneralDecision.membership
#print axioms ATL.Complexity.GeneralComplete.complete
#print axioms ATL.Complexity.GeneralComplete.exponential
#print axioms ATL.Complexity.GeneralComplete.pipeline
#print axioms ATL.Complexity.ExactCode.cells
#print axioms ATL.Complexity.ExactCode.degree
#print axioms ATL.Complexity.ExactCode.tree
#print axioms ATL.Complexity.ExactCode.support
#print axioms ATL.Complexity.ExactLayout.original
#print axioms ATL.Complexity.ExactLayout.vector
#print axioms ATL.Complexity.ExactLayout.header
#print axioms ATL.Complexity.ExactMarks.cat
#print axioms ATL.Complexity.ExactMarks.plain
#print axioms ATL.Complexity.ExactMarks.first
#print axioms ATL.Complexity.ExactMarks.stream
#print axioms ATL.Complexity.ExactInput.below
#print axioms ATL.Complexity.ExactInput.layout
#print axioms ATL.Complexity.ExactInput.length
#print axioms ATL.Complexity.ExactInput.tape
#print axioms ATL.Complexity.ExactSweep.nil
#print axioms ATL.Complexity.ExactSweep.cons
#print axioms ATL.Complexity.ExactSweep.append
#print axioms ATL.Complexity.ExactSweep.rawGo
#print axioms ATL.Complexity.ExactSweep.skip
#print axioms ATL.Complexity.ExactColumn.mask
#print axioms ATL.Complexity.ExactColumn.op
#print axioms ATL.Complexity.ExactColumn.stream
#print axioms ATL.Complexity.ExactCommit.raw
#print axioms ATL.Complexity.ExactCommit.resolve
#print axioms ATL.Complexity.ExactCommit.row
#print axioms ATL.Complexity.ExactCommit.clean
#print axioms ATL.Complexity.ExactReturn.back
#print axioms ATL.Complexity.ExactReturn.home
#print axioms ATL.Complexity.ExactReturn.rewind
#print axioms ATL.Complexity.ExactRound.header
#print axioms ATL.Complexity.ExactRound.sweep
#print axioms ATL.Complexity.ExactRound.round
#print axioms ATL.Complexity.ExactPasses.loop
#print axioms ATL.Complexity.ExactPasses.beginPass
#print axioms ATL.Complexity.ExactPasses.seek
#print axioms ATL.Complexity.ExactPasses.finish
#print axioms ATL.Complexity.ExactOutput.cat
#print axioms ATL.Complexity.ExactOutput.raw
#print axioms ATL.Complexity.ExactOutput.mask
#print axioms ATL.Complexity.ExactOutput.one
#print axioms ATL.Complexity.ExactOutput.stream
#print axioms ATL.Complexity.ExactOutput.header
#print axioms ATL.Complexity.ExactOutput.output
#print axioms ATL.Complexity.ExactDelete.pull
#print axioms ATL.Complexity.ExactDelete.pad
#print axioms ATL.Complexity.ExactDelete.trim
#print axioms ATL.Complexity.ExactDelete.remove
#print axioms ATL.Complexity.ExactPack.keep
#print axioms ATL.Complexity.ExactPack.run
#print axioms ATL.Complexity.ExactPack.finish
#print axioms ATL.Complexity.ExactRun.players
#print axioms ATL.Complexity.ExactRun.path
#print axioms ATL.Complexity.ExactTape.blank
#print axioms ATL.Complexity.ExactTape.before
#print axioms ATL.Complexity.ExactTape.afterPack
#print axioms ATL.Complexity.ExactTape.call
#print axioms ATL.Complexity.ExactPrepare.rejected
#print axioms ATL.Complexity.ExactPrepare.run
#print axioms ATL.Complexity.ExactClock.compression
#print axioms ATL.Complexity.ExactClock.setup
#print axioms ATL.Complexity.ExactClock.bound
#print axioms ATL.Complexity.TightDecision.decision
#print axioms ATL.Complexity.TightDecision.membership
#print axioms ATL.Complexity.TightComplete.complete
#print axioms ATL.Complexity.TightComplete.exponential
#print axioms ATL.Complexity.TightComplete.pipeline
#print axioms ATL.Encoding.Listed.Forward.start
#print axioms ATL.Encoding.Listed.Forward.step
#print axioms ATL.Encoding.Listed.Forward.bisim
#print axioms ATL.Encoding.Listed.Forward.cover
#print axioms ATL.Encoding.Listed.Forward.truth
#print axioms ATL.Encoding.Listed.Forward.round_trip
#print axioms ATL.Encoding.Listed.Forward.menu_mass
#print axioms ATL.Encoding.Listed.Forward.weight
#print axioms ATL.Encoding.Listed.Forward.memberships
#print axioms ATL.Encoding.Listed.Forward.size
#print axioms ATL.Encoding.Listed.Forward.signature
#print axioms ATL.Encoding.Listed.Forward.member
#print axioms ATL.Encoding.Listed.Forward.simple
#print axioms ATL.Encoding.Listed.Forward.arity
#print axioms ATL.Encoding.Listed.Forward.allows
#print axioms ATL.Encoding.Listed.Forward.resolves
#print axioms ATL.Encoding.Listed.Forward.valid
#print axioms ATL.Encoding.Listed.Forward.reduced
#print axioms ATL.Encoding.Listed.Forward.Diagonal.count
#print axioms ATL.Encoding.Listed.Forward.Diagonal.input
#print axioms ATL.Encoding.Listed.Forward.Diagonal.lower
#print axioms ATL.Encoding.Listed.Forward.Diagonal.no_uniform_cube
#print axioms ATL.Encoding.Listed.Forward.Shared.expansion
#print axioms ATL.Encoding.Listed.Forward.Shared.read_iff
#print axioms ATL.Encoding.Listed.Forward.Shared.decode_iff
#print axioms ATL.Encoding.Listed.Forward.Shared.recovered
#print axioms ATL.Encoding.Listed.Forward.Shared.ref_length
#print axioms ATL.Encoding.Listed.Forward.Shared.dict_bound
#print axioms ATL.Encoding.Listed.Forward.Shared.length
#print axioms ATL.Encoding.Listed.Forward.Shared.budget
#print axioms ATL.Encoding.Listed.Forward.Shared.cubic
#print axioms ATL.Encoding.Listed.Forward.rejected
#print axioms ATL.Encoding.Listed.Forward.emitted
#print axioms ATL.Encoding.Listed.Forward.answer
#print axioms ATL.Encoding.Listed.Forward.states
#print axioms ATL.Encoding.Listed.Forward.payload_lower
#print axioms ATL.Encoding.Listed.Forward.upper
#print axioms ATL.Encoding.Listed.Forward.fixed_cubic
#print axioms ATL.FiniteCGS.shared_exact
#print axioms ATL.FiniteCGS.fixed_players
#print axioms ATL.FiniteCGS.charged_signature
#print axioms ATL.FiniteCGS.one_state
#print axioms ATL.FiniteCGS.Stress.entries
#print axioms ATL.FiniteCGS.Stress.counts
#print axioms ATL.FiniteCGS.Stress.unbounded
#print axioms ATL.FiniteCGS.Stress.hits_exceed
#print axioms ATL.FiniteCGS.distinct_joint
#print axioms ATL.FiniteCGS.distinct_copies
#print axioms ATL.FiniteCGS.lookup_number
#print axioms ATL.FiniteCGS.number_lookup
#print axioms ATL.FiniteCGS.number_inj
#print axioms ATL.Encoding.Listed.Forward.Direct.initial
#print axioms ATL.Encoding.Listed.Forward.Direct.hit
#print axioms ATL.Encoding.Listed.Forward.Direct.address_eq
#print axioms ATL.Encoding.Listed.Forward.Direct.scanned
#print axioms ATL.Encoding.Listed.Forward.Direct.first_eq
#print axioms ATL.Encoding.Listed.Forward.Direct.cell_eq
#print axioms ATL.Encoding.Listed.Forward.Direct.build_eq
#print axioms ATL.Encoding.Listed.Forward.Direct.references_eq
#print axioms ATL.Encoding.Listed.Forward.Direct.table_eq
#print axioms ATL.Encoding.Listed.Forward.Direct.write_eq
#print axioms ATL.Encoding.Listed.Forward.Direct.recovered
#print axioms ATL.Encoding.Listed.Forward.Direct.length
#print axioms ATL.Encoding.Listed.Forward.Direct.exact_tests
#print axioms ATL.Encoding.Listed.Forward.Direct.test_bound
#print axioms ATL.Encoding.Listed.Forward.Direct.test_cube
#print axioms ATL.Encoding.Listed.Forward.Direct.choices_fit
#print axioms ATL.Encoding.Listed.Forward.Direct.tests_le
#print axioms ATL.Encoding.Listed.Forward.Direct.square
#print axioms ATL.Encoding.Listed.Forward.Direct.prepare_eq
#print axioms ATL.Encoding.Listed.Forward.Direct.prepare_le
#print axioms ATL.Encoding.Listed.Forward.Direct.generate_le
#print axioms ATL.Encoding.Listed.Forward.Direct.generate_cube
#print axioms ATL.Encoding.Listed.Forward.Slices.totals
#print axioms ATL.Encoding.Listed.Forward.Slices.dictionary
#print axioms ATL.Encoding.Listed.Forward.Slices.capacity_eq
#print axioms ATL.Encoding.Listed.Forward.Slices.assemble_eq
#print axioms ATL.Encoding.Listed.Forward.Cache.results_eq
#print axioms ATL.Encoding.Listed.Forward.Cache.data_eq
#print axioms ATL.Encoding.Listed.Forward.Cache.reads_eq
#print axioms ATL.Encoding.Listed.Forward.Cache.destinations_eq
#print axioms ATL.Encoding.Listed.Forward.Cache.read_bound
#print axioms ATL.Encoding.Listed.Forward.Cache.generated
#print axioms ATL.Encoding.Listed.Forward.Cache.reads
#print axioms ATL.Encoding.Listed.Forward.Cache.reads_le
#print axioms ATL.Encoding.Listed.Forward.Cache.bounded
#print axioms ATL.Encoding.Listed.Forward.Cache.erase
#print axioms ATL.Encoding.Listed.Forward.Cache.all_words
#print axioms ATL.Encoding.Listed.Forward.Cache.targets_eq
#print axioms ATL.Encoding.Listed.Forward.Cache.target_length
#print axioms ATL.Encoding.Listed.Forward.Cache.fixed
#print axioms ATL.Encoding.Listed.Forward.Cache.table
#print axioms ATL.Encoding.Listed.Forward.Cache.same
#print axioms ATL.Encoding.Listed.Forward.Cache.recovered
#print axioms ATL.Encoding.Listed.Forward.Cache.vector_eq
#print axioms ATL.Encoding.Listed.Forward.Cache.visit_eq
#print axioms ATL.Encoding.Listed.Forward.Cache.cells
#print axioms ATL.Encoding.Listed.Forward.Slices.render_eq
#print axioms ATL.Encoding.Listed.Forward.Slices.offset
#print axioms ATL.Encoding.Listed.Forward.Slices.traverse
#print axioms ATL.Encoding.Listed.Forward.Slices.complete
#print axioms ATL.Encoding.Listed.Forward.Slices.equivalence
#print axioms ATL.Encoding.Listed.Forward.Slices.rejection
#print axioms ATL.Encoding.Listed.Forward.Slices.costs
#print axioms ATL.Encoding.Listed.Forward.Slices.success
#print axioms ATL.Encoding.Listed.Forward.Slices.endpoint
#print axioms ATL.Encoding.Listed.Forward.Slices.fields
#print axioms ATL.Encoding.Listed.Forward.Slices.list_eq
#print axioms ATL.Encoding.Listed.Forward.Slices.reference_eq
#print axioms ATL.Encoding.Listed.Forward.Slices.copied
#print axioms ATL.Encoding.Listed.Forward.Slices.copied_length
#print axioms ATL.Encoding.Listed.Forward.Slices.hit_length
#print axioms ATL.Encoding.Listed.Forward.Slices.take_row
#print axioms ATL.Encoding.Listed.Forward.Slices.take_rows
#print axioms ATL.Encoding.Listed.Forward.Slices.read_view
#print axioms ATL.Encoding.Listed.Forward.Slices.parse_eq
#print axioms ATL.Encoding.Listed.Forward.ActionBits.comparison
#print axioms ATL.Encoding.Listed.Forward.ActionBits.skip
#print axioms ATL.Encoding.Listed.Forward.ActionBits.inspect_eq
#print axioms ATL.Encoding.Listed.Forward.ActionBits.length
#print axioms ATL.Encoding.Listed.Forward.ActionBits.profile
#print axioms ATL.Encoding.Listed.Forward.ActionBits.same
#print axioms ATL.Encoding.Listed.Forward.ActionBits.valid
#print axioms ATL.Encoding.Listed.Forward.ActionBits.erase
#print axioms ATL.Encoding.Listed.Forward.ActionBits.bounds
#print axioms ATL.Encoding.Listed.Forward.ActionBits.all_words
#print axioms ATL.Encoding.Listed.Forward.ActionBits.same_row
#print axioms ATL.Encoding.Listed.Forward.ActionBits.row_bound
#print axioms ATL.Encoding.Listed.Forward.ActionBits.same_rows
#print axioms ATL.Encoding.Listed.Forward.ActionBits.aggregate
#print axioms ATL.Encoding.Listed.Forward.ActionBits.storage
#print axioms ATL.Encoding.Listed.Forward.ActionBits.walk_eq
#print axioms ATL.Encoding.Listed.Forward.ActionBits.charge
#print axioms ATL.Encoding.Listed.Forward.Active.product
#print axioms ATL.Encoding.Listed.Forward.Active.players
#print axioms ATL.Encoding.Listed.Forward.Active.width
#print axioms ATL.Encoding.Listed.Forward.Active.cubic
#print axioms ATL.Encoding.Listed.Forward.Active.distributed
#print axioms ATL.Encoding.Listed.Forward.Active.idle
#print axioms ATL.Encoding.Listed.Forward.Active.entries_bound
#print axioms ATL.Encoding.Listed.Forward.Active.digits
#print axioms ATL.Encoding.Listed.Forward.Active.dense
#print axioms ATL.Encoding.Listed.Forward.Active.width_product
#print axioms ATL.Encoding.Listed.Forward.Tags.exact_result
#print axioms ATL.Encoding.Listed.Forward.Tags.same
#print axioms ATL.Encoding.Listed.Forward.Tags.exact_tags
#print axioms ATL.Encoding.Listed.Forward.Tags.limits
#print axioms ATL.Encoding.Listed.Forward.Tags.output
#print axioms ATL.Encoding.Listed.Forward.Tags.select_eq
#print axioms ATL.Encoding.Listed.Forward.Tags.proposal_eq
#print axioms ATL.Encoding.Listed.Forward.Tags.proposals_eq
#print axioms ATL.Encoding.Listed.Forward.Tags.menu_eq
#print axioms ATL.Encoding.Listed.Forward.Tags.count
#print axioms ATL.Encoding.Listed.Forward.Tags.render_eq
#print axioms ATL.Encoding.Listed.Forward.Tags.rows_eq
#print axioms ATL.Encoding.Listed.Forward.Tags.field_eq
#print axioms ATL.Encoding.Listed.Forward.Tags.final_counter
#print axioms ATL.Encoding.Listed.Forward.Tags.tag_bits
#print axioms ATL.Encoding.Listed.Forward.Tags.finish
#print axioms ATL.Encoding.Listed.Forward.Tape.scan_eq
#print axioms ATL.Encoding.Listed.Forward.Tape.widths
#print axioms ATL.Encoding.Listed.Forward.Tape.metrics
#print axioms ATL.Encoding.Listed.Forward.Tape.next
#print axioms ATL.Encoding.Listed.Forward.Tape.same
#print axioms ATL.Encoding.Listed.Forward.Tape.aggregate
#print axioms ATL.Encoding.Listed.Forward.Tape.valid
#print axioms ATL.Encoding.Listed.Forward.Tape.assemble_eq
#print axioms ATL.Encoding.Listed.Forward.Tape.erase
#print axioms ATL.Encoding.Listed.Forward.Tape.bounds
#print axioms ATL.Encoding.Listed.Forward.Tape.output
#print axioms ATL.Encoding.Listed.Forward.Tape.combined
#print axioms ATL.Encoding.Listed.Forward.Tape.probe_eq
#print axioms ATL.Encoding.Listed.Forward.Tape.render_eq
#print axioms ATL.Encoding.Listed.Forward.Tape.row_limits
#print axioms ATL.Encoding.Listed.Forward.Generate.cut_eq
#print axioms ATL.Encoding.Listed.Forward.Generate.row_eq
#print axioms ATL.Encoding.Listed.Forward.Generate.rows_eq
#print axioms ATL.Encoding.Listed.Forward.Generate.words
#print axioms ATL.Encoding.Listed.Forward.Generate.length
#print axioms ATL.Encoding.Listed.Forward.Generate.records
#print axioms ATL.Encoding.Listed.Forward.Generate.small_tail
#print axioms ATL.Encoding.Listed.Forward.Generate.written
#print axioms ATL.Encoding.Listed.Forward.Generate.charges
#print axioms ATL.Encoding.Listed.Forward.Generate.read_eq
#print axioms ATL.Encoding.Listed.Forward.Generate.parse_eq
#print axioms ATL.Encoding.Listed.Forward.Generate.capacity_eq
#print axioms ATL.Encoding.Listed.Forward.Generate.erase
#print axioms ATL.Encoding.Listed.Forward.Generate.bounds
#print axioms ATL.Encoding.Listed.Forward.Generate.combined
#print axioms ATL.Encoding.Listed.Forward.Generate.endpoint
#print axioms ATL.Encoding.Listed.Forward.Generate.directory_eq
#print axioms ATL.Encoding.Listed.Forward.Generate.assemble_eq
#print axioms ATL.Encoding.Listed.Forward.Tape.payload
#print axioms ATL.Encoding.Listed.Forward.Tape.row_lower
#print axioms ATL.Encoding.Listed.Forward.Tape.lower
#print axioms ATL.Encoding.Listed.Forward.Tape.visits
#print axioms ATL.Encoding.Listed.Forward.Tape.diagonal
#print axioms ATL.Encoding.Listed.Forward.Generate.same
#print axioms ATL.Encoding.Listed.Forward.Generate.rejection
#print axioms ATL.Encoding.Listed.Forward.Generate.success
#print axioms ATL.Encoding.Listed.Forward.Generate.sharp
#print axioms ATL.Encoding.Listed.Forward.Head.before
#print axioms ATL.Encoding.Listed.Forward.Head.penultimate
#print axioms ATL.Encoding.Listed.Forward.Head.first
#print axioms ATL.Encoding.Listed.Forward.Head.cycle
#print axioms ATL.Encoding.Listed.Forward.Head.price_bound
#print axioms ATL.Encoding.Listed.Forward.Head.add
#print axioms ATL.Encoding.Listed.Forward.Head.stable
#print axioms ATL.Encoding.Listed.Forward.Head.return_head
#print axioms ATL.Encoding.Listed.Forward.Head.traversal
#print axioms ATL.Encoding.Listed.Forward.Head.pass
#print axioms ATL.Encoding.Listed.Forward.Head.budget
#print axioms ATL.Encoding.Listed.Forward.Head.read_length
#print axioms ATL.Encoding.Listed.Forward.Head.read_body
#print axioms ATL.Encoding.Listed.Forward.Head.read_tag
#print axioms ATL.Encoding.Listed.Forward.Head.restore_width
#print axioms ATL.Encoding.Listed.Forward.Head.restore_query
#print axioms ATL.Encoding.Listed.Forward.Head.nonempty_cost
#print axioms ATL.Encoding.Listed.Forward.Head.constant
#print axioms ATL.Encoding.Listed.Forward.Head.actual
#print axioms ATL.Encoding.Listed.Forward.Head.frozen
#print axioms ATL.Encoding.Listed.Forward.Head.compare
#print axioms ATL.Encoding.Listed.Forward.Head.inspect
#print axioms ATL.Encoding.Listed.Forward.Head.balance
#print axioms ATL.Encoding.Listed.Forward.Head.account
#print axioms ATL.Encoding.Listed.Forward.MenuControl.sandwich
#print axioms ATL.Encoding.Listed.Forward.MenuControl.all_words
#print axioms ATL.Encoding.Listed.Forward.MenuControl.sharp
#print axioms ATL.Encoding.Listed.Forward.MenuControl.size
#print axioms ATL.Encoding.Listed.Forward.MenuControl.ones_header
#print axioms ATL.Encoding.Listed.Forward.MenuControl.requests
#print axioms ATL.Encoding.Listed.Forward.MenuControl.clocks
#print axioms ATL.Encoding.Listed.Forward.MenuControl.agrees
#print axioms ATL.Encoding.Listed.Forward.MenuControl.add
#print axioms ATL.Encoding.Listed.Forward.MenuControl.embed
#print axioms ATL.Encoding.Listed.Forward.MenuControl.correct
#print axioms ATL.Encoding.Listed.Forward.MenuControl.row
#print axioms ATL.Encoding.Listed.Forward.MenuControl.limit
#print axioms ATL.Encoding.Listed.Forward.MenuControl.stable
#print axioms ATL.Encoding.Listed.Forward.MenuControl.bounded
#print axioms ATL.Encoding.Listed.Forward.MenuControl.push_append
#print axioms ATL.Encoding.Listed.Forward.MenuControl.reverse_tags
#print axioms ATL.Encoding.Listed.Forward.MenuControl.hit_header
#print axioms ATL.Encoding.Listed.Forward.MenuControl.send_tags
#print axioms ATL.Encoding.Listed.Forward.MenuControl.flush
#print axioms ATL.Encoding.Listed.Forward.MenuControl.tail
#print axioms ATL.Encoding.Listed.Forward.MenuControl.many
#print axioms ATL.Encoding.Listed.Forward.MenuControl.bound
#print axioms ATL.Encoding.Listed.Forward.MenuControl.load
#print axioms ATL.Encoding.Listed.Forward.MenuControl.clear
#print axioms ATL.Encoding.Listed.Forward.MenuControl.player
#print axioms ATL.Encoding.Listed.Forward.MenuControl.dispatch
#print axioms ATL.Encoding.Listed.Forward.MenuControl.selected
#print axioms ATL.Encoding.Listed.Forward.MenuControl.cost_bound
#print axioms ATL.Encoding.Listed.Forward.MenuControl.input_step
#print axioms ATL.Encoding.Listed.Forward.MenuControl.menus
#print axioms ATL.Encoding.Listed.Forward.MenuControl.exact_bits
#print axioms ATL.Encoding.Listed.Forward.MenuControl.total
#print axioms ATL.Encoding.Listed.Forward.MenuControl.first
#print axioms ATL.Encoding.Listed.Forward.MenuControl.pass_lower
#print axioms ATL.Encoding.Listed.Forward.MenuControl.many_lower
#print axioms ATL.Encoding.Listed.Forward.MenuControl.lower
#print axioms ATL.Encoding.Listed.Forward.MenuControl.rejection
#print axioms ATL.Encoding.Listed.Forward.MenuControl.success
#print axioms ATL.Encoding.Listed.Forward.MenuControl.result
#print axioms ATL.Encoding.Listed.Forward.MenuControl.same
#print axioms ATL.Encoding.Listed.Forward.MenuControl.limit_all
#print axioms ATL.Encoding.Listed.Forward.Physical.one
#print axioms ATL.Encoding.Listed.Forward.Physical.batch
#print axioms ATL.Encoding.Listed.Forward.Physical.execution
#print axioms ATL.Encoding.Listed.Forward.Stack.stop
#print axioms ATL.Encoding.Listed.Forward.Stack.agrees
#print axioms ATL.Encoding.Listed.Forward.Stack.outcome_eq
#print axioms ATL.Encoding.Listed.Forward.Stack.call_eq
#print axioms ATL.Encoding.Listed.Forward.Stack.unary_length
#print axioms ATL.Encoding.Listed.Forward.Stack.local_change
#print axioms ATL.Encoding.Listed.Forward.Stack.locality
#print axioms ATL.Encoding.Listed.Forward.Physical.read_place
#print axioms ATL.Encoding.Listed.Forward.Physical.parallel
#print axioms ATL.Encoding.Listed.Forward.Physical.double
#print axioms ATL.Encoding.Listed.Forward.Stack.frozen
#print axioms ATL.Encoding.Listed.Forward.Stack.complete
#print axioms ATL.Encoding.Listed.Forward.Stack.exact_row
#print axioms ATL.Encoding.Listed.Forward.Stack.body_tick
#print axioms ATL.Encoding.Listed.Forward.Stack.transfer
#print axioms ATL.Encoding.Listed.Forward.Stack.simulate
#print axioms ATL.Encoding.Listed.Forward.Stack.runs
#print axioms ATL.Encoding.Listed.Forward.Stack.observation
#print axioms ATL.Encoding.Listed.Forward.Physical.top
#print axioms ATL.Encoding.Listed.Forward.Physical.outside
#print axioms ATL.Encoding.Listed.Forward.Physical.stay
#print axioms ATL.Encoding.Listed.Forward.Physical.pop
#print axioms ATL.Encoding.Listed.Forward.Physical.push
#print axioms ATL.Encoding.Listed.Forward.Physical.realize
#print axioms ATL.Encoding.Listed.Forward.Physical.even
#print axioms ATL.Encoding.Listed.Forward.Physical.next
#print axioms ATL.Encoding.Listed.Forward.Physical.odd
#print axioms ATL.Encoding.Listed.Forward.Physical.observation
#print axioms ATL.Encoding.Listed.Forward.Physical.row
#print axioms ATL.Encoding.Listed.Forward.Physical.injective
#print axioms ATL.Encoding.Listed.Forward.Physical.One.unique
#print axioms ATL.Encoding.Listed.Forward.Physical.Batch.unique
#print axioms ATL.Encoding.Listed.Forward.Physical.measured
#print axioms ATL.Encoding.Listed.Forward.Stack.drive_eq
#print axioms ATL.Encoding.Listed.Forward.Stack.same
#print axioms ATL.Encoding.Listed.Forward.Stack.rejection
#print axioms ATL.Encoding.Listed.Forward.Stack.success
#print axioms ATL.Encoding.Listed.Forward.Layer.rewind
#print axioms ATL.Encoding.Listed.Forward.Layer.action
#print axioms ATL.Encoding.Listed.Forward.Layer.step_block
#print axioms ATL.Encoding.Listed.Forward.Layer.actions
#print axioms ATL.Encoding.Listed.Forward.Layer.input_le
#print axioms ATL.Encoding.Listed.Forward.Layer.aggregate
#print axioms ATL.Encoding.Listed.Forward.Layer.single
#print axioms ATL.Encoding.Listed.Forward.Layer.result
#print axioms ATL.Encoding.Listed.Forward.Layer.size
#print axioms ATL.Encoding.Listed.Forward.Layer.monotone
#print axioms ATL.Encoding.Listed.Forward.Layer.blocks
#print axioms ATL.Encoding.Listed.Forward.Layer.charge
#print axioms ATL.Encoding.Listed.Forward.Layer.layers
#print axioms ATL.Encoding.Listed.Forward.Layer.unary_append
#print axioms ATL.Encoding.Listed.Forward.Layer.header
#print axioms ATL.Encoding.Listed.Forward.Layer.grow
#print axioms ATL.Encoding.Listed.Forward.Layer.measure
#print axioms ATL.Encoding.Listed.Forward.Layer.code
#print axioms ATL.Encoding.Listed.Forward.Layer.payload
#print axioms ATL.Encoding.Listed.Forward.Layer.first
#print axioms ATL.Encoding.Listed.Forward.Layer.physical
#print axioms ATL.Encoding.Listed.Forward.Layer.flip
#print axioms ATL.Encoding.Listed.Forward.Layer.reverse_marks
#print axioms ATL.Encoding.Listed.Forward.Layer.reversed
#print axioms ATL.Encoding.Listed.Forward.Layer.product
#print axioms ATL.Encoding.Listed.Forward.Layer.generated
#print axioms ATL.Encoding.Listed.Forward.Layer.chunk_length
#print axioms ATL.Encoding.Listed.Forward.Layer.split
#print axioms ATL.Encoding.Listed.Forward.Layer.record
#print axioms ATL.Encoding.Listed.Forward.Layer.records
#print axioms ATL.Encoding.Listed.Forward.Layer.clear
#print axioms ATL.Encoding.Listed.Forward.Layer.erase
#print axioms ATL.Encoding.Listed.Forward.Layer.swap
#print axioms ATL.Encoding.Listed.Forward.Layer.layer
#print axioms ATL.Encoding.Listed.Forward.Local.add
#print axioms ATL.Encoding.Listed.Forward.Local.fixed
#print axioms ATL.Encoding.Listed.Forward.Local.extend
#print axioms ATL.Encoding.Listed.Forward.Local.agrees
#print axioms ATL.Encoding.Listed.Forward.Local.double
#print axioms ATL.Encoding.Listed.Forward.Local.simulation
#print axioms ATL.Encoding.Listed.Forward.Ticket.exact_cost
#print axioms ATL.Encoding.Listed.Forward.Ticket.limit
#print axioms ATL.Encoding.Listed.Forward.Ticket.directory
#print axioms ATL.Encoding.Listed.Forward.Ticket.aggregate
#print axioms ATL.Encoding.Listed.Forward.Ticket.setup_eq
#print axioms ATL.Encoding.Listed.Forward.Ticket.drive_eq
#print axioms ATL.Encoding.Listed.Forward.Ticket.record
#print axioms ATL.Encoding.Listed.Forward.Ticket.turn
#print axioms ATL.Encoding.Listed.Forward.Ticket.before
#print axioms ATL.Encoding.Listed.Forward.Ticket.ready
#print axioms ATL.Encoding.Listed.Forward.Ticket.first
#print axioms ATL.Encoding.Listed.Forward.Ticket.physical
#print axioms ATL.Encoding.Listed.Forward.Ticket.measure
#print axioms ATL.Encoding.Listed.Forward.Ticket.copy
#print axioms ATL.Encoding.Listed.Forward.Ticket.write
#print axioms ATL.Encoding.Listed.Forward.Ticket.restore
#print axioms ATL.Encoding.Listed.Forward.Ticket.carry
#print axioms ATL.Encoding.Listed.Forward.Ticket.batch
#print axioms ATL.Encoding.Listed.Forward.Ticket.bounds
#print axioms ATL.Encoding.Listed.Forward.Ticket.sharp
#print axioms ATL.Encoding.Listed.Forward.Ticket.rejection
#print axioms ATL.Encoding.Listed.Forward.Ticket.success
#print axioms ATL.Encoding.Listed.Forward.Ticket.initial
#print axioms ATL.Encoding.Listed.Forward.Ticket.digits
#print axioms ATL.Encoding.Listed.Forward.Ticket.fit
#print axioms ATL.Encoding.Listed.Forward.Ticket.succ
#print axioms ATL.Encoding.Listed.Forward.Ticket.start
#print axioms ATL.Encoding.Listed.Forward.Ticket.drive_valid
#print axioms ATL.Encoding.Listed.Forward.Ticket.assemble_eq
#print axioms ATL.Encoding.Listed.Forward.Ticket.same
#print axioms ATL.Encoding.Listed.Forward.RowMachine.players
#print axioms ATL.Encoding.Listed.Forward.RowMachine.fields_le
#print axioms ATL.Encoding.Listed.Forward.RowMachine.aggregate
#print axioms ATL.Encoding.Listed.Forward.RowMachine.split
#print axioms ATL.Encoding.Listed.Forward.RowMachine.tag_local
#print axioms ATL.Encoding.Listed.Forward.RowMachine.menu_local
#print axioms ATL.Encoding.Listed.Forward.RowMachine.next
#print axioms ATL.Encoding.Listed.Forward.RowMachine.short
#print axioms ATL.Encoding.Listed.Forward.RowMachine.exact_batch
#print axioms ATL.Encoding.Listed.Forward.RowMachine.bounds
#print axioms ATL.Encoding.Listed.Forward.RowMachine.valid
#print axioms ATL.Encoding.Listed.Forward.RowMachine.sharp
#print axioms ATL.Encoding.Listed.Forward.RowMachine.generate
#print axioms ATL.Encoding.Listed.Forward.RowMachine.frame
#print axioms ATL.Encoding.Listed.Forward.RowMachine.last
#print axioms ATL.Encoding.Listed.Forward.RowMachine.scan
#print axioms ATL.Encoding.Listed.Forward.RowMachine.erase
#print axioms ATL.Encoding.Listed.Forward.RowMachine.clear
#print axioms ATL.Encoding.Listed.Forward.RowMachine.erase_all
#print axioms ATL.Encoding.Listed.Forward.RowMachine.add
#print axioms ATL.Encoding.Listed.Forward.RowMachine.fixed
#print axioms ATL.Encoding.Listed.Forward.RowMachine.dispatch
#print axioms ATL.Encoding.Listed.Forward.RowMachine.local_call
#print axioms ATL.Encoding.Listed.Forward.RowMachine.gen_step
#print axioms ATL.Encoding.Listed.Forward.RowMachine.tag_step
#print axioms ATL.Encoding.Listed.Forward.RowMachine.emit_step
#print axioms ATL.Encoding.Listed.Forward.RowMachine.remaining
#print axioms ATL.Encoding.Listed.Forward.RowMachine.call
#print axioms ATL.Encoding.Listed.Forward.RowMachine.before
#print axioms ATL.Encoding.Listed.Forward.RowMachine.complete
#print axioms ATL.Encoding.Listed.Forward.RowMachine.first
#print axioms ATL.Encoding.Listed.Forward.RowMachine.read_place
#print axioms ATL.Encoding.Listed.Forward.RowMachine.parallel
#print axioms ATL.Encoding.Listed.Forward.RowMachine.double
#print axioms ATL.Encoding.Listed.Forward.RowMachine.labels
#print axioms ATL.Encoding.Listed.Forward.RowMachine.reverse
#print axioms ATL.Encoding.Listed.Forward.RowMachine.duplicate
#print axioms ATL.Encoding.Listed.Forward.RowMachine.prepare
#print axioms ATL.Encoding.Listed.Forward.RowMachine.even
#print axioms ATL.Encoding.Listed.Forward.RowMachine.successor
#print axioms ATL.Encoding.Listed.Forward.RowMachine.odd
#print axioms ATL.Encoding.Listed.Forward.RowMachine.observation
#print axioms ATL.Encoding.Listed.Forward.RowMachine.physical
#print axioms ATL.Encoding.Listed.Forward.RowMachine.agrees
#print axioms ATL.Encoding.Listed.Forward.RowMachine.rejection
#print axioms ATL.Encoding.Listed.Forward.RowMachine.success
#print axioms ATL.Encoding.Listed.Forward.RowMachine.valid_report
#print axioms ATL.Encoding.Listed.Forward.RowMachine.threshold
#print axioms ATL.Encoding.Listed.Forward.RowMachine.same
#print axioms ATL.Encoding.Listed.Forward.Feed.aggregate
#print axioms ATL.Encoding.Listed.Forward.Feed.add
#print axioms ATL.Encoding.Listed.Forward.Feed.charge
#print axioms ATL.Encoding.Listed.Forward.Feed.cost
#print axioms ATL.Encoding.Listed.Forward.Feed.bound
#print axioms ATL.Encoding.Listed.Forward.Feed.batch
#print axioms ATL.Encoding.Listed.Forward.Feed.address
#print axioms ATL.Encoding.Listed.Forward.Feed.labels
#print axioms ATL.Encoding.Listed.Forward.Feed.mask
#print axioms ATL.Encoding.Listed.Forward.Feed.width
#print axioms ATL.Encoding.Listed.Forward.Feed.restore
#print axioms ATL.Encoding.Listed.Forward.Feed.begin_row
#print axioms ATL.Encoding.Listed.Forward.Feed.fixed
#print axioms ATL.Encoding.Listed.Forward.Feed.first
#print axioms ATL.Encoding.Listed.Forward.Feed.suffix
#print axioms ATL.Encoding.Listed.Forward.Feed.fits
#print axioms ATL.Encoding.Listed.Forward.Feed.execution
#print axioms ATL.Encoding.Listed.Forward.Feed.final_value
#print axioms ATL.Encoding.Listed.Forward.Feed.dispatch
#print axioms ATL.Encoding.Listed.Forward.Feed.shortcut
#print axioms ATL.Encoding.Listed.Forward.Feed.duration
#print axioms ATL.Encoding.Listed.Forward.Feed.call
#print axioms ATL.Encoding.Listed.Forward.Feed.reset
#print axioms ATL.Encoding.Listed.Forward.Feed.players
#print axioms ATL.Encoding.Listed.Forward.Feed.menus
#print axioms ATL.Encoding.Listed.Forward.Feed.copy
#print axioms ATL.Encoding.Listed.Forward.Feed.back
#print axioms ATL.Encoding.Listed.Forward.Feed.erase
#print axioms ATL.Encoding.Listed.Forward.Feed.move
#print axioms ATL.Encoding.Listed.Forward.Feed.digit
#print axioms ATL.Encoding.Listed.Forward.Feed.read_place
#print axioms ATL.Encoding.Listed.Forward.Feed.parallel
#print axioms ATL.Encoding.Listed.Forward.Feed.double
#print axioms ATL.Encoding.Listed.Forward.Feed.destination
#print axioms ATL.Encoding.Listed.Forward.Feed.row
#print axioms ATL.Encoding.Listed.Forward.Feed.even
#print axioms ATL.Encoding.Listed.Forward.Feed.successor
#print axioms ATL.Encoding.Listed.Forward.Feed.odd
#print axioms ATL.Encoding.Listed.Forward.Feed.observation
#print axioms ATL.Encoding.Listed.Forward.Feed.physical
#print axioms ATL.Encoding.Listed.Forward.Feed.lower
#print axioms ATL.Encoding.Listed.Forward.Feed.sharp
#print axioms ATL.Encoding.Listed.Forward.Feed.rejection
#print axioms ATL.Encoding.Listed.Forward.Feed.success
#print axioms ATL.Encoding.Listed.Forward.Feed.agrees
#print axioms ATL.Encoding.Listed.Forward.Feed.sufficient
#print axioms ATL.Encoding.Listed.Forward.Feed.collected
#print axioms ATL.Encoding.Listed.Forward.Feed.ok
#print axioms ATL.Encoding.Listed.Forward.Feed.same
#print axioms ATL.Encoding.Listed.Forward.Census.row_le
#print axioms ATL.Encoding.Listed.Forward.Census.aggregate
#print axioms ATL.Encoding.Listed.Forward.Census.take
#print axioms ATL.Encoding.Listed.Forward.Census.restore
#print axioms ATL.Encoding.Listed.Forward.Census.destinations
#print axioms ATL.Encoding.Listed.Forward.Census.before
#print axioms ATL.Encoding.Listed.Forward.Census.execution
#print axioms ATL.Encoding.Listed.Forward.Census.physical
#print axioms ATL.Encoding.Listed.Forward.Census.reset
#print axioms ATL.Encoding.Listed.Forward.Census.players
#print axioms ATL.Encoding.Listed.Forward.Census.menus
#print axioms ATL.Encoding.Listed.Forward.Census.multiply
#print axioms ATL.Encoding.Listed.Forward.Census.back
#print axioms ATL.Encoding.Listed.Forward.Census.erase
#print axioms ATL.Encoding.Listed.Forward.Census.move
#print axioms ATL.Encoding.Listed.Forward.Census.digit
#print axioms ATL.Encoding.Listed.Forward.Census.batch
#print axioms ATL.Encoding.Listed.Forward.Census.rewind
#print axioms ATL.Encoding.Listed.Forward.Census.rows
#print axioms ATL.Encoding.Listed.Forward.Census.labels
#print axioms ATL.Encoding.Listed.Forward.Census.mask
#print axioms ATL.Encoding.Listed.Forward.Census.row
#print axioms ATL.Encoding.Listed.Forward.Census.bound
#print axioms ATL.Encoding.Listed.Forward.Census.rejection
#print axioms ATL.Encoding.Listed.Forward.Census.success
#print axioms ATL.Encoding.Listed.Forward.Census.read_eq
#print axioms ATL.Encoding.Listed.Forward.Census.count_eq
#print axioms ATL.Encoding.Listed.Forward.Census.process_eq
#print axioms ATL.Encoding.Listed.Forward.Census.same
#print axioms ATL.Encoding.Listed.Forward.Local.halt
#print axioms ATL.Encoding.Listed.Forward.Local.successor
#print axioms ATL.Encoding.Listed.Forward.Local.odd
#print axioms ATL.Encoding.Listed.Forward.Local.observation
#print axioms ATL.Encoding.Listed.Forward.Local.physical
#print axioms ATL.Encoding.Listed.Forward.Gauge.width
#print axioms ATL.Encoding.Listed.Forward.Gauge.address
#print axioms ATL.Encoding.Listed.Forward.Gauge.reverse
#print axioms ATL.Encoding.Listed.Forward.Gauge.back
#print axioms ATL.Encoding.Listed.Forward.Gauge.carry
#print axioms ATL.Encoding.Listed.Forward.Gauge.one
#print axioms ATL.Encoding.Listed.Forward.Gauge.loop
#print axioms ATL.Encoding.Listed.Forward.Gauge.cost_le
#print axioms ATL.Encoding.Listed.Forward.Gauge.last
#print axioms ATL.Encoding.Listed.Forward.Gauge.minimal
#print axioms ATL.Encoding.Listed.Forward.Gauge.padded
#print axioms ATL.Encoding.Listed.Forward.Gauge.restore
#print axioms ATL.Encoding.Listed.Forward.Gauge.return_marks
#print axioms ATL.Encoding.Listed.Forward.Gauge.emit
#print axioms ATL.Encoding.Listed.Forward.Gauge.width_out
#print axioms ATL.Encoding.Listed.Forward.Local.trace
#print axioms ATL.Encoding.Listed.Forward.Local.segment
#print axioms ATL.Encoding.Listed.Forward.Prime.execution
#print axioms ATL.Encoding.Listed.Forward.Prime.physical
#print axioms ATL.Encoding.Listed.Forward.Prime.width_le
#print axioms ATL.Encoding.Listed.Forward.Prime.address_le
#print axioms ATL.Encoding.Listed.Forward.Prime.aggregate
#print axioms ATL.Encoding.Listed.Forward.Prime.source_step
#print axioms ATL.Encoding.Listed.Forward.Prime.count_step
#print axioms ATL.Encoding.Listed.Forward.Prime.target_step
#print axioms ATL.Encoding.Listed.Forward.Prime.address_step
#print axioms ATL.Encoding.Listed.Forward.Prime.readWidth
#print axioms ATL.Encoding.Listed.Forward.Prime.measure
#print axioms ATL.Encoding.Listed.Forward.Prime.targetWidth
#print axioms ATL.Encoding.Listed.Forward.Prime.seed
#print axioms ATL.Encoding.Listed.Forward.Prime.release
#print axioms ATL.Encoding.Listed.Forward.Prime.entry
#print axioms ATL.Encoding.Listed.Forward.Prime.run_eq
#print axioms ATL.Encoding.Listed.Forward.Prime.ok
#print axioms ATL.Encoding.Listed.Forward.Prime.same
#print axioms ATL.Encoding.Listed.Forward.Prime.bound
#print axioms ATL.Encoding.Listed.Forward.Pilot.gauge_step
#print axioms ATL.Encoding.Listed.Forward.Pilot.players
#print axioms ATL.Encoding.Listed.Forward.Pilot.atoms
#print axioms ATL.Encoding.Listed.Forward.Pilot.states
#print axioms ATL.Encoding.Listed.Forward.Pilot.width
#print axioms ATL.Encoding.Listed.Forward.Pilot.raw
#print axioms ATL.Encoding.Listed.Forward.Pilot.execution
#print axioms ATL.Encoding.Listed.Forward.Pilot.bound
#print axioms ATL.Encoding.Listed.Forward.Pilot.point
#print axioms ATL.Encoding.Listed.Forward.Pilot.restore
#print axioms ATL.Encoding.Listed.Forward.Pilot.before
#print axioms ATL.Encoding.Listed.Forward.Preamble.execution
#print axioms ATL.Encoding.Listed.Forward.Preamble.limits
#print axioms ATL.Encoding.Listed.Forward.Preamble.bound
#print axioms ATL.Encoding.Listed.Forward.Preamble.zero
#print axioms ATL.Encoding.Listed.Forward.Preamble.write
#print axioms ATL.Encoding.Listed.Forward.Preamble.back
#print axioms ATL.Encoding.Listed.Forward.Preamble.carry
#print axioms ATL.Encoding.Listed.Forward.Preamble.one
#print axioms ATL.Encoding.Listed.Forward.Preamble.capacity
#print axioms ATL.Encoding.Listed.Forward.Preamble.keys
#print axioms ATL.Encoding.Listed.Forward.Preamble.flip
#print axioms ATL.Encoding.Listed.Forward.Preamble.pad
#print axioms ATL.Encoding.Listed.Forward.Preamble.erase
#print axioms ATL.Encoding.Listed.Forward.Preamble.complete
#print axioms ATL.Encoding.Listed.Forward.Preamble.ordered
#print axioms ATL.Encoding.Listed.Forward.Preamble.identity
#print axioms ATL.Encoding.Listed.Forward.Preamble.final_le
#print axioms ATL.Encoding.Listed.Forward.Preamble.join
#print axioms ATL.Encoding.Listed.Forward.Preamble.restore
#print axioms ATL.Encoding.Listed.Forward.Preamble.send
#print axioms ATL.Encoding.Listed.Forward.Preamble.mono
#print axioms ATL.Encoding.Listed.Forward.Preamble.leading
#print axioms ATL.Encoding.Listed.Forward.Preamble.extend
#print axioms ATL.Encoding.Listed.Forward.Preamble.point
#print axioms ATL.Encoding.Listed.Forward.Engine.size
#print axioms ATL.Encoding.Listed.Forward.Engine.setup_le
#print axioms ATL.Encoding.Listed.Forward.Engine.aggregate
#print axioms ATL.Encoding.Listed.Forward.Engine.header_step
#print axioms ATL.Encoding.Listed.Forward.Engine.count_step
#print axioms ATL.Encoding.Listed.Forward.Engine.emit_step
#print axioms ATL.Encoding.Listed.Forward.Engine.directory_step
#print axioms ATL.Encoding.Listed.Forward.Engine.add
#print axioms ATL.Encoding.Listed.Forward.Engine.fixed
#print axioms ATL.Encoding.Listed.Forward.Engine.framed
#print axioms ATL.Encoding.Listed.Forward.Engine.appended
#print axioms ATL.Encoding.Listed.Forward.Engine.rows
#print axioms ATL.Encoding.Listed.Forward.Engine.execution
#print axioms ATL.Encoding.Listed.Forward.Engine.sharp
#print axioms ATL.Encoding.Listed.Forward.Engine.double
#print axioms ATL.Encoding.Listed.Forward.Engine.trace
#print axioms ATL.Encoding.Listed.Forward.Engine.segment
#print axioms ATL.Encoding.Listed.Forward.Engine.split
#print axioms ATL.Encoding.Listed.Forward.Engine.resume
#print axioms ATL.Encoding.Listed.Forward.Engine.load
#print axioms ATL.Encoding.Listed.Forward.Engine.prepare
#print axioms ATL.Encoding.Listed.Forward.Engine.writePrefix
#print axioms ATL.Encoding.Listed.Forward.Engine.start
#print axioms ATL.Encoding.Listed.Forward.Engine.even
#print axioms ATL.Encoding.Listed.Forward.Engine.successor
#print axioms ATL.Encoding.Listed.Forward.Engine.odd
#print axioms ATL.Encoding.Listed.Forward.Engine.observation
#print axioms ATL.Encoding.Listed.Forward.Engine.physical
#print axioms ATL.Encoding.Listed.Forward.Engine.dictionary
#print axioms ATL.Encoding.Listed.Forward.Engine.references
#print axioms ATL.Encoding.Listed.Forward.Engine.transfer
#print axioms ATL.Encoding.Listed.Forward.Engine.output
#print axioms ATL.Encoding.Listed.Forward.Engine.length
#print axioms ATL.Encoding.Listed.Forward.Engine.success
#print axioms ATL.Encoding.Listed.Forward.Engine.projections
#print axioms ATL.Encoding.Listed.Forward.Engine.agrees
#print axioms ATL.Encoding.Listed.Forward.Engine.sufficient
#print axioms ATL.Encoding.Listed.Forward.Engine.same
#print axioms ATL.Encoding.Listed.Forward.Engine.rejection
#print axioms ATL.Encoding.Listed.Forward.Measure.charges
#print axioms ATL.Encoding.Listed.Forward.Measure.fields
#print axioms ATL.Encoding.Listed.Forward.Measure.directory
#print axioms ATL.Encoding.Listed.Forward.Measure.feed
#print axioms ATL.Encoding.Listed.Forward.Measure.layers
#print axioms ATL.Encoding.Listed.Forward.Measure.visits
#print axioms ATL.Encoding.Listed.Forward.Measure.row
#print axioms ATL.Encoding.Listed.Forward.Measure.sharp
#print axioms ATL.Encoding.Listed.Forward.Measure.digits
#print axioms ATL.Encoding.Listed.Forward.Measure.raw
#print axioms ATL.Encoding.Listed.Forward.Measure.bound
#print axioms ATL.Encoding.Listed.Forward.Measure.scans
#print axioms ATL.Encoding.Listed.Forward.Measure.factor
#print axioms ATL.Encoding.Listed.Forward.Measure.census
#print axioms ATL.Encoding.Listed.Forward.Measure.fixedSharp
#print axioms ATL.Encoding.Listed.Forward.Measure.stress
#print axioms ATL.Encoding.Listed.Forward.Measure.singleCount
#print axioms ATL.Encoding.Listed.Forward.Measure.signature
#print axioms ATL.Encoding.Listed.Forward.Measure.preamble
#print axioms ATL.Encoding.Listed.Forward.Measure.setup
#print axioms ATL.Encoding.Listed.Forward.Measure.ticks
#print axioms ATL.Encoding.Listed.Forward.Measure.cubic
#print axioms ATL.Encoding.Listed.Forward.Measure.fixed
#print axioms ATL.Encoding.Listed.Forward.Measure.physical
#print axioms ATL.Encoding.Listed.Forward.Measure.packed
#print axioms ATL.Encoding.Listed.Forward.Measure.cancel
#print axioms ATL.Encoding.Listed.Forward.Measure.transfer
#print axioms ATL.Encoding.Listed.Forward.Measure.triangle
#print axioms ATL.Encoding.Listed.Forward.Measure.payload
#print axioms ATL.Encoding.Listed.Forward.Measure.count
#print axioms ATL.Encoding.Listed.Forward.Measure.arities
#print axioms ATL.Encoding.Listed.Forward.Measure.widths
#print axioms ATL.Encoding.Listed.Forward.Measure.volume
#print axioms ATL.Encoding.Listed.Forward.Measure.scale
#print axioms ATL.Encoding.Listed.Forward.Measure.localChoices
#print axioms ATL.Encoding.Listed.Forward.Bare.comparison
#print axioms ATL.Encoding.Listed.Forward.Bare.fixedSignature
#print axioms ATL.Encoding.Listed.Forward.Bare.directoryRun
#print axioms ATL.Encoding.Listed.Forward.Bare.appendRows
#print axioms ATL.Encoding.Listed.Forward.Bare.readGame_iff
#print axioms ATL.Encoding.Listed.Forward.Bare.inputBits
#print axioms ATL.Encoding.Listed.Forward.Bare.read_source
#print axioms ATL.Encoding.Listed.Forward.Bare.word
#print axioms ATL.Encoding.Listed.Forward.Bare.execution
#print axioms ATL.Encoding.Listed.Forward.Bare.independent
#print axioms ATL.Encoding.Listed.Forward.Bare.size
#print axioms ATL.Encoding.Listed.Forward.Bare.correct
#print axioms ATL.Encoding.Listed.Forward.Bare.pilot
#print axioms ATL.Encoding.Listed.Forward.Bare.setup
#print axioms ATL.Encoding.Listed.Forward.Bare.runPrime
#print axioms ATL.Encoding.Listed.Forward.Bare.input
#print axioms ATL.Encoding.Listed.Forward.Bare.output
#print axioms ATL.Encoding.Listed.Forward.Bare.census
#print axioms ATL.Encoding.Listed.Forward.Bare.read_iff
#print axioms ATL.Encoding.Listed.Forward.Bare.encoded
#print axioms ATL.Encoding.Listed.Forward.Bare.read_result
#print axioms ATL.Encoding.Listed.Forward.Bare.physical
#print axioms ATL.Encoding.Listed.Forward.Bare.model
#print axioms ATL.Encoding.Listed.Forward.Gate.advance
#print axioms ATL.Encoding.Listed.Forward.Gate.reject
#print axioms ATL.Encoding.Listed.Forward.Gate.accept
#print axioms ATL.Encoding.Listed.Forward.Gate.add
#print axioms ATL.Encoding.Listed.Forward.Gate.one
#print axioms ATL.Encoding.Listed.Forward.Gate.backward
#print axioms ATL.Encoding.Listed.Forward.Gate.handoff
#print axioms ATL.Encoding.Listed.Forward.Gate.engine
#print axioms ATL.Encoding.Listed.Forward.Gate.fixed
#print axioms ATL.Encoding.Listed.Forward.Gate.first
#print axioms ATL.Encoding.Listed.Forward.Gate.rejected
#print axioms ATL.Encoding.Listed.Forward.Gate.length
#print axioms ATL.Encoding.Listed.Forward.Gate.cubic
#print axioms ATL.Encoding.Listed.Forward.Gate.loadedModel
#print axioms ATL.Encoding.Listed.Forward.Gate.modelHalt
#print axioms ATL.Encoding.Listed.Forward.Gate.seekRun
#print axioms ATL.Encoding.Listed.Forward.Gate.turn
#print axioms ATL.Encoding.Listed.Forward.Gate.push
#print axioms ATL.Encoding.Listed.Forward.Gate.started
#print axioms ATL.Encoding.Listed.Forward.Gate.accepted
#print axioms ATL.Encoding.Listed.Forward.Gate.complete
#print axioms ATL.Encoding.Listed.Forward.Gate.sextic
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.subtract
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.countdown
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.clear
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.rewind
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.load
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Steps.join
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.once
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.marks_succ
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.breakdown
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.field_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.traversal
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.charge_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.linear_cursor
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.arbitrary
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.dispatch
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.segment
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.cursor
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.erasure
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.native
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.save_nil
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.save_append
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.header
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.size
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.reset
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.bits
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.wire
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.project
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.restore
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.solo
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.inspections
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.output_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.oneId
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.payload
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.proposal
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.push_append
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.skip
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.scan
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.realize
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.double
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.physical
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.selector
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Pipe.scale
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Pipe.bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Pipe.monotone
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Pipe.exponential
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Pipe.valid
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.fee_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.fee_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.path_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.sum_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.first
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.physical
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.join
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.more
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.stays
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.lift
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Pipe.first
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Pipe.physical
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.carry
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.increment
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.addition_time
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.increase
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Pipe.ignores
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Pipe.prepStep
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Pipe.genStep
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Pipe.batchStep
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Prep.join
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Prep.more
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Prep.lift
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Prep.header
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.length
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.one
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.all
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.order
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Prep.first
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Prep.subtotal
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Prep.bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Prep.single
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Prep.walk
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Prep.exactInput
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Prep.flip
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.single
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Batch.walk
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.word_value
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.representation
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.ones
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.wrap
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.reverse_marks
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.members
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.distinct
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.compare
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.back
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.width
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.one
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.take_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.descend
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.all
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.arity
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.present
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.bits_present
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.checked
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.oneGroup
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.groups
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.join
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.more
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.payload
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.header
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.proposal
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.group
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.physical
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.unused
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.duplicate
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.reset
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.emit
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.sub
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.rewind
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.round
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.cap
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.first
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.correct
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.field_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.selected_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.inject
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.allowed
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.matched
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.singleton
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Resolve.grade
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Reader.active
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Reader.fixed
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Reader.first
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.power
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.reduced
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.outputCell
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.comparison
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.erase
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.reverse
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.transfer
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.resolve
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.add
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.join
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.more
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Cut.stays
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Cut.same
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Cut.first
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.count
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.reset
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.cut
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.menus
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.arities
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.write
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.flip
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.inverse
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.length
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.dense
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.generate
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.input
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.output
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.before
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.stable
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.first
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.players
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.atoms
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.states
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.gauge
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.point
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.restore
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.segment
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.gaugeStep
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.cutStep
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.pipeStep
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.resolveStep
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.unary_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.double
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.even
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.successor
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.visible
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.observation
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.physical
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.header
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.labels
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.back
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.scale
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.pipe_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.resolve_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.row_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Reader.add
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Reader.seekRun
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Reader.turn
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Reader.put
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Reader.backward
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.single
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.rows
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.target
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.overhead
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.subtotal
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.onBits
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.onLists
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.table_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.bits
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.width_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.local_size
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.scales
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.add
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.join
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.more
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.dictionary
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.cubic
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.labels
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.refillLabels
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.count
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.refill
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.cutStep
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.cut
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.index
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.reset
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.sub
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.back
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.countdown
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.before
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.stable
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.first
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.segment
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.gaugeStep
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.players
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.atoms
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.states
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.keys
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.keyWidth
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.stateWidth
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.splitTable
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.lookup
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.single
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.double
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.even
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.successor
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.odd
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.observation
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.physical
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.point
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.restore
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.header
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.walk_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.fee_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.fees_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.setup_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.scan
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.scan_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.visit
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.seek
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.restoreDir
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.menus
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.labelBits
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.clear
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.send
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.erase
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.rewind
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.refs
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.recover
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.splitRefs
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.flip
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.rows
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.input_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.result_eq
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.size
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.setup
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.fixedSignature
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.comparison
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.later
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.front
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.back
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.launch
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.first
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.dense
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.width_product
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.active
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.growth
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.output_le
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.inputSize
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.outputSize
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.no_uniform_cube
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.fixedSharp
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.priced
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.uniform
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.prefix_bounds
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full.cubic_iff
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.entries_floor
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.frame_bound
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.exponential_iff
#print axioms ATL.Model.Refinement.mono
#print axioms ATL.Model.Refinement.down
#print axioms ATL.Model.Refinement.labels
#print axioms ATL.Model.Refinement.stable
#print axioms ATL.Model.Refinement.survives
#print axioms ATL.Model.Refinement.closed
#print axioms ATL.Model.Refinement.greatest
#print axioms ATL.Model.Refinement.simulation
#print axioms ATL.Model.Refinement.bisimulation
#print axioms ATL.Model.Refinement.stopped
#print axioms ATL.Model.Refinement.finite
#print axioms ATL.Model.Refinement.oneWay
#print axioms ATL.Model.Refinement.twoWay
#print axioms ATL.Model.Refinement.positive
#print axioms ATL.Model.Refinement.agreement
#print axioms ATL.Model.Refinement.allCoalitions
#print axioms ATL.Model.Refinement.specified
#print axioms ATL.PairRefinement.mem
#print axioms ATL.PairRefinement.length
#print axioms ATL.PairRefinement.stable
#print axioms ATL.PairRefinement.rectangle
#print axioms ATL.FiniteCGS.side_covers
#print axioms ATL.FiniteCGS.product_split
#print axioms ATL.FiniteCGS.side_length
#print axioms ATL.Encoding.Listed.Relation.accepted_iff
#print axioms ATL.Encoding.Listed.Relation.represents
#print axioms ATL.Encoding.Listed.Relation.rejected
#print axioms ATL.Encoding.Listed.Relation.returns
#print axioms ATL.Encoding.Listed.Relation.correct
#print axioms ATL.Encoding.Listed.Relation.reads
#print axioms ATL.Encoding.Listed.Relation.product_le
#print axioms ATL.Encoding.Listed.Relation.row_le
#print axioms ATL.Encoding.Listed.Relation.count_le
#print axioms ATL.Encoding.Listed.Relation.probes_le
#print axioms ATL.RelationCheck.initial
#print axioms ATL.RelationCheck.rounds
#print axioms ATL.RelationCheck.decide_simulation
#print axioms ATL.RelationCheck.decide_bisimulation
#print axioms ATL.RelationCheck.correct
#print axioms ATL.RelationCheck.optional
#print axioms ATL.RelationCheck.at_tabulate
#print axioms ATL.RelationCheck.pair_reads
#print axioms ATL.RelationCheck.every_eq
#print axioms ATL.RelationCheck.some_eq
#print axioms ATL.RelationCheck.matchesAt_eq
#print axioms ATL.RelationCheck.reply_reads
#print axioms ATL.RelationCheck.move_reads
#print axioms ATL.RelationCheck.reads
#print axioms ATL.RelationCheck.represents_move
#print axioms ATL.RelationCheck.faithful
#print axioms ATL.RelationCheck.proposal_mass
#print axioms ATL.RelationCheck.prepared
#print axioms ATL.RelationCheck.scale
#print axioms ATL.RelationCheck.total_reads
#print axioms ATL.RelationCheck.volume_eq
#print axioms ATL.RelationCheck.explicit_reads
#print axioms ATL.Encoding.Listed.Signature.label_bound
#print axioms ATL.Encoding.Listed.Signature.output_bound
#print axioms ATL.Encoding.Listed.Signature.beyond
#print axioms ATL.Encoding.Listed.Signature.ticks
#print axioms ATL.Encoding.Listed.Signature.layer_mem
#print axioms ATL.Encoding.Listed.Signature.shorter_mem
#print axioms ATL.Encoding.Listed.Signature.layer_size
#print axioms ATL.Encoding.Listed.Signature.shorter_size
#print axioms ATL.Encoding.Listed.Signature.distinct
#print axioms ATL.Encoding.Listed.Signature.missing
#print axioms ATL.Encoding.Listed.Signature.legal
#print axioms ATL.Encoding.Listed.Signature.reduced
#print axioms ATL.Encoding.Listed.Signature.set_size
#print axioms ATL.Encoding.Listed.Signature.game_size
#print axioms ATL.Encoding.Listed.Signature.player_floor
#print axioms ATL.Encoding.Listed.Signature.single_reduced
#print axioms ATL.Encoding.Listed.Signature.single_size_exact
#print axioms ATL.Encoding.Listed.Signature.player_sharp
#print axioms ATL.Encoding.Listed.Signature.universal
#print axioms ATL.Encoding.Listed.Signature.raw_exact
#print axioms ATL.Encoding.Listed.Signature.uniform
#print axioms ATL.Encoding.Listed.Signature.sharp
#print axioms ATL.Encoding.Listed.Relation.run_eq
#print axioms ATL.Encoding.Listed.Relation.run_price
#print axioms ATL.Encoding.Listed.Relation.erase_meter
#print axioms ATL.Encoding.Listed.Relation.fixed_word
#print axioms ATL.Encoding.Listed.Relation.encoded
#print axioms ATL.Encoding.Listed.Relation.rejection
#print axioms ATL.Encoding.Listed.Relation.yes
#print axioms ATL.Encoding.Listed.Relation.no
#print axioms ATL.Encoding.Listed.Relation.verdict
#print axioms ATL.Encoding.Listed.Relation.body_length
#print axioms ATL.Encoding.Listed.Relation.length
#print axioms ATL.Encoding.Listed.Relation.small
#print axioms ATL.Encoding.Listed.Relation.both
#print axioms ATL.Encoding.Listed.Relation.probe_bound
#print axioms ATL.Encoding.Listed.Relation.limited_eq
#print axioms ATL.Encoding.Listed.Relation.over
#print axioms ATL.Encoding.Listed.Relation.all_words
#print axioms ATL.Encoding.Listed.Relation.limited_iff
#print axioms ATL.Encoding.Listed.Relation.batch_eq
#print axioms ATL.Encoding.Listed.Relation.batch_cells
#print axioms ATL.Encoding.Listed.Relation.bill_bound
#print axioms ATL.Encoding.Listed.Relation.batch_bound
#print axioms ATL.Encoding.Listed.Relation.data_eq
#print axioms ATL.Encoding.Listed.Relation.ok_eq
#print axioms ATL.Encoding.Listed.Relation.breakdown
#print axioms ATL.Encoding.Listed.Relation.per_le
#print axioms ATL.Encoding.Listed.Relation.evaluations
#print axioms ATL.Encoding.Listed.Relation.setup_le
#print axioms ATL.Encoding.Listed.Relation.solve_theory
#print axioms ATL.Encoding.Listed.Relation.valid_reduce
#print axioms ATL.Encoding.Listed.Relation.theory_reduce
#print axioms ATL.Encoding.Listed.Relation.solve_reduce
#print axioms ATL.Encoding.Listed.Relation.decoded
#print axioms ATL.Encoding.Listed.Relation.attempts
#print axioms ATL.Encoding.Listed.Relation.prefix_free
#print axioms ATL.Encoding.Listed.Relation.clean_growth
#print axioms ATL.Encoding.Listed.Relation.growth_frame
#print axioms ATL.Encoding.Listed.Relation.growth_size
#print axioms ATL.Encoding.Listed.Relation.growth_reads
#print axioms ATL.Encoding.Listed.Relation.growth_yes
#print axioms ATL.Encoding.Listed.Relation.scale_witness
#print axioms ATL.Encoding.Listed.Relation.no_uniform_polynomial
#print axioms ATL.Encoding.Listed.Serial.ordinary
#print axioms ATL.Encoding.Listed.Serial.legal_pair
#print axioms ATL.Encoding.Listed.Serial.match_iff
#print axioms ATL.Encoding.Listed.Serial.reflection
#print axioms ATL.Encoding.Listed.Serial.comparison
#print axioms ATL.Encoding.Listed.Serial.one_player
#print axioms ATL.Encoding.Listed.Serial.chosen
#print axioms ATL.Encoding.Listed.Serial.valid
#print axioms ATL.Encoding.Listed.Serial.edges
#print axioms ATL.Encoding.Listed.Serial.row_size
#print axioms ATL.Encoding.Listed.Serial.adjacency_size
#print axioms ATL.Encoding.Listed.Serial.totals
#print axioms ATL.Encoding.Listed.Serial.overhead
#print axioms ATL.Encoding.Listed.Serial.pair_size
#print axioms ATL.Encoding.Listed.Serial.linear
#print axioms ATL.Game.Ordinary.grand_outcome
#print axioms ATL.Game.Ordinary.empty_outcome
#print axioms ATL.Game.Ordinary.grand
#print axioms ATL.Game.Ordinary.empty
#print axioms ATL.Encoding.Listed.Relation.equal_masks
#print axioms ATL.Encoding.Listed.Relation.signed_correct
#print axioms ATL.Encoding.Listed.Relation.complement
#print axioms ATL.Encoding.Listed.Relation.compare_invalid
#print axioms ATL.Encoding.Listed.Relation.compare_true
#print axioms ATL.Encoding.Listed.Relation.mass_same
#print axioms ATL.Encoding.Listed.Relation.cost_same
#print axioms ATL.Encoding.Listed.Relation.signed_reads
#print axioms ATL.Encoding.Listed.Relation.signed_bound
#print axioms ATL.FixedCoalitionTest.permitted
#print axioms ATL.FixedCoalitionTest.dual_iff
#print axioms ATL.FixedCoalitionTest.reverse_rows
#print axioms ATL.FixedCoalitionTest.dual_failure
#print axioms ATL.FixedCoalitionTest.unavoidable_split
#print axioms ATL.FixedCoalitionTest.normal
#print axioms ATL.FixedCoalitionTest.separates
#print axioms ATL.Formula.supported_next
#print axioms ATL.Formula.opposite_next
#print axioms ATL.Model.Refinement.flip_inclusion
#print axioms ATL.Model.Refinement.inclusion_closed
#print axioms ATL.Model.Refinement.inclusion_iff
#print axioms ATL.Model.Refinement.next_suffices
#print axioms ATL.Model.Refinement.inclusion_round
#print axioms ATL.Model.Refinement.indexed_inclusion
#print axioms ATL.RelationCheck.Signed.same
#print axioms ATL.RelationCheck.Signed.semantics
#print axioms ATL.RelationCheck.Signed.decides
#print axioms ATL.Model.inclusion_forward
#print axioms ATL.Encoding.Listed.Relation.determined_result
#print axioms ATL.Encoding.Listed.Relation.turn_based
#print axioms ATL.Game.determined_of_controller
#print axioms ATL.Game.reverse_complement
#print axioms ATL.Model.determined_transfer
#print axioms ATL.Model.determined_iff
#print axioms ATL.Model.turn_based_source
#print axioms ATL.FixedCoalitionTest.turns
#print axioms ATL.FixedCoalitionTest.to_target
#print axioms ATL.FixedCoalitionTest.target_wins
#print axioms ATL.FixedCoalitionTest.wrong_side
#print axioms ATL.Game.restrict_replies
#print axioms ATL.Game.determined_iff_reverse
#print axioms ATL.Game.determined_iff_dual
#print axioms ATL.Encoding.Listed.Relation.Reader.dependentRun
#print axioms ATL.Encoding.Listed.Relation.Reader.clear
#print axioms ATL.Encoding.Listed.Relation.Reader.payloadRun
#print axioms ATL.Encoding.Listed.Relation.Reader.bodyRun
#print axioms ATL.Encoding.Listed.Relation.Reader.unwind
#print axioms ATL.Encoding.Listed.Relation.Reader.carry
#print axioms ATL.Encoding.Listed.Relation.Reader.buildRun
#print axioms ATL.Encoding.Listed.Relation.Reader.turn
#print axioms ATL.Encoding.Listed.Relation.Reader.width_le
#print axioms ATL.Encoding.Listed.Relation.Reader.ceiling_length
#print axioms ATL.Encoding.Listed.Relation.Reader.prepareRun
#print axioms ATL.Encoding.Listed.Relation.Reader.fixed
#print axioms ATL.Encoding.Listed.Relation.Reader.halted_wanted
#print axioms ATL.Encoding.Listed.Relation.Reader.firstOfTrace
#print axioms ATL.Encoding.Listed.Relation.Reader.first
#print axioms ATL.Encoding.Listed.Relation.Reader.polynomial
#print axioms ATL.Encoding.Listed.Relation.Reader.atDeadline
#print axioms ATL.Encoding.Listed.Relation.Reader.recover
#print axioms ATL.Encoding.Listed.Relation.Reader.reject
#print axioms ATL.Encoding.Listed.Relation.Reader.positive_eq
#print axioms ATL.Encoding.Listed.Relation.Reader.atoms
#print axioms ATL.Encoding.Listed.Relation.Reader.states
#print axioms ATL.Encoding.Listed.Relation.Reader.fuelRun
#print axioms ATL.Encoding.Listed.Relation.Reader.players
#print axioms ATL.Encoding.Listed.Relation.Reader.compareRun
#print axioms ATL.Encoding.Listed.Relation.Reader.collect
#print axioms ATL.Encoding.Listed.Relation.Reader.short
#print axioms ATL.Encoding.Listed.Relation.Reader.indexRun
#print axioms ATL.Encoding.Listed.Relation.Reader.vectorRun
#print axioms ATL.Encoding.Listed.Relation.Reader.maskRun
#print axioms ATL.Encoding.Listed.Relation.Reader.labelRun
#print axioms ATL.Encoding.Listed.Relation.Reader.members
#print axioms ATL.Encoding.Listed.Relation.Reader.proposal
#print axioms ATL.Encoding.Listed.Relation.Reader.proposals
#print axioms ATL.Encoding.Listed.Relation.Reader.menu
#print axioms ATL.Encoding.Listed.Relation.Reader.image_eq
#print axioms ATL.Encoding.Listed.Relation.Reader.parse_iff
#print axioms ATL.Encoding.Listed.Relation.Reader.parse_eq
#print axioms ATL.Encoding.Listed.Relation.Reader.repeatRun
#print axioms ATL.Encoding.Listed.Relation.Reader.directoryTarget
#print axioms ATL.Encoding.Listed.Relation.Reader.unaryRun
#print axioms ATL.Encoding.Listed.Relation.Reader.pairRun
#print axioms ATL.Encoding.Listed.Relation.Reader.isoRun
#print axioms ATL.Encoding.Listed.Relation.Reader.reset
#print axioms ATL.Encoding.Listed.Relation.Reader.menus
#print axioms ATL.Encoding.Listed.Relation.Reader.row
#print axioms ATL.Encoding.Listed.Relation.Reader.rows
#print axioms ATL.Encoding.Listed.Relation.Reader.partRun
#print axioms ATL.Encoding.Listed.Relation.Reader.restRun
#print axioms ATL.Encoding.Listed.Relation.Reader.allWords
#print axioms ATL.Encoding.Listed.Relation.Reader.save_nil
#print axioms ATL.Encoding.Listed.Relation.Reader.save_append
#print axioms ATL.Encoding.Listed.Relation.Reader.plus
#print axioms ATL.Encoding.Listed.Relation.Reader.Trace.refl
#print axioms ATL.Encoding.Listed.Relation.Reader.Trace.one
#print axioms ATL.Encoding.Listed.Relation.Reader.Trace.more
#print axioms ATL.Encoding.Listed.Relation.Reader.Trace.join
#print axioms ATL.Encoding.Listed.Relation.Reader.Trace.next
#print axioms ATL.Encoding.Listed.Relation.Reader.hit
#print axioms ATL.Encoding.Listed.Relation.Reader.suffix
#print axioms ATL.Encoding.Listed.Relation.Reader.bindRead
#print axioms ATL.Encoding.Listed.Relation.Reader.before
#print axioms ATL.Encoding.Listed.Relation.Reader.linear
#print axioms ATL.Encoding.Listed.Relation.Reader.deadline
#print axioms ATL.Encoding.Listed.Relation.Reader.read_iff
#print axioms ATL.Encoding.Listed.Relation.Reader.read_none
#print axioms ATL.Encoding.Listed.Relation.Reader.malformed
#print axioms ATL.Encoding.Listed.Relation.Reader.resume
#print axioms ATL.Encoding.Listed.Relation.Reader.pays
#print axioms ATL.Encoding.Listed.Relation.Reader.decrease
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.initial
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.add
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.mark
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.load
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.forward
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.turn
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.put
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.backward
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.ready
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.activeRun
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.frozen
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.beforeSetup
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.transfer
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.firstHalt
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.uniquePlace
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.observe_iff
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Loader.terminal
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.runs
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.observation
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.result_eq
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.bound
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.playerStep
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.atomStep
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.stateStep
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.indexStep
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.compareStep
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.menuStep
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.proposalStep
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.simulate
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Tapes.add
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Tapes.quad
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Tapes.mid
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Tapes.aligned
#print axioms ATL.Encoding.Listed.Relation.Reader.Serial.Tapes.early
#print axioms ATL.Encoding.Listed.Relation.Validation.readRun
#print axioms ATL.Encoding.Listed.Relation.Validation.splitting
#print axioms ATL.Encoding.Listed.Relation.Validation.modelCall
#print axioms ATL.Encoding.Listed.Relation.Validation.leftRun
#print axioms ATL.Encoding.Listed.Relation.Validation.rightRun
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Checked.plus
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Checked.fixed
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Checked.two
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Checked.evenRun
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Checked.earliest
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Checked.verdict
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.Checked.halts
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.fault_stable
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.resolve_fault
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.single_fault
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.rows_fault
#print axioms ATL.Encoding.Listed.Wire.Pull.Project.Model.invalid
#print axioms ATL.Encoding.Listed.Relation.Validation.plus
#print axioms ATL.Encoding.Listed.Relation.Validation.fixed
#print axioms ATL.Encoding.Listed.Relation.Validation.Within
#print axioms ATL.Encoding.Listed.Relation.Validation.segment
#print axioms ATL.Encoding.Listed.Relation.Validation.Split.add
#print axioms ATL.Encoding.Listed.Relation.Validation.Split.join
#print axioms ATL.Encoding.Listed.Relation.Validation.Split.left
#print axioms ATL.Encoding.Listed.Relation.Validation.Split.right
#print axioms ATL.Encoding.Listed.Relation.Validation.Split.header
#print axioms ATL.Encoding.Listed.Relation.Validation.Split.merge
#print axioms ATL.Encoding.Listed.Relation.Validation.Split.splitRun
#print axioms ATL.Encoding.Listed.Relation.Validation.Split.cost_le
#print axioms ATL.Encoding.Listed.Relation.Validation.Split.double
#print axioms ATL.Encoding.Listed.Relation.Validation.Split.even
#print axioms ATL.Encoding.Listed.Relation.Validation.Split.plus
#print axioms ATL.Encoding.Listed.Relation.Validation.Split.fixed
#print axioms ATL.Encoding.Listed.Relation.Validation.Split.first
#print axioms ATL.Encoding.Listed.Relation.Validation.separate
#print axioms ATL.Encoding.Listed.Relation.Validation.pairLayout
#print axioms ATL.Encoding.Listed.Relation.Validation.sizes
#print axioms ATL.Encoding.Listed.Relation.Validation.oneBound
#print axioms ATL.Encoding.Listed.Relation.Validation.costs
#print axioms ATL.Encoding.Listed.Relation.Validation.price_eq
#print axioms ATL.Encoding.Listed.Relation.Validation.permitted_iff
#print axioms ATL.Encoding.Listed.Relation.Validation.done
#print axioms ATL.Encoding.Listed.Relation.Validation.compiled
#print axioms ATL.Encoding.Listed.Relation.Validation.first
#print axioms ATL.Encoding.Listed.Relation.Validation.deadline
#print axioms ATL.Encoding.Listed.Relation.Validation.noAnswer
#print axioms ATL.Encoding.Listed.Relation.Validation.reject_iff
#print axioms ATL.Encoding.Listed.Relation.Validation.pass_iff
#print axioms ATL.Encoding.Listed.Relation.Validation.cells
#print axioms ATL.Encoding.Listed.Relation.Validation.terminal
#print axioms ATL.Encoding.Listed.Relation.Validation.Consumer.decodedGame
#print axioms ATL.Encoding.Listed.Relation.Validation.Consumer.onOutput
#print axioms ATL.Encoding.Listed.Relation.Validation.Consumer.correct
#print axioms ATL.Encoding.Listed.Relation.Validation.Consumer.extract_eq
#print axioms ATL.Encoding.Listed.Relation.Validation.Consumer.agree
#print axioms ATL.Encoding.Listed.Relation.Validation.Consumer.interface
#print axioms ATL.Encoding.Listed.Relation.VM.store
#print axioms ATL.Encoding.Listed.Relation.VM.clear
#print axioms ATL.Encoding.Listed.Relation.VM.reverse
#print axioms ATL.Encoding.Listed.Relation.VM.replace
#print axioms ATL.Encoding.Listed.Relation.VM.emitRun
#print axioms ATL.Encoding.Listed.Relation.VM.stageRun
#print axioms ATL.Encoding.Listed.Relation.VM.count
#print axioms ATL.Encoding.Listed.Relation.VM.range
#print axioms ATL.Encoding.Listed.Relation.VM.memory_size
#print axioms ATL.Encoding.Listed.Relation.VM.address
#print axioms ATL.Encoding.Listed.Relation.VM.test_eq
#print axioms ATL.Encoding.Listed.Relation.VM.label_eq
#print axioms ATL.Encoding.Listed.Relation.VM.init_eq
#print axioms ATL.Encoding.Listed.Relation.VM.cell_eq
#print axioms ATL.Encoding.Listed.Relation.VM.seed_eq
#print axioms ATL.Encoding.Listed.Relation.VM.sweep_eq
#print axioms ATL.Encoding.Listed.Relation.VM.initialRun
#print axioms ATL.Encoding.Listed.Relation.VM.cycleRun
#print axioms ATL.Encoding.Listed.Relation.VM.roundsRun
#print axioms ATL.Encoding.Listed.Relation.VM.first
#print axioms ATL.Encoding.Listed.Relation.VM.physical
#print axioms ATL.Encoding.Listed.Relation.VM.Expr.size
#print axioms ATL.Encoding.Listed.Relation.VM.Expr.bound
#print axioms ATL.Encoding.Listed.Relation.VM.Expr.gateRun
#print axioms ATL.Encoding.Listed.Relation.VM.Expr.execute
#print axioms ATL.Encoding.Listed.Relation.VM.Expr.all
#print axioms ATL.Encoding.Listed.Relation.VM.Expr.any
#print axioms ATL.Encoding.Listed.Relation.VM.Expr.foldBound
#print axioms ATL.Encoding.Listed.Relation.VM.join
#print axioms ATL.Encoding.Listed.Relation.VM.more
#print axioms ATL.Encoding.Listed.Relation.VM.seek
#print axioms ATL.Encoding.Listed.Relation.VM.restore
#print axioms ATL.Encoding.Listed.Relation.VM.lookup
#print axioms ATL.Encoding.Listed.Relation.VM.onPass
#print axioms ATL.Encoding.Listed.Relation.VM.writer
#print axioms ATL.Encoding.Listed.Relation.VM.program_iff
#print axioms ATL.Encoding.Listed.Relation.VM.sizeOnWords
#print axioms ATL.Encoding.Listed.Relation.VM.validate_eq
#print axioms ATL.Encoding.Listed.Relation.VM.decide_eq
#print axioms ATL.Encoding.Listed.Relation.VM.decides
#print axioms ATL.Encoding.Listed.Relation.VM.endpoint
#print axioms ATL.Encoding.Listed.Relation.VM.exprLinear
#print axioms ATL.Encoding.Listed.Relation.VM.emitLinear
#print axioms ATL.Encoding.Listed.Relation.VM.stageLinear
#print axioms ATL.Encoding.Listed.Relation.VM.roundsLinear
#print axioms ATL.Encoding.Listed.Relation.VM.linear
#print axioms ATL.Encoding.Listed.Relation.VM.eval_eq
#print axioms ATL.Encoding.Listed.Relation.VM.clock
#print axioms ATL.Encoding.Listed.Relation.VM.layerBound
#print axioms ATL.Encoding.Listed.Relation.VM.testBound
#print axioms ATL.Encoding.Listed.Relation.VM.initBound
#print axioms ATL.Encoding.Listed.Relation.VM.cellBound
#print axioms ATL.Encoding.Listed.Relation.VM.stageSize
#print axioms ATL.Encoding.Listed.Relation.VM.stageBound
#print axioms ATL.Encoding.Listed.Relation.VM.sidePos
#print axioms ATL.Encoding.Listed.Relation.VM.menuBound
#print axioms ATL.Encoding.Listed.Relation.VM.fitsMenu
#print axioms ATL.Encoding.Listed.Relation.VM.sizes
#print axioms ATL.Encoding.Listed.Relation.VM.semantic
#print axioms ATL.Encoding.Listed.Relation.VM.evaluation
#print axioms ATL.Encoding.Listed.Relation.VM.roundsSize
#print axioms ATL.Encoding.Listed.Relation.VM.programSize
#print axioms ATL.Encoding.Listed.Relation.VM.upper
#print axioms ATL.Encoding.Listed.Relation.VM.position
#print axioms ATL.Encoding.Listed.Relation.VM.column
#print axioms ATL.Encoding.Listed.Relation.VM.row
#print axioms ATL.Encoding.Listed.Relation.VM.rowMajor
#print axioms ATL.Encoding.Listed.Relation.VM.LabelWriter.pairRun
#print axioms ATL.Encoding.Listed.Relation.VM.LabelWriter.restoreRun
#print axioms ATL.Encoding.Listed.Relation.VM.LabelWriter.body
#print axioms ATL.Encoding.Listed.Relation.VM.LabelWriter.first
#print axioms ATL.Encoding.Listed.Relation.VM.LabelWriter.physical
#print axioms ATL.Encoding.Listed.Relation.VM.AddressWriter.widthRun
#print axioms ATL.Encoding.Listed.Relation.VM.AddressWriter.copies
#print axioms ATL.Encoding.Listed.Relation.VM.AddressWriter.rowRun
#print axioms ATL.Encoding.Listed.Relation.VM.AddressWriter.colRun
#print axioms ATL.Encoding.Listed.Relation.VM.AddressWriter.header
#print axioms ATL.Encoding.Listed.Relation.VM.AddressWriter.first
#print axioms ATL.Encoding.Listed.Relation.VM.AddressWriter.physical
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.closed
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.inaccessible
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.independent
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.active
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.commute
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.project
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.readPrefix
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.finish
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.row
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.rowBound
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.batch
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.batchBound
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.pilotStep
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.clearing
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.packed
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.load
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.first
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.physical
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.split
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.setupBound
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.bound
#print axioms ATL.Encoding.Listed.Relation.VM.Streams.terminal
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.flip
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.link
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.enter
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.labels
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.menus
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.dest
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.move
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.prepare
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.first
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.physical
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.parts
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.bound
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.growth
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.emitted
#print axioms ATL.Encoding.Listed.Relation.VM.Unpack.onTape
#print axioms ATL.Encoding.Listed.Relation.VM.Driver.add
#print axioms ATL.Encoding.Listed.Relation.VM.Driver.immediate
#print axioms ATL.Encoding.Listed.Relation.VM.Driver.First.lift
#print axioms ATL.Encoding.Listed.Relation.VM.Driver.First.thenRun
#print axioms ATL.Encoding.Listed.Relation.VM.Driver.localRun
#print axioms ATL.Encoding.Listed.Relation.VM.Driver.localFirst
#print axioms ATL.Encoding.Listed.Relation.VM.Driver.First.later
#print axioms ATL.Encoding.Listed.Relation.VM.Driver.sync
#print axioms ATL.Encoding.Listed.Relation.VM.Driver.localStable
#print axioms ATL.Encoding.Listed.Relation.VM.Prepare.validate
#print axioms ATL.Encoding.Listed.Relation.VM.Prepare.initial
#print axioms ATL.Encoding.Listed.Relation.VM.Prepare.link
#print axioms ATL.Encoding.Listed.Relation.VM.Prepare.fork
#print axioms ATL.Encoding.Listed.Relation.VM.Prepare.first
#print axioms ATL.Encoding.Listed.Relation.VM.Prepare.terminal
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.untouched
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.link
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.restore
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.right
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.left
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.columnStep
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.rowStep
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.rewindY
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.rewindX
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.countY
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.countX
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.emitCell
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.one
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.columns
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.join
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.resetY
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.row
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.rows
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.body_eq
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.widthRun
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.setup
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.resetX
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.first
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.physical
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.initLength
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.size
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.exactTime
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.clock
#print axioms ATL.Encoding.Listed.Relation.VM.Seed.mono
#print axioms ATL.Encoding.Listed.Relation.VM.Initial.dense_eq
#print axioms ATL.Encoding.Listed.Relation.VM.Initial.aligned
#print axioms ATL.Encoding.Listed.Relation.VM.Initial.writer
#print axioms ATL.Encoding.Listed.Relation.VM.Initial.bound
#print axioms ATL.Encoding.Listed.Relation.VM.Initial.transport
#print axioms ATL.Encoding.Listed.Relation.VM.Initial.link
#print axioms ATL.Encoding.Listed.Relation.VM.Initial.first
#print axioms ATL.Encoding.Listed.Relation.VM.Initial.head
#print axioms ATL.Encoding.Listed.Relation.VM.Initial.clock
#print axioms ATL.Encoding.Listed.Relation.VM.Initial.terminal
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.twice
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.move
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.digit
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.field
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.charge
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.emit
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.rewind
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.flip
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.indexRun
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.costBound
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.batch
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.first
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.bound
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.size
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.physical
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.order
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.length
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.gameBound
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.startPoint
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.startDest
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.firstPair
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.stable
#print axioms ATL.Encoding.Listed.Relation.VM.Numeral.pairBound
#print axioms ATL.Encoding.Listed.Relation.VM.Numbers.link
#print axioms ATL.Encoding.Listed.Relation.VM.Numbers.fork
#print axioms ATL.Encoding.Listed.Relation.VM.Numbers.first
#print axioms ATL.Encoding.Listed.Relation.VM.Group.filtered
#print axioms ATL.Encoding.Listed.Relation.VM.Group.distribute
#print axioms ATL.Encoding.Listed.Relation.VM.Group.transform
#print axioms ATL.Encoding.Listed.Relation.VM.Group.select
#print axioms ATL.Encoding.Listed.Relation.VM.Group.leaders
#print axioms ATL.Encoding.Listed.Relation.VM.Group.matching
#print axioms ATL.Encoding.Listed.Relation.VM.Group.exactMenu
#print axioms ATL.Encoding.Listed.Relation.VM.Group.key_eq
#print axioms ATL.Encoding.Listed.Relation.VM.Group.hit_eq
#print axioms ATL.Encoding.Listed.Relation.VM.Group.erase
#print axioms ATL.Encoding.Listed.Relation.VM.Group.generated
#print axioms ATL.Encoding.Listed.Relation.VM.Group.paired
#print axioms ATL.Encoding.Listed.Relation.VM.Group.width
#print axioms ATL.Encoding.Listed.Relation.VM.Group.result
#print axioms ATL.Encoding.Listed.Relation.VM.Group.Witness.interleaving
#print axioms ATL.Encoding.Listed.Relation.VM.Group.Witness.separates
#print axioms ATL.Encoding.Listed.Relation.VM.Group.Witness.no_move
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.join
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.push_append
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.moreX
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.moreY
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.compare
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.pick
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.cost
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.skip
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.restoreMask
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.restoreRef
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.emit
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.compared
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.line
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.scan
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.profiles
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.rewind
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.group
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.header
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.action
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.inspect
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.maskRun
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.candidate
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.release
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.identify
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.call
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.step
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.walk
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.blocks_eq
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.count
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.discard
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.advance
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.weight_cons
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.drain
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.first
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.fields
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.entries_le
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.rows_le
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.step_le
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.total_le
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.bound
#print axioms ATL.Encoding.Listed.Relation.VM.Gather.physical
#print axioms ATL.Encoding.Listed.Relation.VM.Cut.field
#print axioms ATL.Encoding.Listed.Relation.VM.Cut.extract
#print axioms ATL.Encoding.Listed.Relation.VM.Cut.restore
#print axioms ATL.Encoding.Listed.Relation.VM.Cut.first
#print axioms ATL.Encoding.Listed.Relation.VM.Copies.reverse
#print axioms ATL.Encoding.Listed.Relation.VM.Copies.send
#print axioms ATL.Encoding.Listed.Relation.VM.Copies.halves
#print axioms ATL.Encoding.Listed.Relation.VM.Copies.first
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.next
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.cutLink
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.genLink
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.copyLink
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.gatherLink
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.generate
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.row
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.batch
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.first
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.proposals_eq
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.table_eq
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.unary_le
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.sizes
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.volume
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.layers
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.gather_le
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.row_le
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.charge
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.bound
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.values_le
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.record_le
#print axioms ATL.Encoding.Listed.Relation.VM.Rows.space
#print axioms ATL.Encoding.Listed.Relation.VM.Indexed.mask
#print axioms ATL.Encoding.Listed.Relation.VM.Indexed.link
#print axioms ATL.Encoding.Listed.Relation.VM.Indexed.splitLink
#print axioms ATL.Encoding.Listed.Relation.VM.Indexed.one
#print axioms ATL.Encoding.Listed.Relation.VM.Indexed.fork
#print axioms ATL.Encoding.Listed.Relation.VM.Indexed.first
#print axioms ATL.Encoding.Listed.Relation.VM.Script.length
#print axioms ATL.Encoding.Listed.Relation.VM.Script.single
#print axioms ATL.Encoding.Listed.Relation.VM.Script.simulate
#print axioms ATL.Encoding.Listed.Relation.VM.Script.first
#print axioms ATL.Encoding.Listed.Relation.VM.Script.physical
#print axioms ATL.Encoding.Listed.Relation.VM.Script.once
#print axioms ATL.Encoding.Listed.Relation.VM.Script.readOp
#print axioms ATL.Encoding.Listed.Relation.VM.Script.chain
#print axioms ATL.Encoding.Listed.Relation.VM.Script.writeLit
#print axioms ATL.Encoding.Listed.Relation.VM.Script.writeGate
#print axioms ATL.Encoding.Listed.Relation.VM.Script.reflectRun
#print axioms ATL.Encoding.Listed.Relation.VM.Framed.widthRun
#print axioms ATL.Encoding.Listed.Relation.VM.Framed.restoreRun
#print axioms ATL.Encoding.Listed.Relation.VM.Framed.rowsRun
#print axioms ATL.Encoding.Listed.Relation.VM.Framed.resetRun
#print axioms ATL.Encoding.Listed.Relation.VM.Framed.colsRun
#print axioms ATL.Encoding.Listed.Relation.VM.Framed.backRun
#print axioms ATL.Encoding.Listed.Relation.VM.Framed.read
#print axioms ATL.Encoding.Listed.Relation.VM.Framed.call
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.snoc
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.fold_eq
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.closeRun
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.closeAll
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.shift
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.skip
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.restore
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.consTime
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.uScan
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.uRun
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.vScan
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.vRun
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.blockPush
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.blockAppend
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.yScan
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.yRun
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.skipScan
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.advanceRun
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.xScan
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.xRun
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.agree
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.direct
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.transposed
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.run
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.forward
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.reverse
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.each_le
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.sizeRow
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.sizeMenu
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.read_le
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.u_le
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.v_le
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.y_le
#print axioms ATL.Encoding.Listed.Relation.VM.Nest.bound
#print axioms ATL.Encoding.Listed.Relation.VM.Cell.reverse
#print axioms ATL.Encoding.Listed.Relation.VM.Cell.writeStore
#print axioms ATL.Encoding.Listed.Relation.VM.Cell.run
#print axioms ATL.Encoding.Listed.Relation.VM.Cell.eq
#print axioms ATL.Encoding.Listed.Relation.VM.Cell.bound
#print axioms ATL.Encoding.Listed.Relation.VM.Cell.link
#print axioms ATL.Encoding.Listed.Relation.VM.Cell.first
#print axioms ATL.Encoding.Listed.Relation.VM.Cell.upper
#print axioms ATL.Encoding.Listed.Relation.VM.Cursor.walkRun
#print axioms ATL.Encoding.Listed.Relation.VM.Cursor.advance
#print axioms ATL.Encoding.Listed.Relation.VM.Cursor.clear
#print axioms ATL.Encoding.Listed.Relation.VM.Cursor.restore
#print axioms ATL.Encoding.Listed.Relation.VM.Cursor.next
#print axioms ATL.Encoding.Listed.Relation.VM.Cursor.reset
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.next
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.writeLink
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.rightLink
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.resetYLink
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.leftLink
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.resetXLink
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.order
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.head
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.present
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.cols
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.rows
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.barrierRun
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.code
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.first
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.recordSize
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.move_le
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.size_le
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.reset_le
#print axioms ATL.Encoding.Listed.Relation.VM.Sweep.bound
#print axioms ATL.Encoding.Listed.Relation.VM.RepeatCount.unary
#print axioms ATL.Encoding.Listed.Relation.VM.RepeatCount.count
#print axioms ATL.Encoding.Listed.Relation.VM.RepeatCount.first
#print axioms ATL.Encoding.Listed.Relation.VM.Stages.link
#print axioms ATL.Encoding.Listed.Relation.VM.Stages.next
#print axioms ATL.Encoding.Listed.Relation.VM.Stages.one
#print axioms ATL.Encoding.Listed.Relation.VM.Stages.first
#print axioms ATL.Encoding.Listed.Relation.VM.Stages.generated
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.flipped
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.groupLink
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.countLink
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.menusLink
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.roundsLink
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.installLink
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.execute
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.generate
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.prepare
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.point
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.resume
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.bound
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.first
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.stable
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.observed
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.completed
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.terminal
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.decides
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.dominates
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.indexed
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.remainingPoly
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.polynomial
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.uniform
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.values_ge
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.record_ge
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.volume_ge
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.lower
#print axioms ATL.Encoding.Listed.Relation.VM.Pipeline.separation
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.serial
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.lift
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.forcePin
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.project
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.reflects
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.decreases
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.localStep
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.unfoldWins
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.invariant
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.reaches
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.claim
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.imageStep
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.preimageStep
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.presentation
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.encoded
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.semantic
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.transfer
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.hard_of_writers
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Witness.existential
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Witness.universal
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Witness.erased
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.tags
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.vertices
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.numberedVertices
#print axioms ATL.Complexity.Numbering.weight_prod
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.color_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.mem_offers
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.mem_neighbours
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.graph
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.covered
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.certify
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.certificate
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.output_iff
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.reduction_presents
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.reduction_iff
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.state_degree
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.tag_degree
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.state_edges
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.tag_edges
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.count_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.output_length
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Growth.clock
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.quadratic
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.output_le
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.quartic
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.polynomial_output
#print axioms ATL.Complexity.StateCount.Quadratic.load
#print axioms ATL.Complexity.StateCount.load
#print axioms ATL.Complexity.StateCount.first_three
#print axioms ATL.Complexity.QuadraticOutput.Done.fixed
#print axioms ATL.Complexity.QuadraticOutput.Done.unary
#print axioms ATL.Complexity.QuadraticOutput.Done.zeroField
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble.atoms_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble.vertices_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble.pred_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble.sizes
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble.digits
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble.room
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble.bits_length
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble.framing
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble.split
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble.take
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble.ready
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble.prefix_space
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Rows.table_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Rows.row_length
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Rows.ports_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Rows.ports_local
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Rows.fold_fn
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Rows.send_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Rows.batch_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Rows.writeRow_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Rows.localRow_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Rows.writeTable_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Rows.write_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Rows.streamed_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Rows.writers_of_stream
#print axioms ATL.Complexity.QuadraticOutput.repeat_run
#print axioms ATL.Complexity.QuadraticOutput.copies
#print axioms ATL.Complexity.QuadraticOutput.Done.append
#print axioms ATL.Complexity.QuadraticOutput.Done.zeros
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.tag_id
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.target_val
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.extra_val
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.point_val
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.neutral
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.next_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.row_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.split
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.take
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.Fits.old
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.Fits.mark
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.load_marker
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.fixed_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.offset_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.load_base
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.number
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.writeIndex_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.groups
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.sendGroup_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.allEdges_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.arity_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.Fits.small
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.repeated
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.plain_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.special_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.threeRows_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.Printed.append
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.complete
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.logSpace
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.prefix_space
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Root.cast_val
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.source_val
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.tag_val
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.target_val
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.base_label
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.labels
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.edges
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.row_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.peel
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.table
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.split
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Addressed.base_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Addressed.index_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Addressed.field_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Addressed.tailCount_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Addressed.label_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.address_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.extra_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.three_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.complete
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal.prefix_space
#print axioms ATL.Complexity.PairLimit.checkLoaded
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.id_val
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.send_val
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.edges
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.neutral
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.row_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.plus_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.pick_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.optional_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.program_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.three_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.claim_tag
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.challenge_tag
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.claim_ok
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.challenge_ok
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.limit_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.boundary
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.claim_emit
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.challenge_emit
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.block_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.expand_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.triples
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.interval
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.drop_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.schedule
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.expand_row
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.canonical
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.split
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.complete
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows.prefix_space
#print axioms ATL.Complexity.PairLimit.compareStored
#print axioms ATL.Complexity.PairLimit.clearStored
#print axioms ATL.Complexity.IndexedRepeat.prior_run
#print axioms ATL.Complexity.IndexedRepeat.descend
#print axioms ATL.Complexity.IndexedRepeat.later_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.color_hot
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.flat
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.remaining_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.inside_lt
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.root_band
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.terminal_band
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.claim_band
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.challenge_band
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.source_val
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.next_val
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.pin_row
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.writePin_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.root_addr
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.root_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Pins.terminal_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.source_val
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.reply_val
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.mark
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.row_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.address_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.fixed_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.zero_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.matchesAt
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.root_reply
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.dispatch_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.in_order
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.ask_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.triple_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.selected_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.interval
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.schedule
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.three_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.block_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.split
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.complete
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.prefix_space
#print axioms ATL.Complexity.NestedAddress.equal
#print axioms ATL.Complexity.NestedAddress.below
#print axioms ATL.Complexity.NestedAddress.save_run
#print axioms ATL.Complexity.NestedAddress.restore_run
#print axioms ATL.Complexity.NestedAddress.advance
#print axioms ATL.Complexity.NestedAddress.suffix
#print axioms ATL.Complexity.NestedAddress.scan_run
#print axioms ATL.Complexity.NestedAddress.dispatch_run
#print axioms ATL.Complexity.NestedAddress.walk_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.match_address
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.dynamic_reply
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.dynamic_emit
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.dynamic_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.Questions.dynamic_three
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags.interval
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags.schedule
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags.groups
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags.block_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags.split
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags.extend_valid
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags.setup
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags.Printed.append
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags.initialized
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags.complete
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags.space_bound
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags.prefix_space
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.TerminalTags.decoded
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.TerminalTags.right
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.TerminalTags.interval
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.TerminalTags.schedule
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.TerminalTags.question
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.TerminalTags.ask_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.TerminalTags.three_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.TerminalTags.split
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.TerminalTags.claim_pin
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.TerminalTags.complete
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.TerminalTags.prefix_space
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedTags.target
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedTags.address
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedTags.three_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedTags.group_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedTags.cells_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedTags.run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedScan.time
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedScan.address
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedScan.triple
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedScan.pair_interval
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedScan.interval
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedScan.remaining
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedScan.zero_end
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedScan.schedule
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedScan.split
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedScan.block_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedScan.complete
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SeedScan.prefix_space
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.coords
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.time
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.address
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.interval
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.remaining
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.schedule
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.target
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.next_val
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.destination_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.band_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.band_ok
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.advance_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.plan_ok
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.three_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.cells_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.empty
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.split
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.zero
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.block_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.complete
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags.prefix_space
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.start
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.triple
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.interval
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.schedule
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.empty
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.split
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.destination_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.field_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.visit_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.pin_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.three_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.group_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.block_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.complete
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags.prefix_space
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable.start
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable.same
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable.written
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable.table
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable.output_eq
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable.frame_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable.states_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable.body_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable.right_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable.suffix_run
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable.complete
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable.computes
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable.logSpace
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.writers
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.simultaneous
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.hard
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.zero_empty
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.hard_iff
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.legal_output
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.uncapped
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.answer_iff
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.test_iff
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.uncapped_hard
#print axioms ATL.Encoding.Listed.Relation.ChoiceGraph.negative_hard
#print axioms ATL.Complexity.DoubleSweep.length
#print axioms ATL.Complexity.DoubleSweep.live
#print axioms ATL.Complexity.DoubleSweep.tick
#print axioms ATL.Complexity.DoubleSweep.read_sym
#print axioms ATL.Complexity.DoubleSweep.return_one
#print axioms ATL.Complexity.DoubleSweep.finish_one
#print axioms ATL.Complexity.DoubleSweep.outward
#print axioms ATL.Complexity.DoubleSweep.pad
#print axioms ATL.Complexity.DoubleSweep.cycle
#print axioms ATL.Complexity.DoubleSweep.stored
#print axioms ATL.Complexity.DoubleSweep.initial
#print axioms ATL.Complexity.DoubleSweep.cost_succ
#print axioms ATL.Complexity.DoubleSweep.path
#print axioms ATL.Complexity.DoubleSweep.first_halt
#print axioms ATL.Complexity.DoubleSweep.bound
#print axioms ATL.Complexity.DoubleSweep.membership
#print axioms ATL.Encoding.Listed.Relation.StackSweep.beyond
#print axioms ATL.Encoding.Listed.Relation.StackSweep.selected
#print axioms ATL.Encoding.Listed.Relation.StackSweep.grows
#print axioms ATL.Encoding.Listed.Relation.StackSweep.update_column
#print axioms ATL.Encoding.Listed.Relation.StackSweep.send_at
#print axioms ATL.Encoding.Listed.Relation.StackSweep.back_at
#print axioms ATL.Encoding.Listed.Relation.StackSweep.round
#print axioms ATL.Encoding.Listed.Relation.StackSweep.step_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.initial_fits
#print axioms ATL.Encoding.Listed.Relation.StackSweep.input_column
#print axioms ATL.Encoding.Listed.Relation.StackSweep.input_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.aligned_iff
#print axioms ATL.Encoding.Listed.Relation.StackSweep.simulate
#print axioms ATL.Encoding.Listed.Relation.StackSweep.halt
#print axioms ATL.Encoding.Listed.Relation.StackSweep.membership
#print axioms ATL.Encoding.Listed.Relation.StackSweep.unpack_pack
#print axioms ATL.Encoding.Listed.Relation.StackSweep.pack_unpack
#print axioms ATL.Encoding.Listed.Relation.StackSweep.tops
#print axioms ATL.Encoding.Listed.Relation.StackSweep.actions_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.aligned
#print axioms ATL.Encoding.Listed.Relation.StackSweep.start_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.local_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.duration
#print axioms ATL.Encoding.Listed.Relation.StackSweep.physical_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.first_halt
#print axioms ATL.Encoding.Listed.Relation.StackSweep.inP
#print axioms ATL.Encoding.Listed.Relation.StackSweep.evaluate
#print axioms ATL.Encoding.Listed.Relation.StackSweep.clock_le
#print axioms ATL.Encoding.Listed.Relation.StackSweep.correct
#print axioms ATL.Encoding.Listed.Relation.StackSweep.decreases
#print axioms ATL.Encoding.Listed.Relation.StackSweep.terminates
#print axioms ATL.Encoding.Listed.Relation.StackSweep.total
#print axioms ATL.Encoding.Listed.Relation.StackSweep.postfix_inP
#print axioms ATL.Encoding.Listed.Relation.StackSweep.generated
#print axioms ATL.Encoding.Listed.Relation.StackSweep.generated_iff
#print axioms ATL.Encoding.Listed.Relation.StackSweep.continue_right
#print axioms ATL.Encoding.Listed.Relation.StackSweep.transfer
#print axioms ATL.Encoding.Listed.Relation.StackSweep.before_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.loaded_aligned
#print axioms ATL.Encoding.Listed.Relation.StackSweep.pending_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.load_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.install_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.loaded_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.loader_total
#print axioms ATL.Encoding.Listed.Relation.StackSweep.reversed_inP
#print axioms ATL.Encoding.Listed.Relation.StackSweep.load_time
#print axioms ATL.Encoding.Listed.Relation.StackSweep.loaded_generated
#print axioms ATL.Encoding.Listed.Relation.StackSweep.load_correct
#print axioms ATL.Encoding.Listed.Relation.StackSweep.transfer_fits
#print axioms ATL.Encoding.Listed.Relation.StackSweep.rejected
#print axioms ATL.Encoding.Listed.Relation.StackSweep.with_loader
#print axioms ATL.Encoding.Listed.Relation.StackSweep.generated_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.prefix_bound
#print axioms ATL.Encoding.Listed.Relation.StackSweep.inP_of_generator
#print axioms ATL.Encoding.Listed.Relation.StackSweep.zero_generates
#print axioms ATL.Encoding.Listed.Relation.StackSweep.zero_inP
#print axioms ATL.Encoding.Listed.Relation.StackSweep.script_transfer
#print axioms ATL.Encoding.Listed.Relation.StackSweep.route_out
#print axioms ATL.Encoding.Listed.Relation.StackSweep.point_transfer
#print axioms ATL.Encoding.Listed.Relation.StackSweep.point_program
#print axioms ATL.Encoding.Listed.Relation.StackSweep.pointed_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.pointed_result
#print axioms ATL.Encoding.Listed.Relation.StackSweep.point_clock
#print axioms ATL.Encoding.Listed.Relation.StackSweep.protect_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.framed_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.framed_script
#print axioms ATL.Encoding.Listed.Relation.StackSweep.splice_right
#print axioms ATL.Encoding.Listed.Relation.StackSweep.splice_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.exchange_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.cell_transfer
#print axioms ATL.Encoding.Listed.Relation.StackSweep.cell_time
#print axioms ATL.Encoding.Listed.Relation.StackSweep.cell_bound
#print axioms ATL.Encoding.Listed.Relation.StackSweep.sweep_ext
#print axioms ATL.Encoding.Listed.Relation.StackSweep.enter_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.leave_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.cursor_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.advance_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.rewind_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.included
#print axioms ATL.Encoding.Listed.Relation.StackSweep.expand_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.expand_transfer
#print axioms ATL.Encoding.Listed.Relation.StackSweep.reserve_cell
#print axioms ATL.Encoding.Listed.Relation.StackSweep.wide_cell
#print axioms ATL.Encoding.Listed.Relation.StackSweep.write_advance
#print axioms ATL.Encoding.Listed.Relation.StackSweep.extended_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.inP_of_producer
#print axioms ATL.Encoding.Listed.Relation.StackSweep.final_query
#print axioms ATL.Encoding.Listed.Relation.StackSweep.splice_reject
#print axioms ATL.Encoding.Listed.Relation.StackSweep.through_query
#print axioms ATL.Encoding.Listed.Relation.StackSweep.keep_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.loop_exit
#print axioms ATL.Encoding.Listed.Relation.StackSweep.loop_body
#print axioms ATL.Encoding.Listed.Relation.StackSweep.loop_step
#print axioms ATL.Encoding.Listed.Relation.StackSweep.has_row
#print axioms ATL.Encoding.Listed.Relation.StackSweep.col_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.col_time
#print axioms ATL.Encoding.Listed.Relation.StackSweep.reset_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.line_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.row_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.reset_time
#print axioms ATL.Encoding.Listed.Relation.StackSweep.row_time
#print axioms ATL.Encoding.Listed.Relation.StackSweep.one_bit
#print axioms ATL.Encoding.Listed.Relation.StackSweep.two_bits
#print axioms ATL.Encoding.Listed.Relation.StackSweep.close_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.round_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.round_time
#print axioms ATL.Encoding.Listed.Relation.StackSweep.round_bound
#print axioms ATL.Encoding.Listed.Relation.StackSweep.extended_transfer
#print axioms ATL.Encoding.Listed.Relation.StackSweep.dec_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.iter_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.iter_generated
#print axioms ATL.Encoding.Listed.Relation.StackSweep.iter_bound
#print axioms ATL.Encoding.Listed.Relation.StackSweep.query_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.prepared_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.prepared_iff
#print axioms ATL.Encoding.Listed.Relation.StackSweep.prepared_time
#print axioms ATL.Encoding.Listed.Relation.StackSweep.put_menus
#print axioms ATL.Encoding.Listed.Relation.StackSweep.turn_both
#print axioms ATL.Encoding.Listed.Relation.StackSweep.menu_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.menus_transfer
#print axioms ATL.Encoding.Listed.Relation.StackSweep.menus_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.turn_time
#print axioms ATL.Encoding.Listed.Relation.StackSweep.menus_time
#print axioms ATL.Encoding.Listed.Relation.StackSweep.sent
#print axioms ATL.Encoding.Listed.Relation.StackSweep.send_count
#print axioms ATL.Encoding.Listed.Relation.StackSweep.count_transfer
#print axioms ATL.Encoding.Listed.Relation.StackSweep.count_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.count_time
#print axioms ATL.Encoding.Listed.Relation.StackSweep.count_route
#print axioms ATL.Encoding.Listed.Relation.StackSweep.to_count
#print axioms ATL.Encoding.Listed.Relation.StackSweep.index_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.index_forward
#print axioms ATL.Encoding.Listed.Relation.StackSweep.index_time
#print axioms ATL.Encoding.Listed.Relation.StackSweep.index_bound
#print axioms ATL.Encoding.Listed.Relation.StackSweep.suffix_polynomial
#print axioms ATL.Encoding.Listed.Relation.StackSweep.fed_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.inP_of_feed
#print axioms ATL.Encoding.Listed.Relation.StackSweep.routed_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.routed_local
#print axioms ATL.Encoding.Listed.Relation.StackSweep.bank_injective
#print axioms ATL.Encoding.Listed.Relation.StackSweep.routed_physical
#print axioms ATL.Encoding.Listed.Relation.StackSweep.cut_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.layer_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.copies_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.gather_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.one_row
#print axioms ATL.Encoding.Listed.Relation.StackSweep.one_row_time
#print axioms ATL.Encoding.Listed.Relation.StackSweep.batch_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.batch_time
#print axioms ATL.Encoding.Listed.Relation.StackSweep.game_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.game_time
#print axioms ATL.Encoding.Listed.Relation.StackSweep.game_bound
#print axioms ATL.Encoding.Listed.Relation.StackSweep.board_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.board_bound
#print axioms ATL.Encoding.Listed.Relation.StackSweep.pair_ext
#print axioms ATL.Encoding.Listed.Relation.StackSweep.switch_eq
#print axioms ATL.Encoding.Listed.Relation.StackSweep.finish_pair
#print axioms ATL.Encoding.Listed.Relation.StackSweep.saved_transfer
#print axioms ATL.Encoding.Listed.Relation.StackSweep.both_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.reverse_mask
#print axioms ATL.Encoding.Listed.Relation.StackSweep.grouping_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.numbers_forward
#print axioms ATL.Encoding.Listed.Relation.StackSweep.grouping_bound
#print axioms ATL.Encoding.Listed.Relation.StackSweep.grouping_poly
#print axioms ATL.Encoding.Listed.Relation.StackSweep.numbers_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.open_field
#print axioms ATL.Encoding.Listed.Relation.StackSweep.close_field
#print axioms ATL.Encoding.Listed.Relation.StackSweep.field_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.five_ext
#print axioms ATL.Encoding.Listed.Relation.StackSweep.four_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.fields_route
#print axioms ATL.Encoding.Listed.Relation.StackSweep.single_point
#print axioms ATL.Encoding.Listed.Relation.StackSweep.binary_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.binary_forward
#print axioms ATL.Encoding.Listed.Relation.StackSweep.binary_bound
#print axioms ATL.Encoding.Listed.Relation.StackSweep.binary_poly
#print axioms ATL.Encoding.Listed.Relation.StackSweep.binary_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.save_seed
#print axioms ATL.Encoding.Listed.Relation.StackSweep.seed_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.seed_bound
#print axioms ATL.Encoding.Listed.Relation.StackSweep.seed_poly
#print axioms ATL.Encoding.Listed.Relation.StackSweep.seed_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.seed_forward
#print axioms ATL.Encoding.Listed.Relation.StackSweep.exchange_banks
#print axioms ATL.Encoding.Listed.Relation.StackSweep.to_seed
#print axioms ATL.Encoding.Listed.Relation.StackSweep.read_game
#print axioms ATL.Encoding.Listed.Relation.StackSweep.unpack_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.unpack_bound
#print axioms ATL.Encoding.Listed.Relation.StackSweep.unpack_poly
#print axioms ATL.Encoding.Listed.Relation.StackSweep.validated_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.validation_success
#print axioms ATL.Encoding.Listed.Relation.StackSweep.read_deck
#print axioms ATL.Encoding.Listed.Relation.StackSweep.issue_deck
#print axioms ATL.Encoding.Listed.Relation.StackSweep.model_stable
#print axioms ATL.Encoding.Listed.Relation.StackSweep.model_pass
#print axioms ATL.Encoding.Listed.Relation.StackSweep.model_fail
#print axioms ATL.Encoding.Listed.Relation.StackSweep.valid_model
#print axioms ATL.Encoding.Listed.Relation.StackSweep.invalid_model
#print axioms ATL.Encoding.Listed.Relation.StackSweep.extended_reject
#print axioms ATL.Encoding.Listed.Relation.StackSweep.right_reject
#print axioms ATL.Encoding.Listed.Relation.StackSweep.after_reject
#print axioms ATL.Encoding.Listed.Relation.StackSweep.route_valid
#print axioms ATL.Encoding.Listed.Relation.StackSweep.route_invalid
#print axioms ATL.Encoding.Listed.Relation.StackSweep.next_model
#print axioms ATL.Encoding.Listed.Relation.StackSweep.to_unpack
#print axioms ATL.Encoding.Listed.Relation.StackSweep.models_valid
#print axioms ATL.Encoding.Listed.Relation.StackSweep.models_invalid
#print axioms ATL.Encoding.Listed.Relation.StackSweep.models_bound
#print axioms ATL.Encoding.Listed.Relation.StackSweep.split_until
#print axioms ATL.Encoding.Listed.Relation.StackSweep.split_out
#print axioms ATL.Encoding.Listed.Relation.StackSweep.split_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.log_plan
#print axioms ATL.Encoding.Listed.Relation.StackSweep.parse_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.mark_cap
#print axioms ATL.Encoding.Listed.Relation.StackSweep.fuel_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.reader_run
#print axioms ATL.Encoding.Listed.Relation.StackSweep.validation_poly
#print axioms ATL.Encoding.Listed.Relation.StackSweep.raw_path
#print axioms ATL.Encoding.Listed.Relation.StackSweep.raw_aligned
#print axioms ATL.Encoding.Listed.Relation.StackSweep.raw_initial
#print axioms ATL.Encoding.Listed.Relation.StackSweep.full_feed
#print axioms ATL.Encoding.Listed.Relation.StackSweep.comparison_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.comparison_inP
#print axioms ATL.Encoding.Listed.Relation.StackSweep.comparison_complete
#print axioms ATL.Encoding.Listed.Relation.StackSweep.comparison_complete_iff
#print axioms ATL.Encoding.Listed.Relation.StackSweep.same_limit
#print axioms ATL.Encoding.Listed.Relation.StackSweep.sweep_poly
#print axioms ATL.Encoding.Listed.Relation.StackSweep.deadline_poly
#print axioms ATL.Encoding.Listed.Relation.StackSweep.tape_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.tape_decides
#print axioms ATL.Encoding.Listed.Relation.StackSweep.tape_observe
#print axioms ATL.Encoding.Listed.Relation.StackSweep.tape_accepts
#print axioms ATL.Encoding.Listed.Relation.StackSweep.tape_polynomial
#print axioms ATL.Encoding.Listed.Relation.StackSweep.legal_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.illegal_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.menu_lower
#print axioms ATL.Encoding.Listed.Relation.StackSweep.tape_lower
#print axioms ATL.Encoding.Listed.Relation.StackSweep.tape_separation
#print axioms ATL.Encoding.Listed.Relation.StackSweep.no_uniform_clock
#print axioms ATL.Encoding.Listed.Relation.StackSweep.legal_verdict
#print axioms ATL.Encoding.Listed.Relation.StackSweep.common_reduction
#print axioms ATL.Encoding.Listed.Relation.StackSweep.reader_first
#print axioms ATL.Encoding.Listed.Relation.StackSweep.over_cap
#print axioms ATL.Encoding.Listed.Relation.StackSweep.cap_boundary
#print axioms ATL.Encoding.Listed.Forward.Common.singleton
#print axioms ATL.Encoding.Listed.Forward.Common.single_menu
#print axioms ATL.Encoding.Listed.Forward.Common.arity_eq
#print axioms ATL.Encoding.Listed.Forward.Common.shared
#print axioms ATL.Encoding.Listed.Forward.Common.slot
#print axioms ATL.Encoding.Listed.Forward.Common.recover_move
#print axioms ATL.Encoding.Listed.Forward.Common.recover_row
#print axioms ATL.Encoding.Listed.Forward.Common.exact_table
#print axioms ATL.Encoding.Listed.Forward.Common.comparison
#print axioms ATL.Encoding.Listed.Forward.Common.hit_count
#print axioms ATL.Encoding.Listed.Forward.Common.slot_empty
#print axioms ATL.Encoding.Listed.Forward.Common.reference_count
#print axioms ATL.Encoding.Listed.Forward.Common.target_count
#print axioms ATL.Encoding.Listed.Forward.Common.slot_mass
#print axioms ATL.Encoding.Listed.Forward.Common.stored_count
#print axioms ATL.Encoding.Listed.Forward.Common.literal_count
#print axioms ATL.Encoding.Listed.Forward.Common.all_single
#print axioms ATL.Encoding.Listed.Forward.Common.mixed
#print axioms ATL.Encoding.Listed.Forward.Common.read_iff
#print axioms ATL.Encoding.Listed.Forward.Common.read_restore
#print axioms ATL.Encoding.Listed.Forward.Common.slot_length
#print axioms ATL.Encoding.Listed.Forward.Common.entry_length
#print axioms ATL.Encoding.Listed.Forward.Common.dictionary_length
#print axioms ATL.Encoding.Listed.Forward.Common.length
#print axioms ATL.Encoding.Listed.Forward.Common.active_le
#print axioms ATL.Encoding.Listed.Forward.Common.stored_le
#print axioms ATL.Encoding.Listed.Forward.Common.inline_le
#print axioms ATL.Encoding.Listed.Forward.Common.fit
#print axioms ATL.Encoding.Listed.Forward.Common.references
#print axioms ATL.Encoding.Listed.Forward.Common.reference_budget
#print axioms ATL.Encoding.Listed.Forward.Common.membership_budget
#print axioms ATL.Encoding.Listed.Forward.Common.proposal_budget
#print axioms ATL.Encoding.Listed.Forward.Common.label_budget
#print axioms ATL.Encoding.Listed.Forward.Common.key_budget
#print axioms ATL.Encoding.Listed.Forward.Common.bit_budget
#print axioms ATL.Encoding.Listed.Forward.Common.quadratic
#print axioms ATL.Encoding.Listed.Forward.Common.literal_memberships
#print axioms ATL.Encoding.Listed.Forward.Common.active_comparison
#print axioms ATL.Encoding.Listed.Forward.Common.separation
#print axioms ATL.Encoding.Listed.Forward.Common.diagonal
#print axioms ATL.Noncompactness.along
#print axioms ATL.Noncompactness.no_model
#print axioms ATL.Noncompactness.clock
#print axioms ATL.Noncompactness.eventual
#print axioms ATL.Noncompactness.delay_iff
#print axioms ATL.Noncompactness.bounded
#print axioms ATL.Noncompactness.finite_fragment
#print axioms ATL.Noncompactness.noncompact
#print axioms ATL.Noncompactness.finite_consistent
#print axioms ATL.Noncompactness.segment_finite
#print axioms ATL.Noncompactness.before_goal
#print axioms ATL.Noncompactness.early_hit
#print axioms ATL.Noncompactness.segment_lower
#print axioms ATL.Noncompactness.sharp
#print axioms ATL.Encoding.Listed.Forward.Common.upper_bits
#print axioms ATL.Encoding.Listed.Forward.Common.family_input
#print axioms ATL.Encoding.Listed.Forward.Common.family_counts
#print axioms ATL.Encoding.Listed.Forward.Common.lower_bits
#print axioms ATL.Encoding.Listed.Forward.Common.tight
#print axioms ATL.Model.StablePartition.projection
#print axioms ATL.Model.StablePartition.satisfies_iff
#print axioms ATL.Model.StablePartition.representative_independent
#print axioms ATL.Model.StablePartition.quotient_independent
#print axioms ATL.TypeElimination.survivors_length_le_types
#print axioms ATL.TypeElimination.ScheduledModel.stateCount_eq
#print axioms ATL.TypeElimination.ScheduledModel.stateCount_of_survivor
#print axioms ATL.TypeElimination.ScheduledModel.agenda_length_le_closure
#print axioms ATL.TypeElimination.ScheduledModel.survivors_length_le
#print axioms ATL.TypeElimination.ScheduledModel.survivors_pos_of_accepts
#print axioms ATL.TypeElimination.ScheduledModel.stateCount_bound
#print axioms ATL.TypeElimination.ScheduledModel.satisfying_witness_bound
#print axioms ATL.Encoding.Listed.Forward.Common.RowPass.exact
#print axioms ATL.Encoding.Listed.Forward.Common.RowPass.exact_list
#print axioms ATL.Encoding.Listed.Forward.Common.RowPass.table_input
#print axioms ATL.Encoding.Listed.Forward.Common.RowPass.exact_dictionary
#print axioms ATL.Encoding.Listed.Forward.Common.RowPass.selected_singleton
#print axioms ATL.Encoding.Listed.Forward.Common.RowPass.selected_targets
#print axioms ATL.Encoding.Listed.Forward.Common.RowPass.selected_slots
#print axioms ATL.Encoding.Listed.Forward.Common.RowPass.no_singleton_select
#print axioms ATL.Encoding.Listed.Forward.Common.RowPass.no_singleton_pack
#print axioms ATL.Encoding.Listed.Forward.Common.RowPass.no_singleton_exact
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.add
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.write_nil
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.write_append
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.reset
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.bits
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.destination
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.targets
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.inner
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.oneProposal
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.proposals
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.outer
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.append_seq
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.inspect
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.bumped
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.restorePlayers
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.rewind
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.flush
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.restoreLabels
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.labelBits
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.labels
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.back
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.player
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.singleton_body
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.seek
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.emit_slot
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.writeSlots
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.ordinary_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.compact_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.search
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.writeRow
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.row
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.dictionary
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.fixed
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.first
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.parallel
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.read_place
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.double
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.even
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.successor
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.odd
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.observation
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.one
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.full
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.menu_length
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.proposal_le
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.body_le
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.menu_le
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.seek_le
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.slots_le
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.slot_length_le
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.shorter
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.shared_le
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.compact_le
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.row_le
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.linear
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.scan_step
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.call
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.collect
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.turn
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.dispatch
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.ordered
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.many_le
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.output_le
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.players
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.labels
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.count
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.gauge_step
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.gauge
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.saveCount
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.saveWidth
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.header
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.point
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.copy
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.reset
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.refs
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.clear
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.restore
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.prepare
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.input
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.output
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.before
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.execution
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.transfer
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.setup_le
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.table_le
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.intermediate
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.cubic
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.add
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.upstream
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.switch
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.handoff
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.downstream
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.cubic
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.input_cubic
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.comparison
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.inputSize
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.lower
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.sharp
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.stress
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.gap
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.Finite.apply_mem
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.Finite.unary_mem
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.final_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.reader_idle
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.local_second
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.local_engine
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.locality
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.graph_iff
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.finite_control
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.append
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.slide
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.interior
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.origin
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.add
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.copy
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.rewind
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.enter
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.last
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.before
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.fixed
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.first
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.splitTime
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.upstream
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.switch
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.handoff
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.downstream
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.physical
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.cubic
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.cost_snoc
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.loop_le
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.width_le
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.width_setup
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.length
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.payload_le
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.states_le
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.linear
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.proposal_read
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.body_read
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.slots_read
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.row_read
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.many_read
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.read_bound
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.tight
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.upper
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.diagonal_lower
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.stage_tight
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.locality
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.graph_iff
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.finite_control
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.split
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.length_le
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.linear_tail
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.tight_tail
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.comparison
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.sharp
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.gap
#print axioms ATL.Encoding.Listed.Forward.Common.profile_floor
#print axioms ATL.Encoding.Listed.Forward.Common.index_floor
#print axioms ATL.Encoding.Listed.Forward.Common.output_obstruction
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.slot_cost
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.target_cost
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.stored_le
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.bits_le
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.distinct
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.subset_sum
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.inject_sum
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.key_count
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.cost
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.rekey
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.shortest
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.sharp
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.obstruction
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.Support.separate
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.Support.pay
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.sees_row
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.Support.varying
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.Support.per_player
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.Support.shared_cost
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.Support.row_cost
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.Support.bound
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.minimum
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.support_sharp
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.support_obstruction
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.Match.count
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.Match.sees
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.Match.bound
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.Match.at_start
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.image_support
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.image_occurs
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.transport
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.agrees_iff
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.Match.agrees
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.renamed_iff
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.Renamed.supported
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.renamed_minimum
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.renamed_obstruction
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.trans
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.limits
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.round_trip
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.emits
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.copy_step
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.run_dest
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.readout
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.tick_dest
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.after_dest
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.lower
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.outward
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.retreat
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.turn
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.attainable
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.optimum
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.tape_obstruction
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.add
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.commute
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.blank
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.skip
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.fill
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.enter
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.third
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.pivot
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.sweep
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.inward
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.before
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.close
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.stay_done
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.penultimate
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.first_halt
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.path
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.travel
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.saving
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.splitTime
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.upstream
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.switch
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.handoff
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.downstream
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.physical
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.shorter
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.comparison
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.locality
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.graph_iff
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.finite_control
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.return_bound
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Travel.far
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Online.inspect_end
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Online.remaining
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Online.penalty
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.consume
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.common
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.same_dest
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.optimal
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.choices_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.dict
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.balance
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.upper
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.diagonal_size
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.diagonal_ratio
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.split
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.bounds
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.relative
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.diagonal_ticks
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.unbounded
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.resolve_literal
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.restore_literal
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.literal_iff
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.choices_le
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.weight_le
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.dict_total
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.plain_bound
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.original_plain
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.plain_minimum
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.reach
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.stack_floor
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.rise
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.attainable
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.stage_floor
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.idle
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.engine
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.front
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.trace
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.gate
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.plain_optimum
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.materialization
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.clock
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.proposal_exact
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.body_exact
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.menu_exact
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.seek_exact
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.slots_exact
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.search_exact
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.slots_full
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.row_exact
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.projected
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.many_exact
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.ledger_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.ledger_halt
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.charge
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.charge_prefix
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.first_slot
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.unsuccessful
#print axioms ATL.Encoding.Listed.Forward.Common.Order.seek
#print axioms ATL.Encoding.Listed.Forward.Common.Order.selected
#print axioms ATL.Encoding.Listed.Forward.Common.Order.sum
#print axioms ATL.Encoding.Listed.Forward.Common.Order.stable
#print axioms ATL.Encoding.Listed.Forward.Common.Order.delayed
#print axioms ATL.Encoding.Listed.Forward.Common.Order.first_available
#print axioms ATL.Encoding.Listed.Forward.Common.Order.best
#print axioms ATL.Encoding.Listed.Forward.Common.Order.exact_halt
#print axioms ATL.Encoding.Listed.Forward.Common.Order.difference
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.single
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.zero
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.order
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.cell_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.choose_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.common_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.inline_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.build_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.table_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.write_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.shared_length
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.menu_length
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.exact_row
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.exact_total
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.two_sided
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.diagonal_work
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.gap
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Blocks.factor
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Blocks.group
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Blocks.adjacent
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Blocks.all_ranks
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Blocks.ranks
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Blocks.first
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Blocks.last_width
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Blocks.last
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Blocks.singleton
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Blocks.count
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Blocks.values
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Blocks.bounded
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Blocks.emit_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.length
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.low
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.read
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.wire
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.add
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.setup
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.scan
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.back
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.pass
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.items
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.rewind
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.block
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.split_runs
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.loop
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.finite
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.flip
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.output_length
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.header
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.header_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.fields
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.plan_halt
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.stride
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.plan_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.proposal_halt
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.ledger
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.charge
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.products
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.volume
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stride.budget
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.link
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.blocks
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.span
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.load
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.prepare
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.clear
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.erase
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.collect
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.cleanup
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.one
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.many
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.finite
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.reverse
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.literal_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.shared_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.menu_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.row_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.row_halt
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.word_length
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.cost_bound
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.total_bound
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.time_bound
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.valid_literal
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.append
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.flatten
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.valid_plan
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.valid_row
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Stream.row_bound
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Product.copy
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Product.back
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Product.times
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Product.clear
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Product.move
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Product.factor
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Product.fold
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Product.extra
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Product.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.mul_step
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.conv_step
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.send_step
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.send_run
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.call
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.products
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.convert
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.drain
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.prepared
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.finite
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.product
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.split
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.target_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.origin
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.fits
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.cell_halt
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.padded_cost
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.address_time
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.unit_bound
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.product_bound
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.digit_bound
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.work_bound
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.exact_setup
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.arity
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.factors
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.row_work
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Setup.physical_bound
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.link
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.pad
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.load
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.prepare
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.clear
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.erase
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.collect
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.cleanup
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.one
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.many
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.finite
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.reverse
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.literal_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.request_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.shared_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.menu_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.row_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.row_halt
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.pair_length
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.frame_length
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.same
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.delta
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.ledger
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.lower_row
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow.row_difference
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Source.heads
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Source.cut
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Source.split_row
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Source.read_row
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Source.shared_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Source.menu_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Source.stream
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Source.compiled
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Source.at_head
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Source.scan_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Source.whole
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Source.extract_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Source.dictionary_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Source.link
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.data_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.headers_cons
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.rev
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.first
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.prefixRun
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.indexRun
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.otherRun
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.later
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.suffixRun
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.baseRun
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.restore
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.read
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.pack_append
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.pack_frame
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.send
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.width
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.gapRun
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.startRun
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.strideRun
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.blocksRun
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.reverse
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.drain
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.chunks
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.assemble
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.count
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.raw_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.start_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.input_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.request
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.drain_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.ledger
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.link
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.skip
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.pass
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.back
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.clear
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.eraseBase
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.eraseWidth
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.miss
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.hit
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.ordered
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.absent
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.present
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.called
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.compiled
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.ledger
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Labels.link
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Labels.read
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Labels.write
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Labels.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Labels.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.link
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.rank
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.pre
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.post
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.base
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.width
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.rewind
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.reset
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.load
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.restore
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.once
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.one
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.actions
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.inline_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Arity.skip
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Arity.seek
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Arity.read
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Arity.back
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Arity.restore
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Arity.measure
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Arity.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Inline.measureStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Inline.loopStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Inline.commute
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Inline.emit
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Inline.header
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Inline.prepared
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Inline.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Inline.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.MenusRun.link
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.MenusRun.move
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.MenusRun.restore
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.MenusRun.advance
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.MenusRun.call
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.MenusRun.prior
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.MenusRun.split
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.MenusRun.sweep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.MenusRun.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Protect.arity
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Protect.action
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Protect.inlineSafe
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Protect.safe
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Protect.view
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Protect.preserve
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.dispatch
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.link
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.simulate
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.finishStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.read
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.width
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.base
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.count
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.pack
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.players
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.getBase
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.getWidth
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.unpack
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.swept
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.suffix
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.ledger
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Advance.trapped
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Advance.link
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Advance.active
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Advance.untilNext
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Advance.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Advance.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Archive.select
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Archive.seek
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Archive.labels
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Archive.repeatSafe
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Archive.aritySafe
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Archive.inlineStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Archive.menus
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Archive.safe
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.view
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.preserve
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.dispatch
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.link
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.simulate
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.skipStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.backlabels
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.storelabels
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.backcount
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.storecount
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.backbase
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.storebase
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.backaddr
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.storeaddr
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.storedest
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.storerows
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.fetchlabels
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.fetchcount
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.fetchbase
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.fetchaddr
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.fetchdest
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.fetchrows
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.pack
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.unpack
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.send
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.reverse
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.row
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.batch
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.extracted
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.headerStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.censusStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.widthStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.directoryStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.point
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.pair
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.states
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.duplicate
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.cleared
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.erase
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.seed
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.launch
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.bare
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.parse
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.count
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.prepared
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.finite
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.interface
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.multiply
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.convert
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.emit
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.safe
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.view
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.preserve
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.firstStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.secondStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.simulate
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.finite
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.labels
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.players
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.volume
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.address
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.source
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.transfer
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.tapes
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.readback
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.multiply
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.back
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.erase
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.move
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.digit
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.reset
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.players
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.menus
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.take
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.restore
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.destinations
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.labels
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.mask
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.row
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.batch
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.rewind
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.rows
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.before
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Capture.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.add
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.fixed
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.trace
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.segment
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.parseStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.collectStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.widthStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.identityStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.dictionaryStep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.volume
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.restored
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.commands
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.joined
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.emitted
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.targets
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.initial
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.input
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.word
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.before
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.complete
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.double
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.even
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.successor
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.odd
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.observation
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.finite
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.tapes
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.readback
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.parsed
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.captured
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.measured
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.prepared
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Front.identityPrefix
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Front.factor
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.rows
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.batch
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.combined
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.prepare
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.comparison
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.charged
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.fixedSignature
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.referencesLength
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.handoff
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.clock
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.original
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.append
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.literalCost
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.commonCost
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.actions
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.menuCost
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.menusCost
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.rowCost
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.advance
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.row
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.directory
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.driver
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.rowFits
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.header
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.data
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.chunk
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.split
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.account
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.payload
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.preparation
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.cellCost
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.price
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.arityTime
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.actionTime
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.toll
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.scaled
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.sharedTime
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.sweep
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.program
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.census
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.transfer
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.exactTime
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.fixedTime
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.outputTime
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.stress
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.single
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.separation
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.lower
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.sharp
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.refined
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.productFloor
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.gapFloor
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.actionFloor
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.totalAppend
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.menuFloor
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.players
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.address
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.sourceWidth
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.scales
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost.layout

-- GvD06, signed alternating tree automaton and finite alphabet.
#print axioms ATL.AlternatingTree.mem_compile
#print axioms ATL.AlternatingTree.compile_spec
#print axioms ATL.AlternatingTree.recurring_iff
#print axioms ATL.AlternatingTree.Run.buchi_iff
#print axioms ATL.AlternatingTree.expansion_iff
#print axioms ATL.TreeAutomaton.length_parts
#print axioms ATL.TreeAutomaton.self_mem
#print axioms ATL.TreeAutomaton.opposite
#print axioms ATL.TreeAutomaton.modal_mono
#print axioms ATL.TreeAutomaton.delta_mono
#print axioms ATL.TreeAutomaton.clash
#print axioms ATL.TreeAutomaton.states_length
#print axioms ATL.TreeAutomaton.least
#print axioms ATL.TreeAutomaton.Run.stable
#print axioms ATL.TreeAutomaton.disjoint
#print axioms ATL.TreeAutomaton.finite_image
#print axioms ATL.TreeAutomaton.positive_modal
#print axioms ATL.TreeAutomaton.negative_modal
#print axioms ATL.TreeAutomaton.has_budget
#print axioms ATL.TreeAutomaton.rank_ok
#print axioms ATL.TreeAutomaton.rank_le
#print axioms ATL.TreeAutomaton.progress
#print axioms ATL.TreeAutomaton.nested
#print axioms ATL.TreeAutomaton.accepts_of_holds
#print axioms ATL.TreeAutomaton.accepts_iff
#print axioms ATL.TreeAutomaton.root_language
#print axioms ATL.TreeAutomaton.nonempty_iff
#print axioms ATL.TreeAutomaton.covers
#print axioms ATL.TreeAutomaton.mem_states
#print axioms ATL.TreeAutomaton.mem_slots
#print axioms ATL.TreeAutomaton.row_mono
#print axioms ATL.TreeAutomaton.transition_spec
#print axioms ATL.TreeAutomaton.part_size
#print axioms ATL.TreeAutomaton.trim
#print axioms ATL.TreeAutomaton.transition_iff
#print axioms ATL.TreeAutomaton.machine_of_run
#print axioms ATL.TreeAutomaton.run_of_machine
#print axioms ATL.TreeAutomaton.language
#print axioms ATL.TreeAutomaton.satisfiable
#print axioms ATL.TreeAutomaton.base_mem
#print axioms ATL.TreeAutomaton.names_spec
#print axioms ATL.TreeAutomaton.decode
#print axioms ATL.TreeAutomaton.number_length
#print axioms ATL.TreeAutomaton.number_truth
#print axioms ATL.TreeAutomaton.numbered_sat
#print axioms ATL.TreeAutomaton.projected_language
#print axioms ATL.TreeAutomaton.projected_nonempty
#print axioms ATL.Complexity.SerialMaps.small
#print axioms ATL.Complexity.SerialMaps.recover
#print axioms ATL.Complexity.SerialMaps.canonical_map
#print axioms ATL.Complexity.SerialMaps.correct
#print axioms ATL.Complexity.SerialMaps.fixed
#print axioms ATL.Complexity.SerialMaps.supplied
#print axioms ATL.Complexity.SerialMaps.tight
#print axioms ATL.Complexity.SerialMaps.general
#print axioms ATL.Complexity.SerialMaps.length_of_canonical
#print axioms ATL.Complexity.SerialMaps.payload
#print axioms ATL.Complexity.SerialMaps.wide_length
#print axioms ATL.Complexity.SerialMaps.atom_width
#print axioms ATL.Complexity.SerialMaps.pad_overhead
#print axioms ATL.Complexity.SerialMaps.padded_length
#print axioms ATL.Complexity.SerialMaps.local_iff
#print axioms ATL.Complexity.SerialMaps.loaded
#print axioms ATL.Complexity.SerialMaps.guard
#print axioms ATL.Complexity.SerialMaps.checked
#print axioms ATL.Complexity.SerialMaps.width_rejected
#print axioms ATL.Complexity.SerialMaps.parse_rejected
#print axioms ATL.Complexity.Serial.covers
#print axioms ATL.Complexity.Serial.yes
#print axioms ATL.Complexity.Serial.no
#print axioms ATL.Complexity.Serial.thenRun
#print axioms ATL.Complexity.Serial.proceed
#print axioms ATL.Complexity.Serial.plain
#print axioms ATL.Complexity.Serial.skip
#print axioms ATL.Complexity.Serial.Run.room
#print axioms ATL.Complexity.Serial.abort
#print axioms ATL.Complexity.Serial.Trace.lift
#print axioms ATL.Complexity.Serial.jump
#print axioms ATL.Complexity.Serial.first_here
#print axioms ATL.Complexity.Serial.here_digit
#print axioms ATL.Complexity.Serial.here_next
#print axioms ATL.Complexity.Serial.rewind
#print axioms ATL.Complexity.Serial.entry
#print axioms ATL.Complexity.Serial.leave
#print axioms ATL.Complexity.Serial.Run.trace
#print axioms ATL.Complexity.Serial.inverse
#print axioms ATL.Complexity.Serial.recover
#print axioms ATL.Complexity.Serial.tick
#print axioms ATL.Complexity.Serial.exec
#print axioms ATL.Complexity.Serial.sound
#print axioms ATL.Complexity.Serial.logarithmic
#print axioms ATL.Complexity.Serial.flipBank
#print axioms ATL.Complexity.Serial.place
#print axioms ATL.Complexity.Serial.back_run
#print axioms ATL.Complexity.Serial.bump_eq
#print axioms ATL.Complexity.Serial.grow_run
#print axioms ATL.Complexity.Serial.inc_run
#print axioms ATL.Complexity.Serial.shrink_length
#print axioms ATL.Complexity.Serial.shrink_value
#print axioms ATL.Complexity.Serial.borrow_run
#print axioms ATL.Complexity.Serial.dec_run
#print axioms ATL.Complexity.Serial.bump_value
#print axioms ATL.Complexity.Serial.bump_width
#print axioms ATL.Complexity.Serial.bump_exact
#print axioms ATL.Complexity.Serial.seek_run
#print axioms ATL.Complexity.Serial.left_run
#print axioms ATL.Complexity.Serial.eat_run
#print axioms ATL.Complexity.Serial.copy_run
#print axioms ATL.Complexity.Serial.snoc
#print axioms ATL.Complexity.Serial.valid_cons
#print axioms ATL.Complexity.Serial.valid_index
#print axioms ATL.Complexity.Serial.prepend
#print axioms ATL.Complexity.Serial.compare_run
#print axioms ATL.Complexity.Serial.peel
#print axioms ATL.Complexity.Serial.push
#print axioms ATL.Complexity.Serial.smaller
#print axioms ATL.Complexity.Serial.forest_iff
#print axioms ATL.Complexity.Serial.tree_iff
#print axioms ATL.Complexity.Serial.bit_nil
#print axioms ATL.Complexity.Serial.pop_run
#print axioms ATL.Complexity.Serial.bit_cons
#print axioms ATL.Complexity.Serial.finish_run
#print axioms ATL.Complexity.Serial.cons_result
#print axioms ATL.Complexity.Serial.leaf_run
#print axioms ATL.Complexity.Serial.body_run
#print axioms ATL.Complexity.Serial.rejected
#print axioms ATL.Complexity.Serial.complete
#print axioms ATL.Complexity.Serial.continue_scan
#print axioms ATL.Complexity.Serial.validate
#print axioms ATL.Complexity.Serial.init_run
#print axioms ATL.Complexity.Serial.tally_run
#print axioms ATL.Complexity.Serial.parse_run
#print axioms ATL.Complexity.Serial.lead_run
#print axioms ATL.Complexity.Serial.validate_word
#print axioms ATL.Complexity.Serial.good_iff
#print axioms ATL.Complexity.Serial.invalid
#print axioms ATL.Complexity.Serial.emit_run
#print axioms ATL.Complexity.Serial.literal_run
#print axioms ATL.Complexity.Serial.header_run
#print axioms ATL.Complexity.Serial.intro_run
#print axioms ATL.Complexity.Serial.field_run
#print axioms ATL.Complexity.Serial.atom_step
#print axioms ATL.Complexity.Serial.neg_step
#print axioms ATL.Complexity.Serial.or_step
#print axioms ATL.Complexity.Serial.modal_step
#print axioms ATL.Complexity.Serial.next_step
#print axioms ATL.Complexity.Serial.always_step
#print axioms ATL.Complexity.Serial.stream_tree
#print axioms ATL.Complexity.Serial.stream_all
#print axioms ATL.Complexity.Serial.stream_first
#print axioms ATL.Complexity.Serial.begin_run
#print axioms ATL.Complexity.Serial.wide_run
#print axioms ATL.Complexity.Serial.mark_run
#print axioms ATL.Complexity.Serial.prefix_run
#print axioms ATL.Complexity.Serial.tight_run
#print axioms ATL.Complexity.Serial.total
#print axioms ATL.Complexity.Serial.space_bound
#print axioms ATL.Complexity.Serial.wide_prints
#print axioms ATL.Complexity.Serial.tight_prints
#print axioms ATL.Complexity.Serial.wide_space
#print axioms ATL.Complexity.Serial.tight_space
#print axioms ATL.Complexity.Serial.wide_timed
#print axioms ATL.Complexity.Serial.tight_timed
#print axioms ATL.Complexity.Serial.fixed_reduction
#print axioms ATL.Complexity.Serial.supplied_reduction
#print axioms ATL.Complexity.Serial.tight_reduction
#print axioms ATL.Complexity.Serial.general_reduction
#print axioms ATL.Hintikka.roundtrip
#print axioms ATL.Hintikka.Closed.unpack
#print axioms ATL.Hintikka.extended_conj
#print axioms ATL.Hintikka.extended_grand
#print axioms ATL.Hintikka.extended_always
#print axioms ATL.Hintikka.extended_until
#print axioms ATL.Hintikka.extended_closed
#print axioms ATL.Hintikka.of_model
#print axioms ATL.Hintikka.witness_of_model
#print axioms ATL.Hintikka.always_invariant
#print axioms ATL.Hintikka.until_exclusion
#print axioms ATL.Hintikka.truth
#print axioms ATL.Hintikka.model_of_witness
#print axioms ATL.Hintikka.on_frame
#print axioms ATL.Hintikka.signs
#print axioms ATL.Hintikka.sufficient
#print axioms ATL.Hintikka.kit_size
#print axioms ATL.Hintikka.source_size
#print axioms ATL.Hintikka.core_bound
#print axioms ATL.Hintikka.restrict_closed
#print axioms ATL.Hintikka.restrict
#print axioms ATL.Hintikka.finite_labels
#print axioms ATL.Hintikka.inside
#print axioms ATL.Hintikka.envelope_size
#print axioms ATL.Hintikka.envelope_closed
#print axioms ATL.Hintikka.covered
#print axioms ATL.Hintikka.extended_size
#print axioms ATL.Hintikka.extended_covered
#print axioms ATL.Hintikka.minimal_exists
#print axioms ATL.Hintikka.Minimal.within
#print axioms ATL.Hintikka.sr_bound
#print axioms ATL.Hintikka.sr_contains
#print axioms ATL.Hintikka.sr_closed
#print axioms ATL.Hintikka.sr_next
#print axioms ATL.Hintikka.serial_true
#print axioms ATL.Hintikka.minimize_inside
#print axioms ATL.Hintikka.sr_model
#print axioms ATL.Hintikka.minimal_choice
#print axioms ATL.Hintikka.rigid_choice
#print axioms ATL.Hintikka.Boundary.cl_subset
#print axioms ATL.Hintikka.Boundary.absent
#print axioms ATL.Hintikka.Boundary.introduced
#print axioms ATL.Hintikka.Boundary.no_closed
#print axioms ATL.Hintikka.Boundary.minimal
#print axioms ATL.Hintikka.Boundary.state_outside
#print axioms ATL.Hintikka.enumerate
#print axioms ATL.Hintikka.Tableau.order_exists
#print axioms ATL.Hintikka.Tableau.Order.width_pos
#print axioms ATL.Hintikka.Tableau.Order.low_mem
#print axioms ATL.Hintikka.Tableau.Order.high_mem
#print axioms ATL.Hintikka.Tableau.Order.unique_owner
#print axioms ATL.Hintikka.Tableau.Order.unique_selected
#print axioms ATL.Hintikka.Tableau.Order.contained
#print axioms ATL.Hintikka.Tableau.Order.force
#print axioms ATL.Hintikka.Tableau.Order.respond
#print axioms ATL.Hintikka.Tableau.Order.pre_bound
#print axioms ATL.Hintikka.fuse
#print axioms ATL.Hintikka.fuse_reply
#print axioms ATL.Hintikka.common_outcome
#print axioms ATL.Hintikka.Tableau.Order.next_model
#print axioms ATL.Hintikka.Tableau.bound_length
#print axioms ATL.Hintikka.Tableau.enough
#print axioms ATL.Hintikka.Tableau.serial_allowed
#print axioms ATL.Hintikka.Tableau.bounded
#print axioms ATL.Hintikka.Tableau.has_order
#print axioms ATL.Hintikka.Tableau.sr_sub_model
#print axioms ATL.Hintikka.Tableau.initial_model
#print axioms ATL.Hintikka.Tableau.local_survival
#print axioms ATL.Hintikka.Tableau.masks_length
#print axioms ATL.Hintikka.Tableau.mem_masks
#print axioms ATL.Hintikka.Tableau.common_bound
#print axioms ATL.Hintikka.Tableau.distinct_bound
#print axioms ATL.Hintikka.Tableau.no_target
#print axioms ATL.Hintikka.Minimality.node_closed
#print axioms ATL.Hintikka.Minimality.forced
#print axioms ATL.Hintikka.Minimality.unique
#print axioms ATL.Hintikka.Minimality.absent
#print axioms ATL.Hintikka.Minimality.successors
#print axioms ATL.Hintikka.Minimality.only_node
#print axioms ATL.Hintikka.Minimality.eliminated
#print axioms ATL.Hintikka.Minimality.satisfies
#print axioms ATL.Hintikka.Minimality.actual
#print axioms ATL.Hintikka.Minimality.obstruction
#print axioms ATL.Hintikka.Minimality.concrete_order
#print axioms ATL.Hintikka.Minimality.consistent_node
#print axioms ATL.Hintikka.Minimality.self_loop
#print axioms ATL.Hintikka.Minimality.graph
#print axioms ATL.Hintikka.Minimality.unmarked
#print axioms ATL.Hintikka.Minimality.enlarged_closed
#print axioms ATL.Hintikka.Minimality.beta_conflict
#print axioms ATL.Hintikka.Tableau.Board.yes_force
#print axioms ATL.Hintikka.Tableau.Board.no_reply
#print axioms ATL.Hintikka.Tableau.Board.yes_child
#print axioms ATL.Hintikka.Tableau.Board.no_child
#print axioms ATL.Hintikka.Tableau.Board.until_step
#print axioms ATL.Hintikka.Tableau.Board.fail_step
#print axioms ATL.Hintikka.Tableau.Board.complete
#print axioms ATL.Hintikka.Tableau.Board.later
#print axioms ATL.Hintikka.Tableau.Board.grow
#print axioms ATL.Hintikka.Tableau.Board.uniform
#print axioms ATL.Hintikka.Tableau.Board.finite_rank
#print axioms ATL.Hintikka.Tableau.Board.minimum
#print axioms ATL.Hintikka.Tableau.Board.ranked
#print axioms ATL.Hintikka.Tableau.Board.nearer
#print axioms ATL.Hintikka.Tableau.Board.Cycle.select
#print axioms ATL.Hintikka.Tableau.Board.Cycle.edge
#print axioms ATL.Hintikka.Tableau.Board.Cycle.decrease
#print axioms ATL.Hintikka.Tableau.Board.Cycle.service
#print axioms ATL.Hintikka.Tableau.Board.Cycle.image
#print axioms ATL.Hintikka.Tableau.Board.Cycle.enforce
#print axioms ATL.Hintikka.Tableau.Board.Cycle.oppose
#print axioms ATL.Hintikka.Tableau.Board.Cycle.fulfil
#print axioms ATL.Hintikka.Tableau.Board.Cycle.failure
#print axioms ATL.Hintikka.Tableau.Board.Cycle.structure_of_cycle
#print axioms ATL.Hintikka.Tableau.Board.Cycle.positional
#print axioms ATL.Hintikka.Tableau.Live.finite_vertices
#print axioms ATL.Hintikka.Tableau.Live.schedule
#print axioms ATL.Hintikka.Tableau.Live.extraction
#print axioms ATL.Hintikka.Tableau.Live.realizes_until
#print axioms ATL.Hintikka.Tableau.Live.necessary
#print axioms ATL.Hintikka.Tableau.Live.no_open
#print axioms ATL.Hintikka.Tableau.Event.pending
#print axioms ATL.Hintikka.Tableau.Event.of_pending
#print axioms ATL.Hintikka.Tableau.Event.grand_unindexed
#print axioms ATL.Hintikka.Tableau.Event.grand_dual
#print axioms ATL.Hintikka.Tableau.Board.follows_event
#print axioms ATL.Hintikka.Tableau.Board.carry
#print axioms ATL.Hintikka.Tableau.Board.marked_realized
#print axioms ATL.Hintikka.Tableau.Board.mark_grow
#print axioms ATL.Hintikka.Tableau.Board.target_mark
#print axioms ATL.Hintikka.Tableau.Board.layer_mark
#print axioms ATL.Hintikka.Tableau.Board.realized_iff_marked
#print axioms ATL.Hintikka.Tableau.Rounds.constant
#print axioms ATL.Hintikka.Tableau.Rounds.mem
#print axioms ATL.Hintikka.Tableau.Rounds.strict
#print axioms ATL.Hintikka.Tableau.Rounds.stable
#print axioms ATL.Hintikka.Tableau.Rounds.rising
#print axioms ATL.Hintikka.Tableau.Rounds.bounded
#print axioms ATL.Hintikka.Tableau.orders_exist
#print axioms ATL.Hintikka.Tableau.nodes
#print axioms ATL.Hintikka.Tableau.Orders.mark_bound
#print axioms ATL.Hintikka.Tableau.Orders.terminal_marks
#print axioms ATL.Hintikka.Tableau.Orders.Stable.transfer
#print axioms ATL.Hintikka.Tableau.Orders.Stable.terminal_iff
#print axioms ATL.Hintikka.Tableau.Orders.agenda_exists
#print axioms ATL.Hintikka.Tableau.Orders.pass_sub
#print axioms ATL.Hintikka.Tableau.Orders.sweep_sub
#print axioms ATL.Hintikka.Tableau.Orders.stage_sub
#print axioms ATL.Hintikka.Tableau.Orders.termination
#print axioms ATL.Hintikka.Tableau.Orders.stopped
#print axioms ATL.Hintikka.Tableau.Orders.split_pass
#print axioms ATL.Hintikka.Tableau.Orders.fixed_e3
#print axioms ATL.Hintikka.Tableau.Orders.fixed_tests
#print axioms ATL.Hintikka.Tableau.Orders.stable_final
#print axioms ATL.Hintikka.Tableau.Orders.finished
#print axioms ATL.Hintikka.Tableau.Orders.live_open
#print axioms ATL.Hintikka.Tableau.Orders.open_model
#print axioms ATL.Hintikka.Tableau.Orders.literal_closed
#print axioms ATL.Hintikka.Tableau.Orders.marks_mono
#print axioms ATL.Hintikka.Tableau.Orders.final_sound
#print axioms ATL.Hintikka.Tableau.Orders.SoundSet.keep2
#print axioms ATL.Hintikka.Tableau.Orders.SoundSet.keep3
#print axioms ATL.Hintikka.Tableau.Orders.SoundSet.keep_pass
#print axioms ATL.Hintikka.Tableau.Orders.SoundSet.greatest
#print axioms ATL.Hintikka.Tableau.Orders.agenda_invariant
#print axioms ATL.Hintikka.Tableau.Orders.Run.invariant
#print axioms ATL.Hintikka.Tableau.Orders.Run.bound
#print axioms ATL.Hintikka.Tableau.Orders.Run.terminal
#print axioms ATL.Hintikka.Tableau.Order.index_unique
#print axioms ATL.Hintikka.Tableau.Order.low_match
#print axioms ATL.Hintikka.Tableau.Order.high_match
#print axioms ATL.Hintikka.Tableau.Order.remap
#print axioms ATL.Hintikka.Tableau.Order.Same.flip
#print axioms ATL.Hintikka.Tableau.Order.Same.body_sub
#print axioms ATL.Hintikka.Tableau.Order.Same.pre
#print axioms ATL.Hintikka.Tableau.Order.Same.event_imp
#print axioms ATL.Hintikka.Tableau.Order.Same.event
#print axioms ATL.Hintikka.Tableau.Orders.initial_sub
#print axioms ATL.Hintikka.Tableau.Orders.initial_eq
#print axioms ATL.Hintikka.Tableau.Orders.first_eq
#print axioms ATL.Hintikka.Tableau.Orders.total_imp
#print axioms ATL.Hintikka.Tableau.Orders.marks_imp
#print axioms ATL.Hintikka.Tableau.Orders.change_order
#print axioms ATL.Hintikka.Tableau.Orders.final_eq
#print axioms ATL.Hintikka.Tableau.Orders.open_iff
#print axioms ATL.Hintikka.Tableau.Orders.construct_sub
#print axioms ATL.Hintikka.Tableau.Orders.construct_complete
#print axioms ATL.Hintikka.Tableau.Orders.construction
#print axioms ATL.Hintikka.Tableau.Orders.menu
#print axioms ATL.Hintikka.Tableau.Live.finite_carrier
#print axioms ATL.Hintikka.Tableau.Orders.finite_model
#print axioms ATL.Hintikka.Tableau.Prepare.true_test
#print axioms ATL.Hintikka.Tableau.Prepare.true_guard
#print axioms ATL.Hintikka.Tableau.Prepare.equivalent
#print axioms ATL.Hintikka.Tableau.Prepare.decides
#print axioms ATL.Hintikka.Tableau.Prepare.pivot_count
#print axioms ATL.Hintikka.Tableau.Prepare.pivot_size
#print axioms ATL.Hintikka.Tableau.Prepare.test_size
#print axioms ATL.Hintikka.Tableau.Prepare.input_size
#print axioms ATL.Hintikka.Tableau.Prepare.cover_test
#print axioms ATL.Hintikka.Tableau.Prepare.nested
#print axioms ATL.Hintikka.Tableau.Prepare.cover_needs
#print axioms ATL.Hintikka.Tableau.Prepare.margin_enough
#print axioms ATL.Hintikka.Tableau.Prepare.margin_bound
#print axioms ATL.Hintikka.Tableau.Prepare.carries
#print axioms ATL.Hintikka.Tableau.Prepare.target_decided
#print axioms ATL.Hintikka.Tableau.Order.fuse_goals
#print axioms ATL.Hintikka.Tableau.Order.post
#print axioms ATL.Hintikka.Tableau.Order.low_default
#print axioms ATL.Hintikka.Tableau.Order.high_default
#print axioms ATL.Hintikka.Tableau.Order.low_progress
#print axioms ATL.Hintikka.Tableau.Order.high_progress
#print axioms ATL.Hintikka.Tableau.Order.grand_progress
#print axioms ATL.Hintikka.Tableau.Orders.region_stable
#print axioms ATL.Hintikka.Tableau.Orders.region_child
#print axioms ATL.Hintikka.Tableau.Orders.region_hit
#print axioms ATL.Hintikka.Tableau.Orders.service_hit
#print axioms ATL.Hintikka.Tableau.Orders.service_step
#print axioms ATL.Hintikka.Tableau.Orders.region_root
#print axioms ATL.Hintikka.Tableau.Orders.reach_service
#print axioms ATL.Hintikka.Tableau.Orders.fail_service
#print axioms ATL.Hintikka.Tableau.Orders.region_sound
#print axioms ATL.Hintikka.Tableau.Orders.responsive_open
#print axioms ATL.Hintikka.Tableau.Prepare.responsive
#print axioms ATL.Hintikka.Tableau.Prepare.survives
#print axioms ATL.Hintikka.Tableau.Prepare.small
#print axioms ATL.Hintikka.Tableau.Prepare.correct
#print axioms ATL.Hintikka.Tableau.Prepare.project
#print axioms ATL.Hintikka.Tableau.Prepare.separation
#print axioms ATL.Hintikka.Tableau.Prepare.pivot_pair
#print axioms ATL.Hintikka.Tableau.Prepare.extra_length
#print axioms ATL.Hintikka.Tableau.Prepare.compact_length
#print axioms ATL.Hintikka.Tableau.Prepare.test_mem
#print axioms ATL.Hintikka.Tableau.Prepare.extra_closed
#print axioms ATL.Hintikka.Tableau.Prepare.compact_enough
#print axioms ATL.Hintikka.Tableau.Prepare.compact_bound
#print axioms ATL.Hintikka.Tableau.Live.short_schedule
#print axioms ATL.Hintikka.Tableau.Live.short_menu
#print axioms ATL.Hintikka.Tableau.Live.short_states
#print axioms ATL.Hintikka.Tableau.Live.economical
#print axioms ATL.Hintikka.Tableau.Prepare.linear_exponent
#print axioms ATL.Hintikka.Tableau.Grand.impossible
#print axioms ATL.Hintikka.Tableau.Grand.valid
#print axioms ATL.Hintikka.Tableau.Grand.down
#print axioms ATL.Hintikka.Tableau.Grand.forced
#print axioms ATL.Hintikka.Tableau.Grand.expand
#print axioms ATL.Hintikka.Tableau.Grand.root
#print axioms ATL.Hintikka.Tableau.Grand.self
#print axioms ATL.Hintikka.Tableau.Grand.only
#print axioms ATL.Hintikka.Tableau.Grand.keep2
#print axioms ATL.Hintikka.Tableau.Grand.keep_pass
#print axioms ATL.Hintikka.Tableau.Grand.skipped
#print axioms ATL.Hintikka.Tableau.Grand.rejected
#print axioms ATL.Hintikka.Tableau.Prepare.source_support
#print axioms ATL.Hintikka.Tableau.Prepare.pivot_support
#print axioms ATL.Hintikka.Tableau.Prepare.test_support
#print axioms ATL.Hintikka.Tableau.Prepare.input_support
#print axioms ATL.Hintikka.Tableau.Prepare.tight
#print axioms ATL.Hintikka.Tableau.Prepare.agreement
#print axioms ATL.Hintikka.Tableau.Prepare.tight_instance
#print axioms ATL.AlternatingTree.finite_max
#print axioms ATL.AlternatingTree.Run.delay_up
#print axioms ATL.AlternatingTree.Run.child_iff
#print axioms ATL.AlternatingTree.Run.escape
#print axioms ATL.AlternatingTree.Run.suffix
#print axioms ATL.AlternatingTree.Run.bounded
#print axioms ATL.AlternatingTree.Machine.initial_valid
#print axioms ATL.AlternatingTree.Machine.child_valid
#print axioms ATL.AlternatingTree.Machine.phase_mono
#print axioms ATL.AlternatingTree.Machine.phase_up
#print axioms ATL.AlternatingTree.Run.uniform
#print axioms ATL.AlternatingTree.Run.representative
#print axioms ATL.AlternatingTree.Run.choose
#print axioms ATL.AlternatingTree.Run.progress
#print axioms ATL.AlternatingTree.Run.wins
#print axioms ATL.AlternatingTree.first_nat
#print axioms ATL.AlternatingTree.Machine.plan
#print axioms ATL.AlternatingTree.Plan.clause
#print axioms ATL.AlternatingTree.Plan.thread
#print axioms ATL.AlternatingTree.Plan.reset
#print axioms ATL.AlternatingTree.Plan.buchi
#print axioms ATL.AlternatingTree.Machine.nonempty_iff
#print axioms ATL.AlternatingTree.Cell.count
#print axioms ATL.AlternatingTree.Cell.size
#print axioms ATL.AlternatingTree.Cell.extensional
#print axioms ATL.AlternatingTree.Cell.complete
#print axioms ATL.AlternatingTree.cross_size
#print axioms ATL.AlternatingTree.cross_mem
#print axioms ATL.AlternatingTree.choice_count
#print axioms ATL.AlternatingTree.choices_complete
#print axioms ATL.AlternatingTree.Machine.finite
#print axioms ATL.AlternatingTree.Machine.phase_change
#print axioms ATL.AlternatingTree.Machine.phase_bound
#print axioms ATL.AlternatingTree.Machine.outer_valid
#print axioms ATL.AlternatingTree.Machine.fixed
#print axioms ATL.AlternatingTree.Machine.greatest
#print axioms ATL.AlternatingTree.Machine.solved
#print axioms ATL.AlternatingTree.Machine.decision
#print axioms ATL.AlternatingTree.Data.clear_iff
#print axioms ATL.AlternatingTree.Data.same_iff
#print axioms ATL.AlternatingTree.Data.member_iff
#print axioms ATL.AlternatingTree.Data.filter_iff
#print axioms ATL.AlternatingTree.Data.Represents.valid
#print axioms ATL.AlternatingTree.Data.Represents.legal
#print axioms ATL.AlternatingTree.Data.Represents.send
#print axioms ATL.AlternatingTree.Data.Represents.domain_iff
#print axioms ATL.AlternatingTree.Data.Represents.pre_iff
#print axioms ATL.AlternatingTree.Data.Represents.phases_iff
#print axioms ATL.AlternatingTree.Data.Represents.rounds_iff
#print axioms ATL.AlternatingTree.Data.Represents.correct
#print axioms ATL.AlternatingTree.Mapping.preserves
#print axioms ATL.AlternatingTree.Mapping.transfer
#print axioms ATL.AlternatingTree.Coding.equivalent
#print axioms ATL.AlternatingTree.Coding.transition
#print axioms ATL.TreeAutomaton.Eval.agree_iff
#print axioms ATL.TreeAutomaton.Eval.modal_iff
#print axioms ATL.TreeAutomaton.Eval.bits_cover
#print axioms ATL.TreeAutomaton.Eval.bits_count
#print axioms ATL.TreeAutomaton.Eval.unpack_pack
#print axioms ATL.TreeAutomaton.Eval.pack_unpack
#print axioms ATL.TreeAutomaton.Eval.subs_decode
#print axioms ATL.TreeAutomaton.Eval.signed_map
#print axioms ATL.TreeAutomaton.Eval.good_iff
#print axioms ATL.TreeAutomaton.Eval.eval_iff
#print axioms ATL.TreeAutomaton.Eval.member
#print axioms ATL.TreeAutomaton.Eval.request_iff
#print axioms ATL.TreeAutomaton.Eval.represents
#print axioms ATL.TreeAutomaton.Eval.correct
#print axioms ATL.TreeAutomaton.Eval.decideSAT_iff
#print axioms ATL.TreeAutomaton.Eval.ids_bound
#print axioms ATL.TreeAutomaton.Eval.slot_ok
#print axioms ATL.TreeAutomaton.Eval.rename_eq
#print axioms ATL.TreeAutomaton.Eval.projected_length
#print axioms ATL.TreeAutomaton.Eval.projected_sat
#print axioms ATL.TreeAutomaton.Eval.search_iff
#print axioms ATL.TreeAutomaton.Eval.states_count
#print axioms ATL.TreeAutomaton.Eval.alphabet_bound
#print axioms ATL.AlternatingTree.Bill.scan_out
#print axioms ATL.AlternatingTree.Bill.scan_le
#print axioms ATL.AlternatingTree.Bill.probe_count
#print axioms ATL.AlternatingTree.Bill.collect_out
#print axioms ATL.AlternatingTree.Bill.collect_le
#print axioms ATL.AlternatingTree.Data.inspect_out
#print axioms ATL.AlternatingTree.Data.inspect_count
#print axioms ATL.AlternatingTree.Data.trial_out
#print axioms ATL.AlternatingTree.Data.trial_le
#print axioms ATL.AlternatingTree.Data.inner_out
#print axioms ATL.AlternatingTree.Data.outer_out
#print axioms ATL.AlternatingTree.Data.measured_out
#print axioms ATL.AlternatingTree.Data.layer_le
#print axioms ATL.AlternatingTree.Data.inner_le
#print axioms ATL.AlternatingTree.Data.outer_le
#print axioms ATL.AlternatingTree.Data.measured_le
#print axioms ATL.AlternatingTree.Data.exponential
#print axioms ATL.TreeAutomaton.Eval.timed_out
#print axioms ATL.TreeAutomaton.Eval.timed_bound
#print axioms ATL.TreeAutomaton.Eval.timed_correct
#print axioms ATL.TreeAutomaton.Eval.pairs_count
#print axioms ATL.TreeAutomaton.Eval.input_choices
#print axioms ATL.TreeAutomaton.Eval.matrix_out
#print axioms ATL.TreeAutomaton.Eval.matrix_le
#print axioms ATL.TreeAutomaton.Eval.row_out
#print axioms ATL.TreeAutomaton.Eval.row_le
#print axioms ATL.TreeAutomaton.Eval.active_bound
#print axioms ATL.TreeAutomaton.Eval.direction_bound
#print axioms ATL.TreeAutomaton.Eval.power_le
#print axioms ATL.TreeAutomaton.Eval.fixed_player_probes
#print axioms ATL.AlternatingTree.selection_size
#print axioms ATL.AlternatingTree.relation_size
#print axioms ATL.AlternatingTree.Data.domain_bound
#print axioms ATL.AlternatingTree.Data.filtered
#print axioms ATL.AlternatingTree.Data.phases_bound
#print axioms ATL.AlternatingTree.Data.rounds_bound
#print axioms ATL.AlternatingTree.Data.both_bound
#print axioms ATL.AlternatingTree.Data.send_size
#print axioms ATL.AlternatingTree.Bill.find_out
#print axioms ATL.AlternatingTree.Bill.find_count
#print axioms ATL.AlternatingTree.Bill.included_out
#print axioms ATL.AlternatingTree.Bill.included_le
#print axioms ATL.AlternatingTree.Bill.compare_out
#print axioms ATL.AlternatingTree.Bill.compare_le
#print axioms ATL.AlternatingTree.Data.lookup_out
#print axioms ATL.AlternatingTree.Data.lookup_le
#print axioms ATL.AlternatingTree.Data.hit_out
#print axioms ATL.AlternatingTree.Data.hit_le
#print axioms ATL.AlternatingTree.Data.send_out
#print axioms ATL.AlternatingTree.Data.send_le
#print axioms ATL.AlternatingTree.Data.direction_spec
#print axioms ATL.AlternatingTree.Data.support_spec
#print axioms ATL.AlternatingTree.Data.intersect_spec
#print axioms ATL.AlternatingTree.Data.joins_spec
#print axioms ATL.AlternatingTree.Data.updates_spec
#print axioms ATL.AlternatingTree.Data.administrative_spec
#print axioms ATL.TreeAutomaton.Eval.fits.scalar
#print axioms ATL.TreeAutomaton.Eval.fits.mul
#print axioms ATL.TreeAutomaton.Eval.fits.add
#print axioms ATL.TreeAutomaton.Eval.fits.cap
#print axioms ATL.TreeAutomaton.Eval.price_bound
#print axioms ATL.TreeAutomaton.Eval.extra_bound
#print axioms ATL.TreeAutomaton.Eval.charged_bound
#print axioms ATL.TreeAutomaton.Eval.charge_power_le
#print axioms ATL.TreeAutomaton.Eval.charged_correct
#print axioms ATL.AlternatingTree.Generate.copy_spec
#print axioms ATL.AlternatingTree.Generate.transform_spec
#print axioms ATL.AlternatingTree.Generate.selections_spec
#print axioms ATL.AlternatingTree.Generate.product_spec
#print axioms ATL.AlternatingTree.Generate.tabulate_spec
#print axioms ATL.AlternatingTree.Generate.indices_spec
#print axioms ATL.AlternatingTree.Generate.cells_spec
#print axioms ATL.AlternatingTree.Work.Pays.weaken
#print axioms ATL.AlternatingTree.Work.Pays.thenDo
#print axioms ATL.AlternatingTree.Work.Pays.join
#print axioms ATL.AlternatingTree.Work.loop_step
#print axioms ATL.AlternatingTree.Work.reduce_spec
#print axioms ATL.AlternatingTree.Work.all_spec
#print axioms ATL.AlternatingTree.Work.any_spec
#print axioms ATL.AlternatingTree.Work.keep_spec
#print axioms ATL.AlternatingTree.Generate.edges_spec
#print axioms ATL.AlternatingTree.Generate.actions_spec
#print axioms ATL.AlternatingTree.Generate.included
#print axioms ATL.AlternatingTree.Generate.live_spec
#print axioms ATL.AlternatingTree.Generate.count_spec
#print axioms ATL.AlternatingTree.Generate.domain_spec
#print axioms ATL.TreeAutomaton.Eval.Prepare.atoms_out
#print axioms ATL.TreeAutomaton.Eval.Prepare.atoms_le
#print axioms ATL.TreeAutomaton.Eval.Prepare.seek_out
#print axioms ATL.TreeAutomaton.Eval.Prepare.seek_le
#print axioms ATL.TreeAutomaton.Eval.Prepare.offset
#print axioms ATL.TreeAutomaton.Eval.Prepare.address_out
#print axioms ATL.TreeAutomaton.Eval.Prepare.address_le
#print axioms ATL.TreeAutomaton.Eval.Prepare.remap_out
#print axioms ATL.TreeAutomaton.Eval.Prepare.remap_le
#print axioms ATL.TreeAutomaton.Eval.Prepare.atoms_nil
#print axioms ATL.TreeAutomaton.Eval.Prepare.project_out
#print axioms ATL.TreeAutomaton.Eval.Prepare.project_le
#print axioms ATL.TreeAutomaton.Eval.Prepare.nodes_out
#print axioms ATL.TreeAutomaton.Eval.Prepare.nodes_count
#print axioms ATL.TreeAutomaton.Eval.Prepare.prepare_out
#print axioms ATL.TreeAutomaton.Eval.Prepare.prepare_le
#print axioms ATL.TreeAutomaton.Eval.Prepare.signInto_out
#print axioms ATL.TreeAutomaton.Eval.Prepare.signInto_count
#print axioms ATL.TreeAutomaton.Eval.Prepare.sign_out
#print axioms ATL.TreeAutomaton.Eval.Prepare.sign_count
#print axioms ATL.TreeAutomaton.Eval.Profile.split_zero
#print axioms ATL.TreeAutomaton.Eval.Profile.split_succ
#print axioms ATL.TreeAutomaton.Eval.Profile.scan_iff
#print axioms ATL.TreeAutomaton.Eval.Profile.scan_count
#print axioms ATL.TreeAutomaton.Eval.Profile.test_out
#print axioms ATL.TreeAutomaton.Eval.Profile.test_count
#print axioms ATL.TreeAutomaton.Eval.Weighted.reduce_out
#print axioms ATL.TreeAutomaton.Eval.Weighted.reduce_le
#print axioms ATL.TreeAutomaton.Eval.Weighted.matrix_out
#print axioms ATL.TreeAutomaton.Eval.Weighted.matrix_le
#print axioms ATL.TreeAutomaton.Eval.Weighted.read_spec
#print axioms ATL.TreeAutomaton.Eval.Weighted.row_out
#print axioms ATL.TreeAutomaton.Eval.Weighted.row_le
#print axioms ATL.TreeAutomaton.Eval.Compare.prefix_spec
#print axioms ATL.TreeAutomaton.Eval.Compare.mask_iff
#print axioms ATL.TreeAutomaton.Eval.Compare.mask_count
#print axioms ATL.TreeAutomaton.Eval.Compare.formula_iff
#print axioms ATL.TreeAutomaton.Eval.Compare.formula_out
#print axioms ATL.TreeAutomaton.Eval.Compare.formula_le
#print axioms ATL.TreeAutomaton.Eval.Compare.code_out
#print axioms ATL.TreeAutomaton.Eval.Compare.code_le
#print axioms ATL.TreeAutomaton.Eval.Compare.triple_out
#print axioms ATL.TreeAutomaton.Eval.Compare.triple_le
#print axioms ATL.TreeAutomaton.Eval.Compare.signed_size
#print axioms ATL.TreeAutomaton.Eval.Compare.table_states
#print axioms ATL.TreeAutomaton.Eval.Compare.findWith_out
#print axioms ATL.TreeAutomaton.Eval.Compare.findWith_le
#print axioms ATL.TreeAutomaton.Eval.Compare.findCode_out
#print axioms ATL.TreeAutomaton.Eval.Compare.findCode_le
#print axioms ATL.TreeAutomaton.Eval.Compare.findTriple_out
#print axioms ATL.TreeAutomaton.Eval.Compare.findTriple_le
#print axioms ATL.TreeAutomaton.Eval.Compare.descent_out
#print axioms ATL.TreeAutomaton.Eval.Compare.descent_le
#print axioms ATL.TreeAutomaton.Eval.Compare.request_out
#print axioms ATL.TreeAutomaton.Eval.Compare.request_le
#print axioms ATL.TreeAutomaton.Eval.Run.states_small
#print axioms ATL.TreeAutomaton.Eval.Run.start_sound
#print axioms ATL.TreeAutomaton.Eval.Run.domain_pool
#print axioms ATL.TreeAutomaton.Eval.Run.Pool.filter
#print axioms ATL.TreeAutomaton.Eval.Run.phase_pool
#print axioms ATL.TreeAutomaton.Eval.Run.round_pool
#print axioms ATL.TreeAutomaton.Eval.Run.send_sound
#print axioms ATL.TreeAutomaton.Eval.Run.has_eq
#print axioms ATL.TreeAutomaton.Eval.Run.find_spec
#print axioms ATL.TreeAutomaton.Eval.Run.subset_spec
#print axioms ATL.TreeAutomaton.Eval.Run.same_spec
#print axioms ATL.TreeAutomaton.Eval.Run.lookup_spec
#print axioms ATL.TreeAutomaton.Eval.Run.meet_spec
#print axioms ATL.TreeAutomaton.Eval.Run.support_spec
#print axioms ATL.TreeAutomaton.Eval.Run.hit_spec
#print axioms ATL.TreeAutomaton.Eval.Run.send_spec
#print axioms ATL.TreeAutomaton.Eval.Run.child_spec
#print axioms ATL.TreeAutomaton.Eval.Run.row_spec
#print axioms ATL.TreeAutomaton.Eval.Run.inspect_spec
#print axioms ATL.TreeAutomaton.Eval.Run.cross_view
#print axioms ATL.TreeAutomaton.Eval.Run.trial_spec
#print axioms ATL.TreeAutomaton.Eval.Run.reserve_spec
#print axioms ATL.TreeAutomaton.Eval.Run.inner_spec
#print axioms ATL.TreeAutomaton.Eval.Run.outer_spec
#print axioms ATL.TreeAutomaton.Eval.Run.execute_spec
#print axioms ATL.TreeAutomaton.Eval.Run.power_spec
#print axioms ATL.TreeAutomaton.Eval.Run.menu_spec
#print axioms ATL.TreeAutomaton.Eval.Run.range_cast
#print axioms ATL.TreeAutomaton.Eval.Run.directions_spec
#print axioms ATL.TreeAutomaton.Eval.Run.alphabet_spec
#print axioms ATL.TreeAutomaton.Eval.Run.build_spec
#print axioms ATL.TreeAutomaton.Eval.Run.run_spec
#print axioms ATL.TreeAutomaton.Eval.Run.solve_spec
#print axioms ATL.TreeAutomaton.Eval.Run.withWidth_eq
#print axioms ATL.TreeAutomaton.Eval.Run.clock_spec
#print axioms ATL.TreeAutomaton.Eval.Run.clock_measured
#print axioms ATL.TreeAutomaton.Eval.Run.clock_correct
#print axioms ATL.TreeAutomaton.Eval.Run.Under.unit
#print axioms ATL.TreeAutomaton.Eval.Run.Under.raise
#print axioms ATL.TreeAutomaton.Eval.Run.Under.mul
#print axioms ATL.TreeAutomaton.Eval.Run.Under.add
#print axioms ATL.TreeAutomaton.Eval.Run.Under.scan
#print axioms ATL.TreeAutomaton.Eval.Run.Limits.small
#print axioms ATL.TreeAutomaton.Eval.Run.Limits.setup
#print axioms ATL.TreeAutomaton.Eval.Run.Limits.sweeps
#print axioms ATL.TreeAutomaton.Eval.Run.limits
#print axioms ATL.TreeAutomaton.Eval.Run.total_le
#print axioms ATL.TreeAutomaton.Eval.Run.exponent_le
#print axioms ATL.TreeAutomaton.Eval.Run.indexed_time
#print axioms ATL.TreeAutomaton.Eval.Run.nonempty_time
#print axioms ATL.CPreCircuit.Net.lit_iff
#print axioms ATL.CPreCircuit.Net.any_iff
#print axioms ATL.CPreCircuit.Net.all_iff
#print axioms ATL.CPreCircuit.Net.bound_mono
#print axioms ATL.CPreCircuit.Net.eval_congr
#print axioms ATL.CPreCircuit.Net.Fits.weaken
#print axioms ATL.CPreCircuit.Net.fits_lit
#print axioms ATL.CPreCircuit.Net.fan_depth
#print axioms ATL.CPreCircuit.Net.fan_size
#print axioms ATL.CPreCircuit.Net.fits_any
#print axioms ATL.CPreCircuit.Net.fits_all
#print axioms ATL.CPreCircuit.Net.both_iff
#print axioms ATL.CPreCircuit.Net.either_iff
#print axioms ATL.CPreCircuit.Net.fits_both
#print axioms ATL.CPreCircuit.Net.fits_either
#print axioms ATL.CPreCircuit.unpack_pack
#print axioms ATL.CPreCircuit.guarantees_iff
#print axioms ATL.CPreCircuit.agrees_executable
#print axioms ATL.CPreCircuit.digit_injective
#print axioms ATL.CPreCircuit.rawLength_bounds
#print axioms ATL.CPreCircuit.destination_lt
#print axioms ATL.CPreCircuit.raw_coalition
#print axioms ATL.CPreCircuit.raw_target
#print axioms ATL.CPreCircuit.raw_destination
#print axioms ATL.CPreCircuit.covers
#print axioms ATL.CPreCircuit.represents
#print axioms ATL.CPreCircuit.reject_fits
#print axioms ATL.CPreCircuit.reject_false
#print axioms ATL.CPreCircuit.conflict_fits
#print axioms ATL.CPreCircuit.conflict_iff
#print axioms ATL.CPreCircuit.equals_iff
#print axioms ATL.CPreCircuit.hits_iff
#print axioms ATL.CPreCircuit.valid_iff
#print axioms ATL.CPreCircuit.equals_fits
#print axioms ATL.CPreCircuit.valid_fits
#print axioms ATL.CPreCircuit.hits_fits
#print axioms ATL.CPreCircuit.force_iff
#print axioms ATL.CPreCircuit.checked_iff
#print axioms ATL.CPreCircuit.force_fits
#print axioms ATL.CPreCircuit.checked_fits
#print axioms ATL.CPreCircuit.raw_language
#print axioms ATL.CPreCircuit.game_iff
#print axioms ATL.CPreCircuit.level
#print axioms ATL.CPreCircuit.raised
#print axioms ATL.CPreCircuit.checked_bound
#print axioms ATL.CPreCircuit.dimension_bound
#print axioms ATL.CPreCircuit.header_length
#print axioms ATL.CPreCircuit.starts_cons
#print axioms ATL.CPreCircuit.peel
#print axioms ATL.CPreCircuit.unique
#print axioms ATL.CPreCircuit.prepend_matches
#print axioms ATL.CPreCircuit.prepend_tail
#print axioms ATL.CPreCircuit.tag_iff
#print axioms ATL.CPreCircuit.tag_fits
#print axioms ATL.CPreCircuit.Net.eval_shift
#print axioms ATL.CPreCircuit.Net.depth_shift
#print axioms ATL.CPreCircuit.Net.size_shift
#print axioms ATL.CPreCircuit.Net.bound_shift
#print axioms ATL.CPreCircuit.Net.Fits.shift
#print axioms ATL.CPreCircuit.branch_iff
#print axioms ATL.CPreCircuit.family_iff
#print axioms ATL.CPreCircuit.branch_bound
#print axioms ATL.CPreCircuit.family_bound
#print axioms ATL.CPreCircuit.in_AC0
#print axioms ATL.CPreCircuit.encoded_iff
#print axioms ATL.CPreCircuit.family_game
#print axioms ATL.CPreCircuit.realize_table
#print axioms ATL.CPreCircuit.realized_iff
#print axioms ATL.CPreCircuit.yes_game
#print axioms ATL.CPreCircuit.game_AC0
#print axioms ATL.CPreCircuit.same_prefix
#print axioms ATL.CPreCircuit.scheduled_AC0
#print axioms ATL.CPreCircuit.Ambiguity.identical
#print axioms ATL.CPreCircuit.Ambiguity.winning
#print axioms ATL.CPreCircuit.Ambiguity.losing
#print axioms ATL.CPreCircuit.Ambiguity.no_raw_decoder
#print axioms ATL.Encoding.Guarded.visit_spec
#print axioms ATL.Encoding.Guarded.batch_out
#print axioms ATL.Encoding.Guarded.batch_cost
#print axioms ATL.Encoding.Guarded.batch_get
#print axioms ATL.Encoding.Guarded.sum_affine
#print axioms ATL.Encoding.Guarded.sum_constant
#print axioms ATL.Encoding.Guarded.local_le
#print axioms ATL.Encoding.Guarded.same
#print axioms ATL.Encoding.Guarded.Boundary.fixed_mass
#print axioms ATL.Encoding.Guarded.Boundary.expansion
#print axioms ATL.Encoding.Guarded.Boundary.unbounded_expansion
#print axioms ATL.Encoding.Guarded.Boundary.literal_ATS
#print axioms ATL.Encoding.Guarded.Input.widen
#print axioms ATL.Encoding.Guarded.Input.product
#print axioms ATL.Encoding.Guarded.Input.combine
#print axioms ATL.Encoding.Guarded.Input.inc
#print axioms ATL.Encoding.Guarded.Input.count_bound
#print axioms ATL.Encoding.Guarded.Input.transitions
#print axioms ATL.Encoding.Guarded.Input.row_bits
#print axioms ATL.Encoding.Guarded.Input.pack_charge
#print axioms ATL.Encoding.Guarded.Input.row_cost
#print axioms ATL.Encoding.Guarded.Input.prefix_cost
#print axioms ATL.Encoding.Guarded.Input.write_cost
#print axioms ATL.Encoding.Guarded.FromATS.options_iff
#print axioms ATL.Encoding.Guarded.FromATS.options_cost
#print axioms ATL.Encoding.Guarded.FromATS.options_size
#print axioms ATL.Encoding.Guarded.FromATS.options_selected
#print axioms ATL.Encoding.Guarded.FromATS.guard_iff
#print axioms ATL.Encoding.Guarded.FromATS.guard_common
#print axioms ATL.Encoding.Guarded.FromATS.guard_size
#print axioms ATL.Encoding.Guarded.FromATS.guard_cost
#print axioms ATL.Encoding.Guarded.FromATS.players_le
#print axioms ATL.Encoding.Guarded.FromATS.guard_le
#print axioms ATL.Encoding.Guarded.FromATS.rules_out
#print axioms ATL.Encoding.Guarded.FromATS.rules_size
#print axioms ATL.Encoding.Guarded.FromATS.rules_cost
#print axioms ATL.Encoding.Guarded.FromATS.rules_choose
#print axioms ATL.Encoding.Guarded.FromATS.indices_spec
#print axioms ATL.Encoding.Guarded.FromATS.compile_order
#print axioms ATL.Encoding.Guarded.FromATS.compile_run
#print axioms ATL.Encoding.Guarded.FromATS.compile_common
#print axioms ATL.Encoding.Guarded.FromATS.compile_size
#print axioms ATL.Encoding.Guarded.FromATS.compile_cost
#print axioms ATL.Encoding.Guarded.FromATS.expand_row
#print axioms ATL.Encoding.Guarded.FromATS.count_spec
#print axioms ATL.Encoding.Guarded.FromATS.lengthOf_spec
#print axioms ATL.Encoding.Guarded.FromATS.counts_out
#print axioms ATL.Encoding.Guarded.FromATS.counts_length
#print axioms ATL.Encoding.Guarded.FromATS.counts_cost
#print axioms ATL.Encoding.Guarded.FromATS.package_read
#print axioms ATL.Encoding.Guarded.FromATS.package_size
#print axioms ATL.Encoding.Guarded.FromATS.package_cost
#print axioms ATL.Encoding.Guarded.FromATS.build_length
#print axioms ATL.Encoding.Guarded.FromATS.build_get
#print axioms ATL.Encoding.Guarded.FromATS.output_eq
#print axioms ATL.Encoding.Guarded.FromATS.output_expand
#print axioms ATL.Encoding.Guarded.FromATS.build_size
#print axioms ATL.Encoding.Guarded.FromATS.build_cost
#print axioms ATL.Encoding.Guarded.FromATS.same_rows
#print axioms ATL.Encoding.Guarded.FromATS.same_model
#print axioms ATL.Encoding.Guarded.FromATS.bisimulation
#print axioms ATL.Encoding.Guarded.FromATS.occurrence_bound
#print axioms ATL.Encoding.Guarded.FromATS.quadratic
#print axioms ATL.Encoding.Guarded.Compression.collectGuard_out
#print axioms ATL.Encoding.Guarded.Compression.collectGuard_cost
#print axioms ATL.Encoding.Guarded.Compression.collectRules_out
#print axioms ATL.Encoding.Guarded.Compression.collectRules_cost
#print axioms ATL.Encoding.Guarded.Compression.gather_out
#print axioms ATL.Encoding.Guarded.Compression.gather_cost
#print axioms ATL.Encoding.Guarded.Compression.fetch_out
#print axioms ATL.Encoding.Guarded.Compression.fetch_cost
#print axioms ATL.Encoding.Guarded.Compression.cover
#print axioms ATL.Encoding.Guarded.Compression.reverse
#print axioms ATL.Encoding.Guarded.Compression.step
#print axioms ATL.Encoding.Guarded.Compression.bisimulation
#print axioms ATL.Encoding.Guarded.Compression.menu_length
#print axioms ATL.Encoding.Guarded.Compression.product_bound
#print axioms ATL.Encoding.Guarded.Compression.row_bound
#print axioms ATL.Encoding.Guarded.Compression.identical_states
#print axioms ATL.Encoding.Guarded.Compression.table_count
#print axioms ATL.Encoding.Guarded.Compression.atomFrom_before
#print axioms ATL.Encoding.Guarded.Compression.atomFrom_at
#print axioms ATL.Encoding.Guarded.Compression.atomFrom_size
#print axioms ATL.Encoding.Guarded.Compression.atomFrom_cost
#print axioms ATL.Encoding.Guarded.Compression.restrictAtom_eval
#print axioms ATL.Encoding.Guarded.Compression.restrictAtom_size
#print axioms ATL.Encoding.Guarded.Compression.restrictAtom_cost
#print axioms ATL.Encoding.Guarded.ToExplicit.test_out
#print axioms ATL.Encoding.Guarded.ToExplicit.test_le
#print axioms ATL.Encoding.Guarded.ToExplicit.select_out
#print axioms ATL.Encoding.Guarded.ToExplicit.select_le
#print axioms ATL.Encoding.Guarded.ToExplicit.run_out
#print axioms ATL.Encoding.Guarded.ToExplicit.run_le
#print axioms ATL.Encoding.Guarded.ToExplicit.table_out
#print axioms ATL.Encoding.Guarded.ToExplicit.table_le
#print axioms ATL.Encoding.Guarded.ToExplicit.generate_out
#print axioms ATL.Encoding.Guarded.ToExplicit.generate_le
#print axioms ATL.Encoding.Guarded.ToExplicit.materialize_out
#print axioms ATL.Encoding.Guarded.ToExplicit.output_length
#print axioms ATL.Encoding.Guarded.ToExplicit.materialize_le
#print axioms ATL.Encoding.Guarded.ToExplicit.price_bound
#print axioms ATL.Encoding.Guarded.ToExplicit.exponential
#print axioms ATL.Encoding.Guarded.FromExplicit.linear
#print axioms ATL.Encoding.Guarded.FromExplicit.output_le
#print axioms ATL.Encoding.Guarded.FromExplicit.length
#print axioms ATL.Encoding.Guarded.FromExplicit.result_eq
#print axioms ATL.Encoding.Guarded.FromExplicit.recover
#print axioms ATL.Encoding.Guarded.FromExplicit.correct
#print axioms ATL.Encoding.Guarded.FromExplicit.supplied_mass
#print axioms ATL.Encoding.Guarded.FromExplicit.canonical
#print axioms ATL.Encoding.Guarded.FromExplicit.dummy_entries
#print axioms ATL.Encoding.Guarded.FromExplicit.dummy_size
#print axioms ATL.Encoding.Guarded.FromExplicit.dummy_unbounded
#print axioms ATL.Encoding.Guarded.FromExplicit.prefix_eval
#print axioms ATL.Encoding.Guarded.FromExplicit.prefix_count
#print axioms ATL.Encoding.Guarded.FromExplicit.key_eval
#print axioms ATL.Encoding.Guarded.FromExplicit.key_count
#print axioms ATL.Encoding.Guarded.FromExplicit.emit_count
#print axioms ATL.Encoding.Guarded.FromExplicit.compile_count
#print axioms ATL.Encoding.Guarded.FromExplicit.compile_bounds
#print axioms ATL.Encoding.Guarded.FromExplicit.choose_correct
#print axioms ATL.Encoding.Guarded.FromExplicit.complete_run
#print axioms ATL.Encoding.Guarded.FromExplicit.bindings_length
#print axioms ATL.Encoding.Guarded.FromExplicit.bindings_complete
#print axioms ATL.Encoding.Guarded.FromExplicit.run
#print axioms ATL.Encoding.Guarded.FromExplicit.bounds
#print axioms ATL.Encoding.Guarded.FromExplicit.expand
#print axioms ATL.Encoding.Guarded.Compression.matchAt
#print axioms ATL.Encoding.Guarded.Compression.matching
#print axioms ATL.Encoding.Guarded.Compression.size_pos
#print axioms ATL.Encoding.Guarded.Compression.weight_le
#print axioms ATL.Encoding.Guarded.Compression.size_le
#print axioms ATL.Encoding.Guarded.Compression.sum_append
#print axioms ATL.Encoding.Guarded.Compression.sum_atom
#print axioms ATL.Encoding.Guarded.Compression.literals_le
#print axioms ATL.Encoding.Guarded.Compression.listed_le
#print axioms ATL.Encoding.Guarded.Compression.mentions_lt
#print axioms ATL.Encoding.Guarded.Compression.mentions_le
#print axioms ATL.Encoding.Guarded.Compression.eval_eq
#print axioms ATL.Encoding.Guarded.Compression.choose_eq
#print axioms ATL.Encoding.Guarded.Compression.invariant
#print axioms ATL.Encoding.Guarded.Compression.package_read
#print axioms ATL.Encoding.Guarded.Compression.package_expand
#print axioms ATL.Encoding.Guarded.Compression.package_size
#print axioms ATL.Encoding.Guarded.Compression.package_cost
#print axioms ATL.Encoding.Guarded.Compression.build_length
#print axioms ATL.Encoding.Guarded.Compression.at_state
#print axioms ATL.Encoding.Guarded.Compression.output
#print axioms ATL.Encoding.Guarded.Compression.same_states
#print axioms ATL.Encoding.Guarded.Compression.charges
#print axioms ATL.Encoding.Guarded.Compression.normalize_cost
#print axioms ATL.Encoding.Guarded.Compression.legal_mem
#print axioms ATL.Encoding.Guarded.Compression.legal_count
#print axioms ATL.Encoding.Guarded.Compression.contains_spec
#print axioms ATL.Encoding.Guarded.Compression.unused_none
#print axioms ATL.Encoding.Guarded.Compression.unused_some
#print axioms ATL.Encoding.Guarded.Compression.unused_cost
#print axioms ATL.Encoding.Guarded.Compression.exhausted
#print axioms ATL.Encoding.Guarded.Compression.reps_eq
#print axioms ATL.Encoding.Guarded.Compression.compress_cost
#print axioms ATL.Encoding.Guarded.Compression.reps_length
#print axioms ATL.Encoding.Guarded.Compression.reps_mentioned
#print axioms ATL.Encoding.Guarded.Compression.reps_missing
#print axioms ATL.Encoding.Guarded.Compression.reps_cover
#print axioms ATL.Encoding.Guarded.Compression.reps_nonempty
#print axioms ATL.Encoding.Guarded.Compression.reps_pos
#print axioms ATL.Encoding.Guarded.Compression.rewriteGuard_eval
#print axioms ATL.Encoding.Guarded.Compression.rewriteGuard_size
#print axioms ATL.Encoding.Guarded.Compression.rewriteGuard_cost
#print axioms ATL.Encoding.Guarded.Compression.rewriteRules_eval
#print axioms ATL.Encoding.Guarded.Compression.rewriteRules_size
#print axioms ATL.Encoding.Guarded.Compression.rewriteRules_cost
#print axioms ATL.Encoding.Guarded.Compression.rewriteProgram_eval
#print axioms ATL.Encoding.Guarded.Compression.rewriteProgram_size
#print axioms ATL.Encoding.Guarded.Compression.rewriteProgram_cost
#print axioms ATL.Encoding.Guarded.Compression.replace_eval
#print axioms ATL.Encoding.Guarded.Compression.replace_size
#print axioms ATL.Encoding.Guarded.Compression.menu_short
#print axioms ATL.Encoding.Guarded.Compression.square
#print axioms ATL.Encoding.Guarded.Compression.replace_cost
#print axioms ATL.Encoding.Guarded.Compression.cardinality_out
#print axioms ATL.Encoding.Guarded.Compression.cardinality_cost
#print axioms ATL.Encoding.Guarded.Compression.lengths_out
#print axioms ATL.Encoding.Guarded.Compression.lengths_bound
#print axioms ATL.Encoding.Guarded.Input.write_length
#print axioms ATL.Encoding.Guarded.Input.second_le
#print axioms ATL.Encoding.Guarded.Input.total
#print axioms ATL.Encoding.Guarded.Input.toATS
#print axioms ATL.Encoding.Guarded.Compression.through_eq
#print axioms ATL.Encoding.Guarded.Compression.clock
#print axioms ATL.Encoding.Guarded.Compression.explicit
#print axioms ATL.Encoding.Guarded.Compression.toATS
#print axioms ATL.Encoding.Guarded.Input.packRow_eq
#print axioms ATL.Encoding.Guarded.Input.write_eq
#print axioms ATL.Encoding.Guarded.Input.read_back
#print axioms ATL.Encoding.Guarded.Input.same_game
#print axioms ATL.Encoding.Guarded.Input.dimensions
#print axioms ATL.Encoding.Guarded.Input.width_le
#print axioms ATL.Encoding.Guarded.Input.prefix_length
#print axioms ATL.Encoding.Guarded.Input.arities
#print axioms ATL.Encoding.Guarded.Input.row_length
#print axioms ATL.Encoding.Guarded.Cube.flip_flip
#print axioms ATL.Encoding.Guarded.Cube.bits_indices
#print axioms ATL.Encoding.Guarded.Cube.indices_bits
#print axioms ATL.Encoding.Guarded.Cube.vertices_mem
#print axioms ATL.Encoding.Guarded.Cube.vertices_nodup
#print axioms ATL.Encoding.Guarded.Cube.vertices_length
#print axioms ATL.Encoding.Guarded.Cube.flip_perm
#print axioms ATL.Encoding.Guarded.Cube.sum_perm
#print axioms ATL.Encoding.Guarded.Cube.split_sum
#print axioms ATL.Encoding.Guarded.Cube.one_end
#print axioms ATL.Encoding.Guarded.Cube.lane
#print axioms ATL.Encoding.Guarded.Cube.count_lanes
#print axioms ATL.Encoding.Guarded.Cube.count
#print axioms ATL.Encoding.Guarded.Cube.lower
#print axioms ATL.Encoding.Guarded.Cube.same_hit
#print axioms ATL.Encoding.Guarded.Cube.once
#print axioms ATL.Encoding.Guarded.Cube.fees
#print axioms ATL.Encoding.Guarded.Cube.separated
#print axioms ATL.Encoding.Guarded.Cube.outgoing
#print axioms ATL.Encoding.Guarded.Cube.embed
#print axioms ATL.Encoding.Guarded.Cube.repeated
#print axioms ATL.Encoding.Guarded.Cube.mass
#print axioms ATL.Encoding.Guarded.Cube.label
#print axioms ATL.Encoding.Guarded.Cube.forces
#print axioms ATL.Encoding.Guarded.Cube.distinct
#print axioms ATL.Encoding.Guarded.Cube.required
#print axioms ATL.Encoding.Guarded.Cube.any_root
#print axioms ATL.Encoding.Guarded.Cube.no_uniform_linear
#print axioms ATL.Encoding.Guarded.Packed.pair_spec
#print axioms ATL.Encoding.Guarded.Packed.zip_self
#print axioms ATL.Encoding.Guarded.Packed.prepare_spec
#print axioms ATL.Encoding.Guarded.Packed.reject
#print axioms ATL.Encoding.Guarded.Packed.prepare_cost
#print axioms ATL.Encoding.Guarded.Packed.keys
#print axioms ATL.Encoding.Guarded.Packed.no_truncation
#print axioms ATL.Encoding.Guarded.Packed.recover
#print axioms ATL.Encoding.Guarded.Packed.faithful
#print axioms ATL.Encoding.Guarded.Packed.cost
#print axioms ATL.Encoding.Guarded.Packed.length
#print axioms ATL.Encoding.Guarded.Packed.slot
#print axioms ATL.Encoding.Guarded.Packed.missing
#print axioms ATL.Encoding.Guarded.Packed.build_cost
#print axioms ATL.Encoding.Guarded.Packed.exact_rows
#print axioms ATL.Encoding.Guarded.Packed.whole
#print axioms ATL.Encoding.Guarded.Packed.monotone
#print axioms ATL.Encoding.Guarded.Packed.fixed
#print axioms ATL.Encoding.Guarded.Sparse.Needle.present
#print axioms ATL.Encoding.Guarded.Sparse.Needle.standard
#print axioms ATL.Encoding.Guarded.Sparse.Needle.altered
#print axioms ATL.Encoding.Guarded.Sparse.Needle.observe
#print axioms ATL.Encoding.Guarded.Sparse.Needle.invariant
#print axioms ATL.Encoding.Guarded.Sparse.Needle.read_all
#print axioms ATL.Encoding.Guarded.Sparse.Needle.no_bound
#print axioms ATL.Encoding.Guarded.FromATS.rules_exact
#print axioms ATL.Encoding.Guarded.FromATS.package_exact
#print axioms ATL.Encoding.Guarded.FromATS.build_exact
#print axioms ATL.Encoding.Guarded.FromATS.occurrence_product
#print axioms ATL.Encoding.Guarded.FromATS.cardinality_product
#print axioms ATL.Encoding.Guarded.FromATS.normalized_product
#print axioms ATL.Encoding.Guarded.FromATS.repeated_cost
#print axioms ATL.Encoding.Guarded.FromATS.unbounded_build
#print axioms ATL.Encoding.Guarded.Compression.frontFactored
#print axioms ATL.Encoding.Guarded.Compression.durationFactored
#print axioms ATL.Encoding.Guarded.Compression.frontLinear
#print axioms ATL.Encoding.Guarded.Compression.durationLinear
#print axioms ATL.Encoding.Guarded.Compression.literalLinear
#print axioms ATL.Encoding.Guarded.Compression.sharedLinear
#print axioms ATL.Encoding.Guarded.Compression.literalCoordinates
#print axioms ATL.Encoding.Guarded.Compression.literalDuration
#print axioms ATL.Encoding.Guarded.Compression.literalDirect
#print axioms ATL.Encoding.Guarded.Compression.literalClock
#print axioms ATL.Encoding.Guarded.Compression.literal
#print axioms ATL.Encoding.Guarded.Sparse.absent
#print axioms ATL.Encoding.Guarded.Sparse.found
#print axioms ATL.Encoding.Guarded.Sparse.exact_index
#print axioms ATL.Encoding.Guarded.Sparse.at_index
#print axioms ATL.Encoding.Guarded.Sparse.charges
#print axioms ATL.Encoding.Guarded.Sparse.lookup_cost
#print axioms ATL.Encoding.Guarded.Sparse.Menu.onto
#print axioms ATL.Encoding.Guarded.Sparse.Menu.one_to_one
#print axioms ATL.Encoding.Guarded.Sparse.Needle.padding_size
#print axioms ATL.Encoding.Guarded.Sparse.Needle.padding_eval
#print axioms ATL.Encoding.Guarded.Sparse.Needle.printed_size
#print axioms ATL.Encoding.Guarded.Sparse.Needle.input_size
#print axioms ATL.Encoding.Guarded.Sparse.Needle.at_root
#print axioms ATL.Encoding.Guarded.Sparse.Needle.everywhere
#print axioms ATL.Encoding.Guarded.FromATS.options_total_size
#print axioms ATL.Encoding.Guarded.FromATS.guard_total_size
#print axioms ATL.Encoding.Guarded.FromATS.program_exact_size
#print axioms ATL.Encoding.Guarded.FromATS.output_exact
#print axioms ATL.Encoding.Guarded.FromATS.totalHits_le
#print axioms ATL.Encoding.Guarded.FromATS.totalHits_eq
#print axioms ATL.Encoding.Guarded.FromATS.output_reduced
#print axioms ATL.Encoding.Guarded.FromATS.output_linear
#print axioms ATL.Encoding.Guarded.FromATS.repeated_output
#print axioms ATL.Encoding.Guarded.FromATS.unbounded_output
#print axioms ATL.Encoding.Guarded.Probe.indistinguishable
#print axioms ATL.Encoding.Guarded.Probe.necessary
#print axioms ATL.Encoding.Guarded.Probe.lower
#print axioms ATL.Encoding.Guarded.Probe.scan_spec
#print axioms ATL.Encoding.Guarded.Probe.optimal
#print axioms ATL.Encoding.Guarded.Sparse.substitute_eval
#print axioms ATL.Encoding.Guarded.Sparse.substitute_size
#print axioms ATL.Encoding.Guarded.Sparse.substitute_cost
#print axioms ATL.Encoding.Guarded.Sparse.run
#print axioms ATL.Encoding.Guarded.Sparse.identity
#print axioms ATL.Encoding.Guarded.Sparse.package_linear
#print axioms ATL.Encoding.Guarded.Sparse.number_linear
#print axioms ATL.Encoding.Guarded.Sparse.reduced_clock
#print axioms ATL.Encoding.Guarded.Sparse.reduced_explicit
#print axioms ATL.Encoding.Guarded.Sparse.reduced_literal
#print axioms ATL.Encoding.Guarded.Sparse.build_length
#print axioms ATL.Encoding.Guarded.Sparse.at_state
#print axioms ATL.Encoding.Guarded.Sparse.bisimulation
#print axioms ATL.Encoding.Guarded.Sparse.dense_size
#print axioms ATL.Encoding.Guarded.Sparse.dimensions
#print axioms ATL.Encoding.Guarded.Sparse.number_cost
#print axioms ATL.Encoding.Guarded.Sparse.front_clock
#print axioms ATL.Encoding.Guarded.Sparse.explicit
#print axioms ATL.Encoding.Guarded.Sparse.literal_time
#print axioms ATL.Encoding.Guarded.Sparse.literal
#print axioms ATL.Encoding.Guarded.Sparse.rewrite_size
#print axioms ATL.Encoding.Guarded.Sparse.rules_size
#print axioms ATL.Encoding.Guarded.Sparse.program_size
#print axioms ATL.Encoding.Guarded.Sparse.players
#print axioms ATL.Encoding.Guarded.Sparse.numbered_size
#print axioms ATL.Encoding.Guarded.Sparse.measure_out
#print axioms ATL.Encoding.Guarded.Sparse.measure_cost
#print axioms ATL.Encoding.Guarded.Sparse.lengths_length
#print axioms ATL.Encoding.Guarded.Sparse.lengths_cost
#print axioms ATL.Encoding.Guarded.Sparse.package_read
#print axioms ATL.Encoding.Guarded.Sparse.package_cost
#print axioms ATL.Encoding.Guarded.Cube.no_sparse_linear
#print axioms ATL.Encoding.Guarded.Sparse.formula_bound
#print axioms ATL.Encoding.Guarded.Sparse.printed_bound
#print axioms ATL.Encoding.Guarded.Input.write_affine
#print axioms ATL.Encoding.Guarded.Chain.distance
#print axioms ATL.Encoding.Guarded.Chain.unique
#print axioms ATL.Encoding.Guarded.Priority.selected
#print axioms ATL.Encoding.Guarded.Priority.none_selected
#print axioms ATL.Encoding.Guarded.Priority.can
#print axioms ATL.Encoding.Guarded.Priority.incompatible
#print axioms ATL.Encoding.Guarded.Priority.countdown
#print axioms ATL.Encoding.Guarded.Priority.chain
#print axioms ATL.Encoding.Guarded.Priority.unique
#print axioms ATL.Encoding.Guarded.Veto.lower
#print axioms ATL.Encoding.Guarded.Veto.attained
#print axioms ATL.Encoding.Guarded.Compression.mention_lt
#print axioms ATL.Encoding.Guarded.Compression.tablePower
#print axioms ATL.Encoding.Guarded.Compression.tableFixed
#print axioms ATL.Encoding.Guarded.Compression.frontByTable
#print axioms ATL.Encoding.Guarded.Compression.durationByTable
#print axioms ATL.Encoding.Guarded.Compression.frontFixed
#print axioms ATL.Encoding.Guarded.Compression.durationFixed
#print axioms ATL.Encoding.Guarded.Compression.literalFixed
#print axioms ATL.Encoding.Guarded.Minimum.mono
#print axioms ATL.Encoding.Guarded.Minimum.lift
#print axioms ATL.Encoding.Guarded.Minimum.singleton
#print axioms ATL.Encoding.Guarded.Minimum.minimum
#print axioms ATL.Encoding.Guarded.Minimum.compare
#print axioms ATL.Encoding.Guarded.Minimum.dense
#print axioms ATL.Encoding.Guarded.Minimum.sparse
#print axioms ATL.Encoding.Guarded.Minimum.same_size
#print axioms ATL.Encoding.Guarded.Minimum.same_game
#print axioms ATL.Encoding.Guarded.Minimum.named_worst
#print axioms ATL.Encoding.Guarded.Priority.actions
#print axioms ATL.Encoding.Guarded.Priority.capacity
#print axioms ATL.Encoding.Guarded.Priority.product
#print axioms ATL.Encoding.Guarded.Priority.any_root
#print axioms ATL.Encoding.Guarded.Priority.power
#print axioms ATL.Encoding.Guarded.Priority.exponential
#print axioms ATL.Encoding.Guarded.Priority.available
#print axioms ATL.Encoding.Guarded.Priority.option_count
#print axioms ATL.Encoding.Guarded.Priority.marked
#print axioms ATL.Encoding.Guarded.Priority.injective
#print axioms ATL.Encoding.Guarded.Priority.dispatch_size
#print axioms ATL.Encoding.Guarded.Priority.size
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.generate_out
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.generate_length
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.read_eq
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.correct
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.satisfies
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.storage_exact
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.storage_bound
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.overhead_exact
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.generate_cost
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.overhead_bound
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.total_bound
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.repeated_table
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.repeated_cost
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.unbounded_total
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.menu_has
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.menu_out
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.menu_cost
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.store_spec
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.store_out
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.index_read
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.prepare_out
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.prepare_cost
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.Trie.absent
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.Trie.previous
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.Trie.updated
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.Trie.put_cost
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.key_eq
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.scan_out
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.scan_cost
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.inspect_out
#print axioms ATL.Encoding.Guarded.FromATS.Canonical.inspect_cost
#print axioms ATL.Encoding.Guarded.Compression.profilesByTests
#print axioms ATL.Encoding.Guarded.Compression.tableSharp
#print axioms ATL.Encoding.Guarded.Sparse.tableSharp
#print axioms ATL.Encoding.Guarded.Sparse.frontSharp
#print axioms ATL.Encoding.Guarded.Sparse.durationSharp
#print axioms ATL.Encoding.Guarded.Sparse.literalSharp
#print axioms ATL.Encoding.Guarded.Sparse.numbered_mentions
#print axioms ATL.Encoding.Guarded.Sparse.tableFixed
#print axioms ATL.Encoding.Guarded.Sparse.frontFixed
#print axioms ATL.Encoding.Guarded.Sparse.durationFixed
#print axioms ATL.Encoding.Guarded.Sparse.literalFixed
#print axioms ATL.Encoding.Guarded.Veto.veto
#print axioms ATL.Encoding.Guarded.Veto.size
#print axioms ATL.Encoding.Guarded.Veto.chain
#print axioms ATL.Encoding.Guarded.Veto.unanimous
#print axioms ATL.Encoding.Guarded.Veto.covered
#print axioms ATL.Encoding.Guarded.Veto.can
#print axioms ATL.Encoding.Guarded.Veto.cannot
#print axioms ATL.Encoding.Guarded.Veto.necessary
#print axioms ATL.Encoding.Guarded.Minimum.count_states
#print axioms ATL.Encoding.Guarded.Minimum.witness
#print axioms ATL.Encoding.Guarded.Minimum.worst
#print axioms ATL.Encoding.Guarded.Active.players
#print axioms ATL.Encoding.Guarded.Active.doubling
#print axioms ATL.Encoding.Guarded.Active.logarithm
#print axioms ATL.Encoding.Guarded.Active.size
#print axioms ATL.Encoding.Guarded.Active.precise
#print axioms ATL.Encoding.Guarded.Active.slot
#print axioms ATL.Encoding.Guarded.Active.missing
#print axioms ATL.Encoding.Guarded.Active.same_rows
#print axioms ATL.Encoding.Guarded.Active.counted
#print axioms ATL.Encoding.Guarded.Active.time_for
#print axioms ATL.Encoding.Guarded.Active.indexed
#print axioms ATL.Encoding.Guarded.Active.coordinates
#print axioms ATL.Encoding.Guarded.Active.trees
#print axioms ATL.Encoding.Guarded.Active.whole
#print axioms ATL.Encoding.Guarded.Active.reject
#print axioms ATL.Encoding.Guarded.Active.cost
#print axioms ATL.Encoding.Guarded.Active.pairs
#print axioms ATL.Encoding.Guarded.Active.read
#print axioms ATL.Encoding.Guarded.Active.select
#print axioms ATL.Encoding.Guarded.Active.faithful
#print axioms ATL.Encoding.Guarded.Active.length
#print axioms ATL.Encoding.Guarded.Cube.sparse_required
#print axioms ATL.Encoding.Guarded.Cube.sparse_log
#print axioms ATL.Encoding.Guarded.Cube.padded_mass
#print axioms ATL.Encoding.Guarded.Cube.padded_forces
#print axioms ATL.Encoding.Guarded.Cube.sparse_exact
#print axioms ATL.Encoding.Guarded.Cube.sparse_all
#print axioms ATL.Encoding.Guarded.Active.suffix
#print axioms ATL.Encoding.Guarded.Active.generation
#print axioms ATL.Encoding.Guarded.Sparse.Index.same_atom
#print axioms ATL.Encoding.Guarded.Sparse.Index.same_guard
#print axioms ATL.Encoding.Guarded.Sparse.Index.same_rules
#print axioms ATL.Encoding.Guarded.Sparse.Index.sizes
#print axioms ATL.Encoding.Guarded.Sparse.Index.same_package
#print axioms ATL.Encoding.Guarded.Sparse.Index.charge
#print axioms ATL.Encoding.Guarded.Sparse.Index.identical
#print axioms ATL.Encoding.Guarded.Sparse.Index.same_rows
#print axioms ATL.Encoding.Guarded.Sparse.Index.eq
#print axioms ATL.Encoding.Guarded.Sparse.Index.relation
#print axioms ATL.Encoding.Guarded.Sparse.Index.cost
#print axioms ATL.Encoding.Guarded.Sparse.Index.overhead
#print axioms ATL.Encoding.Guarded.Sparse.Index.clock
#print axioms ATL.Encoding.Guarded.Sparse.Index.explicit
#print axioms ATL.Encoding.Guarded.Sparse.Index.literal
#print axioms ATL.Encoding.Guarded.Active.prepend_spec
#print axioms ATL.Encoding.Guarded.Active.blocks_spec
#print axioms ATL.Encoding.Guarded.Active.keys_len
#print axioms ATL.Encoding.Guarded.Active.layer
#print axioms ATL.Encoding.Guarded.Active.upper
#print axioms ATL.Encoding.Guarded.Active.lower
#print axioms ATL.Encoding.Guarded.Active.worst
#print axioms ATL.Encoding.Guarded.Active.copy_spec
#print axioms ATL.Encoding.Guarded.Active.write_out
#print axioms ATL.Encoding.Guarded.Active.write_cost
#print axioms ATL.Encoding.Guarded.Active.emit_out
#print axioms ATL.Encoding.Guarded.Active.emit_cost
#print axioms ATL.Complexity.ATSClauses.eight
#print axioms ATL.Complexity.ATSClauses.all_patterns
#print axioms ATL.Complexity.ATSClauses.states_length
#print axioms ATL.Complexity.ATSClauses.all_states
#print axioms ATL.Complexity.ATSClauses.bit_iff
#print axioms ATL.Complexity.ATSClauses.list_iff
#print axioms ATL.Complexity.ATSClauses.all_actions
#print axioms ATL.Complexity.ATSClauses.menu_iff
#print axioms ATL.Complexity.ATSClauses.label_iff
#print axioms ATL.Complexity.ATSClauses.all_players
#print axioms ATL.Complexity.ATSClauses.read
#print axioms ATL.Complexity.ATSClauses.list_bound
#print axioms ATL.Complexity.ATSClauses.menu_bound
#print axioms ATL.Complexity.ATSClauses.row_bound
#print axioms ATL.Complexity.ATSClauses.polynomial
#print axioms ATL.Complexity.ATSClauses.singleton
#print axioms ATL.Complexity.ATSClauses.predecessor
#print axioms ATL.Complexity.ATSClauses.next
#print axioms ATL.Encoding.Listed.Certificate.fetch_pack
#print axioms ATL.Encoding.Listed.Certificate.pack_fetch
#print axioms ATL.Encoding.Listed.Certificate.bits_length
#print axioms ATL.Encoding.Listed.Certificate.check_iff
#print axioms ATL.Encoding.Listed.Certificate.short
#print axioms ATL.Encoding.Listed.Certificate.check_cost
#print axioms ATL.Encoding.Listed.Certificate.binary
#print axioms ATL.Encoding.Listed.Certificate.outcome
#print axioms ATL.Encoding.Listed.Certificate.correct
#print axioms ATL.Encoding.Listed.Certificate.legal_cost
#print axioms ATL.Encoding.Listed.Certificate.next_cost
#print axioms ATL.Encoding.Listed.Certificate.cost
#print axioms ATL.Encoding.Listed.Certificate.coordinate
#print axioms ATL.Encoding.Listed.Certificate.budget
#print axioms ATL.Encoding.Listed.Certificate.bounded
#print axioms ATL.Encoding.Listed.Certificate.weight_bound
#print axioms ATL.Encoding.Listed.Certificate.small
#print axioms ATL.Encoding.Listed.Certificate.cubic
#print axioms ATL.Encoding.Listed.Certificate.contains_spec
#print axioms ATL.Encoding.Listed.Certificate.contains_cost
#print axioms ATL.Encoding.Listed.Certificate.chosen_spec
#print axioms ATL.Encoding.Listed.Certificate.chosen_cost
#print axioms ATL.Encoding.Listed.Certificate.possible_spec
#print axioms ATL.Encoding.Listed.Certificate.possible_cost
#print axioms ATL.Encoding.Listed.Certificate.test_spec
#print axioms ATL.Encoding.Listed.Certificate.test_linear
#print axioms ATL.Encoding.Listed.Certificate.test_cost
#print axioms ATL.Encoding.Listed.Certificate.digit_read
#print axioms ATL.Encoding.Listed.Certificate.digit_sound
#print axioms ATL.Encoding.Listed.Certificate.digit_cost
#print axioms ATL.Encoding.Listed.Certificate.digit_paid
#print axioms ATL.Encoding.Listed.Certificate.parse_iff
#print axioms ATL.Encoding.Listed.Certificate.parse_cost
#print axioms ATL.Encoding.Listed.Certificate.every_spec
#print axioms ATL.Encoding.Listed.Certificate.every_cost
#print axioms ATL.Encoding.Listed.Certificate.good_spec
#print axioms ATL.Encoding.Listed.Certificate.accepted
#print axioms ATL.Encoding.Listed.Certificate.probe_spec
#print axioms ATL.Encoding.Listed.Raw.valid
#print axioms ATL.Encoding.Listed.Raw.reduced
#print axioms ATL.Encoding.Listed.Raw.real
#print axioms ATL.Encoding.Listed.Raw.cpre
#print axioms ATL.Encoding.Listed.Raw.mask
#print axioms ATL.Encoding.Listed.Raw.marked
#print axioms ATL.Encoding.Listed.Raw.next
#print axioms ATL.Encoding.Listed.Raw.checked
#print axioms ATL.Encoding.Listed.Raw.raw
#print axioms ATL.Encoding.Listed.Raw.counterexample
#print axioms ATL.IndexedATS.supported_iff
#print axioms ATL.IndexedATS.response_supported
#print axioms ATL.IndexedATS.cpre_supported
#print axioms ATL.IndexedATS.raw_sound
#print axioms ATL.IndexedATS.raw_exact
#print axioms ATL.IndexedATS.raw_all
#print axioms ATL.Complexity.ATSClauses.states_nodup
#print axioms ATL.Complexity.ATSClauses.players_nodup
#print axioms ATL.Complexity.ATSClauses.players_length
#print axioms ATL.Complexity.ATSClauses.decode_encode
#print axioms ATL.Complexity.ATSClauses.name_player
#print axioms ATL.Complexity.ATSClauses.encode_decode
#print axioms ATL.Complexity.ATSClauses.player_name
#print axioms ATL.Complexity.ATSClauses.local_surjective
#print axioms ATL.Complexity.ATSClauses.allows
#print axioms ATL.Complexity.ATSClauses.expand_name
#print axioms ATL.Complexity.ATSClauses.common
#print axioms ATL.Complexity.ATSClauses.valid
#print axioms ATL.Complexity.ATSClauses.target
#print axioms ATL.Complexity.ATSClauses.mask_eq
#print axioms ATL.Complexity.ATSClauses.legal
#print axioms ATL.Complexity.ATSClauses.transfer
#print axioms ATL.Complexity.ATSClauses.numbered_next
#print axioms ATL.Complexity.ATSClauses.compiled
#print axioms ATL.Complexity.ATSClauses.ids_length
#print axioms ATL.Complexity.ATSClauses.id_mem
#print axioms ATL.Complexity.ATSClauses.restore_slot
#print axioms ATL.Complexity.ATSClauses.compact_sat
#print axioms ATL.Complexity.ATSClauses.compact_next
#print axioms ATL.Complexity.ATSClauses.numbered_weight
#print axioms ATL.Complexity.ATSClauses.numbered_memberships
#print axioms ATL.Complexity.ATSClauses.numbered_bits
#print axioms ATL.Complexity.ATSClauses.reduction_length
#print axioms ATL.Complexity.ATSClauses.reduction_correct
#print axioms ATL.Complexity.ATSClauses.Binary.same_iff
#print axioms ATL.Complexity.ATSClauses.Binary.same_cost
#print axioms ATL.Complexity.ATSClauses.Binary.same_self
#print axioms ATL.Complexity.ATSClauses.Binary.seek_eq
#print axioms ATL.Complexity.ATSClauses.Binary.seek_cost
#print axioms ATL.Complexity.ATSClauses.Binary.seek_hit
#print axioms ATL.Complexity.ATSClauses.Binary.seek_miss
#print axioms ATL.Complexity.ATSClauses.Binary.code_inj
#print axioms ATL.Complexity.ATSClauses.Binary.code_position
#print axioms ATL.Complexity.ATSClauses.Binary.seek_slot
#print axioms ATL.Complexity.ATSClauses.Binary.seek_slot_cost
#print axioms ATL.Complexity.ATSClauses.Binary.three_eta
#print axioms ATL.Complexity.ATSClauses.Binary.signs_length
#print axioms ATL.Complexity.ATSClauses.Binary.lit_length
#print axioms ATL.Complexity.ATSClauses.Binary.getLit_read
#print axioms ATL.Complexity.ATSClauses.Binary.getLit_sound
#print axioms ATL.Complexity.ATSClauses.Binary.getLit_iff
#print axioms ATL.Complexity.ATSClauses.Binary.getLit_cost
#print axioms ATL.Complexity.ATSClauses.Binary.getLit_paid
#print axioms ATL.Complexity.ATSClauses.Binary.getRow_read
#print axioms ATL.Complexity.ATSClauses.Binary.getRow_sound
#print axioms ATL.Complexity.ATSClauses.Binary.row_length
#print axioms ATL.Complexity.ATSClauses.Binary.getRow_paid
#print axioms ATL.Complexity.ATSClauses.Binary.getRow_cost
#print axioms ATL.Complexity.ATSClauses.Binary.readForm_iff
#print axioms ATL.Complexity.ATSClauses.Binary.readForm_cost
#print axioms ATL.Complexity.ATSClauses.Binary.names_length
#print axioms ATL.Complexity.ATSClauses.Binary.printed_size
#print axioms ATL.Complexity.ATSClauses.Binary.parse_iff
#print axioms ATL.Complexity.ATSClauses.Binary.parse_cost
#print axioms ATL.Complexity.ATSClauses.Binary.print_injective
#print axioms ATL.Complexity.ATSClauses.Binary.position_val
#print axioms ATL.Complexity.ATSClauses.Binary.recover
#print axioms ATL.Complexity.ATSClauses.Binary.fill_eq
#print axioms ATL.Complexity.ATSClauses.Binary.fill_bound
#print axioms ATL.Complexity.ATSClauses.Binary.build_eq
#print axioms ATL.Complexity.ATSClauses.Binary.build_bound
#print axioms ATL.Complexity.ATSClauses.Binary.names_positive
#print axioms ATL.Complexity.ATSClauses.Binary.pack_get
#print axioms ATL.Complexity.ATSClauses.Binary.pack_bound
#print axioms ATL.Complexity.ATSClauses.Binary.sat_nil
#print axioms ATL.Complexity.ATSClauses.Binary.yes_iff
#print axioms ATL.Complexity.ATSClauses.Binary.yes_print
#print axioms ATL.Complexity.ATSClauses.Binary.name_mem
#print axioms ATL.Complexity.ATSClauses.Binary.pack_sat
#print axioms ATL.Complexity.ATSClauses.Binary.printed_length
#print axioms ATL.Complexity.ATSClauses.Binary.printed_sat
#print axioms ATL.Complexity.ATSClauses.Binary.printed_names
#print axioms ATL.Complexity.ATSClauses.Binary.printed_bits
#print axioms ATL.Complexity.ATSClauses.Emit.join_bound
#print axioms ATL.Complexity.ATSClauses.Emit.sweep_out
#print axioms ATL.Complexity.ATSClauses.Emit.sweep_bound
#print axioms ATL.Complexity.ATSClauses.Emit.dest_out
#print axioms ATL.Complexity.ATSClauses.Emit.points_length
#print axioms ATL.Complexity.ATSClauses.Emit.points_order
#print axioms ATL.Complexity.ATSClauses.Emit.points_data
#print axioms ATL.Complexity.ATSClauses.Emit.scan_bound
#print axioms ATL.Complexity.ATSClauses.Emit.scan_out
#print axioms ATL.Complexity.ATSClauses.Emit.members_out
#print axioms ATL.Complexity.ATSClauses.Emit.visits_pos
#print axioms ATL.Complexity.ATSClauses.Emit.members_bound
#print axioms ATL.Complexity.ATSClauses.Emit.proposal_out
#print axioms ATL.Complexity.ATSClauses.Emit.proposal_bound
#print axioms ATL.Complexity.ATSClauses.Emit.entry_out
#print axioms ATL.Complexity.ATSClauses.Emit.entry_bound
#print axioms ATL.Complexity.ATSClauses.Emit.players_order
#print axioms ATL.Complexity.ATSClauses.Emit.writeRow_out
#print axioms ATL.Complexity.ATSClauses.Emit.writeRow_menus
#print axioms ATL.Complexity.ATSClauses.Emit.writeRow_bound
#print axioms ATL.Complexity.ATSClauses.Emit.table_out
#print axioms ATL.Complexity.ATSClauses.Emit.table_bound
#print axioms ATL.Complexity.ATSClauses.Emit.start_out
#print axioms ATL.Complexity.ATSClauses.Emit.mask_list
#print axioms ATL.Complexity.ATSClauses.Emit.query_out
#print axioms ATL.Complexity.ATSClauses.Emit.write_eq
#print axioms ATL.Complexity.ATSClauses.Emit.write_charge
#print axioms ATL.Complexity.ATSClauses.Emit.width_bound
#print axioms ATL.Complexity.ATSClauses.Emit.write_bound
#print axioms ATL.Complexity.ATSClauses.Emit.choices
#print axioms ATL.Complexity.ATSClauses.Emit.menu_total
#print axioms ATL.Complexity.ATSClauses.Emit.binary_floor
#print axioms ATL.Complexity.ATSClauses.Emit.write_linear
#print axioms ATL.Complexity.ATSOnWords.agrees
#print axioms ATL.Complexity.ATSOnWords.Represents.iff
#print axioms ATL.Complexity.ATSOnWords.Represents.pre
#print axioms ATL.Complexity.ATSClauses.Binary.target
#print axioms ATL.Complexity.ATSClauses.Binary.yes_sat
#print axioms ATL.Complexity.ATSClauses.Binary.no_unsat
#print axioms ATL.Complexity.ATSClauses.Binary.reduction
#print axioms ATL.Complexity.ATSClauses.Binary.pre
#print axioms ATL.Complexity.ATSClauses.Binary.holds
#print axioms ATL.Complexity.ATSClauses.Binary.cells_length
#print axioms ATL.Complexity.ATSClauses.Binary.dimensions
#print axioms ATL.Complexity.ATSClauses.Binary.packed_cost
#print axioms ATL.Complexity.ATSClauses.Binary.emit_cost
#print axioms ATL.Complexity.ATSClauses.Binary.clock
#print axioms ATL.Complexity.ATSClauses.Binary.cubic
#print axioms ATL.Complexity.ATSClauses.Binary.all_words
#print axioms ATL.Complexity.ATSClauses.CNF.volume_nil
#print axioms ATL.Complexity.ATSClauses.CNF.volume_cons
#print axioms ATL.Complexity.ATSClauses.CNF.aux_val
#print axioms ATL.Complexity.ATSClauses.CNF.chain_length
#print axioms ATL.Complexity.ATSClauses.CNF.rows_length
#print axioms ATL.Complexity.ATSClauses.CNF.counts
#print axioms ATL.Complexity.ATSClauses.CNF.hits_cons
#print axioms ATL.Complexity.ATSClauses.CNF.all_cons
#print axioms ATL.Complexity.ATSClauses.CNF.all_append
#print axioms ATL.Complexity.ATSClauses.CNF.wins_triple
#print axioms ATL.Complexity.ATSClauses.CNF.wins_unit
#print axioms ATL.Complexity.ATSClauses.CNF.wins_taut
#print axioms ATL.Complexity.ATSClauses.CNF.wins_link
#print axioms ATL.Complexity.ATSClauses.CNF.chain_hit
#print axioms ATL.Complexity.ATSClauses.CNF.rows_hold
#print axioms ATL.Complexity.ATSClauses.CNF.translated
#print axioms ATL.Complexity.ATSClauses.CNF.sound
#print axioms ATL.Complexity.ATSClauses.CNF.Agrees.weaken
#print axioms ATL.Complexity.ATSClauses.CNF.Agrees.compose
#print axioms ATL.Complexity.ATSClauses.CNF.Agrees.project_eq
#print axioms ATL.Complexity.ATSClauses.CNF.Agrees.read
#print axioms ATL.Complexity.ATSClauses.CNF.written
#print axioms ATL.Complexity.ATSClauses.CNF.preserved
#print axioms ATL.Complexity.ATSClauses.CNF.keep_chain
#print axioms ATL.Complexity.ATSClauses.CNF.fill_chain
#print axioms ATL.Complexity.ATSClauses.CNF.fill_rows
#print axioms ATL.Complexity.ATSClauses.CNF.project_seed
#print axioms ATL.Complexity.ATSClauses.CNF.projection
#print axioms ATL.Complexity.ATSClauses.CNF.correct
#print axioms ATL.Complexity.ATSClauses.CNF.scan_spec
#print axioms ATL.Complexity.ATSClauses.CNF.shape_spec
#print axioms ATL.Complexity.ATSClauses.CNF.segment_spec
#print axioms ATL.Complexity.ATSClauses.CNF.stream_spec
#print axioms ATL.Complexity.ATSClauses.CNF.materialized
#print axioms ATL.Complexity.ATSClauses.CNF.materialized_size
#print axioms ATL.Complexity.ATSClauses.CNF.writer_out
#print axioms ATL.Complexity.ATSClauses.CNF.writer_cost
#print axioms ATL.Complexity.ATSClauses.CNF.writer_correct
#print axioms ATL.Complexity.ATSVerifier.prefix_length
#print axioms ATL.Complexity.ATSVerifier.prefix_pair
#print axioms ATL.Complexity.ATSVerifier.unpack_length
#print axioms ATL.Complexity.ATSVerifier.unpack_fill
#print axioms ATL.Complexity.ATSVerifier.seed_eq
#print axioms ATL.Complexity.ATSVerifier.good_iff
#print axioms ATL.Complexity.ATSVerifier.holds_iff
#print axioms ATL.Complexity.ATSVerifier.forced
#print axioms ATL.Complexity.ATSVerifier.sound
#print axioms ATL.Complexity.ATSVerifier.read_actual
#print axioms ATL.Complexity.ATSVerifier.mark_actual
#print axioms ATL.Complexity.ATSVerifier.complete
#print axioms ATL.Complexity.ATSVerifier.tableau_iff
#print axioms ATL.Complexity.ATSVerifier.correct
#print axioms ATL.Complexity.ATSVerifier.formula_length
#print axioms ATL.Complexity.ATSVerifier.formula_literals
#print axioms ATL.Complexity.ATSVerifier.dimensions
#print axioms ATL.Complexity.ATSVerifier.probe_spec
#print axioms ATL.Complexity.ATSVerifier.initial_out
#print axioms ATL.Complexity.ATSVerifier.initial_bound
#print axioms ATL.Complexity.ATSVerifier.prepend_out
#print axioms ATL.Complexity.ATSVerifier.prepend_bound
#print axioms ATL.Complexity.ATSVerifier.generate_out
#print axioms ATL.Complexity.ATSVerifier.updates_cost
#print axioms ATL.Complexity.ATSVerifier.build_cost
#print axioms ATL.Complexity.ATSVerifier.generate_cost
#print axioms ATL.Complexity.ATSVerifier.generate_bound
#print axioms ATL.Complexity.ATSVerifier.dimension_bound
#print axioms ATL.Complexity.ATSVerifier.all_bounds
#print axioms ATL.Complexity.ATSClauses.CNF.game_correct
#print axioms ATL.Complexity.ATSClauses.CNF.game_bound
#print axioms ATL.Complexity.ATSClauses.CNF.game_from_dimensions
#print axioms ATL.Complexity.ATSVerifier.game
#print axioms ATL.Complexity.ATSVerifier.game_cost
#print axioms ATL.Complexity.ATSVerifier.game_six
#print axioms ATL.Complexity.ATSVerifier.transfer
#print axioms ATL.Complexity.ATSClauses.Binary.spelled_size
#print axioms ATL.Complexity.ATSClauses.Binary.render_eq
#print axioms ATL.Complexity.ATSClauses.Binary.render_cost
#print axioms ATL.Complexity.ATSClauses.Binary.write_eq
#print axioms ATL.Complexity.ATSClauses.Binary.write_cost
#print axioms ATL.Complexity.ATSClauses.Binary.write_bound
#print axioms ATL.Complexity.ATSClauses.Binary.write_correct
#print axioms ATL.Complexity.ATSChange.Step.reverse
#print axioms ATL.Complexity.ATSChange.Step.invariant
#print axioms ATL.Complexity.ATSChange.Step.eventual
#print axioms ATL.Complexity.ATSChange.truth
#print axioms ATL.Complexity.ATSDirectory.onto
#print axioms ATL.Complexity.ATSDirectory.allows
#print axioms ATL.Complexity.ATSDirectory.expand_decode
#print axioms ATL.Complexity.ATSDirectory.common
#print axioms ATL.Complexity.ATSDirectory.valid
#print axioms ATL.Complexity.ATSDirectory.target
#print axioms ATL.Complexity.ATSDirectory.legal
#print axioms ATL.Complexity.ATSDirectory.transfer
#print axioms ATL.Complexity.ATSDirectory.labels_eq
#print axioms ATL.Complexity.ATSDirectory.truth
#print axioms ATL.Complexity.ATSDirectory.on_word
#print axioms ATL.Complexity.ATSSNSAT.node_count
#print axioms ATL.Complexity.ATSSNSAT.mem_block
#print axioms ATL.Complexity.ATSSNSAT.all_states
#print axioms ATL.Complexity.ATSSNSAT.block_length
#print axioms ATL.Complexity.ATSSNSAT.states_length
#print axioms ATL.Complexity.ATSSNSAT.block_nodup
#print axioms ATL.Complexity.ATSSNSAT.states_nodup
#print axioms ATL.Complexity.ATSSNSAT.all_both
#print axioms ATL.Complexity.ATSSNSAT.both_length
#print axioms ATL.Complexity.ATSSNSAT.both_nodup
#print axioms ATL.Complexity.ATSSNSAT.all_players
#print axioms ATL.Complexity.ATSSNSAT.players_length
#print axioms ATL.Complexity.ATSSNSAT.players_nodup
#print axioms ATL.Complexity.ATSSNSAT.all_actions
#print axioms ATL.Complexity.ATSSNSAT.actions_positive
#print axioms ATL.Complexity.ATSSNSAT.actions_bound
#print axioms ATL.Complexity.ATSSNSAT.label_pattern
#print axioms ATL.Complexity.ATSSNSAT.permits_pattern
#print axioms ATL.Complexity.ATSSNSAT.permits_root
#print axioms ATL.Complexity.ATSSNSAT.permits_negative
#print axioms ATL.Complexity.ATSSNSAT.land_spec
#print axioms ATL.Complexity.ATSSNSAT.singleton
#print axioms ATL.Complexity.ATSSNSAT.step
#print axioms ATL.Complexity.ATSSNSAT.root_step
#print axioms ATL.Complexity.ATSSNSAT.list_iff
#print axioms ATL.Complexity.ATSSNSAT.menu_iff
#print axioms ATL.Complexity.ATSSNSAT.list_bound
#print axioms ATL.Complexity.ATSSNSAT.menu_bound
#print axioms ATL.Complexity.ATSSNSAT.row_bound
#print axioms ATL.Complexity.ATSSNSAT.polynomial
#print axioms ATL.Complexity.ATSSNSAT.on_clause
#print axioms ATL.Complexity.ATSSNSAT.honest_iff
#print axioms ATL.Complexity.ATSSNSAT.question_congr
#print axioms ATL.Complexity.ATSSNSAT.ask_iff
#print axioms ATL.Complexity.ATSSNSAT.ask_eq
#print axioms ATL.Complexity.ATSSNSAT.stable
#print axioms ATL.Complexity.ATSSNSAT.solves
#print axioms ATL.Complexity.ATSSNSAT.unique
#print axioms ATL.Complexity.ATSSNSAT.unfold_win
#print axioms ATL.Complexity.ATSSNSAT.done_iff
#print axioms ATL.Complexity.ATSSNSAT.done_plain
#print axioms ATL.Complexity.ATSSNSAT.root_plain
#print axioms ATL.Complexity.ATSSNSAT.middle_loses
#print axioms ATL.Complexity.ATSSNSAT.negative_iff
#print axioms ATL.Complexity.ATSSNSAT.pattern_iff
#print axioms ATL.Complexity.ATSSNSAT.root_iff
#print axioms ATL.Complexity.ATSSNSAT.calibrated
#print axioms ATL.Complexity.ATSSNSAT.correct
#print axioms ATL.Complexity.ATSSNSAT.all_levels
#print axioms ATL.Complexity.ATSSNSAT.last
#print axioms ATL.Complexity.ATSSNSAT.accepts_iff
#print axioms ATL.Complexity.ATSSNSAT.assignment_valid
#print axioms ATL.Complexity.ATSSNSAT.verifies_false
#print axioms ATL.Complexity.ATSSNSAT.descent
#print axioms ATL.Complexity.ATSSNSAT.bounded_witness
#print axioms ATL.Complexity.ATSSNSAT.witness_sound
#print axioms ATL.Complexity.ATSSNSAT.three_way
#print axioms ATL.Complexity.ATSSNSAT.players_pos
#print axioms ATL.Complexity.ATSSNSAT.valid
#print axioms ATL.Complexity.ATSSNSAT.team_eq
#print axioms ATL.Complexity.ATSSNSAT.full_eq
#print axioms ATL.Complexity.ATSSNSAT.query_eq
#print axioms ATL.Complexity.ATSSNSAT.query_size
#print axioms ATL.Complexity.ATSSNSAT.legal
#print axioms ATL.Complexity.ATSSNSAT.word_correct
#print axioms ATL.Complexity.ATSSNSAT.last_word
#print axioms ATL.Complexity.ATSSNSAT.root_index
#print axioms ATL.Complexity.ATSSNSAT.root_bits
#print axioms ATL.Complexity.ATSSNSAT.team_list
#print axioms ATL.Complexity.ATSSNSAT.full_list
#print axioms ATL.Complexity.ATSSNSAT.tag_eq
#print axioms ATL.Complexity.ATSSNSAT.short_eq
#print axioms ATL.Complexity.ATSSNSAT.question_eq
#print axioms ATL.Complexity.ATSOracle.copy_eq
#print axioms ATL.Complexity.ATSOracle.rounds_calls
#print axioms ATL.Complexity.ATSOracle.rounds_work
#print axioms ATL.Complexity.ATSOracle.evaluate_calls
#print axioms ATL.Complexity.ATSOracle.evaluate_work
#print axioms ATL.Complexity.ATSOracle.batch_correct
#print axioms ATL.Complexity.ATSOracle.read_top
#print axioms ATL.Complexity.ATSOracle.read_step
#print axioms ATL.Complexity.ATSOracle.read_keep
#print axioms ATL.Complexity.ATSOracle.read_reach
#print axioms ATL.Complexity.ATSOracle.step
#print axioms ATL.Complexity.ATSOracle.keep
#print axioms ATL.Complexity.ATSOracle.reach
#print axioms ATL.Complexity.ATSOracle.read_not
#print axioms ATL.Complexity.ATSOracle.read_or
#print axioms ATL.Complexity.ATSOracle.evaluate_correct
#print axioms ATL.Complexity.ATSOracle.typed
#print axioms ATL.Complexity.ATSOracle.run_correct
#print axioms ATL.Complexity.ATSOracle.decoded_correct
#print axioms ATL.Complexity.ATSOracle.nodes_le
#print axioms ATL.Complexity.ATSOracle.batches_le
#print axioms ATL.Complexity.ATSOracle.run_calls
#print axioms ATL.Complexity.ATSOracle.run_work
#print axioms ATL.Complexity.ATSOracle.batch_cap
#print axioms ATL.Complexity.ATSOracle.call_cap
#print axioms ATL.Complexity.ATSOracle.round_cap
#print axioms ATL.Complexity.ATSOracle.work_cap
#print axioms ATL.Complexity.ATSOracle.run_bound
#print axioms ATL.Complexity.ATSOracle.with_adapter
#print axioms ATL.Complexity.ATSOracle.release_stable
#print axioms ATL.Complexity.ATSOracle.release_iff
#print axioms ATL.Complexity.ATSOracle.read_release
#print axioms ATL.Complexity.ATSOracle.release_correct
#print axioms ATL.Complexity.ATSOracle.release_price
#print axioms ATL.Complexity.ATSOracle.answers_eq
#print axioms ATL.Complexity.ATSOracle.events_order
#print axioms ATL.Complexity.ATSOracle.events_logged
#print axioms ATL.Complexity.ATSOracle.record_mirrors
#print axioms ATL.Complexity.ATSOracle.empty
#print axioms ATL.Complexity.ATSOracle.preserve
#print axioms ATL.Complexity.ATSOracle.follow
#print axioms ATL.Complexity.ATSOracle.observe_mirrors
#print axioms ATL.Complexity.ATSOracle.erasure
#print axioms ATL.Complexity.ATSOracle.history
#print axioms ATL.Complexity.ATSOracle.invocations
#print axioms ATL.Complexity.ATSOracle.receipts
#print axioms ATL.Complexity.ATSOracle.invoice_eq
#print axioms ATL.Complexity.ATSOracle.invoice_bound
#print axioms ATL.Complexity.ATSOracle.total_bound
#print axioms ATL.Complexity.ATSOracle.event_exact
#print axioms ATL.Complexity.ATSOracle.answer
#print axioms ATL.Complexity.ATSQuery.before_zero
#print axioms ATL.Complexity.ATSQuery.before_succ
#print axioms ATL.Complexity.ATSQuery.before_last
#print axioms ATL.Complexity.ATSQuery.before_mono
#print axioms ATL.Complexity.ATSQuery.pick_lt
#print axioms ATL.Complexity.ATSQuery.pick_player
#print axioms ATL.Complexity.ATSQuery.pick_eq
#print axioms ATL.Complexity.ATSQuery.player_iff
#print axioms ATL.Complexity.ATSQuery.holds_iff
#print axioms ATL.Complexity.ATSQuery.label_block
#print axioms ATL.Complexity.ATSQuery.label_pick
#print axioms ATL.Complexity.ATSQuery.label_conflict
#print axioms ATL.Complexity.ATSQuery.check_iff
#print axioms ATL.Complexity.ATSQuery.correct
#print axioms ATL.Complexity.ATSQuery.vector
#print axioms ATL.Complexity.ATSQuery.player_length
#print axioms ATL.Complexity.ATSQuery.player_occurrences
#print axioms ATL.Complexity.ATSQuery.size
#print axioms ATL.Complexity.ATSQuery.entries_indices
#print axioms ATL.Complexity.ATSQuery.entries_values
#print axioms ATL.Complexity.ATSQuery.attach_spec
#print axioms ATL.Complexity.ATSQuery.gather_spec
#print axioms ATL.Complexity.ATSQuery.push_spec
#print axioms ATL.Complexity.ATSQuery.first_succ
#print axioms ATL.Complexity.ATSQuery.first_last
#print axioms ATL.Complexity.ATSQuery.cursor_spec
#print axioms ATL.Complexity.ATSQuery.write_out
#print axioms ATL.Complexity.ATSQuery.write_cost
#print axioms ATL.Complexity.ATSQuery.row_budget
#print axioms ATL.Complexity.ATSQuery.bad_bound
#print axioms ATL.Complexity.ATSQuery.write_bound
#print axioms ATL.Complexity.ATSQuery.dimensions
#print axioms ATL.Complexity.ATSSNSAT.Emit.points_length
#print axioms ATL.Complexity.ATSSNSAT.Emit.points_order
#print axioms ATL.Complexity.ATSSNSAT.Emit.points_data
#print axioms ATL.Complexity.ATSSNSAT.Emit.scan_out
#print axioms ATL.Complexity.ATSSNSAT.Emit.scan_exact
#print axioms ATL.Complexity.ATSSNSAT.Emit.selected_out
#print axioms ATL.Complexity.ATSSNSAT.Emit.selected_bound
#print axioms ATL.Complexity.ATSSNSAT.Emit.address_out
#print axioms ATL.Complexity.ATSSNSAT.Emit.proposal_out
#print axioms ATL.Complexity.ATSSNSAT.Emit.proposal_bound
#print axioms ATL.Complexity.ATSSNSAT.Emit.entry_out
#print axioms ATL.Complexity.ATSSNSAT.Emit.entry_bound
#print axioms ATL.Complexity.ATSSNSAT.Emit.agents_order
#print axioms ATL.Complexity.ATSSNSAT.Emit.states_order
#print axioms ATL.Complexity.ATSSNSAT.Emit.labels_out
#print axioms ATL.Complexity.ATSSNSAT.Emit.row_out
#print axioms ATL.Complexity.ATSSNSAT.Emit.row_bound
#print axioms ATL.Complexity.ATSSNSAT.Emit.rows_out
#print axioms ATL.Complexity.ATSSNSAT.Emit.rows_cost
#print axioms ATL.Complexity.ATSSNSAT.Emit.rows_bound
#print axioms ATL.Complexity.ATSSNSAT.Emit.tableCost_mono
#print axioms ATL.Complexity.ATSSNSAT.Emit.budget_mono
#print axioms ATL.Complexity.ATSSNSAT.writeAt_eq
#print axioms ATL.Complexity.ATSSNSAT.writeAt_cost
#print axioms ATL.Complexity.ATSSNSAT.bound_mono
#print axioms ATL.Complexity.ATSSNSAT.compiled
#print axioms ATL.Complexity.ATSService.request_word
#print axioms ATL.Complexity.ATSService.request_iff
#print axioms ATL.Complexity.ATSService.query_iff
#print axioms ATL.Complexity.ATSService.service_exact
#print axioms ATL.Complexity.ATSService.request_length
#print axioms ATL.Complexity.ATSService.request_cost
#print axioms ATL.Complexity.ATSService.limits
#print axioms ATL.Complexity.ATSService.length_bound
#print axioms ATL.Complexity.ATSService.charge_bound
#print axioms ATL.Complexity.ATSService.quadratic
#print axioms ATL.Complexity.ATSService.service_bound
#print axioms ATL.Complexity.ATSService.order
#print axioms ATL.Complexity.ATSService.count
#print axioms ATL.Complexity.ATSService.count_bound
#print axioms ATL.Complexity.ATSService.event
#print axioms ATL.Complexity.ATSService.event_correct
#print axioms ATL.Complexity.ATSService.bill
#print axioms ATL.Complexity.ATSService.bits_paid
#print axioms ATL.Complexity.ATSService.bits_bound
#print axioms ATL.Complexity.ATSService.fine_bound
#print axioms ATL.Complexity.ATSService.total_bound
#print axioms ATL.Complexity.ATSService.answer
#print axioms ATL.Complexity.ATSService.replay
#print axioms ATL.Complexity.ATSService.replay_result
#print axioms ATL.Complexity.ATSValidity.separate
#print axioms ATL.Complexity.ATSValidity.all_choices
#print axioms ATL.Complexity.ATSValidity.missing
#print axioms ATL.Complexity.ATSValidity.both_iff
#print axioms ATL.Complexity.ATSValidity.both_cost
#print axioms ATL.Complexity.ATSValidity.local_iff
#print axioms ATL.Complexity.ATSValidity.shared_iff
#print axioms ATL.Complexity.ATSValidity.exclude_iff
#print axioms ATL.Complexity.ATSValidity.unique_iff
#print axioms ATL.Complexity.ATSValidity.shared_cost
#print axioms ATL.Complexity.ATSValidity.exclude_cost
#print axioms ATL.Complexity.ATSValidity.unique_cost
#print axioms ATL.Complexity.ATSValidity.distinct_iff
#print axioms ATL.Complexity.ATSValidity.distinct_charge
#print axioms ATL.Complexity.ATSValidity.order
#print axioms ATL.Complexity.ATSValidity.calls
#print axioms ATL.Complexity.ATSValidity.missing_iff
#print axioms ATL.Complexity.ATSValidity.inhabited_iff
#print axioms ATL.Complexity.ATSValidity.correct
#print axioms ATL.Complexity.ATSValidity.distinct_bound
#print axioms ATL.Complexity.ATSValidity.passing_bound
#print axioms ATL.Complexity.ATSValidity.inhabited_bound
#print axioms ATL.Complexity.ATSValidity.cost
#print axioms ATL.Complexity.ATSFrame.scan_eq
#print axioms ATL.Complexity.ATSFrame.trace_eq
#print axioms ATL.Complexity.ATSFrame.parse_out
#print axioms ATL.Complexity.ATSFrame.parse_iff
#print axioms ATL.Complexity.ATSFrame.parse_cost_eq
#print axioms ATL.Complexity.ATSFrame.counters
#print axioms ATL.Complexity.ATSFrame.parse_sharp
#print axioms ATL.Complexity.ATSFrame.parse_cost
#print axioms ATL.Complexity.ATSFrame.collect_exact
#print axioms ATL.Complexity.ATSFrame.pack_exact
#print axioms ATL.Complexity.ATSFrame.destinations
#print axioms ATL.Complexity.ATSFrame.proposal_exact
#print axioms ATL.Complexity.ATSFrame.menu_exact
#print axioms ATL.Complexity.ATSFrame.row_exact
#print axioms ATL.Complexity.ATSFrame.header_exact
#print axioms ATL.Complexity.ATSFrame.start
#print axioms ATL.Complexity.ATSFrame.read_exact
#print axioms ATL.Complexity.ATSFrame.receipt
#print axioms ATL.Complexity.ATSFrame.cost_exact
#print axioms ATL.Complexity.ATSTree.after_out
#print axioms ATL.Complexity.ATSTree.paid_fail
#print axioms ATL.Complexity.ATSTree.paid_finish
#print axioms ATL.Complexity.ATSTree.paid_after
#print axioms ATL.Complexity.ATSTree.available_eq
#print axioms ATL.Complexity.ATSTree.paid_atom
#print axioms ATL.Complexity.ATSTree.paid_mask
#print axioms ATL.Complexity.ATSTree.paid_tag
#print axioms ATL.Complexity.ATSTree.aux_out
#print axioms ATL.Complexity.ATSTree.aux_paid
#print axioms ATL.Complexity.ATSTree.known_out
#print axioms ATL.Complexity.ATSTree.known_success
#print axioms ATL.Complexity.ATSTree.known_failure
#print axioms ATL.Complexity.ATSTree.parse_out
#print axioms ATL.Complexity.ATSTree.parse_linear
#print axioms ATL.Complexity.ATSTree.linear
#print axioms ATL.Complexity.ATSTree.parse_cost
#print axioms ATL.Complexity.ATSTree.roundTrip
#print axioms ATL.Complexity.ATSTree.exactRead
#print axioms ATL.Complexity.ATSDecode.parse_out
#print axioms ATL.Complexity.ATSDecode.parse_iff
#print axioms ATL.Complexity.ATSDecode.allowance
#print axioms ATL.Complexity.ATSDecode.sharp
#print axioms ATL.Complexity.ATSDecode.parse_cost
#print axioms ATL.Complexity.ATSSNSAT.Input.Reader.takeN_iff
#print axioms ATL.Complexity.ATSSNSAT.Input.Reader.takeN_cost
#print axioms ATL.Complexity.ATSSNSAT.Input.Reader.fill_iff
#print axioms ATL.Complexity.ATSSNSAT.Input.readPart_iff
#print axioms ATL.Complexity.ATSSNSAT.Input.literal_exact
#print axioms ATL.Complexity.ATSSNSAT.Input.permitted_iff
#print axioms ATL.Complexity.ATSSNSAT.Input.validate_iff
#print axioms ATL.Complexity.ATSSNSAT.Input.complete_read
#print axioms ATL.Complexity.ATSSNSAT.Input.complete_sound
#print axioms ATL.Complexity.ATSSNSAT.Input.header_read
#print axioms ATL.Complexity.ATSSNSAT.Input.header_sound
#print axioms ATL.Complexity.ATSSNSAT.Input.parse_iff
#print axioms ATL.Complexity.ATSSNSAT.Input.round_trip
#print axioms ATL.Complexity.ATSSNSAT.Input.injective
#print axioms ATL.Complexity.ATSSNSAT.Input.dimensions
#print axioms ATL.Complexity.ATSSNSAT.Input.yes_iff
#print axioms ATL.Complexity.ATSSNSAT.Input.yes_encode
#print axioms ATL.Complexity.ATSSNSAT.Input.Reader.Rate.takeN_success
#print axioms ATL.Complexity.ATSSNSAT.Input.Reader.Rate.takeN_failure
#print axioms ATL.Complexity.ATSSNSAT.Input.Reader.Rate.consumed
#print axioms ATL.Complexity.ATSSNSAT.Input.Reader.Rate.directory
#print axioms ATL.Complexity.ATSSNSAT.Input.Reader.Rate.cost
#print axioms ATL.Complexity.ATSSNSAT.Input.matrix_fee
#print axioms ATL.Complexity.ATSSNSAT.Input.complete_cost
#print axioms ATL.Complexity.ATSSNSAT.Input.header_cost
#print axioms ATL.Complexity.ATSSNSAT.Input.parse_cost
#print axioms ATL.Complexity.ATSSNSAT.Input.budget_mono
#print axioms ATL.Complexity.ATSSNSAT.Input.literal_length
#print axioms ATL.Complexity.ATSSNSAT.Input.flat_bounds
#print axioms ATL.Complexity.ATSSNSAT.Input.Reader.directory_bounds
#print axioms ATL.Complexity.ATSSNSAT.Input.matrix_bounds
#print axioms ATL.Complexity.ATSSNSAT.Input.encode_length
#print axioms ATL.Complexity.ATSSNSAT.Input.minimum
#print axioms ATL.Complexity.ATSSNSAT.Input.np
#print axioms ATL.Complexity.ATSSNSAT.Input.literal_rate
#print axioms ATL.Complexity.ATSSNSAT.Input.matrix_rate
#print axioms ATL.Complexity.ATSSNSAT.Input.validation_cost
#print axioms ATL.Complexity.ATSSNSAT.Input.complete_linear
#print axioms ATL.Complexity.ATSSNSAT.Input.parse_linear
#print axioms ATL.Complexity.ATSSNSAT.Input.prefix_free
#print axioms ATL.Complexity.ATSSNSAT.Input.reject_extension
#print axioms ATL.Complexity.ATSSNSAT.Input.reject_truncation
#print axioms ATL.Complexity.ATSSNSAT.Input.rejected
#print axioms ATL.Complexity.ATSSNSAT.Input.translated
#print axioms ATL.Complexity.ATSSNSAT.Input.total
#print axioms ATL.Complexity.ATSSNSAT.Input.bounded
#print axioms ATL.Complexity.ATSSNSAT.Input.transfer
#print axioms ATL.Complexity.ATSSNSAT.Input.states_bound
#print axioms ATL.Complexity.ATSSNSAT.Input.fine
#print axioms ATL.Complexity.ATSSNSAT.Input.proposal
#print axioms ATL.Complexity.ATSSNSAT.Input.table
#print axioms ATL.Complexity.ATSSNSAT.Input.polynomial
#print axioms ATL.Complexity.ATSSAT.test_iff
#print axioms ATL.Complexity.ATSSAT.solve_iff
#print axioms ATL.Complexity.ATSSAT.realizes
#print axioms ATL.Complexity.ATSSAT.sound
#print axioms ATL.Complexity.ATSSAT.complete
#print axioms ATL.Complexity.ATSSAT.cost
#print axioms ATL.Complexity.ATSSAT.verifier
#print axioms ATL.Complexity.ATSCheck.validation_iff
#print axioms ATL.Complexity.ATSCheck.correct
#print axioms ATL.Complexity.ATSCheck.work_bound
#print axioms ATL.Complexity.ATSCheck.calls
#print axioms ATL.Complexity.ATSCheck.calls_bound
#print axioms ATL.Complexity.ATSDecision.failure
#print axioms ATL.Complexity.ATSDecision.success
#print axioms ATL.Complexity.ATSDecision.correct
#print axioms ATL.Complexity.ATSDecision.bounds
#print axioms ATL.Complexity.ATSDecision.decision
#print axioms ATL.Complexity.ATSDecision.exhaustive_iff
#print axioms ATL.Complexity.ATSPreWord.encoded
#print axioms ATL.Complexity.ATSPreWord.extract_bound
#print axioms ATL.Complexity.ATSPreWord.cost
#print axioms ATL.Complexity.ATSPreWord.correct
#print axioms ATL.Complexity.ATSPreWord.round_trip
#print axioms ATL.Complexity.ATSPreWord.raw
#print axioms ATL.Complexity.ATSPreWord.certificate_bound
#print axioms ATL.Complexity.ATSPreWord.certificate_cost
#print axioms ATL.Complexity.ATSPreWord.certificate_iff
#print axioms ATL.Complexity.ATSPreWord.quadratic
#print axioms ATL.Complexity.ATSPreWord.exchange
#print axioms ATL.Complexity.ATSRecount.length_eq
#print axioms ATL.Complexity.ATSRecount.lookups_eq
#print axioms ATL.Complexity.ATSRecount.dictionary_bound
#print axioms ATL.Complexity.ATSRecount.translate_out
#print axioms ATL.Complexity.ATSRecount.translate_cost
#print axioms ATL.Complexity.ATSRecount.dictionary_extra
#print axioms ATL.Complexity.ATSRecount.clock
#print axioms ATL.Complexity.ATSRecount.cubic
#print axioms ATL.Complexity.ATSRecount.all_words
#print axioms ATL.Complexity.ATSRecount.occurrence_eq
#print axioms ATL.Complexity.ATSRecount.dimensions_eq
#print axioms ATL.Complexity.ATSRecount.fromCNF_out
#print axioms ATL.Complexity.ATSRecount.fromCNF_correct
#print axioms ATL.Complexity.ATSRecount.fromCNF_cost
#print axioms ATL.Complexity.ATSRecount.fromCNF_bound
#print axioms ATL.Complexity.ATSRecount.fromCNF_dimensions
#print axioms ATL.Complexity.ATSRecount.game_out
#print axioms ATL.Complexity.ATSRecount.game_extra
#print axioms ATL.Complexity.ATSRecount.game
#print axioms ATL.Complexity.ATSRecount.game_cost
#print axioms ATL.Complexity.ATSRecount.scale_budget
#print axioms ATL.Complexity.ATSRecount.game_six
#print axioms ATL.Complexity.ATSRecount.transfer
#print axioms ATL.Complexity.ATSRecount.surcharge_bound
#print axioms ATL.Complexity.ATSRecount.reserve
#print axioms ATL.Complexity.ATSRecount.request_bound
#print axioms ATL.Complexity.ATSRecount.request_dimensions
#print axioms ATL.Complexity.ATSRecount.extra_bound
#print axioms ATL.Complexity.ATSRecount.service_total
#print axioms ATL.Complexity.ATSVerifier.Family.measure_eq
#print axioms ATL.Complexity.ATSVerifier.Family.power_eq
#print axioms ATL.Complexity.ATSVerifier.Family.prepare_eq
#print axioms ATL.Complexity.ATSVerifier.Family.base_le
#print axioms ATL.Complexity.ATSVerifier.Family.setup_bound
#print axioms ATL.Complexity.ATSVerifier.Family.scale
#print axioms ATL.Complexity.ATSVerifier.Family.write_eq
#print axioms ATL.Complexity.ATSVerifier.Family.write_cost
#print axioms ATL.Complexity.ATSVerifier.Family.write_bound
#print axioms ATL.Complexity.ATSVerifier.Family.transfer
#print axioms ATL.Complexity.ATSVerifier.Family.paired_bound
#print axioms ATL.Complexity.ATSVerifier.Family.admissible
#print axioms ATL.Complexity.ATSVerifier.Family.clock
#print axioms ATL.Complexity.ATSVerifier.Family.language_iff
#print axioms ATL.Complexity.ATSVerifier.Family.project
#print axioms ATL.Complexity.ATSVerifier.Family.uniform
#print axioms ATL.Complexity.ATSVerifier.Family.Choice.extended
#print axioms ATL.Complexity.ATSVerifier.Family.Choice.projected
#print axioms ATL.Complexity.ATSVerifier.Family.Choice.gate_iff
#print axioms ATL.Complexity.ATSVerifier.Family.Choice.combine_iff
#print axioms ATL.Complexity.ATSVerifier.Family.Choice.correct
#print axioms ATL.Complexity.ATSVerifier.Family.Choice.gate_size
#print axioms ATL.Complexity.ATSVerifier.Family.Choice.block_size
#print axioms ATL.Complexity.ATSVerifier.Family.Choice.combine_size
#print axioms ATL.Complexity.ATSVerifier.Family.Choice.writer_out
#print axioms ATL.Complexity.ATSVerifier.Family.Choice.writer_cost
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.fits
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.generate_iff
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.shape
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.bill
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.summary
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.represents
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.paid_dimensions
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.budget_scale
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.game_cost
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.write_bound
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.transfer
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.language_iff
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.project
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.uniform
#print axioms ATL.Complexity.ATSVerifier.Family.Bounded.reduce
#print axioms ATL.Complexity.ATSBatch.positive_grid
#print axioms ATL.Complexity.ATSBatch.query_units
#print axioms ATL.Complexity.ATSBatch.row_bound
#print axioms ATL.Complexity.ATSBatch.batch_sum
#print axioms ATL.Complexity.ATSBatch.many
#print axioms ATL.Complexity.ATSBatch.ordered
#print axioms ATL.Complexity.ATSBatch.invoice_bound
#print axioms ATL.Complexity.ATSBatch.bits_bound
#print axioms ATL.Complexity.ATSBatch.total_aggregate
#print axioms ATL.Complexity.ATSBatch.width_product
#print axioms ATL.Complexity.ATSBatch.entries
#print axioms ATL.Complexity.ATSBatch.funded
#print axioms ATL.Complexity.ATSBatch.wire
#print axioms ATL.Complexity.ATSBatch.rate_bound
#print axioms ATL.Complexity.ATSBatch.units_bound
#print axioms ATL.Complexity.ATSBatch.allowance_bound
#print axioms ATL.Complexity.ATSBatch.quadratic
#print axioms ATL.Complexity.ATSBatch.invoice_log
#print axioms ATL.Complexity.ATSBatch.total_log
#print axioms ATL.Complexity.ATSBatch.invoice_quartic
#print axioms ATL.Complexity.ATSBatch.total_quartic
#print axioms ATL.Complexity.ATSBatch.total_bound
#print axioms ATL.Complexity.ATSBatch.check_allowance
#print axioms ATL.Complexity.ATSBatch.evaluation_bound
#print axioms ATL.Complexity.ATSBatch.check_work
#print axioms ATL.Complexity.ATSBatch.decision_allowance
#print axioms ATL.Complexity.ATSBatch.decision_work
#print axioms ATL.Complexity.ATSBatch.decision_log
#print axioms ATL.Complexity.ATSBatch.decision
#print axioms ATL.Complexity.ATSCheck.split_queries
#print axioms ATL.Complexity.ATSCheck.same_first
#print axioms ATL.Complexity.ATSCheck.same_validation
#print axioms ATL.Complexity.ATSCheck.replay
#print axioms ATL.Complexity.ATSDecision.replay
#print axioms ATL.Complexity.ATSDecision.local_decision
#print axioms ATL.Complexity.ATSDecision.sized
#print axioms ATL.Complexity.ATSVerifier.History.input_length
#print axioms ATL.Complexity.ATSVerifier.History.tail_length
#print axioms ATL.Complexity.ATSVerifier.History.split
#print axioms ATL.Complexity.ATSVerifier.History.pinned
#print axioms ATL.Complexity.ATSVerifier.History.projection
#print axioms ATL.Complexity.ATSVerifier.History.transfer
#print axioms ATL.Complexity.ATSSNSAT.Power.product
#print axioms ATL.Complexity.ATSSNSAT.Power.states_bound
#print axioms ATL.Complexity.ATSSNSAT.Power.proposals
#print axioms ATL.Complexity.ATSSNSAT.Power.menus
#print axioms ATL.Complexity.ATSSNSAT.Power.rows
#print axioms ATL.Complexity.ATSSNSAT.Power.table
#print axioms ATL.Complexity.ATSSNSAT.Power.bound_eighth
#print axioms ATL.Complexity.ATSSNSAT.Power.scale
#print axioms ATL.Complexity.ATSSNSAT.Power.eighth
#print axioms ATL.Complexity.ATSSNSAT.Power.scaled
#print axioms ATL.Complexity.ATSSNSAT.Power.encoded
#print axioms ATL.Complexity.ATSSNSAT.Power.encoded_scaled
#print axioms ATL.Complexity.ATSSNSAT.Link.control_earlier
#print axioms ATL.Complexity.ATSSNSAT.Link.hit_pair
#print axioms ATL.Complexity.ATSSNSAT.Link.hit_unit
#print axioms ATL.Complexity.ATSSNSAT.Link.all_three
#print axioms ATL.Complexity.ATSSNSAT.Link.control_iff
#print axioms ATL.Complexity.ATSSNSAT.Link.covers
#print axioms ATL.Complexity.ATSSNSAT.Link.join_iff
#print axioms ATL.Complexity.ATSSNSAT.Link.writer_all
#print axioms ATL.Complexity.ATSSNSAT.Link.local_iff
#print axioms ATL.Complexity.ATSSNSAT.Link.question_iff
#print axioms ATL.Complexity.ATSSNSAT.Link.answer_iff
#print axioms ATL.Complexity.ATSSNSAT.Link.read_pack
#print axioms ATL.Complexity.ATSSNSAT.Link.stored_eq
#print axioms ATL.Complexity.ATSSNSAT.Link.view_out
#print axioms ATL.Complexity.ATSSNSAT.Link.view_cost
#print axioms ATL.Complexity.ATSSNSAT.Link.view_bound
#print axioms ATL.Complexity.ATSSNSAT.Link.prepare_out
#print axioms ATL.Complexity.ATSSNSAT.Link.prepare_cost
#print axioms ATL.Complexity.ATSSNSAT.Link.prepare_bound
#print axioms ATL.Complexity.ATSSequential.input_eq
#print axioms ATL.Complexity.ATSSequential.unique
#print axioms ATL.Complexity.ATSSequential.final_iff
#print axioms ATL.Complexity.ATSSequential.padded
#print axioms ATL.Complexity.ATSSequential.horizon
#print axioms ATL.Complexity.ATSSequential.one
#print axioms ATL.Complexity.ATSSequential.consistent
#print axioms ATL.Complexity.ATSSequential.sequential
#print axioms ATL.Complexity.ATSSequential.target
#print axioms ATL.Complexity.ATSSequential.limits
#print axioms ATL.Complexity.ATSSequential.source_length
#print axioms ATL.Complexity.ATSSequential.generated_bound
#print axioms ATL.Complexity.ATSSequential.build_eq
#print axioms ATL.Complexity.ATSSequential.build_cost
#print axioms ATL.Complexity.ATSSequential.write_eq
#print axioms ATL.Complexity.ATSSequential.cost
#print axioms ATL.Complexity.ATSSequential.project
#print axioms ATL.Complexity.ATSSequential.reduce
#print axioms ATL.Complexity.ATSDialogue.replay_eq
#print axioms ATL.Complexity.ATSDialogue.causal
#print axioms ATL.Complexity.ATSDialogue.terminal
#print axioms ATL.Complexity.ATSDialogue.final
#print axioms ATL.Complexity.ATSDialogue.consistent
#print axioms ATL.Complexity.ATSDialogue.projection_iff
#print axioms ATL.Complexity.ATSDialogue.verified
#print axioms ATL.Complexity.ATSDialogue.transfer
#print axioms ATL.Complexity.ATSDecision.original_bit
#print axioms ATL.Complexity.ATSDecision.bit_eq
#print axioms ATL.Complexity.ATSDecision.agrees
#print axioms ATL.Complexity.ATSDecision.compatibility
#print axioms ATL.Complexity.ATSDecision.on_instances
#print axioms ATL.Complexity.ATSDecision.submitted
#print axioms ATL.Complexity.ATSDecision.accurate
#print axioms ATL.Complexity.ATSDecision.full
#print axioms ATL.Complexity.ATSDecision.validation
#print axioms ATL.Complexity.ATSDecision.count_valid
#print axioms ATL.Complexity.ATSDecision.count_invalid
#print axioms ATL.Complexity.ATSClauses.Binary.read_row
#print axioms ATL.Complexity.ATSClauses.Binary.packed_eq
#print axioms ATL.Complexity.ATSClauses.Binary.on_form
#print axioms ATL.Complexity.ATSClauses.Binary.canonical
#print axioms ATL.Complexity.ATSClauses.Binary.canonical_clock
#print axioms ATL.Complexity.ATSMachineTransfer.sequential_map
#print axioms ATL.Complexity.ATSMachineTransfer.sequential
#print axioms ATL.Complexity.ATSMachineTransfer.dialogue
#print axioms ATL.Complexity.ATSMachineTransfer.bounded_map
#print axioms ATL.Complexity.ATSMachineTransfer.bounded
#print axioms ATL.Complexity.ATSMachineTransfer.one_step
#print axioms ATL.Complexity.ATSOracleTape.one_bit
#print axioms ATL.Complexity.ATSOracleTape.bandwidth
#print axioms ATL.Complexity.ATSOracleTape.ordinary_run
#print axioms ATL.Complexity.ATSOracleTape.ordinary_observe
#print axioms ATL.Complexity.ATSOracleTape.consumes
#print axioms ATL.Complexity.ATSOracleTape.tail_run
#print axioms ATL.Complexity.ATSOracleTape.stop
#print axioms ATL.Complexity.ATSOracleTape.stopped
#print axioms ATL.Complexity.ATSOracleTape.reaches
#print axioms ATL.Complexity.ATSOracleTape.reached_run
#print axioms ATL.Complexity.ATSOracleTape.deliver
#print axioms ATL.Complexity.ATSOracleTape.decides
#print axioms ATL.Complexity.ATSOracleTape.reduction
#print axioms ATL.Complexity.ATSOracleTape.drops
#print axioms ATL.Complexity.ATSOracleTape.reserve
#print axioms ATL.Complexity.ATSOracleTape.bounded
#print axioms ATL.Complexity.ATSOracleTape.seek_balance
#print axioms ATL.Complexity.ATSOracleTape.balance
#print axioms ATL.Complexity.ATSOracleTape.query_length
#print axioms ATL.Complexity.ATSOracleTape.padded
#print axioms ATL.Complexity.ATSOracleTape.terminal_reply
#print axioms ATL.Complexity.ATSOracleTape.first_absent
#print axioms ATL.Complexity.ATSOracleTape.mask_ofFn
#print axioms ATL.Complexity.ATSOracleTape.decode_input
#print axioms ATL.Complexity.ATSOracleTape.verify_input
#print axioms ATL.Complexity.ATSOracleTape.checks
#print axioms ATL.Complexity.ATSOracleTape.reduction_via_replay
#print axioms ATL.Complexity.ATSStack.Listing.read_code
#print axioms ATL.Complexity.ATSStack.shift_col
#print axioms ATL.Complexity.ATSStack.tops_eq
#print axioms ATL.Complexity.ATSStack.Fits.edit
#print axioms ATL.Complexity.ATSStack.Fits.endCol
#print axioms ATL.Complexity.ATSStack.Program.initial_col
#print axioms ATL.Complexity.ATSStack.Program.initial_fits
#print axioms ATL.Complexity.ATSStack.Program.unpack_put
#print axioms ATL.Complexity.ATSStack.Program.compile_step
#print axioms ATL.Complexity.ATSStack.Program.compile_away
#print axioms ATL.Complexity.ATSStack.Program.initial_ready
#print axioms ATL.Complexity.ATSStack.Program.Ready.enter
#print axioms ATL.Complexity.ATSStack.Program.Pass.advance
#print axioms ATL.Complexity.ATSStack.Program.Ready.sweep
#print axioms ATL.Complexity.ATSStack.Program.Pass.turn
#print axioms ATL.Complexity.ATSStack.Program.Back.left
#print axioms ATL.Complexity.ATSStack.Program.Back.walk
#print axioms ATL.Complexity.ATSStack.Program.Back.finish
#print axioms ATL.Complexity.ATSStack.Program.Ready.advance
#print axioms ATL.Complexity.ATSStack.Program.Ready.observe
#print axioms ATL.Complexity.ATSStack.Program.elapsed_succ
#print axioms ATL.Complexity.ATSStack.Program.elapsed_mono
#print axioms ATL.Complexity.ATSStack.Program.boundary
#print axioms ATL.Complexity.ATSStack.Program.compile_observe
#print axioms ATL.Complexity.ATSStack.Program.compile_decides
#print axioms ATL.Complexity.ATSStack.Program.dtime
#print axioms ATL.Complexity.ATSStack.Program.elapsed_poly
#print axioms ATL.Complexity.ATSStack.Program.inP
#print axioms ATL.Complexity.ATSStack.Program.Ready.before_next
#print axioms ATL.Complexity.ATSStack.Program.reach
#print axioms ATL.Complexity.ATSStack.Program.ready_before
#print axioms ATL.Complexity.ATSStack.Program.compile_first
#print axioms ATL.Complexity.ATSStack.Program.compile_first_iff
#print axioms ATL.Complexity.ATSOracleTape.Raw.slice_eq
#print axioms ATL.Complexity.ATSOracleTape.Raw.read_eq
#print axioms ATL.Complexity.ATSOracleTape.Raw.slice_ok
#print axioms ATL.Complexity.ATSOracleTape.Raw.fits
#print axioms ATL.Complexity.ATSOracleTape.Raw.same
#print axioms ATL.Complexity.ATSOracleTape.Raw.Done.before
#print axioms ATL.Complexity.ATSOracleTape.Raw.Done.step
#print axioms ATL.Complexity.ATSOracleTape.Raw.reject
#print axioms ATL.Complexity.ATSOracleTape.Raw.slice_zero
#print axioms ATL.Complexity.ATSOracleTape.Raw.slice_empty
#print axioms ATL.Complexity.ATSOracleTape.Raw.slice_cons
#print axioms ATL.Complexity.ATSOracleTape.Raw.reverse_done
#print axioms ATL.Complexity.ATSOracleTape.Raw.answers_done
#print axioms ATL.Complexity.ATSOracleTape.Raw.mask_done
#print axioms ATL.Complexity.ATSOracleTape.Raw.masks_done
#print axioms ATL.Complexity.ATSOracleTape.Raw.push_path
#print axioms ATL.Complexity.ATSOracleTape.Raw.pull_path
#print axioms ATL.Complexity.ATSOracleTape.Raw.scale_step
#print axioms ATL.Complexity.ATSOracleTape.Raw.scale_path
#print axioms ATL.Complexity.ATSOracleTape.Raw.transfer_path
#print axioms ATL.Complexity.ATSOracleTape.Raw.scale_cost
#print axioms ATL.Complexity.ATSOracleTape.Raw.power_path
#print axioms ATL.Complexity.ATSOracleTape.Raw.power_done
#print axioms ATL.Complexity.ATSOracleTape.Raw.boot
#print axioms ATL.Complexity.ATSOracleTape.Raw.header_path
#print axioms ATL.Complexity.ATSOracleTape.Raw.header_none
#print axioms ATL.Complexity.ATSOracleTape.Raw.take_path
#print axioms ATL.Complexity.ATSOracleTape.Raw.take_none
#print axioms ATL.Complexity.ATSOracleTape.Raw.flip_path
#print axioms ATL.Complexity.ATSOracleTape.Raw.payload_done
#print axioms ATL.Complexity.ATSOracleTape.Raw.power_le
#print axioms ATL.Complexity.ATSOracleTape.Raw.decoded
#print axioms ATL.Complexity.ATSOracleTape.Raw.runs
#print axioms ATL.Complexity.ATSOracleTape.Raw.good
#print axioms ATL.Complexity.ATSReplaySAT.probe_value
#print axioms ATL.Complexity.ATSReplaySAT.probe_bound
#print axioms ATL.Complexity.ATSReplaySAT.sweep_cons
#print axioms ATL.Complexity.ATSReplaySAT.sweep_iff
#print axioms ATL.Complexity.ATSReplaySAT.sweep_bound
#print axioms ATL.Complexity.ATSReplaySAT.agreement
#print axioms ATL.Complexity.ATSReplaySAT.quadratic
#print axioms ATL.Complexity.ATSReplaySAT.single
#print axioms ATL.Complexity.ATSReplaySAT.before
#print axioms ATL.Complexity.ATSReplaySAT.now
#print axioms ATL.Complexity.ATSReplaySAT.token_length
#print axioms ATL.Complexity.ATSReplaySAT.dict_bound
#print axioms ATL.Complexity.ATSReplaySAT.load_lit
#print axioms ATL.Complexity.ATSReplaySAT.load_row
#print axioms ATL.Complexity.ATSReplaySAT.load_all
#print axioms ATL.Complexity.ATSReplaySAT.restore_book
#print axioms ATL.Complexity.ATSReplaySAT.restore_cert
#print axioms ATL.Complexity.ATSReplaySAT.drain
#print axioms ATL.Complexity.ATSReplaySAT.reset
#print axioms ATL.Complexity.ATSReplaySAT.compare_name
#print axioms ATL.Complexity.ATSReplaySAT.store_length
#print axioms ATL.Complexity.ATSReplaySAT.store_restore
#print axioms ATL.Complexity.ATSReplaySAT.miss
#print axioms ATL.Complexity.ATSReplaySAT.found
#print axioms ATL.Complexity.ATSReplaySAT.search
#print axioms ATL.Complexity.ATSReplaySAT.grab
#print axioms ATL.Complexity.ATSReplaySAT.one
#print axioms ATL.Complexity.ATSReplaySAT.clause
#print axioms ATL.Complexity.ATSReplaySAT.rows
#print axioms ATL.Complexity.ATSReplaySAT.entry_load
#print axioms ATL.Complexity.ATSReplaySAT.executes
#print axioms ATL.Complexity.ATSReplaySAT.runs
#print axioms ATL.Complexity.ATSReplaySAT.answer
#print axioms ATL.Complexity.ATSStack.Op.recode_act
#print axioms ATL.Complexity.ATSStack.Program.recode_initial
#print axioms ATL.Complexity.ATSStack.Program.recode_tick
#print axioms ATL.Complexity.ATSStack.Program.recode_runFrom
#print axioms ATL.Complexity.ATSStack.Program.recode_run
#print axioms ATL.Complexity.ATSOracleTape.Engine.clear
#print axioms ATL.Complexity.ATSOracleTape.Engine.send
#print axioms ATL.Complexity.ATSOracleTape.Engine.consume
#print axioms ATL.Complexity.ATSOracleTape.Engine.deliver
#print axioms ATL.Complexity.ATSStack.Program.deadline
#print axioms ATL.Complexity.ATSStack.Program.limited_run
#print axioms ATL.Complexity.ATSOracleTape.Pipeline.physical_bound
#print axioms ATL.Complexity.ATSOracleTape.quartic
#print axioms ATL.Complexity.ATSOracleTape.inP
#print axioms ATL.Complexity.ATSOracleTape.reduction_of_writer
#print axioms ATL.Complexity.ATSOracleTape.adaptive
#print axioms ATL.Complexity.ATSOracleTape.Engine.trace
#print axioms ATL.Complexity.ATSOracleTape.Engine.runs
#print axioms ATL.Complexity.ATSOracleTape.Frame.initial_models
#print axioms ATL.Complexity.ATSOracleTape.Frame.step
#print axioms ATL.Complexity.ATSOracleTape.Frame.ask
#print axioms ATL.Complexity.ATSOracleTape.Frame.finish
#print axioms ATL.Complexity.ATSOracleTape.Frame.move_back
#print axioms ATL.Complexity.ATSOracleTape.Frame.move_space
#print axioms ATL.Complexity.ATSStack.Program.join_first
#print axioms ATL.Complexity.ATSStack.Program.join_second
#print axioms ATL.Complexity.ATSStack.Program.join_path
#print axioms ATL.Complexity.ATSStack.Program.join_continue
#print axioms ATL.Complexity.ATSStack.Program.enter_before
#print axioms ATL.Complexity.ATSStack.Program.frozen
#print axioms ATL.Complexity.ATSStack.Program.stable
#print axioms ATL.Complexity.ATSStack.Program.same_answer
#print axioms ATL.Complexity.ATSStack.Program.limit_initial
#print axioms ATL.Complexity.ATSStack.Program.limit_step
#print axioms ATL.Complexity.ATSStack.Program.limit_next
#print axioms ATL.Complexity.ATSStack.Program.limit_reject
#print axioms ATL.Complexity.ATSOracleTape.Raw.linear
#print axioms ATL.Complexity.ATSOracleTape.Engine.load_leaf
#print axioms ATL.Complexity.ATSOracleTape.Engine.leaf_path
#print axioms ATL.Complexity.ATSOracleTape.Engine.join_runs
#print axioms ATL.Complexity.ATSOracleTape.verify_read
#print axioms ATL.Complexity.ATSOracleTape.Raw.Packet.fuel_le
#print axioms ATL.Complexity.ATSOracleTape.Engine.align
#print axioms ATL.Complexity.ATSOracleTape.Engine.charge_mono
#print axioms ATL.Complexity.ATSStack.Program.runFrom_initial
#print axioms ATL.Complexity.ATSStack.Program.runFrom_add
#print axioms ATL.Complexity.ATSStack.Program.runFrom_step
#print axioms ATL.Complexity.ATSStack.Program.Path.refl
#print axioms ATL.Complexity.ATSStack.Program.Path.step
#print axioms ATL.Complexity.ATSStack.Program.Path.trans
#print axioms ATL.Complexity.ATSStack.Program.Path.mono
#print axioms ATL.Complexity.ATSOracleTape.Frame.follow_cons
#print axioms ATL.Complexity.ATSOracleTape.Frame.follow_prefix
#print axioms ATL.Complexity.ATSOracleTape.Frame.prefix_eq
#print axioms ATL.Complexity.ATSOracleTape.Engine.peek
#print axioms ATL.Complexity.ATSOracleTape.Engine.boot
#print axioms ATL.Complexity.ATSOracleTape.Engine.ordinary
#print axioms ATL.Complexity.ATSOracleTape.Engine.halt
#print axioms ATL.Complexity.ATSOracleTape.Engine.timeout
#print axioms ATL.Complexity.ATSOracleTape.Cells.seed_covers
#print axioms ATL.Complexity.ATSOracleTape.Cells.shift_covers
#print axioms ATL.Complexity.ATSOracleTape.Cells.seed_width
#print axioms ATL.Complexity.ATSOracleTape.Cells.shift_width
#print axioms ATL.Complexity.ATSOracleTape.Pipeline.input
#print axioms ATL.Complexity.ATSOracleTape.Pipeline.total
#print axioms ATL.Complexity.ATSOracleTape.Pipeline.quadratic
#print axioms ATL.Complexity.ATSOracleTape.Pipeline.stack_decider
#print axioms ATL.Complexity.ATSOracleTape.Frame.drive_eq
#print axioms ATL.Complexity.ATSOracleTape.Frame.query_size
#print axioms ATL.Complexity.ATSStack.Program.join_initial
#print axioms ATL.Complexity.ATSStack.Program.join_left
#print axioms ATL.Complexity.ATSStack.Program.join_enter
#print axioms ATL.Complexity.ATSStack.Program.join_right
#print axioms ATL.Complexity.ATSStack.Writer.At.status
#print axioms ATL.Complexity.ATSStack.Writer.At.advance
#print axioms ATL.Complexity.ATSStack.Writer.At.same
#print axioms ATL.Complexity.ATSStack.Writer.seed_next
#print axioms ATL.Complexity.ATSStack.Writer.seed_full
#print axioms ATL.Complexity.ATSStack.Writer.load
#print axioms ATL.Complexity.ATSStack.Writer.rewind
#print axioms ATL.Complexity.ATSStack.Writer.seeded
#print axioms ATL.Complexity.ATSStack.Writer.move
#print axioms ATL.Complexity.ATSStack.Writer.store
#print axioms ATL.Complexity.ATSStack.Writer.Sim.step
#print axioms ATL.Complexity.ATSStack.Writer.Sim.begin_send
#print axioms ATL.Complexity.ATSStack.Writer.simulate
#print axioms ATL.Complexity.ATSStack.Writer.sending
#print axioms ATL.Complexity.ATSStack.Writer.At.sent
#print axioms ATL.Complexity.ATSStack.Writer.At.print
#print axioms ATL.Complexity.ATSStack.Writer.first
#print axioms ATL.Complexity.ATSStack.Safe.nonneg
#print axioms ATL.Complexity.ATSStack.Program.maintain
#print axioms ATL.Complexity.ATSStack.Program.safe
#print axioms ATL.Complexity.ATSStack.Program.nonnegative
#print axioms ATL.Complexity.ATSStack.Program.Ready.segment
#print axioms ATL.Complexity.ATSStack.Program.exact_print
#print axioms ATL.Complexity.ATSStack.Program.print_length
#print axioms ATL.Complexity.ATSStack.Program.printWithin
#print axioms ATL.Complexity.ATSStack.Program.printClock_poly
#print axioms ATL.Complexity.ATSStack.Program.timed
#print axioms ATL.Complexity.ATSStack.Printable.timed
#print axioms ATL.Complexity.ATSStack.sequentialWriter
#print axioms ATL.Complexity.ATSStack.boundedWriter
#print axioms ATL.Complexity.ATSStack.Program.together_initial
#print axioms ATL.Complexity.ATSStack.Program.together_tick
#print axioms ATL.Complexity.ATSStack.Program.together_run
#print axioms ATL.Complexity.ATSStack.Program.past_stop
#print axioms ATL.Complexity.ATSOracleTape.Setup.core_step
#print axioms ATL.Complexity.ATSOracleTape.Setup.mask_exit
#print axioms ATL.Complexity.ATSOracleTape.Setup.frozen_exit
#print axioms ATL.Complexity.ATSOracleTape.Setup.lift_run
#print axioms ATL.Complexity.ATSOracleTape.Setup.marks
#print axioms ATL.Complexity.ATSOracleTape.Setup.zero_start
#print axioms ATL.Complexity.ATSOracleTape.Setup.positive_start
#print axioms ATL.Complexity.ATSOracleTape.Setup.single
#print axioms ATL.Complexity.ATSOracleTape.Setup.enough
#print axioms ATL.Complexity.ATSOracleTape.Setup.ready
#print axioms ATL.Complexity.ATSOracleTape.Setup.prepared
#print axioms ATL.Complexity.ATSOracleTape.Setup.entry_eq
#print axioms ATL.Complexity.ATSOracleTape.Setup.feed_path
#print axioms ATL.Complexity.ATSOracleTape.Setup.feed_bound
#print axioms ATL.Complexity.ATSOracleTape.Setup.finish_prints
#print axioms ATL.Complexity.ATSOracleTape.Setup.Suffix.printable
#print axioms ATL.Complexity.ATSOracleTape.Setup.Suffix.timed
#print axioms ATL.Complexity.ATSOracleTape.Setup.dimension
#print axioms ATL.Complexity.ATSOracleTape.Setup.unary
#print axioms ATL.Complexity.ATSOracleTape.Setup.sequential_bytes
#print axioms ATL.Complexity.ATSOracleTape.Setup.bounded_bytes
#print axioms ATL.Complexity.ATSOracleTape.Setup.sequential_writer
#print axioms ATL.Complexity.ATSOracleTape.Setup.bounded_writer
#print axioms ATL.Complexity.ATSPairSAT.split_pair
#print axioms ATL.Complexity.ATSPairSAT.split_iff
#print axioms ATL.Complexity.ATSPairSAT.same
#print axioms ATL.Complexity.ATSPairSAT.start
#print axioms ATL.Complexity.ATSPairSAT.header
#print axioms ATL.Complexity.ATSPairSAT.no_header
#print axioms ATL.Complexity.ATSPairSAT.take
#print axioms ATL.Complexity.ATSPairSAT.no_payload
#print axioms ATL.Complexity.ATSPairSAT.flip
#print axioms ATL.Complexity.ATSPairSAT.on_pair
#print axioms ATL.Complexity.ATSPairSAT.on_failure
#print axioms ATL.Complexity.ATSPairSAT.check_pair
#print axioms ATL.Complexity.ATSPairSAT.loaded
#print axioms ATL.Complexity.ATSPairSAT.checks_pair
#print axioms ATL.Complexity.ATSPairSAT.rejects_failure
#print axioms ATL.Complexity.ATSPairSAT.pair_cost
#print axioms ATL.Complexity.ATSPairSAT.stack_decides
#print axioms ATL.Complexity.ATSPairSAT.quartic
#print axioms ATL.Complexity.ATSPairSAT.machine
#print axioms ATL.Complexity.ATSPairSAT.polynomial
#print axioms ATL.Complexity.ATSPairSAT.sound
#print axioms ATL.Complexity.ATSPairSAT.witness
#print axioms ATL.Complexity.ATSPairSAT.projected
#print axioms ATL.Complexity.ATSPairSAT.exact_width
#print axioms ATL.Complexity.ATSPairSAT.verifiable
#print axioms ATL.Complexity.ATSPairSAT.oracle
#print axioms ATL.Complexity.ATSPairSAT.concrete
#print axioms ATL.Complexity.ATSPairSAT.reduces
#print axioms ATL.Complexity.ATSOracleTape.Witness.sound
#print axioms ATL.Complexity.ATSOracleTape.Witness.complete
#print axioms ATL.Complexity.ATSOracleTape.Witness.same
#print axioms ATL.Complexity.ATSOracleTape.Witness.load
#print axioms ATL.Complexity.ATSOracleTape.Witness.loaded
#print axioms ATL.Complexity.ATSOracleTape.Witness.core_step
#print axioms ATL.Complexity.ATSOracleTape.Witness.core_exit
#print axioms ATL.Complexity.ATSOracleTape.Witness.core_run
#print axioms ATL.Complexity.ATSOracleTape.Witness.power
#print axioms ATL.Complexity.ATSOracleTape.Witness.take_path
#print axioms ATL.Complexity.ATSOracleTape.Witness.flip
#print axioms ATL.Complexity.ATSOracleTape.Witness.prepend
#print axioms ATL.Complexity.ATSOracleTape.Witness.mark
#print axioms ATL.Complexity.ATSOracleTape.Witness.pack
#print axioms ATL.Complexity.ATSOracleTape.Witness.Bad.step
#print axioms ATL.Complexity.ATSOracleTape.Witness.missing
#print axioms ATL.Complexity.ATSOracleTape.Witness.over
#print axioms ATL.Complexity.ATSOracleTape.Witness.within
#print axioms ATL.Complexity.ATSOracleTape.Witness.short
#print axioms ATL.Complexity.ATSOracleTape.Witness.suffix
#print axioms ATL.Complexity.ATSOracleTape.Witness.cost
#print axioms ATL.Complexity.ATSOracleTape.Witness.runs
#print axioms ATL.Complexity.ATSStack.Oracle.ask_unchanged
#print axioms ATL.Complexity.ATSStack.Oracle.unpack
#print axioms ATL.Complexity.ATSStack.Oracle.adapt_internal
#print axioms ATL.Complexity.ATSStack.Oracle.fixed_step
#print axioms ATL.Complexity.ATSStack.Oracle.internal_step
#print axioms ATL.Complexity.ATSStack.Oracle.armed_step
#print axioms ATL.Complexity.ATSStack.Oracle.flush
#print axioms ATL.Complexity.ATSStack.Oracle.returning
#print axioms ATL.Complexity.ATSStack.Oracle.interior
#print axioms ATL.Complexity.ATSStack.Oracle.sweep_prefix
#print axioms ATL.Complexity.ATSStack.Oracle.sweep
#print axioms ATL.Complexity.ATSStack.Oracle.dispatched
#print axioms ATL.Complexity.ATSStack.Oracle.observe_ready
#print axioms ATL.Complexity.ATSStack.Oracle.slot_next
#print axioms ATL.Complexity.ATSStack.Oracle.slot_mono
#print axioms ATL.Complexity.ATSStack.Oracle.layout
#print axioms ATL.Complexity.ATSStack.Oracle.schedule
#print axioms ATL.Complexity.ATSStack.Oracle.cases_time
#print axioms ATL.Complexity.ATSStack.Oracle.frozen
#print axioms ATL.Complexity.ATSStack.Oracle.stable
#print axioms ATL.Complexity.ATSStack.Oracle.stopped
#print axioms ATL.Complexity.ATSStack.Oracle.snapshot
#print axioms ATL.Complexity.ATSStack.Oracle.slot_poly
#print axioms ATL.Complexity.ATSStack.Oracle.physical_decision
#print axioms ATL.Complexity.ATSStack.Oracle.polynomial
#print axioms ATL.Complexity.ATSStack.Oracle.locate
#print axioms ATL.Complexity.ATSStack.Oracle.exact_query
#print axioms ATL.Complexity.ATSStack.Oracle.internal_live
#print axioms ATL.Complexity.ATSStack.Oracle.before_boundary
#print axioms ATL.Complexity.ATSStack.Oracle.first_halt
#print axioms ATL.Complexity.ATSStack.Oracle.first_iff
#print axioms ATL.Complexity.ATSOracleRounds.exists_replies
#print axioms ATL.Complexity.ATSOracleRounds.Exact.consistent
#print axioms ATL.Complexity.ATSStack.Oracle.runFrom_initial
#print axioms ATL.Complexity.ATSStack.Oracle.runFrom_add
#print axioms ATL.Complexity.ATSStack.Oracle.Path.refl
#print axioms ATL.Complexity.ATSStack.Oracle.Path.step
#print axioms ATL.Complexity.ATSStack.Oracle.Path.trans
#print axioms ATL.Complexity.ATSStack.Oracle.Path.mono
#print axioms ATL.Complexity.ATSStack.Oracle.join_initial
#print axioms ATL.Complexity.ATSStack.Oracle.join_left
#print axioms ATL.Complexity.ATSStack.Oracle.join_enter
#print axioms ATL.Complexity.ATSStack.Oracle.join_right
#print axioms ATL.Complexity.ATSStack.Oracle.join_first
#print axioms ATL.Complexity.ATSStack.Oracle.join_second
#print axioms ATL.Complexity.ATSStack.Oracle.join_path
#print axioms ATL.Complexity.ATSOracleRounds.header
#print axioms ATL.Complexity.ATSOracleRounds.past_length
#print axioms ATL.Complexity.ATSOracleRounds.past_succ
#print axioms ATL.Complexity.ATSOracleRounds.presence
#print axioms ATL.Complexity.ATSOracleRounds.earlier_bits
#print axioms ATL.Complexity.ATSOracleRounds.packet_eq
#print axioms ATL.Complexity.ATSOracleRounds.single
#print axioms ATL.Complexity.ATSOracleRounds.leave
#print axioms ATL.Complexity.ATSOracleRounds.visit
#print axioms ATL.Complexity.ATSOracleRounds.copies
#print axioms ATL.Complexity.ATSOracleRounds.skips
#print axioms ATL.Complexity.ATSOracleRounds.prefix_path
#print axioms ATL.Complexity.ATSOracleRounds.masks_path
#print axioms ATL.Complexity.ATSOracleRounds.query_path
#print axioms ATL.Complexity.ATSOracleRounds.submit
#print axioms ATL.Complexity.ATSOracleRounds.commit
#print axioms ATL.Complexity.ATSOracleRounds.test
#print axioms ATL.Complexity.ATSOracleRounds.reply_path
#print axioms ATL.Complexity.ATSOracleRounds.round_path
#print axioms ATL.Complexity.ATSOracleRounds.round
#print axioms ATL.Complexity.ATSOracleRounds.prior
#print axioms ATL.Complexity.ATSOracleRounds.final_path
#print axioms ATL.Complexity.ATSOracleRounds.decides_rounds
#print axioms ATL.Complexity.ATSOracleRounds.entry
#print axioms ATL.Complexity.ATSOracleRounds.bound_power
#print axioms ATL.Complexity.ATSOracleRounds.stack
#print axioms ATL.Complexity.ATSOracleRounds.controller_decides
#print axioms ATL.Complexity.ATSOracleRounds.physical
#print axioms ATL.Complexity.ATSRoundWitness.valid_header
#print axioms ATL.Complexity.ATSRoundWitness.valid_bound
#print axioms ATL.Complexity.ATSRoundWitness.language_pair
#print axioms ATL.Complexity.ATSRoundWitness.oracle_iff
#print axioms ATL.Complexity.ATSRoundWitness.projection
#print axioms ATL.Complexity.ATSRoundWitness.exact_query
#print axioms ATL.Complexity.ATSRoundWitness.same
#print axioms ATL.Complexity.ATSRoundWitness.Bad.step
#print axioms ATL.Complexity.ATSRoundWitness.enter
#print axioms ATL.Complexity.ATSRoundWitness.header_path
#print axioms ATL.Complexity.ATSRoundWitness.missing
#print axioms ATL.Complexity.ATSRoundWitness.short
#print axioms ATL.Complexity.ATSRoundWitness.skip_path
#print axioms ATL.Complexity.ATSRoundWitness.core_step
#print axioms ATL.Complexity.ATSRoundWitness.core_exit
#print axioms ATL.Complexity.ATSRoundWitness.core_run
#print axioms ATL.Complexity.ATSRoundWitness.power
#print axioms ATL.Complexity.ATSRoundWitness.mismatch
#print axioms ATL.Complexity.ATSRoundWitness.equal
#print axioms ATL.Complexity.ATSRoundWitness.flip
#print axioms ATL.Complexity.ATSRoundWitness.restore
#print axioms ATL.Complexity.ATSRoundWitness.append
#print axioms ATL.Complexity.ATSRoundWitness.runs
#print axioms ATL.Complexity.ATSRoundWitness.feed
#print axioms ATL.Complexity.ATSRoundWitness.verify
#print axioms ATL.Complexity.ATSRoundWitness.aligned
#print axioms ATL.Complexity.ATSRoundWitness.length_cost
#print axioms ATL.Complexity.ATSRoundWitness.decides
#print axioms ATL.Complexity.ATSRoundWitness.polynomial
#print axioms ATL.Complexity.ATSRoundWitness.verifiable
#print axioms ATL.Complexity.ATSRoundWitness.uniform
#print axioms ATL.Complexity.ATSPrintIndex.Route.path
#print axioms ATL.Complexity.ATSPrintIndex.Route.mono
#print axioms ATL.Complexity.ATSPrintIndex.Route.trans
#print axioms ATL.Complexity.ATSPrintIndex.single
#print axioms ATL.Complexity.ATSPrintIndex.read
#print axioms ATL.Complexity.ATSPrintIndex.copy
#print axioms ATL.Complexity.ATSPrintIndex.setup
#print axioms ATL.Complexity.ATSPrintIndex.low_two
#print axioms ATL.Complexity.ATSPrintIndex.decompose
#print axioms ATL.Complexity.ATSPrintIndex.half_limit
#print axioms ATL.Complexity.ATSPrintIndex.half_value
#print axioms ATL.Complexity.ATSPrintIndex.divide
#print axioms ATL.Complexity.ATSPrintIndex.digits
#print axioms ATL.Complexity.ATSPrintIndex.write
#print axioms ATL.Complexity.ATSPrintIndex.path
#print axioms ATL.Complexity.ATSPrintIndex.first_halt
#print axioms ATL.Complexity.ATSPrintIndex.reject
#print axioms ATL.Complexity.ATSPrintIndex.legal
#print axioms ATL.Complexity.ATSPrintIndex.Frame.frame_length
#print axioms ATL.Complexity.ATSPrintIndex.Frame.ext
#print axioms ATL.Complexity.ATSPrintIndex.Frame.lift_step
#print axioms ATL.Complexity.ATSPrintIndex.Frame.lift_path
#print axioms ATL.Complexity.ATSPrintIndex.Frame.load_up
#print axioms ATL.Complexity.ATSPrintIndex.Frame.edit_src
#print axioms ATL.Complexity.ATSPrintIndex.Frame.edit_dst
#print axioms ATL.Complexity.ATSPrintIndex.Frame.flip
#print axioms ATL.Complexity.ATSPrintIndex.Frame.pull
#print axioms ATL.Complexity.ATSPrintIndex.Frame.returned
#print axioms ATL.Complexity.ATSPrintIndex.Frame.clear
#print axioms ATL.Complexity.ATSPrintIndex.Frame.header
#print axioms ATL.Complexity.ATSPrintIndex.Frame.finish_header
#print axioms ATL.Complexity.ATSPrintIndex.Frame.pending
#print axioms ATL.Complexity.ATSPrintIndex.Frame.one
#print axioms ATL.Complexity.ATSPrintIndex.Frame.batch
#print axioms ATL.Complexity.ATSPrintIndex.Frame.stream_bound
#print axioms ATL.Complexity.ATSPrintIndex.Frame.list
#print axioms ATL.Complexity.ATSPrintIndex.Frame.Writes.mono
#print axioms ATL.Complexity.ATSPrintIndex.Frame.Writes.first
#print axioms ATL.Complexity.ATSPrintIndex.load_ready
#print axioms ATL.Complexity.ATSPrintIndex.address
#print axioms ATL.Complexity.ATSPrintIndex.number_length
#print axioms ATL.Complexity.ATSPrintIndex.proposal
#print axioms ATL.Complexity.ATSPrintIndex.proposal_width
#print axioms ATL.Complexity.ATSPrintIndex.menu
#print axioms ATL.Complexity.ATSPrintIndex.menu_width
#print axioms ATL.Complexity.ATSPrintIndex.Clauses.destination
#print axioms ATL.Complexity.ATSPrintIndex.Clauses.proposal_out
#print axioms ATL.Complexity.ATSPrintIndex.Clauses.entry_out
#print axioms ATL.Complexity.ATSPrintIndex.Sequential.destination
#print axioms ATL.Complexity.ATSPrintIndex.Sequential.proposal_out
#print axioms ATL.Complexity.ATSPrintIndex.Sequential.entry_out
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.load_leaf
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.leaf_path
#print axioms ATL.Complexity.InDelta2P.of_sat
#print axioms ATL.Complexity.InDelta2P.sequential
#print axioms ATL.Complexity.InDelta2P.indexed
#print axioms ATL.Complexity.InDelta2P.reduces
#print axioms ATL.Complexity.InDelta2P.legal_map
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.power
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.room
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.total
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.stack_decider
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.polynomial
#print axioms ATL.Complexity.ATSSequential.Verifiable.delta
#print axioms ATL.Complexity.InDelta2P.iff_sequential
#print axioms ATL.Complexity.ATSSequential.projection_inDelta2P
#print axioms ATL.Complexity.InDelta2P.uniform
#print axioms ATL.Complexity.ATSOracleTape.flip_tick
#print axioms ATL.Complexity.ATSOracleTape.flip_run
#print axioms ATL.Complexity.ATSOracleTape.flip_observe
#print axioms ATL.Complexity.ATSOracleTape.flip_decides
#print axioms ATL.Complexity.InDelta2P.complement_closed
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.sufficient
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.verify_input
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.checks
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.load
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.leaf_cost
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.inspect
#print axioms ATL.Complexity.InDelta2P.echo_prefix
#print axioms ATL.Complexity.InDelta2P.echo_submits
#print axioms ATL.Complexity.InDelta2P.echo_decides
#print axioms ATL.Complexity.InDelta2P.of_oracle
#print axioms ATL.Complexity.InDelta2P.of_inNP
#print axioms ATL.Complexity.InDelta2P.of_inP
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.parse_length
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.pair_size
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.accept_iff
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.checked
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.input
#print axioms ATL.Complexity.ATSOracleTape.Adaptive.runs
#print axioms ATL.Complexity.ATSStack.Ordinary.top
#print axioms ATL.Complexity.ATSStack.Ordinary.first
#print axioms ATL.Complexity.ATSStack.Ordinary.act
#print axioms ATL.Complexity.ATSStack.Ordinary.run
#print axioms ATL.Complexity.ATSStack.Ordinary.observe
#print axioms ATL.Complexity.ATSStack.Ordinary.read
#print axioms ATL.Complexity.ATSStack.Ordinary.raw
#print axioms ATL.Complexity.ATSPrintIndex.Prefix.input_length
#print axioms ATL.Complexity.ATSPrintIndex.Prefix.ext
#print axioms ATL.Complexity.ATSPrintIndex.Prefix.lift_step
#print axioms ATL.Complexity.ATSPrintIndex.Prefix.lift_path
#print axioms ATL.Complexity.ATSPrintIndex.Prefix.load_layer
#print axioms ATL.Complexity.ATSPrintIndex.Prefix.edit_both
#print axioms ATL.Complexity.ATSPrintIndex.Prefix.read
#print axioms ATL.Complexity.ATSPrintIndex.Prefix.returned
#print axioms ATL.Complexity.ATSPrintIndex.Prefix.strip
#print axioms ATL.Complexity.ATSPrintIndex.Prefix.restore
#print axioms ATL.Complexity.ATSPrintIndex.Prefix.replace
#print axioms ATL.Complexity.ATSPrintIndex.menu_bound
#print axioms ATL.Complexity.ATSPrintIndex.row_bound
#print axioms ATL.Complexity.ATSPrintIndex.row
#print axioms ATL.Complexity.ATSPrintIndex.table_bound
#print axioms ATL.Complexity.ATSPrintIndex.table
#print axioms ATL.Complexity.ATSPrintIndex.Clauses.fits
#print axioms ATL.Complexity.ATSPrintIndex.Clauses.row_out
#print axioms ATL.Complexity.ATSPrintIndex.Clauses.table_out
#print axioms ATL.Complexity.ATSPrintIndex.Sequential.fits
#print axioms ATL.Complexity.ATSPrintIndex.Sequential.row_out
#print axioms ATL.Complexity.ATSPrintIndex.Sequential.table_out
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.finite
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.cell_load
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.one
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.part
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.fragment
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.fill
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.reload
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.masked
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.layer_eq
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.clause_eq
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.clause
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.restore
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.emit_layer
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.layers
#print axioms ATL.Complexity.ATSPrintIndex.Syntax.sequential
#print axioms ATL.Complexity.ATSPrintIndex.Join.set_load
#print axioms ATL.Complexity.ATSPrintIndex.Join.of_writes
#print axioms ATL.Complexity.ATSPrintIndex.Join.connect
#print axioms ATL.Complexity.ATSPrintIndex.Join.left_step
#print axioms ATL.Complexity.ATSPrintIndex.Join.right_step
#print axioms ATL.Complexity.ATSPrintIndex.Join.banks_left
#print axioms ATL.Complexity.ATSPrintIndex.Join.banks_right
#print axioms ATL.Complexity.ATSPrintIndex.Join.left_path
#print axioms ATL.Complexity.ATSPrintIndex.Join.right_path
#print axioms ATL.Complexity.ATSPrintIndex.Join.Push.trans
#print axioms ATL.Complexity.ATSPrintIndex.Join.Push.mono
#print axioms ATL.Complexity.ATSPrintIndex.Header.single
#print axioms ATL.Complexity.ATSPrintIndex.Header.send
#print axioms ATL.Complexity.ATSPrintIndex.Header.back
#print axioms ATL.Complexity.ATSPrintIndex.Header.cell
#print axioms ATL.Complexity.ATSPrintIndex.Header.write
#print axioms ATL.Complexity.ATSPrintIndex.Final.assemble
#print axioms ATL.Complexity.ATSPrintIndex.Final.clause
#print axioms ATL.Complexity.ATSPrintIndex.Final.sequential
#print axioms ATL.Complexity.ATSPrintDimensions.of_total
#print axioms ATL.Complexity.ATSPrintDimensions.absorb
#print axioms ATL.Complexity.ATSPrintDimensions.common
#print axioms ATL.Complexity.ATSPrintDimensions.step_bound
#print axioms ATL.Complexity.ATSPrintDimensions.one_bound
#print axioms ATL.Complexity.ATSPrintDimensions.sequential_bytes
#print axioms ATL.Complexity.ATSPrintDimensions.bounded_bytes
#print axioms ATL.Complexity.ATSPrintDimensions.sequential
#print axioms ATL.Complexity.ATSPrintDimensions.bounded
#print axioms ATL.Complexity.ATSPrintDimensions.times
#print axioms ATL.Complexity.ATSPrintDimensions.menu
#print axioms ATL.Complexity.ATSPrintDimensions.row
#print axioms ATL.Complexity.ATSPrintDimensions.table
#print axioms ATL.Complexity.ATSPrintDimensions.total
#print axioms ATL.Complexity.ATSPrintDimensions.promote
#print axioms ATL.Complexity.ATSPrintDimensions.Fits.cost_seq
#print axioms ATL.Complexity.ATSPrintDimensions.Fits.cost_bnd
#print axioms ATL.Complexity.ATSPrintDimensions.Fits.table_seq
#print axioms ATL.Complexity.ATSPrintDimensions.Fits.table_bnd
#print axioms ATL.Complexity.ATSPrintDimensions.sequential_table
#print axioms ATL.Complexity.ATSPrintDimensions.bounded_table
#print axioms ATL.Complexity.ATSPrintIndex.Final.expand
#print axioms ATL.Complexity.ATSPrintIndex.Flat.raise_append
#print axioms ATL.Complexity.ATSPrintIndex.Flat.raise_nil
#print axioms ATL.Complexity.ATSPrintIndex.Flat.raise_stream
#print axioms ATL.Complexity.ATSPrintIndex.Flat.dense
#print axioms ATL.Complexity.ATSPrintIndex.Flat.raise_labels
#print axioms ATL.Complexity.ATSPrintIndex.Flat.addresses
#print axioms ATL.Complexity.ATSPrintIndex.Flat.actions
#print axioms ATL.Complexity.ATSPrintIndex.Flat.agents
#print axioms ATL.Complexity.ATSPrintIndex.Flat.streaming
#print axioms ATL.Complexity.ATSPrintIndex.Flat.compact
#print axioms ATL.Complexity.ATSPrintIndex.Flat.address_length
#print axioms ATL.Complexity.ATSPrintIndex.Flat.action_length
#print axioms ATL.Complexity.ATSPrintIndex.Flat.player_length
#print axioms ATL.Complexity.ATSPrintIndex.Flat.label_length
#print axioms ATL.Complexity.ATSPrintIndex.Flat.row_length
#print axioms ATL.Complexity.ATSPrintIndex.Flat.table_length
#print axioms ATL.Complexity.ATSPrintIndex.Flat.push_eq
#print axioms ATL.Complexity.ATSPrintIndex.Flat.forward
#print axioms ATL.Complexity.ATSPrintIndex.Flat.visit_cons
#print axioms ATL.Complexity.ATSPrintIndex.Flat.enumerate
#print axioms ATL.Complexity.ATSPrintIndex.Flat.select
#print axioms ATL.Complexity.ATSPrintIndex.Flat.ClauseScan.members_eq
#print axioms ATL.Complexity.ATSPrintIndex.Flat.ClauseScan.line_eq
#print axioms ATL.Complexity.ATSPrintIndex.Flat.ClauseScan.exact_stream
#print axioms ATL.Complexity.ATSPrintIndex.Flat.SequentialScan.members_eq
#print axioms ATL.Complexity.ATSPrintIndex.Flat.SequentialScan.line_eq
#print axioms ATL.Complexity.ATSPrintIndex.Flat.SequentialScan.exact_stream
#print axioms ATL.Complexity.ATSPrintSizes.eight
#print axioms ATL.Complexity.ATSPrintSizes.forward
#print axioms ATL.Complexity.ATSPrintSizes.restore
#print axioms ATL.Complexity.ATSPrintSizes.sweep
#print axioms ATL.Complexity.ATSPrintSizes.outer
#print axioms ATL.Complexity.ATSPrintSizes.sequential
#print axioms ATL.Complexity.ATSPrintSizes.bounded
#print axioms ATL.Complexity.ATSPrintSizes.budget
#print axioms ATL.Complexity.ATSPrintSizes.runs
#print axioms ATL.Complexity.ATSPrintRoot.first_tick
#print axioms ATL.Complexity.ATSPrintRoot.rest_tick
#print axioms ATL.Complexity.ATSPrintRoot.swap_tick
#print axioms ATL.Complexity.ATSPrintRoot.rest_path
#print axioms ATL.Complexity.ATSPrintRoot.group
#print axioms ATL.Complexity.ATSPrintRoot.groups
#print axioms ATL.Complexity.ATSPrintRoot.finish
#print axioms ATL.Complexity.ATSPrintRoot.path
#print axioms ATL.Complexity.ATSPrintRoot.enter
#print axioms ATL.Complexity.ATSPrintWidth.single
#print axioms ATL.Complexity.ATSPrintWidth.flip
#print axioms ATL.Complexity.ATSPrintWidth.strip
#print axioms ATL.Complexity.ATSPrintWidth.back
#print axioms ATL.Complexity.ATSPrintWidth.skip
#print axioms ATL.Complexity.ATSPrintWidth.count
#print axioms ATL.Complexity.ATSPrintWidth.extract
#print axioms ATL.Complexity.ATSPrintWidth.row
#print axioms ATL.Complexity.ATSPrintWidth.path
#print axioms ATL.Complexity.ATSPrintRows.single
#print axioms ATL.Complexity.ATSPrintRows.flip
#print axioms ATL.Complexity.ATSPrintRows.copy
#print axioms ATL.Complexity.ATSPrintRows.letters
#print axioms ATL.Complexity.ATSPrintRows.frame_cons
#print axioms ATL.Complexity.ATSPrintRows.frames_length
#print axioms ATL.Complexity.ATSPrintRows.later
#print axioms ATL.Complexity.ATSPrintRows.scan
#print axioms ATL.Complexity.ATSPrintRows.decode
#print axioms ATL.Complexity.ATSPrintRows.expansion
#print axioms ATL.Complexity.ATSPrintRows.row_mem
#print axioms ATL.Complexity.ATSPrintRows.row_le
#print axioms ATL.Complexity.ATSPrintRows.path
#print axioms ATL.Complexity.ATSRetained.counters
#print axioms ATL.Complexity.ATSRetained.assembleSeq
#print axioms ATL.Complexity.ATSRetained.assembleOne
#print axioms ATL.Complexity.ATSRetained.Generates.suffix
#print axioms ATL.Complexity.ATSRetained.Generates.route
#print axioms ATL.Complexity.ATSRetained.Generates.bind
#print axioms ATL.Complexity.ATSRetained.setup
#print axioms ATL.Complexity.ATSRetained.seqExpand
#print axioms ATL.Complexity.ATSRetained.oneExpand
#print axioms ATL.Complexity.ATSRetained.seqSuffix
#print axioms ATL.Complexity.ATSRetained.oneSuffix
#print axioms ATL.Complexity.ATSRetained.meterPath
#print axioms ATL.Complexity.ATSRetained.meterCost
#print axioms ATL.Complexity.ATSRetained.seqPrint
#print axioms ATL.Complexity.ATSRetained.onePrint
#print axioms ATL.Complexity.ATSRetained.stopped
#print axioms ATL.Complexity.ATSRetained.pairRun
#print axioms ATL.Complexity.ATSRetained.Generates.pair
#print axioms ATL.Complexity.ATSRetained.withRounds
#print axioms ATL.Complexity.ATSRetained.arguments
#print axioms ATL.Complexity.ATSRetained.charges
#print axioms ATL.Complexity.ATSRetained.root
#print axioms ATL.Complexity.ATSRetained.seqMeter
#print axioms ATL.Complexity.ATSRetained.oneMeter
#print axioms ATL.Complexity.ATSRetained.seqSingle
#print axioms ATL.Complexity.ATSRetained.oneSingle
#print axioms ATL.Complexity.ATSRetained.literal
#print axioms ATL.Complexity.ATSRetained.measuredRoot
#print axioms ATL.Complexity.ATSRetained.measuredSeq
#print axioms ATL.Complexity.ATSRetained.measuredOne
#print axioms ATL.Complexity.ATSRetained.seqStream_eq
#print axioms ATL.Complexity.ATSRetained.oneStream_eq
#print axioms ATL.Complexity.ATSRetained.seqStream_length
#print axioms ATL.Complexity.ATSRetained.oneStream_length
#print axioms ATL.Complexity.ATSRetained.SequentialStream.writer
#print axioms ATL.Complexity.ATSRetained.BoundedStream.writer
#print axioms ATL.Complexity.ATSRetained.SequentialStream.legal
#print axioms ATL.Complexity.ATSRetained.BoundedStream.legal
#print axioms ATL.Complexity.ATSRetained.sequentialSuffix
#print axioms ATL.Complexity.ATSRetained.boundedSuffix
#print axioms ATL.Complexity.ATSRetained.SequentialRows.writer
#print axioms ATL.Complexity.ATSRetained.BoundedRows.writer
#print axioms ATL.Complexity.ATSRetained.SequentialRows.legal
#print axioms ATL.Complexity.ATSRetained.BoundedRows.legal
#print axioms ATL.Complexity.ATSFlagScan.pack_cons
#print axioms ATL.Complexity.ATSFlagScan.visit_map
#print axioms ATL.Complexity.ATSFlagScan.One.same_iff
#print axioms ATL.Complexity.ATSFlagScan.One.one
#print axioms ATL.Complexity.ATSFlagScan.One.selected
#print axioms ATL.Complexity.ATSFlagScan.One.choices_eq
#print axioms ATL.Complexity.ATSFlagScan.One.moves_eq
#print axioms ATL.Complexity.ATSFlagScan.One.line_eq
#print axioms ATL.Complexity.ATSFlagScan.clause_eq
#print axioms ATL.Complexity.ATSFlagScan.Seq.moves_eq
#print axioms ATL.Complexity.ATSFlagScan.Seq.line_eq
#print axioms ATL.Complexity.ATSFlagScan.sequential_eq
#print axioms ATL.Complexity.ATSFlagScan.packed
#print axioms ATL.Complexity.ATSFlagScan.flags_length
#print axioms ATL.Complexity.ATSFlagScan.menu_length
#print axioms ATL.Complexity.ATSFlagScan.row_length
#print axioms ATL.Complexity.ATSFlagScan.One.moves_length
#print axioms ATL.Complexity.ATSFlagScan.One.line_length
#print axioms ATL.Complexity.ATSFlagScan.clause_length
#print axioms ATL.Complexity.ATSFlagScan.Seq.moves_length
#print axioms ATL.Complexity.ATSFlagScan.Seq.line_length
#print axioms ATL.Complexity.ATSFlagScan.sequential_length
#print axioms ATL.Complexity.ATSFlagScan.pack_prefix
#print axioms ATL.Complexity.ATSFlagScan.flags_prefix
#print axioms ATL.Complexity.ATSFlagScan.menu_prefix
#print axioms ATL.Complexity.ATSFlagScan.row_prefix
#print axioms ATL.Complexity.ATSFlagScan.bits_prefix
#print axioms ATL.Complexity.ATSFlagScan.bits_injective
#print axioms ATL.Complexity.ATSPrintVisit.single
#print axioms ATL.Complexity.ATSPrintVisit.marks
#print axioms ATL.Complexity.ATSPrintVisit.increment
#print axioms ATL.Complexity.ATSPrintVisit.suffix
#print axioms ATL.Complexity.ATSPrintVisit.send
#print axioms ATL.Complexity.ATSPrintVisit.back
#print axioms ATL.Complexity.ATSPrintVisit.wipe
#print axioms ATL.Complexity.ATSPrintVisit.emit
#print axioms ATL.Complexity.ATSPrintVisit.candidate
#print axioms ATL.Complexity.ATSPrintVisit.terminate
#print axioms ATL.Complexity.ATSPrintVisit.visit
#print axioms ATL.Complexity.ATSPrintVisit.empty
#print axioms ATL.Complexity.ATSPrintVisit.path
#print axioms ATL.Complexity.ATSFlagScan.initial
#print axioms ATL.Complexity.ATSFlagScan.Writes.seq
#print axioms ATL.Complexity.ATSFlagScan.Writes.mono
#print axioms ATL.Complexity.ATSFlagScan.liftPath
#print axioms ATL.Complexity.ATSFlagScan.square_add
#print axioms ATL.Complexity.ATSFlagScan.join_bound
#print axioms ATL.Complexity.ATSFlagScan.traverse
#print axioms ATL.Complexity.ATSFlagScan.flags_input
#print axioms ATL.Complexity.ATSFlagScan.flags_input_length
#print axioms ATL.Complexity.ATSFlagScan.first
#print axioms ATL.Complexity.ATSFlagScan.rowMore
#print axioms ATL.Complexity.ATSFlagScan.rowStop
#print axioms ATL.Complexity.ATSFlagScan.labelMore
#print axioms ATL.Complexity.ATSFlagScan.labelStop
#print axioms ATL.Complexity.ATSFlagScan.menuMore
#print axioms ATL.Complexity.ATSFlagScan.menuStop
#print axioms ATL.Complexity.ATSFlagScan.actionMore
#print axioms ATL.Complexity.ATSFlagScan.actionStop
#print axioms ATL.Complexity.ATSFlagScan.writeLabels
#print axioms ATL.Complexity.ATSFlagScan.writeAction
#print axioms ATL.Complexity.ATSFlagScan.writeMenu
#print axioms ATL.Complexity.ATSFlagScan.writeRow
#print axioms ATL.Complexity.ATSFlagScan.writeRows
#print axioms ATL.Complexity.ATSFlagScan.writeTable
#print axioms ATL.Complexity.ATSFlagScan.runs
#print axioms ATL.Complexity.ATSFlagScan.installed
#print axioms ATL.Complexity.ATSRetained.flagSize
#print axioms ATL.Complexity.ATSRetained.flagPower
#print axioms ATL.Complexity.ATSRetained.oneFlags_length
#print axioms ATL.Complexity.ATSRetained.seqFlags_length
#print axioms ATL.Complexity.ATSRetained.runFits
#print axioms ATL.Complexity.ATSRetained.routeFits
#print axioms ATL.Complexity.ATSRetained.Generates.length
#print axioms ATL.Complexity.ATSRetained.grow
#print axioms ATL.Complexity.ATSRetained.Generates.pass
#print axioms ATL.Complexity.ATSRetained.turnPath
#print axioms ATL.Complexity.ATSRetained.Generates.reverse
#print axioms ATL.Complexity.ATSRetained.reverse_iff
#print axioms ATL.Complexity.ATSRetained.flagEntry
#print axioms ATL.Complexity.ATSRetained.renderSeq
#print axioms ATL.Complexity.ATSRetained.renderOne
#print axioms ATL.Complexity.ATSRetained.Generates.render
#print axioms ATL.Complexity.ATSRetained.SequentialFlags.stream
#print axioms ATL.Complexity.ATSRetained.BoundedFlags.stream
#print axioms ATL.Complexity.ATSRetained.SequentialFlags.legal
#print axioms ATL.Complexity.ATSRetained.BoundedFlags.legal
#print axioms ATL.Complexity.ATSFlagScan.challenger
#print axioms ATL.Complexity.ATSFlagScan.challenger_size
#print axioms ATL.Complexity.ATSFlagScan.Burst.blanks_succ
#print axioms ATL.Complexity.ATSFlagScan.Burst.blanks_end
#print axioms ATL.Complexity.ATSFlagScan.Burst.split
#print axioms ATL.Complexity.ATSFlagScan.Burst.exact_challenge
#print axioms ATL.Complexity.ATSFlagScan.Burst.single
#print axioms ATL.Complexity.ATSFlagScan.Burst.pulse
#print axioms ATL.Complexity.ATSFlagScan.Burst.burst
#print axioms ATL.Complexity.ATSFlagScan.Burst.skip
#print axioms ATL.Complexity.ATSFlagScan.Burst.post
#print axioms ATL.Complexity.ATSFlagScan.Burst.fill
#print axioms ATL.Complexity.ATSFlagScan.Burst.pre
#print axioms ATL.Complexity.ATSFlagScan.Burst.action
#print axioms ATL.Complexity.ATSFlagScan.Burst.challenger_path
#print axioms ATL.Complexity.ATSFlagScan.Burst.copy
#print axioms ATL.Complexity.ATSFlagScan.Burst.restore
#print axioms ATL.Complexity.ATSFlagScan.Burst.loop
#print axioms ATL.Complexity.ATSFlagScan.Burst.series_path
#print axioms ATL.Complexity.ATSFlagScan.Burst.menu_eq
#print axioms ATL.Complexity.ATSFlagScan.Burst.menu_path
#print axioms ATL.Complexity.ATSRetained.binary
#print axioms ATL.Complexity.ATSRetained.append
#print axioms ATL.Complexity.ATSRetained.letter
#print axioms ATL.Complexity.ATSRetained.fixed
#print axioms ATL.Complexity.ATSRetained.constant
#print axioms ATL.Complexity.ATSRetained.plus
#print axioms ATL.Complexity.ATSRetained.Repeat.push
#print axioms ATL.Complexity.ATSRetained.Repeat.restore
#print axioms ATL.Complexity.ATSRetained.Repeat.runs
#print axioms ATL.Complexity.ATSRetained.Repeat.bound
#print axioms ATL.Complexity.ATSRetained.duplicate
#print axioms ATL.Complexity.ATSRetained.product
#print axioms ATL.Complexity.ATSRetained.witnessCount
#print axioms ATL.Complexity.ATSRetained.horizonCount
#print axioms ATL.Complexity.ATSRetained.sizes
#print axioms ATL.Complexity.ATSRetained.menu_budget
#print axioms ATL.Complexity.ATSRetained.challenger_source
#print axioms ATL.Complexity.ATSRetained.Loop.inactive
#print axioms ATL.Complexity.ATSRetained.Loop.shorter
#print axioms ATL.Complexity.ATSRetained.Loop.cancel
#print axioms ATL.Complexity.ATSRetained.Loop.empty_merge
#print axioms ATL.Complexity.ATSRetained.Loop.reverse_merge
#print axioms ATL.Complexity.ATSRetained.Loop.doneAtZero
#print axioms ATL.Complexity.ATSRetained.Loop.save
#print axioms ATL.Complexity.ATSRetained.Loop.load
#print axioms ATL.Complexity.ATSRetained.Loop.prepare
#print axioms ATL.Complexity.ATSRetained.Loop.call
#print axioms ATL.Complexity.ATSRetained.Loop.leave
#print axioms ATL.Complexity.ATSRetained.Loop.collect
#print axioms ATL.Complexity.ATSRetained.Loop.drain
#print axioms ATL.Complexity.ATSRetained.Loop.once
#print axioms ATL.Complexity.ATSRetained.Loop.beginCall
#print axioms ATL.Complexity.ATSRetained.Loop.run
#print axioms ATL.Complexity.ATSRetained.Family.Bank.route
#print axioms ATL.Complexity.ATSRetained.Family.Bank.bind
#print axioms ATL.Complexity.ATSRetained.Family.Bank.length
#print axioms ATL.Complexity.ATSRetained.Family.input
#print axioms ATL.Complexity.ATSRetained.Family.together
#print axioms ATL.Complexity.ATSRetained.Family.Bank.pair
#print axioms ATL.Complexity.ATSRetained.Family.Bank.pass
#print axioms ATL.Complexity.ATSRetained.Family.reverse
#print axioms ATL.Complexity.ATSRetained.Family.source_iff
#print axioms ATL.Complexity.ATSRetained.Family.readBank
#print axioms ATL.Complexity.ATSRetained.Family.index
#print axioms ATL.Complexity.ATSRetained.Family.lift
#print axioms ATL.Complexity.ATSRetained.Family.bank_eq
#print axioms ATL.Complexity.ATSRetained.Family.concat_eq
#print axioms ATL.Complexity.ATSRetained.Family.loopBound
#print axioms ATL.Complexity.ATSRetained.Family.enterLoop
#print axioms ATL.Complexity.ATSRetained.Family.range
#print axioms ATL.Complexity.ATSRetained.Family.append
#print axioms ATL.Complexity.ATSRetained.Family.letter
#print axioms ATL.Complexity.ATSRetained.Family.fixed
#print axioms ATL.Complexity.ATSRetained.Family.constant
#print axioms ATL.Complexity.ATSRetained.Family.plus
#print axioms ATL.Complexity.ATSRetained.Family.product
#print axioms ATL.Complexity.ATSRetained.Family.static
#print axioms ATL.Complexity.ATSRetained.Family.Switch.path
#print axioms ATL.Complexity.ATSRetained.Family.Switch.choose
#print axioms ATL.Complexity.ATSRetained.Family.branch
#print axioms ATL.Complexity.ATSRetained.Family.Drop.path
#print axioms ATL.Complexity.ATSRetained.Family.suffix
#print axioms ATL.Complexity.ATSRetained.Family.sub
#print axioms ATL.Complexity.ATSRetained.Family.lookup
#print axioms ATL.Complexity.ATSRetained.Family.lt
#print axioms ATL.Complexity.ATSRetained.Family.mux
#print axioms ATL.Complexity.ATSRetained.Family.gate
#print axioms ATL.Complexity.ATSRetained.Family.equal
#print axioms ATL.Complexity.ATSRetained.Family.Access.skip
#print axioms ATL.Complexity.ATSRetained.Family.Access.take
#print axioms ATL.Complexity.ATSRetained.Family.Access.count
#print axioms ATL.Complexity.ATSRetained.Family.Access.find
#print axioms ATL.Complexity.ATSRetained.Family.Access.entry
#print axioms ATL.Complexity.ATSRetained.Family.length
#print axioms ATL.Complexity.ATSRetained.Family.get
#print axioms ATL.Complexity.ATSRetained.Family.Packet.path
#print axioms ATL.Complexity.ATSRetained.Family.Packet.produce
#print axioms ATL.Complexity.ATSRetained.Family.size
#print axioms ATL.Complexity.ATSRetained.Family.frame
#print axioms ATL.Complexity.ATSRetained.Family.seq_append
#print axioms ATL.Complexity.ATSRetained.Family.join
#print axioms ATL.Complexity.ATSRetained.Family.one
#print axioms ATL.Complexity.ATSRetained.Family.cons
#print axioms ATL.Complexity.ATSRetained.Family.enumerate
#print axioms ATL.Complexity.ATSRetained.Family.tabulate
#print axioms ATL.Complexity.ATSRetained.Family.flatten
#print axioms ATL.Complexity.ATSRetained.Family.list_eq
#print axioms ATL.Complexity.ATSRetained.Family.each
#print axioms ATL.Complexity.ATSRetained.Family.current
#print axioms ATL.Complexity.ATSRetained.Family.atom_emit
#print axioms ATL.Complexity.ATSRetained.Family.atom_sign
#print axioms ATL.Complexity.ATSRetained.Family.atom_index
#print axioms ATL.Complexity.ATSRetained.Family.triple_emit
#print axioms ATL.Complexity.ATSRetained.Family.component
#print axioms ATL.Complexity.ATSRetained.Family.Available.atClause
#print axioms ATL.Complexity.ATSRetained.Family.Available.up
#print axioms ATL.Complexity.ATSRetained.Family.allBits
#print axioms ATL.Complexity.ATSRetained.Family.anyBit
#print axioms ATL.Complexity.ATSRetained.Family.Available.label
#print axioms ATL.Complexity.ATSRetained.Family.Available.test
#print axioms ATL.Complexity.ATSRetained.Family.statesPass
#print axioms ATL.Complexity.ATSRetained.Family.choices
#print axioms ATL.Complexity.ATSRetained.Family.finEqual
#print axioms ATL.Complexity.ATSRetained.Family.sink
#print axioms ATL.Complexity.ATSRetained.Family.variableAction
#print axioms ATL.Complexity.ATSRetained.Family.challengerAction
#print axioms ATL.Complexity.ATSRetained.Family.tag
#print axioms ATL.Complexity.ATSRetained.Family.two
#print axioms ATL.Complexity.ATSRetained.Family.challengeMenu
#print axioms ATL.Complexity.ATSRetained.Family.line
#print axioms ATL.Complexity.ATSRetained.Family.rootLine
#print axioms ATL.Complexity.ATSRetained.Family.sinkLine
#print axioms ATL.Complexity.ATSRetained.Family.allRows
#print axioms ATL.Complexity.ATSRetained.Family.fromTable
#print axioms ATL.Complexity.ATSRetained.Family.VectorOf.length
#print axioms ATL.Complexity.ATSRetained.Family.VectorOf.get
#print axioms ATL.Complexity.ATSRetained.Family.VectorOf.up
#print axioms ATL.Complexity.ATSRetained.Family.VectorOf.current
#print axioms ATL.Complexity.ATSRetained.Family.VectorOf.each
#print axioms ATL.Complexity.ATSRetained.Family.chain_map
#print axioms ATL.Complexity.ATSRetained.Family.rows_map
#print axioms ATL.Complexity.ATSRetained.Family.table_rows
#print axioms ATL.Complexity.ATSRetained.Family.minimum
#print axioms ATL.Complexity.ATSRetained.Family.auxiliary
#print axioms ATL.Complexity.ATSRetained.Family.unitPacket
#print axioms ATL.Complexity.ATSRetained.Family.tautPacket
#print axioms ATL.Complexity.ATSRetained.Family.linkPacket
#print axioms ATL.Complexity.ATSRetained.Family.groupPacket
#print axioms ATL.Complexity.ATSRetained.Family.VectorOf.take
#print axioms ATL.Complexity.ATSRetained.Family.measure
#print axioms ATL.Complexity.ATSRetained.Family.volume
#print axioms ATL.Complexity.ATSRetained.Family.translate
#print axioms ATL.Complexity.ATSRetained.Family.shift
#print axioms ATL.Complexity.ATSRetained.Family.gatedClause
#print axioms ATL.Complexity.ATSRetained.Family.gated
#print axioms ATL.Complexity.ATSRetained.Family.pick
#print axioms ATL.Complexity.ATSRetained.Family.combine
#print axioms ATL.Complexity.ATSRetained.Family.select
#print axioms ATL.Complexity.ATSRetained.Family.multiples
#print axioms ATL.Complexity.ATSRetained.Family.quotient
#print axioms ATL.Complexity.ATSRetained.Family.remainder
#print axioms ATL.Complexity.ATSRetained.Family.finite
#print axioms ATL.Complexity.ATSRetained.Family.plusOne
#print axioms ATL.Complexity.ATSRetained.Family.widthNum
#print axioms ATL.Complexity.ATSRetained.Family.widthPos
#print axioms ATL.Complexity.ATSRetained.Family.countNum
#print axioms ATL.Complexity.ATSRetained.Family.leftNum
#print axioms ATL.Complexity.ATSRetained.Family.rightNum
#print axioms ATL.Complexity.ATSRetained.Family.factNum
#print axioms ATL.Complexity.ATSRetained.Family.twoLits
#print axioms ATL.Complexity.ATSRetained.Family.header
#print axioms ATL.Complexity.ATSRetained.Family.seedSymbol
#print axioms ATL.Complexity.ATSRetained.Family.seedNum
#print axioms ATL.Complexity.ATSRetained.Family.initialClause
#print axioms ATL.Complexity.ATSRetained.Family.triplePos
#print axioms ATL.Complexity.ATSRetained.Family.cellRead
#print axioms ATL.Complexity.ATSRetained.Family.transition
#print axioms ATL.Complexity.ATSRetained.Family.stepAt
#print axioms ATL.Complexity.ATSRetained.Family.finalAt
#print axioms ATL.Complexity.ATSRetained.Family.blockOf
#print axioms ATL.Complexity.ATSRetained.Family.formulaOf
#print axioms ATL.Complexity.ATSRetained.Family.boundedForm
#print axioms ATL.Complexity.ATSRetained.Family.boundedTable
#print axioms ATL.Complexity.ATSRetained.boundedFlags
#print axioms ATL.Complexity.ATSRetained.boundedHard
#print axioms ATL.Complexity.ATSRetained.Family.Level.injective
#print axioms ATL.Complexity.ATSRetained.Family.Level.Ready.up
#print axioms ATL.Complexity.ATSRetained.Family.Level.Ready.fetch
#print axioms ATL.Complexity.ATSRetained.Family.Level.row_eq
#print axioms ATL.Complexity.ATSRetained.Family.Level.controlItem
#print axioms ATL.Complexity.ATSRetained.Family.Level.controlRow
#print axioms ATL.Complexity.ATSRetained.Family.Level.joined
#print axioms ATL.Complexity.ATSRetained.Family.Level.shared
#print axioms ATL.Complexity.ATSRetained.Family.Level.up
#print axioms ATL.Complexity.ATSRetained.Family.Level.Shift.num
#print axioms ATL.Complexity.ATSRetained.Family.Level.Ready.move
#print axioms ATL.Complexity.ATSRetained.Family.Level.Named.move
#print axioms ATL.Complexity.ATSRetained.Family.Level.traverse
#print axioms ATL.Complexity.ATSRetained.Family.Level.cmp
#print axioms ATL.Complexity.ATSRetained.Family.Level.same
#print axioms ATL.Complexity.ATSRetained.Family.Level.challenge
#print axioms ATL.Complexity.ATSRetained.Family.Level.ask
#print axioms ATL.Complexity.ATSRetained.Family.Level.history
#print axioms ATL.Complexity.ATSRetained.Family.Level.mismatch
#print axioms ATL.Complexity.ATSRetained.Family.Level.permit
#print axioms ATL.Complexity.ATSRetained.Family.Level.labelBit
#print axioms ATL.Complexity.ATSRetained.Family.Level.variableBit
#print axioms ATL.Complexity.ATSRetained.Family.Level.challengeBit
#print axioms ATL.Complexity.ATSRetained.Family.Level.historyBit
#print axioms ATL.Complexity.ATSRetained.Family.Level.action
#print axioms ATL.Complexity.ATSRetained.Family.Level.variableFlags
#print axioms ATL.Complexity.ATSRetained.Family.Level.variableMenu
#print axioms ATL.Complexity.ATSRetained.Family.Level.clauseFlags
#print axioms ATL.Complexity.ATSRetained.Family.Level.historyFlags
#print axioms ATL.Complexity.ATSRetained.Family.Level.challengerMenu
#print axioms ATL.Complexity.ATSRetained.Family.Level.locals
#print axioms ATL.Complexity.ATSRetained.Family.Level.line
#print axioms ATL.Complexity.ATSRetained.Family.Level.allRows
#print axioms ATL.Complexity.ATSRetained.sequentialFlags
#print axioms ATL.Complexity.ATSRetained.adaptiveHard
#print axioms ATL.Complexity.ATSRetained.predecessorHard
#print axioms ATL.Complexity.ATSRetained.listedHard
#print axioms ATL.Complexity.ATSRetained.totalPreHard
#print axioms ATL.Complexity.ATSRetained.totalListedHard
#print axioms ATL.Complexity.ATSPromise.clockEntry
#print axioms ATL.Complexity.ATSPromise.clockBound
#print axioms ATL.Complexity.ATSPromise.total
#print axioms ATL.Complexity.ATSPromise.polynomial
#print axioms ATL.Complexity.ATSPromise.agree
#print axioms ATL.Complexity.ATSPromise.readBit
#print axioms ATL.Complexity.ATSPromise.enter
#print axioms ATL.Complexity.ATSPromise.readPair
#print axioms ATL.Complexity.ATSPromise.pairBound
#print axioms ATL.Complexity.ATSPromise.extension
#print axioms ATL.Complexity.ATSPromise.question
#print axioms ATL.Complexity.ATSPromise.certificate
#print axioms ATL.Complexity.ATSPromise.upper
#print axioms ATL.Complexity.ATSPromise.accepts
#print axioms ATL.Complexity.ATSPromise.checked
#print axioms ATL.Complexity.ATSPromise.Header.path
#print axioms ATL.Complexity.ATSPromise.Header.read
#print axioms ATL.Complexity.ATSPromise.Compare.path
#print axioms ATL.Complexity.ATSPromise.Compare.prefixBit
#print axioms ATL.Complexity.ATSPromise.Address.emit
#print axioms ATL.Complexity.ATSPromise.Address.width
#print axioms ATL.Complexity.ATSPromise.Address.unique
#print axioms ATL.Complexity.ATSPromise.Address.read
#print axioms ATL.Complexity.ATSPromise.layout
#print axioms ATL.Complexity.ATSPromise.fields
#print axioms ATL.Complexity.ATSPromise.decoded_spec
#print axioms ATL.Complexity.ATSPromise.prefixFields
#print axioms ATL.Complexity.ATSPromise.Proposal.length
#print axioms ATL.Complexity.ATSPromise.Proposal.atIndex
#print axioms ATL.Complexity.ATSPromise.Proposal.read
#print axioms ATL.Complexity.ATSPromise.Skip.size
#print axioms ATL.Complexity.ATSPromise.Skip.count
#print axioms ATL.Complexity.ATSPromise.Skip.back
#print axioms ATL.Complexity.ATSPromise.Skip.reset
#print axioms ATL.Complexity.ATSPromise.Skip.rewind
#print axioms ATL.Complexity.ATSPromise.Skip.bits
#print axioms ATL.Complexity.ATSPromise.Skip.labels
#print axioms ATL.Complexity.ATSPromise.Skip.destinations
#print axioms ATL.Complexity.ATSPromise.Skip.form
#print axioms ATL.Complexity.ATSPromise.Skip.length
#print axioms ATL.Complexity.ATSPromise.Skip.actions
#print axioms ATL.Complexity.ATSPromise.Skip.menus
#print axioms ATL.Complexity.ATSPromise.Skip.row
#print axioms ATL.Complexity.ATSPromise.Skip.rows
#print axioms ATL.Complexity.ATSPromise.Skip.emit
#print axioms ATL.Complexity.ATSPromise.Skip.rowPrefix
#print axioms ATL.Complexity.ATSPromise.Skip.menuPrefix
#print axioms ATL.Complexity.ATSPromise.Skip.actionPrefix
#print axioms ATL.Complexity.ATSPromise.view
#print axioms ATL.Complexity.ATSPromise.View.up
#print axioms ATL.Complexity.ATSPromise.View.width
#print axioms ATL.Complexity.ATSPromise.View.dirLength
#print axioms ATL.Complexity.ATSPromise.View.layout
#print axioms ATL.Complexity.ATSPromise.View.formula
#print axioms ATL.Complexity.ATSPromise.View.split
#print axioms ATL.Complexity.ATSPromise.View.front
#print axioms ATL.Complexity.ATSPromise.View.atRow
#print axioms ATL.Complexity.ATSPromise.View.strip
#print axioms ATL.Complexity.ATSPromise.View.atMenu
#print axioms ATL.Complexity.ATSPromise.View.atAction
#print axioms ATL.Complexity.ATSPromise.Test.bit
#print axioms ATL.Complexity.ATSPromise.Test.iff
#print axioms ATL.Complexity.ATSPromise.Test.toBit
#print axioms ATL.Complexity.ATSPromise.Test.neg
#print axioms ATL.Complexity.ATSPromise.Test.both
#print axioms ATL.Complexity.ATSPromise.Test.implies
#print axioms ATL.Complexity.ATSPromise.Test.marked
#print axioms ATL.Complexity.ATSPromise.Test.someIndex
#print axioms ATL.Complexity.ATSPromise.Test.all
#print axioms ATL.Complexity.ATSPromise.Guess.block
#print axioms ATL.Complexity.ATSPromise.Guess.exactRead
#print axioms ATL.Complexity.ATSPromise.Guess.invert
#print axioms ATL.Complexity.ATSPromise.Guess.path
#print axioms ATL.Complexity.ATSPromise.Guess.read
#print axioms ATL.Complexity.ATSPromise.Guess.eqTest
#print axioms ATL.Complexity.ATSPromise.Guess.digits
#print axioms ATL.Complexity.ATSPromise.Guess.wellformed
#print axioms ATL.Complexity.ATSPromise.Guess.valid
#print axioms ATL.Complexity.ATSPromise.View.bitAt
#print axioms ATL.Complexity.ATSPromise.View.mask
#print axioms ATL.Complexity.ATSPromise.View.atom
#print axioms ATL.Complexity.ATSPromise.View.label
#print axioms ATL.Complexity.ATSPromise.View.inList
#print axioms ATL.Complexity.ATSPromise.View.byIndex
#print axioms ATL.Complexity.ATSPromise.View.probeBit
#print axioms ATL.Complexity.ATSPromise.View.legalAll
#print axioms ATL.Complexity.ATSPromise.View.reachable
#print axioms ATL.Complexity.ATSPromise.View.safeAll
#print axioms ATL.Complexity.ATSPromise.View.verifier
#print axioms ATL.Complexity.ATSPromise.shape
#print axioms ATL.Complexity.ATSPromise.checkedBit
#print axioms ATL.Complexity.ATSPromise.predecessorComplete
#print axioms ATL.Complexity.ATSPromise.Invalid.meet_iff
#print axioms ATL.Complexity.ATSPromise.Invalid.unsoundRow
#print axioms ATL.Complexity.ATSPromise.Invalid.witness
#print axioms ATL.Complexity.ATSPromise.Invalid.incidence
#print axioms ATL.Complexity.ATSPromise.Invalid.uniqueAt
#print axioms ATL.Complexity.ATSPromise.Invalid.oneRow
#print axioms ATL.Complexity.ATSPromise.Invalid.anyRow
#print axioms ATL.Complexity.ATSPromise.Invalid.parsed
#print axioms ATL.Complexity.ATSPromise.Invalid.invalidExtension
#print axioms ATL.Complexity.ATSPromise.Destination.exactMatch
#print axioms ATL.Complexity.ATSPromise.Destination.recover
#print axioms ATL.Complexity.ATSPromise.Destination.remaining
#print axioms ATL.Complexity.ATSPromise.Destination.read
#print axioms ATL.Complexity.ATSPromise.Count.split
#print axioms ATL.Complexity.ATSPromise.Count.fields
#print axioms ATL.Complexity.ATSPromise.Count.complete
#print axioms ATL.Complexity.ATSPromise.Count.read
#print axioms ATL.Complexity.ATSPromise.Checked.success
#print axioms ATL.Complexity.ATSPromise.Checked.every
#print axioms ATL.Complexity.ATSPromise.Checked.list
#print axioms ATL.Complexity.ATSPromise.Checked.directory
#print axioms ATL.Complexity.ATSPromise.Checked.pair
#print axioms ATL.Complexity.ATSPromise.Checked.destinations
#print axioms ATL.Complexity.ATSPromise.Checked.proposalSuffix
#print axioms ATL.Complexity.ATSPromise.Checked.proposalIff
#print axioms ATL.Complexity.ATSPromise.Checked.checkedProposal
#print axioms ATL.Complexity.ATSPromise.Sample.step
#print axioms ATL.Complexity.ATSPromise.Sample.path
#print axioms ATL.Complexity.ATSPromise.Sample.run
#print axioms ATL.Complexity.ATSPromise.Skip.total
#print axioms ATL.Complexity.ATSPromise.Skip.hit
#print axioms ATL.Complexity.ATSPromise.Skip.actionBoundary
#print axioms ATL.Complexity.ATSPromise.Skip.menuBoundary
#print axioms ATL.Complexity.ATSPromise.Skip.rowBoundary
#print axioms ATL.Complexity.ATSPromise.Checked.menu
#print axioms ATL.Complexity.ATSPromise.Checked.menuSuffix
#print axioms ATL.Complexity.ATSPromise.Checked.checkedMenu
#print axioms ATL.Complexity.ATSPromise.Checked.mask
#print axioms ATL.Complexity.ATSPromise.Checked.row
#print axioms ATL.Complexity.ATSPromise.Checked.checkedRow
#print axioms ATL.Complexity.ATSPromise.Checked.checkedRows
#print axioms ATL.Complexity.ATSPromise.Checked.header
#print axioms ATL.Complexity.ATSPromise.Checked.restore
#print axioms ATL.Complexity.ATSPromise.Checked.format
#print axioms ATL.Complexity.ATSPromise.Checked.afterRows
#print axioms ATL.Complexity.ATSPromise.Checked.onFrame
#print axioms ATL.Complexity.ATSPromise.Checked.frameIff
#print axioms ATL.Complexity.ATSPromise.Checked.dimension
#print axioms ATL.Complexity.ATSPromise.Checked.checkedFrame
#print axioms ATL.Complexity.ATSPromise.Syntax.Token.short
#print axioms ATL.Complexity.ATSPromise.Syntax.empty
#print axioms ATL.Complexity.ATSPromise.Syntax.single
#print axioms ATL.Complexity.ATSPromise.Syntax.peel
#print axioms ATL.Complexity.ATSPromise.Syntax.rebuild
#print axioms ATL.Complexity.ATSPromise.Syntax.eat
#print axioms ATL.Complexity.ATSPromise.Syntax.restore
#print axioms ATL.Complexity.ATSPromise.Syntax.skip
#print axioms ATL.Complexity.ATSPromise.Syntax.tag
#print axioms ATL.Complexity.ATSPromise.Syntax.Token.step
#print axioms ATL.Complexity.ATSPromise.Syntax.halt
#print axioms ATL.Complexity.ATSPromise.Syntax.shift
#print axioms ATL.Complexity.ATSPromise.Syntax.complete
#print axioms ATL.Complexity.ATSPromise.Syntax.sound
#print axioms ATL.Complexity.ATSPromise.Syntax.iff_tree
#print axioms ATL.Complexity.ATSPromise.Test.either
#print axioms ATL.Complexity.ATSPromise.Syntax.tokenIff
#print axioms ATL.Complexity.ATSPromise.Syntax.tokenTest
#print axioms ATL.Complexity.ATSPromise.Syntax.localTest
#print axioms ATL.Complexity.ATSPromise.Syntax.port
#print axioms ATL.Complexity.ATSPromise.Syntax.tree
#print axioms ATL.Complexity.ATSPromise.Checked.atEnd
#print axioms ATL.Complexity.ATSPromise.Checked.parseIff
#print axioms ATL.Complexity.ATSPromise.Checked.parsedBit
#print axioms ATL.Complexity.ATSPromise.onWords
#print axioms ATL.Complexity.ATSPromise.decideWords
#print axioms ATL.Complexity.ATSPromise.syntaxInP
#print axioms ATL.Complexity.ATSPromise.reindex
#print axioms ATL.Complexity.ATSPromise.power
#print axioms ATL.Complexity.ATSPromise.guarded
#print axioms ATL.Complexity.ATSPromise.casesOnTest
#print axioms ATL.Complexity.ATSPromise.decodedAt
#print axioms ATL.Complexity.ATSPromise.sourceView
#print axioms ATL.Complexity.ATSPromise.failureTest
#print axioms ATL.Complexity.ATSPromise.failures
#print axioms ATL.Complexity.ATSPromise.illegal
#print axioms ATL.Complexity.ATSPromise.pairSize
#print axioms ATL.Complexity.ATSPromise.totalProjection
#print axioms ATL.Complexity.ATSPromise.failed
#print axioms ATL.Complexity.ATSPromise.invalidNP
#print axioms ATL.Complexity.ATSPromise.illegalNP
#print axioms ATL.Complexity.ATSPromise.Syntax.Segment.chain
#print axioms ATL.Complexity.ATSPromise.Syntax.Token.segment
#print axioms ATL.Complexity.ATSPromise.Syntax.subtree
#print axioms ATL.Complexity.ATSPromise.Syntax.sibling_eq
#print axioms ATL.Complexity.ATSPromise.Syntax.siblingEmit
#print axioms ATL.Complexity.ATSCell.digits
#print axioms ATL.Complexity.ATSCell.unpack
#print axioms ATL.Complexity.ATSCell.monoDigit
#print axioms ATL.Complexity.ATSCell.earlierChild
#print axioms ATL.Complexity.ATSCell.earlierRound
#print axioms ATL.Complexity.ATSCell.space
#print axioms ATL.Complexity.ATSCell.width_lt
#print axioms ATL.Complexity.ATSCell.size_lt
#print axioms ATL.Complexity.ATSCell.take
#print axioms ATL.Complexity.ATSCell.cut
#print axioms ATL.Complexity.ATSCell.separate
#print axioms ATL.Complexity.ATSCell.firstZero
#print axioms ATL.Complexity.ATSCell.ports
#print axioms ATL.Complexity.ATSCell.timer
#print axioms ATL.Complexity.ATSCell.extendBits
#print axioms ATL.Complexity.ATSCell.pad
#print axioms ATL.Complexity.ATSCell.room
#print axioms ATL.Complexity.ATSCell.invalid
#print axioms ATL.Complexity.ATSCell.predecessor
#print axioms ATL.Complexity.ATSCell.bitRead
#print axioms ATL.Complexity.ATSCell.code
#print axioms ATL.Complexity.ATSCell.possible
#print axioms ATL.Complexity.ATSCell.localTest
#print axioms ATL.Complexity.ATSCell.radix
#print axioms ATL.Complexity.ATSCell.labelRead
#print axioms ATL.Complexity.ATSCell.gateTest
#print axioms ATL.Complexity.ATSCell.dispatchTest
#print axioms ATL.Complexity.ATSCell.bodyTest
#print axioms ATL.Complexity.ATSCell.taskTest
#print axioms ATL.Complexity.ATSCell.verifier
#print axioms ATL.Complexity.ATSCell.stable
#print axioms ATL.Complexity.ATSCell.spare
#print axioms ATL.Complexity.ATSCell.initial
#print axioms ATL.Complexity.ATSCell.enabled
#print axioms ATL.Complexity.ATSCell.question
#print axioms ATL.Complexity.ATSCell.last
#print axioms ATL.Complexity.ATSCell.rejected
#print axioms ATL.Complexity.ATSCell.Within.drop
#print axioms ATL.Complexity.ATSCell.Within.length
#print axioms ATL.Complexity.ATSCell.Within.window_eq
#print axioms ATL.Complexity.ATSCell.location
#print axioms ATL.Complexity.ATSCell.atCell
#print axioms ATL.Complexity.ATSCell.Before.child_eq
#print axioms ATL.Complexity.ATSCell.Before.previous
#print axioms ATL.Complexity.ATSCell.indexValue
#print axioms ATL.Complexity.ATSCell.atom
#print axioms ATL.Complexity.ATSCell.neg
#print axioms ATL.Complexity.ATSCell.disj
#print axioms ATL.Complexity.ATSCell.next
#print axioms ATL.Complexity.ATSCell.always
#print axioms ATL.Complexity.ATSCell.untilEq
#print axioms ATL.Complexity.ATSCell.fixed
#print axioms ATL.Complexity.ATSCell.keep
#print axioms ATL.Complexity.ATSCell.exitOr
#print axioms ATL.Complexity.ATSCell.team_eq
#print axioms ATL.Complexity.ATSCell.answer
#print axioms ATL.Complexity.ATSCell.Before.read
#print axioms ATL.Complexity.ATSCell.before
#print axioms ATL.Complexity.ATSCell.alwaysLayers
#print axioms ATL.Complexity.ATSCell.untilLayers
#print axioms ATL.Complexity.ATSCell.Within.cons
#print axioms ATL.Complexity.ATSCell.Within.right
#print axioms ATL.Complexity.ATSCell.computed
#print axioms ATL.Complexity.ATSCell.correct
#print axioms ATL.Complexity.ATSCell.projection
#print axioms ATL.Complexity.ATSCell.sequential
#print axioms ATL.Complexity.ATSCell.membership
#print axioms ATL.Complexity.ATSCell.listedComplete
#print axioms ATL.Complexity.ATSCell.Rule.dispatchTest
#print axioms ATL.Complexity.ATSCell.Rule.bodyTest
#print axioms ATL.Complexity.ATSCell.Rule.taskTest
#print axioms ATL.Complexity.ATSCell.Rule.verifier
#print axioms ATL.Complexity.ATSCell.Rule.stable
#print axioms ATL.Complexity.ATSCell.Rule.initial
#print axioms ATL.Complexity.ATSCell.Rule.enabled
#print axioms ATL.Complexity.ATSCell.Rule.question
#print axioms ATL.Complexity.ATSCell.Rule.last
#print axioms ATL.Complexity.ATSCell.Rule.rejected
#print axioms ATL.Complexity.ATSCell.Rule.atCell
#print axioms ATL.Complexity.ATSCell.Rule.alwaysLayers
#print axioms ATL.Complexity.ATSCell.Rule.untilLayers
#print axioms ATL.Complexity.ATSCell.Rule.label
#print axioms ATL.Complexity.ATSCell.Rule.complement
#print axioms ATL.Complexity.ATSCell.Rule.union
#print axioms ATL.Complexity.ATSCell.Rule.step
#print axioms ATL.Complexity.ATSCell.Rule.projection
#print axioms ATL.Complexity.ATSWide.payload
#print axioms ATL.Complexity.ATSWide.length
#print axioms ATL.Complexity.ATSWide.falseAt
#print axioms ATL.Complexity.ATSWide.pack_sound
#print axioms ATL.Complexity.ATSWide.comparison
#print axioms ATL.Complexity.ATSWide.binary
#print axioms ATL.Complexity.ATSWide.injective
#print axioms ATL.Complexity.ATSWide.sound
#print axioms ATL.Complexity.ATSWide.common
#print axioms ATL.Complexity.ATSWide.same
#print axioms ATL.Complexity.ATSWide.hardness
#print axioms ATL.Complexity.ATSWide.physical
#print axioms ATL.Complexity.ATSWide.standardGate
#print axioms ATL.Complexity.ATSWide.tag
#print axioms ATL.Complexity.ATSWide.trigger_iff
#print axioms ATL.Complexity.ATSWide.releaseGate
#print axioms ATL.Complexity.ATSWide.releaseLayers
#print axioms ATL.Complexity.ATSWide.unchanged
#print axioms ATL.Complexity.ATSWide.computed
#print axioms ATL.Complexity.ATSWide.on_source
#print axioms ATL.Complexity.ATSWide.packed
#print axioms ATL.Complexity.ATSWide.correct
#print axioms ATL.Complexity.ATSWide.sequential
#print axioms ATL.Complexity.ATSWide.complete
#print axioms ATL.Complexity.Implicit.onto
#print axioms ATL.Complexity.Implicit.short
#print axioms ATL.Complexity.Implicit.selected
#print axioms ATL.Complexity.Implicit.outside
#print axioms ATL.Complexity.Implicit.predecessor
#print axioms ATL.Complexity.Implicit.scan
#print axioms ATL.Complexity.Implicit.lookup
#print axioms ATL.Complexity.Implicit.result
#print axioms ATL.Complexity.Implicit.clock
#print axioms ATL.Complexity.Implicit.iff_wins
#print axioms ATL.Complexity.Implicit.quadratic
#print axioms ATL.Complexity.Implicit.bounded
#print axioms ATL.Complexity.Implicit.Boolean.linear
#print axioms ATL.Complexity.Implicit.Boolean.realizes
#print axioms ATL.Complexity.Implicit.Boolean.onto
#print axioms ATL.Complexity.Implicit.Boolean.merge_eq
#print axioms ATL.Complexity.Implicit.Boolean.output
#print axioms ATL.Complexity.Implicit.Boolean.reduce
#print axioms ATL.Complexity.Implicit.Boolean.oneStep
#print axioms ATL.Complexity.Implicit.Boolean.next
#print axioms ATL.Complexity.Implicit.Boolean.small
#print axioms ATL.Complexity.Implicit.Bank.player_addr
#print axioms ATL.Complexity.Implicit.Bank.local_bound
#print axioms ATL.Complexity.Implicit.Bank.lt
#print axioms ATL.Complexity.Implicit.Bank.bit
#print axioms ATL.Complexity.Implicit.Bank.single
#print axioms ATL.Complexity.Implicit.Bank.onto
#print axioms ATL.Complexity.Implicit.Bank.mixed
#print axioms ATL.Complexity.Implicit.Bank.branch_eval
#print axioms ATL.Complexity.Implicit.Bank.test_eval
#print axioms ATL.Complexity.Implicit.Bank.test_size
#print axioms ATL.Complexity.Implicit.Bank.signed_eval
#print axioms ATL.Complexity.Implicit.Bank.signed_size
#print axioms ATL.Complexity.Implicit.Bank.ordered_eval
#print axioms ATL.Complexity.Implicit.Bank.ordered_size
#print axioms ATL.Complexity.Implicit.Bank.matrix
#print axioms ATL.Complexity.Implicit.Bank.transfer
#print axioms ATL.Complexity.Implicit.Bank.square
#print axioms ATL.Complexity.Implicit.Boolean.limit
#print axioms ATL.Complexity.Implicit.Boolean.lookup
#print axioms ATL.Complexity.Implicit.Boolean.execute
#print axioms ATL.Complexity.Implicit.Boolean.cost
#print axioms ATL.Complexity.Implicit.Bank.run_pair
#print axioms ATL.Complexity.Implicit.Bank.local_clock
#print axioms ATL.Complexity.Implicit.Bank.compare
#print axioms ATL.Complexity.Implicit.Wire.append
#print axioms ATL.Complexity.Implicit.Wire.length
#print axioms ATL.Complexity.Implicit.Wire.positive
#print axioms ATL.Complexity.Implicit.Wire.consume
#print axioms ATL.Complexity.Implicit.Wire.exactScan
#print axioms ATL.Complexity.Implicit.Wire.read_iff
#print axioms ATL.Complexity.Implicit.Wire.decode_iff
#print axioms ATL.Complexity.Implicit.Wire.roundTrip
#print axioms ATL.Complexity.Implicit.Wire.prefix_free
#print axioms ATL.Complexity.Implicit.Wire.trailing
#print axioms ATL.Complexity.Implicit.Wire.truncated
#print axioms ATL.Complexity.Implicit.Wire.on_source
#print axioms ATL.Complexity.Implicit.Wire.same
#print axioms ATL.Complexity.Implicit.Wire.reduction
#print axioms ATL.Complexity.Implicit.Wire.menu_length
#print axioms ATL.Complexity.Implicit.Wire.row_length
#print axioms ATL.Complexity.Implicit.Wire.exact_length
#print axioms ATL.Complexity.Implicit.Wire.addresses
#print axioms ATL.Complexity.Implicit.Wire.bound
#print axioms ATL.Complexity.Implicit.Projection.missed_iff
#print axioms ATL.Complexity.Implicit.Projection.reject_iff
#print axioms ATL.Complexity.Implicit.Projection.game
#print axioms ATL.Complexity.Implicit.Projection.decompose
#print axioms ATL.Complexity.Implicit.Projection.initial
#print axioms ATL.Complexity.Implicit.Projection.iff_counter
#print axioms ATL.Complexity.Implicit.Projection.maps
#print axioms ATL.Complexity.Implicit.Projection.correct
#print axioms ATL.Complexity.Implicit.Projection.missed_bits
#print axioms ATL.Complexity.Implicit.Projection.reject_bits
#print axioms ATL.Complexity.Implicit.Projection.emitLiteral
#print axioms ATL.Complexity.Implicit.Projection.emitTerm
#print axioms ATL.Complexity.Implicit.Projection.emitGuard
#print axioms ATL.Complexity.Implicit.Projection.mask
#print axioms ATL.Complexity.Implicit.Projection.emitRow
#print axioms ATL.Complexity.Implicit.Projection.emitAll
#print axioms ATL.Complexity.Implicit.Projection.port
#print axioms ATL.Complexity.Implicit.Projection.timed
#print axioms ATL.Complexity.Implicit.Projection.hardness
#print axioms ATL.Complexity.Implicit.Projection.vector
#print axioms ATL.Complexity.Implicit.Projection.characterization
#print axioms ATL.Complexity.Implicit.Projection.physical
#print axioms ATL.Complexity.Implicit.Projection.preHard
#print axioms ATL.Complexity.Implicit.menu_size
#print axioms ATL.Complexity.Implicit.row_size
#print axioms ATL.Complexity.Implicit.fits
#print axioms ATL.Complexity.Implicit.padded
#print axioms ATL.Complexity.Implicit.Upper.iff_pre
#print axioms ATL.Complexity.Implicit.Upper.ports
#print axioms ATL.Complexity.Implicit.Upper.sufficient
#print axioms ATL.Complexity.Implicit.Upper.complete_of_matrix
#print axioms ATL.Complexity.Implicit.Upper.first
#print axioms ATL.Complexity.Implicit.Upper.resolve
#print axioms ATL.Complexity.Implicit.Upper.position
#print axioms ATL.Complexity.Implicit.Upper.compare
#print axioms ATL.Complexity.Implicit.Upper.agreed
#print axioms ATL.Complexity.Implicit.Upper.shaped
#print axioms ATL.Complexity.Implicit.Upper.split
#print axioms ATL.Complexity.Implicit.Upper.match_iff
#print axioms ATL.Complexity.Implicit.Upper.atomic_test
#print axioms ATL.Complexity.Implicit.Upper.frame_iff
#print axioms ATL.Complexity.Implicit.Reader.eat
#print axioms ATL.Complexity.Implicit.Reader.restore
#print axioms ATL.Complexity.Implicit.Reader.action
#print axioms ATL.Complexity.Implicit.Reader.tag
#print axioms ATL.Complexity.Implicit.Reader.Token.short
#print axioms ATL.Complexity.Implicit.Reader.single
#print axioms ATL.Complexity.Implicit.Reader.peel
#print axioms ATL.Complexity.Implicit.Reader.rebuild
#print axioms ATL.Complexity.Implicit.Reader.Token.step
#print axioms ATL.Complexity.Implicit.Reader.Token.path
#print axioms ATL.Complexity.Implicit.Reader.guardPath
#print axioms ATL.Complexity.Implicit.Reader.suffix_put
#print axioms ATL.Complexity.Implicit.Reader.suffix_bits
#print axioms ATL.Complexity.Implicit.Reader.halt
#print axioms ATL.Complexity.Implicit.Reader.shift
#print axioms ATL.Complexity.Implicit.Reader.complete
#print axioms ATL.Complexity.Implicit.Reader.sound
#print axioms ATL.Complexity.Implicit.Reader.recognizes
#print axioms ATL.Complexity.Implicit.Reader.payload_iff
#print axioms ATL.Complexity.Implicit.Reader.tokenIff
#print axioms ATL.Complexity.Implicit.Reader.localTest
#print axioms ATL.Complexity.Implicit.Reader.port
#print axioms ATL.Complexity.Implicit.Reader.physical
#print axioms ATL.Complexity.Implicit.Stream.call
#print axioms ATL.Complexity.Implicit.Stream.one
#print axioms ATL.Complexity.Implicit.Stream.destEat
#print axioms ATL.Complexity.Implicit.Stream.destRestore
#print axioms ATL.Complexity.Implicit.Stream.dest
#print axioms ATL.Complexity.Implicit.Stream.labelsEat
#print axioms ATL.Complexity.Implicit.Stream.labelsRestore
#print axioms ATL.Complexity.Implicit.Stream.labels
#print axioms ATL.Complexity.Implicit.Stream.value
#print axioms ATL.Complexity.Implicit.Stream.menus
#print axioms ATL.Complexity.Implicit.Stream.putBack
#print axioms ATL.Complexity.Implicit.Stream.sizes_bound
#print axioms ATL.Complexity.Implicit.Stream.allMenus
#print axioms ATL.Complexity.Implicit.Stream.rules
#print axioms ATL.Complexity.Implicit.Stream.count
#print axioms ATL.Complexity.Implicit.Stream.program
#print axioms ATL.Complexity.Implicit.Stream.row
#print axioms ATL.Complexity.Implicit.Stream.rows
#print axioms ATL.Complexity.Implicit.Stream.total
#print axioms ATL.Complexity.Implicit.Stream.menuBoundary
#print axioms ATL.Complexity.Implicit.Stream.ruleBoundary
#print axioms ATL.Complexity.Implicit.Stream.rowBoundary
#print axioms ATL.Complexity.Implicit.Validate.checkRule
#print axioms ATL.Complexity.Implicit.Validate.rulesSuffix
#print axioms ATL.Complexity.Implicit.Validate.programIff
#print axioms ATL.Complexity.Implicit.Validate.checkedRule
#print axioms ATL.Complexity.Implicit.Validate.checkedProgram
#print axioms ATL.Complexity.Implicit.Validate.positiveIff
#print axioms ATL.Complexity.Implicit.Validate.menuSuffix
#print axioms ATL.Complexity.Implicit.Validate.rowIff
#print axioms ATL.Complexity.Implicit.Validate.checkedLine
#print axioms ATL.Complexity.Implicit.Validate.checkedLines
#print axioms ATL.Complexity.Implicit.Validate.format
#print axioms ATL.Complexity.Implicit.Validate.afterRows
#print axioms ATL.Complexity.Implicit.Validate.onFrame
#print axioms ATL.Complexity.Implicit.Validate.frameIff
#print axioms ATL.Complexity.Implicit.Validate.checkedFrame
#print axioms ATL.Complexity.Implicit.Validate.validIff
#print axioms ATL.Complexity.Implicit.Validate.syntaxTest
#print axioms ATL.Complexity.Implicit.Evaluate.literal
#print axioms ATL.Complexity.Implicit.Evaluate.neg
#print axioms ATL.Complexity.Implicit.Evaluate.binary
#print axioms ATL.Complexity.Implicit.Evaluate.run
#print axioms ATL.Complexity.Implicit.Evaluate.compute
#print axioms ATL.Complexity.Implicit.Evaluate.resolveLeaf
#print axioms ATL.Complexity.Implicit.Evaluate.emitPiece
#print axioms ATL.Complexity.Implicit.Evaluate.shiftTrace
#print axioms ATL.Complexity.Implicit.Evaluate.stretch
#print axioms ATL.Complexity.Implicit.Evaluate.prepared
#print axioms ATL.Complexity.Implicit.Evaluate.emptyBit
#print axioms ATL.Complexity.Implicit.Evaluate.emitTrace
#print axioms ATL.Complexity.Implicit.Evaluate.physical
#print axioms ATL.Complexity.Implicit.Access.item
#print axioms ATL.Complexity.Implicit.Access.indexed
#print axioms ATL.Complexity.Implicit.Access.frame
#print axioms ATL.Complexity.Implicit.Access.Frame.up
#print axioms ATL.Complexity.Implicit.Access.Frame.skip
#print axioms ATL.Complexity.Implicit.Access.Frame.tail
#print axioms ATL.Complexity.Implicit.Access.Frame.atRow
#print axioms ATL.Complexity.Implicit.Access.columns
#print axioms ATL.Complexity.Implicit.Access.menuAt
#print axioms ATL.Complexity.Implicit.Access.programAt
#print axioms ATL.Complexity.Implicit.Access.bitAt
#print axioms ATL.Complexity.Implicit.Access.Frame.region
#print axioms ATL.Complexity.Implicit.Access.packed
#print axioms ATL.Complexity.Implicit.Access.selected
#print axioms ATL.Complexity.Implicit.Access.actionArray
#print axioms ATL.Complexity.Implicit.Access.unpack
#print axioms ATL.Complexity.Implicit.Access.skipRules
#print axioms ATL.Complexity.Implicit.Access.defaultIndex
#print axioms ATL.Complexity.Implicit.Access.ruleAt
#print axioms ATL.Complexity.Implicit.Access.value
#print axioms ATL.Complexity.Implicit.Access.emitColumn
#print axioms ATL.Complexity.Implicit.Upper.view
#print axioms ATL.Complexity.Implicit.Upper.queryBits
#print axioms ATL.Complexity.Implicit.Upper.columnBits
#print axioms ATL.Complexity.Implicit.Upper.answerBit
#print axioms ATL.Complexity.Implicit.Upper.verifier
#print axioms ATL.Complexity.Implicit.Upper.complete
#print axioms ATL.Complexity.Implicit.Cells.width_lt
#print axioms ATL.Complexity.Implicit.Cells.size_lt
#print axioms ATL.Complexity.Implicit.Cells.fitsAt
#print axioms ATL.Complexity.Implicit.Cells.fixed
#print axioms ATL.Complexity.Implicit.Cells.queryIff
#print axioms ATL.Complexity.Implicit.Cells.localTest
#print axioms ATL.Complexity.Implicit.Cells.radix
#print axioms ATL.Complexity.Implicit.Cells.labelRead
#print axioms ATL.Complexity.Implicit.Cells.gateTest
#print axioms ATL.Complexity.Implicit.Cells.Rule.dispatchTest
#print axioms ATL.Complexity.Implicit.Cells.Rule.bodyTest
#print axioms ATL.Complexity.Implicit.Cells.atEnd
#print axioms ATL.Complexity.Implicit.Cells.parseIff
#print axioms ATL.Complexity.Implicit.Cells.parsedBit
#print axioms ATL.Complexity.Implicit.Cells.Rule.taskTest
#print axioms ATL.Complexity.Implicit.Cells.Call.ports
#print axioms ATL.Complexity.Implicit.Cells.oracle
#print axioms ATL.Complexity.Implicit.Cells.congrBoth
#print axioms ATL.Complexity.Implicit.Cells.Rule.stable
#print axioms ATL.Complexity.Implicit.Cells.Rule.question
#print axioms ATL.Complexity.Implicit.Cells.Rule.last
#print axioms ATL.Complexity.Implicit.Cells.Rule.rejected
#print axioms ATL.Complexity.Implicit.Cells.controller
#print axioms ATL.Complexity.Implicit.Cells.adaptive
#print axioms ATL.Complexity.Implicit.Cells.Within.drop
#print axioms ATL.Complexity.Implicit.Cells.Within.length
#print axioms ATL.Complexity.Implicit.Cells.Within.window_eq
#print axioms ATL.Complexity.Implicit.Cells.location
#print axioms ATL.Complexity.Implicit.Cells.Rule.atCell
#print axioms ATL.Complexity.Implicit.Cells.Before.read
#print axioms ATL.Complexity.Implicit.Cells.Before.previous
#print axioms ATL.Complexity.Implicit.Cells.strategic
#print axioms ATL.Complexity.Implicit.Cells.atom
#print axioms ATL.Complexity.Implicit.Cells.neg
#print axioms ATL.Complexity.Implicit.Cells.disj
#print axioms ATL.Complexity.Implicit.Cells.next
#print axioms ATL.Complexity.Implicit.Cells.always
#print axioms ATL.Complexity.Implicit.Cells.untilEq
#print axioms ATL.Complexity.Implicit.Cells.bothOr
#print axioms ATL.Complexity.Implicit.Cells.bothAnd
#print axioms ATL.Complexity.Implicit.Cells.standard.same
#print axioms ATL.Complexity.Implicit.Cells.cell
#print axioms ATL.Complexity.Implicit.Cells.label
#print axioms ATL.Complexity.Implicit.Cells.complement
#print axioms ATL.Complexity.Implicit.Cells.union
#print axioms ATL.Complexity.Implicit.Cells.step
#print axioms ATL.Complexity.Implicit.Cells.alwaysLayers
#print axioms ATL.Complexity.Implicit.Cells.untilLayers
#print axioms ATL.Complexity.Implicit.Cells.Within.cons
#print axioms ATL.Complexity.Implicit.Cells.Within.right
#print axioms ATL.Complexity.Implicit.Cells.computed
#print axioms ATL.Complexity.Implicit.Cells.correct
#print axioms ATL.Complexity.Implicit.Cells.membership
#print axioms ATL.Complexity.Implicit.Cells.Wide.physical
#print axioms ATL.Complexity.Implicit.Cells.Wide.standardGate
#print axioms ATL.Complexity.Implicit.Cells.Wide.tag
#print axioms ATL.Complexity.Implicit.Cells.Wide.trigger_iff
#print axioms ATL.Complexity.Implicit.Cells.Wide.releaseGate
#print axioms ATL.Complexity.Implicit.Cells.Wide.releaseLayers
#print axioms ATL.Complexity.Implicit.Cells.Wide.packed
#print axioms ATL.Complexity.Implicit.Cells.Wide.unchanged
#print axioms ATL.Complexity.Implicit.Cells.Wide.computed
#print axioms ATL.Complexity.Implicit.Cells.Wide.correct
#print axioms ATL.Complexity.Implicit.Cells.Wide.membership
#print axioms ATL.Complexity.Implicit.Sequential.simulate
#print axioms ATL.Complexity.Implicit.Sequential.finish
#print axioms ATL.Complexity.Implicit.Sequential.invoke
#print axioms ATL.Complexity.Implicit.Sequential.equality
#print axioms ATL.Complexity.Implicit.Sequential.testQuery
#print axioms ATL.Complexity.Implicit.Sequential.reply
#print axioms ATL.Complexity.Implicit.Sequential.small
#print axioms ATL.Complexity.Implicit.Sequential.room
#print axioms ATL.Complexity.Implicit.Sequential.packed
#print axioms ATL.Complexity.Implicit.Sequential.pad
#print axioms ATL.Complexity.Implicit.Sequential.projected
#print axioms ATL.Complexity.Implicit.Sequential.Round.ports
#print axioms ATL.Complexity.Implicit.Sequential.payloadTest
#print axioms ATL.Complexity.Implicit.Sequential.realizer
#print axioms ATL.Complexity.Implicit.Sequential.unique
#print axioms ATL.Complexity.Implicit.Sequential.sequential
#print axioms ATL.Complexity.Implicit.Hard.atBit
#print axioms ATL.Complexity.Implicit.Hard.atLast
#print axioms ATL.Complexity.Implicit.Hard.onto
#print axioms ATL.Complexity.Implicit.Hard.join
#print axioms ATL.Complexity.Implicit.Hard.eval
#print axioms ATL.Complexity.Implicit.Hard.group_eq
#print axioms ATL.Complexity.Implicit.Hard.challenge
#print axioms ATL.Complexity.Implicit.Hard.resolve
#print axioms ATL.Complexity.Implicit.Hard.pins
#print axioms ATL.Complexity.Implicit.Hard.locked
#print axioms ATL.Complexity.Implicit.Hard.signed
#print axioms ATL.Complexity.Implicit.Hard.criterion
#print axioms ATL.Complexity.Implicit.Hard.transfer
#print axioms ATL.Complexity.Implicit.Hard.strategic
#print axioms ATL.Complexity.Implicit.Hard.fields
#print axioms ATL.Complexity.Implicit.Hard.tailEq
#print axioms ATL.Complexity.Implicit.Hard.splitFields
#print axioms ATL.Complexity.Implicit.Hard.table
#print axioms ATL.Complexity.Implicit.Hard.horizon
#print axioms ATL.Complexity.Implicit.Hard.rootRow
#print axioms ATL.Complexity.Implicit.Hard.negRow
#print axioms ATL.Complexity.Implicit.Hard.yesRow
#print axioms ATL.Complexity.Implicit.Hard.noRow
#print axioms ATL.Complexity.Implicit.Hard.localStep
#print axioms ATL.Complexity.Implicit.Hard.positive
#print axioms ATL.Complexity.Implicit.Hard.negative
#print axioms ATL.Complexity.Implicit.Hard.same
#print axioms ATL.Complexity.Implicit.Hard.unfoldTruth
#print axioms ATL.Complexity.Implicit.Hard.unfoldWin
#print axioms ATL.Complexity.Implicit.Hard.terminals
#print axioms ATL.Complexity.Implicit.Hard.flip
#print axioms ATL.Complexity.Implicit.Hard.step
#print axioms ATL.Complexity.Implicit.Hard.depth
#print axioms ATL.Complexity.Implicit.Hard.onOutput
#print axioms ATL.Complexity.Implicit.Hard.reduction
#print axioms ATL.Complexity.Implicit.Hard.missed_bits
#print axioms ATL.Complexity.Implicit.Hard.reject_bits
#print axioms ATL.Complexity.Implicit.Hard.emitLiteral
#print axioms ATL.Complexity.Implicit.Hard.emitTerm
#print axioms ATL.Complexity.Implicit.Hard.emitGuard
#print axioms ATL.Complexity.Implicit.Hard.header
#print axioms ATL.Complexity.Implicit.Hard.atom
#print axioms ATL.Complexity.Implicit.Hard.pairGuard
#print axioms ATL.Complexity.Implicit.Hard.groupBits
#print axioms ATL.Complexity.Implicit.Hard.groupsLength
#print axioms ATL.Complexity.Implicit.Hard.emitProgram
#print axioms ATL.Complexity.Implicit.Hard.emitMenus
#print axioms ATL.Complexity.Implicit.Hard.rowBits
#print axioms ATL.Complexity.Implicit.Hard.emitRows
#print axioms ATL.Complexity.Implicit.Hard.printQuery
#print axioms ATL.Complexity.Implicit.Hard.emitQuery
#print axioms ATL.Complexity.Implicit.Hard.emitAll
#print axioms ATL.Complexity.Implicit.Hard.timed
#print axioms ATL.Complexity.Implicit.Hard.common
#print axioms ATL.Complexity.Implicit.Hard.complete
#print axioms ATL.Complexity.Implicit.Hard.wideComplete
#print axioms ATL.Flat.propositional
#print axioms ATL.Flat.allNext
#print axioms ATL.Flat.flat
#print axioms ATL.Flat.mentions
#print axioms ATL.Flat.supportAll
#print axioms ATL.Flat.tight
#print axioms ATL.Flat.allSat
#print axioms ATL.Flat.outerSat
#print axioms ATL.Flat.dual
#print axioms ATL.Flat.conditions
#print axioms ATL.Flat.outerValue
#print axioms ATL.Flat.innerValue
#print axioms ATL.Flat.controls
#print axioms ATL.Flat.realize
#print axioms ATL.Flat.pick
#print axioms ATL.Flat.common
#print axioms ATL.Flat.extract
#print axioms ATL.Flat.equivalence
#print axioms ATL.Flat.listSize
#print axioms ATL.Flat.size
#print axioms ATL.Flat.split
#print axioms ATL.Flat.three_iff
#print axioms ATL.Flat.noPlayers
#print axioms ATL.Flat.exact
#print axioms ATL.Flat.package
#print axioms ATL.Complexity.FlatSAT.concat
#print axioms ATL.Complexity.FlatSAT.horizon
#print axioms ATL.Complexity.FlatSAT.accepting
#print axioms ATL.Complexity.FlatSAT.pinned
#print axioms ATL.Complexity.FlatSAT.extend
#print axioms ATL.Complexity.FlatSAT.restrict_iff
#print axioms ATL.Complexity.FlatSAT.tableau
#print axioms ATL.Complexity.FlatSAT.baseAtom
#print axioms ATL.Complexity.FlatSAT.clauseProp
#print axioms ATL.Complexity.FlatSAT.matrixProp
#print axioms ATL.Complexity.FlatSAT.conjunction
#print axioms ATL.Complexity.FlatSAT.clauseEval
#print axioms ATL.Complexity.FlatSAT.matrixEval
#print axioms ATL.Complexity.FlatSAT.all_decode
#print axioms ATL.Complexity.FlatSAT.outer_decode
#print axioms ATL.Complexity.FlatSAT.own_decode
#print axioms ATL.Complexity.FlatSAT.both_decode
#print axioms ATL.Complexity.FlatSAT.query_decode
#print axioms ATL.Complexity.FlatSAT.onInput
#print axioms ATL.Complexity.FlatSAT.valuation
#print axioms ATL.Complexity.FlatSAT.correct
#print axioms ATL.Complexity.FlatSAT.resized_iff
#print axioms ATL.Complexity.FlatSAT.print_iff
#print axioms ATL.Complexity.FlatSAT.both_bits
#print axioms ATL.Complexity.FlatSAT.all_bits
#print axioms ATL.Complexity.FlatSAT.emitPart
#print axioms ATL.Complexity.FlatSAT.emitBoth
#print axioms ATL.Complexity.FlatSAT.emitAtom
#print axioms ATL.Complexity.FlatSAT.neg
#print axioms ATL.Complexity.FlatSAT.emitDisj
#print axioms ATL.Complexity.FlatSAT.emitTop
#print axioms ATL.Complexity.FlatSAT.emitNext
#print axioms ATL.Complexity.FlatSAT.clause_bits
#print axioms ATL.Complexity.FlatSAT.clauses_bits
#print axioms ATL.Complexity.FlatSAT.emitLit
#print axioms ATL.Complexity.FlatSAT.emitClause
#print axioms ATL.Complexity.FlatSAT.emitMatrix
#print axioms ATL.Complexity.FlatSAT.vectorBits
#print axioms ATL.Complexity.FlatSAT.emitOuter
#print axioms ATL.Complexity.FlatSAT.emitOwn
#print axioms ATL.Complexity.FlatSAT.emitLists
#print axioms ATL.Complexity.FlatSAT.emitOutput
#print axioms ATL.Complexity.FlatSAT.transport
#print axioms ATL.Complexity.FlatSAT.emitPrint
#print axioms ATL.Complexity.FlatSAT.nonempty
#print axioms ATL.Complexity.FlatSAT.timed
#print axioms ATL.Complexity.FlatSAT.hardness
#print axioms ATL.Complexity.FlatSAT.first
#print axioms ATL.Complexity.FlatSAT.shiftSweep
#print axioms ATL.Complexity.FlatSAT.consume
#print axioms ATL.Complexity.FlatSAT.every_eq
#print axioms ATL.Complexity.FlatSAT.everyTest
#print axioms ATL.Complexity.FlatSAT.probes
#print axioms ATL.Complexity.FlatSAT.atRoot
#print axioms ATL.Complexity.FlatSAT.visit_iff
#print axioms ATL.Complexity.FlatSAT.allWindows
#print axioms ATL.Complexity.FlatSAT.suffixOf
#print axioms ATL.Complexity.FlatSAT.suffix_eq
#print axioms ATL.Complexity.FlatSAT.plain_eq
#print axioms ATL.Complexity.FlatSAT.body_eq
#print axioms ATL.Complexity.FlatSAT.prop_next
#print axioms ATL.Complexity.FlatSAT.checked_eq
#print axioms ATL.Complexity.FlatSAT.payload
#print axioms ATL.Complexity.FlatSAT.member_eq
#print axioms ATL.Complexity.FlatSAT.named_eq
#print axioms ATL.Complexity.FlatSAT.atomLaw
#print axioms ATL.Complexity.FlatSAT.negLaw
#print axioms ATL.Complexity.FlatSAT.disjLaw
#print axioms ATL.Complexity.FlatSAT.means_eq
#print axioms ATL.Complexity.FlatSAT.recorded
#print axioms ATL.Complexity.FlatSAT.recordLabel
#print axioms ATL.Complexity.FlatSAT.recordValue
#print axioms ATL.Complexity.FlatSAT.inside
#print axioms ATL.Complexity.FlatSAT.nextWindow
#print axioms ATL.Complexity.FlatSAT.coherent_record
#print axioms ATL.Complexity.FlatSAT.tailRead
#print axioms ATL.Complexity.FlatSAT.bodyRead
#print axioms ATL.Complexity.FlatSAT.tagTest
#print axioms ATL.Complexity.FlatSAT.boolTest
#print axioms ATL.Complexity.FlatSAT.plainTest
#print axioms ATL.Complexity.FlatSAT.checkedTest
#print axioms ATL.Complexity.FlatSAT.namedTest
#print axioms ATL.Complexity.FlatSAT.equivTest
#print axioms ATL.Complexity.FlatSAT.valueTest
#print axioms ATL.Complexity.FlatSAT.lawTest
#print axioms ATL.Complexity.FlatSAT.coherentTest
#print axioms ATL.Complexity.FlatSAT.grandTest
#print axioms ATL.Complexity.FlatSAT.low
#print axioms ATL.Complexity.FlatSAT.unique
#print axioms ATL.Complexity.FlatSAT.included
#print axioms ATL.Complexity.FlatSAT.numEq
#print axioms ATL.Complexity.FlatSAT.electTest
#print axioms ATL.Complexity.FlatSAT.challengeTest
#print axioms ATL.Complexity.FlatSAT.obeyTest
#print axioms ATL.Complexity.FlatSAT.acceptTest
#print axioms ATL.Complexity.FlatSAT.together
#print axioms ATL.Complexity.FlatSAT.grandFailure
#print axioms ATL.Complexity.FlatSAT.ownerGrand
#print axioms ATL.Complexity.FlatSAT.member_owner
#print axioms ATL.Complexity.FlatSAT.shared
#print axioms ATL.Complexity.FlatSAT.strategic
#print axioms ATL.Complexity.FlatSAT.respond
#print axioms ATL.Complexity.FlatSAT.forward
#print axioms ATL.Complexity.FlatSAT.transmit
#print axioms ATL.Complexity.FlatSAT.send
#print axioms ATL.Complexity.FlatSAT.readyAt
#print axioms ATL.Complexity.FlatSAT.rejectMove
#print axioms ATL.Complexity.FlatSAT.tableStep
#print axioms ATL.Complexity.FlatSAT.childTruth
#print axioms ATL.Complexity.FlatSAT.rootTruth
#print axioms ATL.Complexity.FlatSAT.backward
#print axioms ATL.Complexity.FlatSAT.criterion
#print axioms ATL.Complexity.FlatSAT.parse
#print axioms ATL.Complexity.FlatSAT.framed
#print axioms ATL.Complexity.FlatSAT.onShape
#print axioms ATL.Complexity.FlatSAT.decide_iff
#print axioms ATL.Complexity.FlatSAT.ports
#print axioms ATL.Complexity.FlatSAT.physical
#print axioms ATL.Complexity.FlatSAT.quantify
#print axioms ATL.Complexity.FlatSAT.membership
#print axioms ATL.Complexity.FlatSAT.complete
#print axioms ATL.Complexity.FlatSAT.Temporal.earliest
#print axioms ATL.Complexity.FlatSAT.Temporal.event
#print axioms ATL.Complexity.FlatSAT.Temporal.moment
#print axioms ATL.Complexity.FlatSAT.Temporal.schedule
#print axioms ATL.Complexity.FlatSAT.Temporal.always_iff
#print axioms ATL.Complexity.FlatSAT.Temporal.release_iff
#print axioms ATL.Complexity.FlatSAT.Temporal.retain
#print axioms ATL.Complexity.FlatSAT.Temporal.short_iff
#print axioms ATL.Complexity.FlatSAT.Temporal.finiteWatch
#print axioms ATL.Complexity.FlatSAT.Temporal.sampleAll
#print axioms ATL.Complexity.FlatSAT.Temporal.count
#print axioms ATL.Complexity.FlatSAT.Temporal.legal_of
#print axioms ATL.Complexity.FlatSAT.Temporal.replay
#print axioms ATL.Complexity.FlatSAT.Temporal.concur
#print axioms ATL.Complexity.FlatSAT.Temporal.nextMem
#print axioms ATL.Complexity.FlatSAT.Temporal.binaryMem
#print axioms ATL.Complexity.FlatSAT.Temporal.alwaysBody
#print axioms ATL.Complexity.FlatSAT.Temporal.untilBody
#print axioms ATL.Complexity.FlatSAT.Temporal.prop_flat
#print axioms ATL.Complexity.FlatSAT.Temporal.flat_iff
#print axioms ATL.Complexity.FlatSAT.Temporal.kind_binary
#print axioms ATL.Complexity.FlatSAT.Temporal.original
#print axioms ATL.Complexity.FlatSAT.Temporal.sense_eq
#print axioms ATL.Complexity.FlatSAT.Temporal.strategic
#print axioms ATL.Complexity.FlatSAT.Temporal.included
#print axioms ATL.Complexity.FlatSAT.Temporal.member_owner
#print axioms ATL.Complexity.FlatSAT.Temporal.shared
#print axioms ATL.Complexity.FlatSAT.Temporal.respond
#print axioms ATL.Complexity.FlatSAT.Temporal.ribbon_cons
#print axioms ATL.Complexity.FlatSAT.Temporal.ribbon_length
#print axioms ATL.Complexity.FlatSAT.Temporal.ribbon_row
#print axioms ATL.Complexity.FlatSAT.Temporal.unary
#print axioms ATL.Complexity.FlatSAT.Temporal.respect
#print axioms ATL.Complexity.FlatSAT.Temporal.operands
#print axioms ATL.Complexity.FlatSAT.Temporal.window
#print axioms ATL.Complexity.FlatSAT.Temporal.recorded
#print axioms ATL.Complexity.FlatSAT.Temporal.recordLabel
#print axioms ATL.Complexity.FlatSAT.Temporal.recordValue
#print axioms ATL.Complexity.FlatSAT.Temporal.coherent_record
#print axioms ATL.Complexity.FlatSAT.Temporal.preserve
#print axioms ATL.Complexity.FlatSAT.Temporal.forward
#print axioms ATL.Complexity.FlatSAT.Temporal.tight_original
#print axioms ATL.Complexity.FlatSAT.Temporal.follows
#print axioms ATL.Complexity.FlatSAT.Temporal.force
#print axioms ATL.Complexity.FlatSAT.Temporal.readyAt
#print axioms ATL.Complexity.FlatSAT.Temporal.rejectMove
#print axioms ATL.Complexity.FlatSAT.Temporal.enforce
#print axioms ATL.Complexity.FlatSAT.Temporal.proposition
#print axioms ATL.Complexity.FlatSAT.Temporal.rowTruth
#print axioms ATL.Complexity.FlatSAT.Temporal.maskedTruth
#print axioms ATL.Complexity.FlatSAT.Temporal.rootTruth
#print axioms ATL.Complexity.FlatSAT.Temporal.construct
#print axioms ATL.Complexity.FlatSAT.Temporal.backward
#print axioms ATL.Complexity.FlatSAT.Temporal.onInput
#print axioms ATL.Complexity.FlatSAT.Temporal.criterion
#print axioms ATL.Complexity.FlatSAT.Temporal.onShape
#print axioms ATL.Complexity.FlatSAT.Temporal.decide_iff
#print axioms ATL.Complexity.FlatSAT.Temporal.maskTest
#print axioms ATL.Complexity.FlatSAT.Temporal.rhsRead
#print axioms ATL.Complexity.FlatSAT.Temporal.syntaxTest
#print axioms ATL.Complexity.FlatSAT.Temporal.rows
#print axioms ATL.Complexity.FlatSAT.Temporal.atTest
#print axioms ATL.Complexity.FlatSAT.Temporal.selectTest
#print axioms ATL.Complexity.FlatSAT.Temporal.signTest
#print axioms ATL.Complexity.FlatSAT.Temporal.timeTest
#print axioms ATL.Complexity.FlatSAT.Temporal.globalTest
#print axioms ATL.Complexity.FlatSAT.Temporal.inspectTest
#print axioms ATL.Complexity.FlatSAT.Temporal.obeyTest
#print axioms ATL.Complexity.FlatSAT.Temporal.acceptTest
#print axioms ATL.Complexity.FlatSAT.Temporal.ports
#print axioms ATL.Complexity.FlatSAT.Temporal.physical
#print axioms ATL.Complexity.FlatSAT.Temporal.quantify
#print axioms ATL.Complexity.FlatSAT.Temporal.membership
#print axioms ATL.Complexity.FlatSAT.Temporal.same
#print axioms ATL.Complexity.FlatSAT.Temporal.includedX
#print axioms ATL.Complexity.FlatSAT.Temporal.onX
#print axioms ATL.Complexity.FlatSAT.Temporal.print_iff
#print axioms ATL.Complexity.FlatSAT.Temporal.hardness
#print axioms ATL.Complexity.FlatSAT.Temporal.complete
#print axioms ATL.Complexity.FlatSAT.Temporal.prop_read
#print axioms ATL.Complexity.FlatSAT.Temporal.paper_read
#print axioms ATL.Complexity.FlatSAT.Temporal.uses_read
#print axioms ATL.Complexity.FlatSAT.Temporal.prop_pack
#print axioms ATL.Complexity.FlatSAT.Temporal.paper_pack
#print axioms ATL.Complexity.FlatSAT.Temporal.uses_pack
#print axioms ATL.Complexity.FlatSAT.Temporal.members_image
#print axioms ATL.Complexity.FlatSAT.Temporal.wide
#print axioms ATL.Complexity.FlatSAT.Temporal.rename_pack
#print axioms ATL.Complexity.FlatSAT.Temporal.sameSupport
#print axioms ATL.Complexity.FlatSAT.Temporal.decoded
#print axioms ATL.Complexity.FlatSAT.Temporal.canonical
#print axioms ATL.Complexity.FlatSAT.Temporal.prop_translate
#print axioms ATL.Complexity.FlatSAT.Temporal.paper_translate
#print axioms ATL.Complexity.FlatSAT.Temporal.uses_translate
#print axioms ATL.Complexity.FlatSAT.Temporal.release_bottom
#print axioms ATL.Complexity.FlatSAT.Temporal.translate_eq
#print axioms ATL.Complexity.FlatSAT.Temporal.originalComplete
#print axioms ATL.Complexity.FlatSAT.Temporal.paperComplete
#print axioms ATL.Complexity.FlatSAT.Temporal.finiteWitness
#print axioms ATL.Complexity.Marker.depthSmall
#print axioms ATL.Complexity.Marker.small
#print axioms ATL.Complexity.Marker.Reach.trans
#print axioms ATL.Complexity.Marker.agStep
#print axioms ATL.Complexity.Marker.ag_iff
#print axioms ATL.Complexity.Marker.forward
#print axioms ATL.Complexity.Marker.back
#print axioms ATL.Complexity.Marker.transfer
#print axioms ATL.Complexity.Marker.stability
#print axioms ATL.Complexity.Marker.recover
#print axioms ATL.Complexity.Marker.reflect
#print axioms ATL.Complexity.Marker.bitLeft
#print axioms ATL.Complexity.Marker.bitRight
#print axioms ATL.Complexity.Marker.realLeft
#print axioms ATL.Complexity.Marker.realRight
#print axioms ATL.Complexity.Marker.nextRight
#print axioms ATL.Complexity.Marker.depthRight
#print axioms ATL.Complexity.Marker.label
#print axioms ATL.Complexity.Marker.invariant
#print axioms ATL.Complexity.Marker.link
#print axioms ATL.Complexity.Marker.Reach.send
#print axioms ATL.Complexity.Marker.number_iff
#print axioms ATL.Complexity.Marker.expand
#print axioms ATL.Complexity.Marker.correct
#print axioms ATL.Complexity.Marker.onCode
#print axioms ATL.Complexity.Marker.word
#print axioms ATL.Complexity.Marker.shift
#print axioms ATL.Complexity.Marker.consume
#print axioms ATL.Complexity.Marker.done
#print axioms ATL.Complexity.Marker.scan_eq
#print axioms ATL.Complexity.Marker.emit
#print axioms ATL.Complexity.Marker.glue
#print axioms ATL.Complexity.Marker.both_bits
#print axioms ATL.Complexity.Marker.repeatTick
#print axioms ATL.Complexity.Marker.prefixBits
#print axioms ATL.Complexity.Marker.leaf_eq
#print axioms ATL.Complexity.Marker.printTree
#print axioms ATL.Complexity.Marker.leafEmit
#print axioms ATL.Complexity.Marker.chooseWord
#print axioms ATL.Complexity.Marker.chunkEmit
#print axioms ATL.Complexity.Marker.nextMem
#print axioms ATL.Complexity.Marker.emptyMask
#print axioms ATL.Complexity.Marker.clean
#print axioms ATL.Complexity.Marker.valid
#print axioms ATL.Complexity.Marker.codeFields
#print axioms ATL.Complexity.Marker.passed_iff
#print axioms ATL.Complexity.Marker.test
#print axioms ATL.Complexity.Marker.writes
#print axioms ATL.Complexity.Marker.exactCode
#print axioms ATL.Complexity.Marker.reject
#print axioms ATL.Complexity.Marker.timed
#print axioms ATL.Complexity.Marker.correctness
#print axioms ATL.Complexity.Marker.reduction
#print axioms ATL.Complexity.Marker.Single.read
#print axioms ATL.Complexity.Marker.Single.successBoth
#print axioms ATL.Complexity.Marker.Single.failureBoth
#print axioms ATL.Complexity.Marker.Single.headers
#print axioms ATL.Complexity.Marker.Single.spec
#print axioms ATL.Complexity.Marker.Single.decision
#print axioms ATL.Complexity.Marker.Single.membership
#print axioms ATL.Complexity.Marker.Single.onSerial
#print axioms ATL.Complexity.Marker.Single.one_iff
#print axioms ATL.Complexity.Marker.Single.transferOne
#print axioms ATL.Complexity.Marker.Single.reduction
#print axioms ATL.Complexity.Marker.Single.limit
#print axioms ATL.Complexity.Marker.Single.bill
#print axioms ATL.Complexity.Marker.Single.stages
#print axioms ATL.Complexity.Marker.Single.pipeline_iff
#print axioms ATL.Complexity.Marker.Single.pipeline_eq
#print axioms ATL.Complexity.Marker.Single.complete_of_joined
#print axioms ATL.Complexity.Marker.Single.appendText
#print axioms ATL.Complexity.Marker.Single.andText
#print axioms ATL.Complexity.Marker.Single.xText
#print axioms ATL.Complexity.Marker.Single.gText
#print axioms ATL.Complexity.Marker.Single.guardText
#print axioms ATL.Complexity.Marker.Single.repeated
#print axioms ATL.Complexity.Marker.Single.headText
#print axioms ATL.Complexity.Marker.Single.leaf_eq
#print axioms ATL.Complexity.Marker.Single.emitTree
#print axioms ATL.Complexity.Marker.Single.fragmentEmit
#print axioms ATL.Complexity.Marker.Single.directEmit
#print axioms ATL.Complexity.Marker.Single.direct_eq
#print axioms ATL.Complexity.Marker.Single.join_of_port

-- SAT-022. A marked read-only input, a one-sided work tape and output.
#print axioms ATL.Complexity.StackPort.Cursor.scanned
#print axioms ATL.Complexity.StackPort.Cursor.advance
#print axioms ATL.Complexity.StackPort.Work.initial
#print axioms ATL.Complexity.StackPort.Work.current
#print axioms ATL.Complexity.StackPort.Work.advance
#print axioms ATL.Complexity.StackPort.write
#print axioms ATL.Complexity.StackPort.stripes
#print axioms ATL.Complexity.StackPort.effect
#print axioms ATL.Complexity.StackPort.step
#print axioms ATL.Complexity.StackPort.seed
#print axioms ATL.Complexity.StackPort.simulate
#print axioms ATL.Complexity.StackPort.finish
#print axioms ATL.Complexity.StackPort.output
#print axioms ATL.Complexity.StackPort.target
#print axioms ATL.Complexity.Marker.Single.sourcePort
#print axioms ATL.Complexity.Marker.Single.joined
#print axioms ATL.Complexity.Marker.Single.timedPipeline
#print axioms ATL.Complexity.Marker.Single.singleRun
#print axioms ATL.Complexity.Marker.Single.complete

-- SAT-023. Finite plans, temporal sampling and a binary writer.
#print axioms ATL.Block.compose_pre
#print axioms ATL.Block.plans_pre
#print axioms ATL.Block.pair
#print axioms ATL.Block.tables
#print axioms ATL.Block.plans_listed
#print axioms ATL.Block.finite_plans
#print axioms ATL.Block.iter_fixed
#print axioms ATL.Block.Least.sample
#print axioms ATL.Block.Greatest.sample
#print axioms ATL.Block.Least.transfer
#print axioms ATL.Block.Greatest.transfer
#print axioms ATL.Block.safe_fixed
#print axioms ATL.Block.until_fixed
#print axioms ATL.Block.safe_mono
#print axioms ATL.Block.until_mono
#print axioms ATL.Block.inside
#print axioms ATL.Block.Sample.next
#print axioms ATL.Block.Sample.always
#print axioms ATL.Block.Sample.until
#print axioms ATL.Block.xs_eq
#print axioms ATL.Block.truth
#print axioms ATL.Block.all_next
#print axioms ATL.Block.scheduled
#print axioms ATL.Block.power_map
#print axioms ATL.Block.boundaries
#print axioms ATL.Block.decoding
#print axioms ATL.Block.recover
#print axioms ATL.Block.inverse
#print axioms ATL.Block.interior
#print axioms ATL.Block.last
#print axioms ATL.Block.marked
#print axioms ATL.Block.arranged
#print axioms ATL.Block.framed
#print axioms ATL.Block.march
#print axioms ATL.Block.round
#print axioms ATL.Block.sampling
#print axioms ATL.Block.painted
#print axioms ATL.Block.encode
#print axioms ATL.Block.equivalent
#print axioms ATL.Block.Input.members
#print axioms ATL.Block.Input.conjunction
#print axioms ATL.Block.Input.implication
#print axioms ATL.Block.Input.marked
#print axioms ATL.Block.Input.repeated
#print axioms ATL.Block.Input.checked
#print axioms ATL.Block.Input.rooted
#print axioms ATL.Block.Input.mapped
#print axioms ATL.Block.Input.exactTree
#print axioms ATL.Block.Input.correct
#print axioms ATL.Block.xs_size
#print axioms ATL.Block.check_size
#print axioms ATL.Block.frame_size
#print axioms ATL.Block.code_size
#print axioms ATL.Block.size
#print axioms ATL.Complexity.BlockWriter.glue
#print axioms ATL.Complexity.BlockWriter.disj
#print axioms ATL.Complexity.BlockWriter.neg
#print axioms ATL.Complexity.BlockWriter.conj
#print axioms ATL.Complexity.BlockWriter.imp
#print axioms ATL.Complexity.BlockWriter.nextBits
#print axioms ATL.Complexity.BlockWriter.alwaysBits
#print axioms ATL.Complexity.BlockWriter.untilBits
#print axioms ATL.Complexity.BlockWriter.repeated
#print axioms ATL.Complexity.BlockWriter.zeros
#print axioms ATL.Complexity.BlockWriter.headText
#print axioms ATL.Complexity.BlockWriter.checkText
#print axioms ATL.Complexity.BlockWriter.layout
#print axioms ATL.Complexity.BlockWriter.payload
#print axioms ATL.Complexity.BlockWriter.scan_eq
#print axioms ATL.Complexity.BlockWriter.exactCode
#print axioms ATL.Complexity.BlockWriter.emit
#print axioms ATL.Complexity.BlockWriter.copyEmit
#print axioms ATL.Complexity.BlockWriter.blankEmit
#print axioms ATL.Complexity.BlockWriter.andEmit
#print axioms ATL.Complexity.BlockWriter.beginEmit
#print axioms ATL.Complexity.BlockWriter.preambleEmit
#print axioms ATL.Complexity.BlockWriter.pieceEmit
#print axioms ATL.Complexity.BlockWriter.directEmit
#print axioms ATL.Complexity.BlockWriter.writes
#print axioms ATL.Complexity.BlockWriter.reject
#print axioms ATL.Complexity.BlockWriter.timed
#print axioms ATL.Complexity.BlockWriter.onTree
#print axioms ATL.Complexity.BlockWriter.canonical
#print axioms ATL.Complexity.BlockWriter.fixed_iff
#print axioms ATL.Complexity.BlockWriter.reduction
#print axioms ATL.Complexity.BlockWriter.supplied

-- One-letter endpoints. Arbitrary names, explicit bit bounds and primitive syntax.
#print axioms ATL.Block.xs_support
#print axioms ATL.Block.quiet
#print axioms ATL.Block.support
#print axioms ATL.Block.finite
#print axioms ATL.Block.named_iff
#print axioms ATL.Block.named_size
#print axioms ATL.Block.named_support
#print axioms ATL.Block.Paper.lower_size
#print axioms ATL.Block.Paper.raise_size
#print axioms ATL.Block.Paper.lower_truth
#print axioms ATL.Block.Paper.raise_truth
#print axioms ATL.Block.Paper.lower_sat
#print axioms ATL.Block.Paper.raise_sat
#print axioms ATL.Block.Paper.equivalent
#print axioms ATL.Block.Paper.length
#print axioms ATL.Block.Paper.members
#print axioms ATL.Block.Paper.wire_size
#print axioms ATL.Block.Paper.wire_truth
#print axioms ATL.Block.Paper.wire_sat
#print axioms ATL.Block.Paper.parse_wire
#print axioms ATL.Block.Paper.wire_injective
#print axioms ATL.Block.Paper.mask_members
#print axioms ATL.Block.Paper.wire_parse
#print axioms ATL.Complexity.BlockWriter.budget
#print axioms ATL.Complexity.BlockWriter.encoded
#print axioms ATL.Complexity.BlockWriter.length
#print axioms ATL.Complexity.BlockWriter.Primitive.atom
#print axioms ATL.Complexity.BlockWriter.Primitive.read
#print axioms ATL.Complexity.BlockWriter.Primitive.tokenEmit
#print axioms ATL.Complexity.BlockWriter.Primitive.headerEmit
#print axioms ATL.Complexity.BlockWriter.Primitive.prepareEmit
#print axioms ATL.Complexity.BlockWriter.Primitive.prepared
#print axioms ATL.Complexity.BlockWriter.Primitive.timed
#print axioms ATL.Complexity.BlockWriter.Primitive.onTree
#print axioms ATL.Complexity.BlockWriter.Primitive.sat
#print axioms ATL.Complexity.BlockWriter.Primitive.paper
#print axioms ATL.Complexity.BlockWriter.Primitive.correct
#print axioms ATL.Complexity.BlockWriter.Primitive.embedding
#print axioms ATL.Complexity.BlockWriter.Primitive.noNeg
#print axioms ATL.Complexity.BlockWriter.Primitive.validTree
#print axioms ATL.Complexity.BlockWriter.Primitive.validWord
#print axioms ATL.Complexity.BlockWriter.Primitive.reading
#print axioms ATL.Complexity.BlockWriter.Primitive.totalTimed
#print axioms ATL.Complexity.BlockWriter.Primitive.total_eq
#print axioms ATL.Complexity.BlockWriter.Primitive.total_iff
#print axioms ATL.Complexity.BlockWriter.Primitive.reduction
#print axioms ATL.Complexity.BlockWriter.singleton_eq
#print axioms ATL.Complexity.BlockWriter.complete
#print axioms ATL.Complexity.BlockWriter.arbitrary
#print axioms ATL.Complexity.BlockWriter.embedding
#print axioms ATL.Complexity.BlockWriter.wideSupport
#print axioms ATL.Complexity.BlockWriter.decodedRun

-- ATL27-08. SingleArena through SingleReading.
#print axioms ATL.SingleArena.Arena.actions
#print axioms ATL.SingleArena.Arena.legal
#print axioms ATL.SingleArena.Arena.next_iff
#print axioms ATL.SingleArena.Arena.strategies
#print axioms ATL.SingleArena.Arena.truth
#print axioms ATL.SingleArena.step
#print axioms ATL.SingleArena.force
#print axioms ATL.SingleArena.numbered_truth
#print axioms ATL.SingleArena.finiteMenus
#print axioms ATL.SingleArena.embedding
#print axioms ATL.SingleArena.revalue
#print axioms ATL.SingleArena.fresh
#print axioms ATL.SingleArena.printed_iff
#print axioms ATL.SingleArena.original
#print axioms ATL.Complexity.SingleLanguage.agrees
#print axioms ATL.Complexity.SingleLanguage.complete
#print axioms ATL.Complexity.SingleLanguage.decoded
#print axioms ATL.Complexity.SingleLanguage.preserves
#print axioms ATL.Complexity.StackPort.loaded
#print axioms ATL.Complexity.StackPort.forwarded
#print axioms ATL.Complexity.StackPort.feed
#print axioms ATL.Complexity.StackPort.observe
#print axioms ATL.Complexity.StackPort.dominates
#print axioms ATL.Complexity.StackPort.cost
#print axioms ATL.Complexity.StackPort.physical
#print axioms ATL.Complexity.StackPort.preimage
#print axioms ATL.Complexity.SingleLiteral.occurs
#print axioms ATL.Complexity.SingleLiteral.visit
#print axioms ATL.Complexity.SingleLiteral.check
#print axioms ATL.Complexity.SingleLiteral.guardTest
#print axioms ATL.Complexity.SingleLiteral.timed
#print axioms ATL.Complexity.SingleLiteral.correct
#print axioms ATL.Complexity.SingleLiteral.membership
#print axioms ATL.Complexity.SingleLiteral.injective
#print axioms ATL.Complexity.SingleLiteral.onTree
#print axioms ATL.Complexity.SingleLiteral.onRaised
#print axioms ATL.Complexity.SingleLiteral.shape
#print axioms ATL.Complexity.SingleLiteral.wrong
#print axioms ATL.Complexity.SingleLiteral.trailing

-- ATL27-08. LiteralMachine through LiteralComplete.
#print axioms ATL.Complexity.LiteralMachine.copyBit
#print axioms ATL.Complexity.LiteralMachine.copying
#print axioms ATL.Complexity.LiteralMachine.save
#print axioms ATL.Complexity.LiteralMachine.leaf
#print axioms ATL.Complexity.LiteralMachine.insert
#print axioms ATL.Complexity.LiteralMachine.resume
#print axioms ATL.Complexity.LiteralMachine.stop
#print axioms ATL.Complexity.LiteralMachine.terminal
#print axioms ATL.Complexity.LiteralMachine.Renders.prepend
#print axioms ATL.Complexity.LiteralMachine.Renders.suffix
#print axioms ATL.Complexity.LiteralMachine.Renders.pair
#print axioms ATL.Complexity.LiteralMachine.Renders.done
#print axioms ATL.Complexity.LiteralMachine.render
#print axioms ATL.Complexity.LiteralMachine.payload
#print axioms ATL.Complexity.LiteralMachine.whole
#print axioms ATL.Complexity.LiteralMachine.scanned
#print axioms ATL.Complexity.LiteralMachine.copyEmit
#print axioms ATL.Complexity.LiteralMachine.pieceEmit
#print axioms ATL.Complexity.LiteralMachine.streamEmit
#print axioms ATL.Complexity.LiteralMachine.onTree
#print axioms ATL.Complexity.LiteralMachine.packed
#print axioms ATL.Complexity.LiteralMachine.readyTree
#print axioms ATL.Complexity.LiteralMachine.Renders.result_eq
#print axioms ATL.Complexity.LiteralMachine.exact
#print axioms ATL.Complexity.LiteralMachine.reject
#print axioms ATL.Complexity.LiteralMachine.execute
#print axioms ATL.Complexity.LiteralMachine.emit
#print axioms ATL.Complexity.LiteralMachine.timed
#print axioms ATL.Complexity.LiteralMachine.nonempty
#print axioms ATL.Complexity.LiteralMachine.after
#print axioms ATL.Complexity.LiteralMachine.correct
#print axioms ATL.Complexity.LiteralMachine.reduction
#print axioms ATL.Complexity.LiteralMachine.lift
#print axioms ATL.Complexity.SingleLiteral.raised
#print axioms ATL.Complexity.SingleLiteral.expanded
#print axioms ATL.Complexity.SingleLiteral.support
#print axioms ATL.Complexity.SingleLiteral.image_sat
#print axioms ATL.Complexity.SingleLiteral.expanded_size
#print axioms ATL.Complexity.SingleLiteral.image_size
#print axioms ATL.Complexity.SingleLiteral.complete
#print axioms ATL.Complexity.SingleLiteral.singleRun
#print axioms ATL.Complexity.SingleLiteral.translate_timed
#print axioms ATL.Complexity.SingleLiteral.translate_tree
#print axioms ATL.Complexity.SingleLiteral.allWords
#print axioms ATL.Complexity.SingleLiteral.reduction
#print axioms ATL.Complexity.SingleLiteral.embedding

-- ATL27-08. SparsePackets through SparseLength.
#print axioms ATL.Complexity.Sparse.consPacket
#print axioms ATL.Complexity.Sparse.unique
#print axioms ATL.Complexity.Sparse.padded
#print axioms ATL.Complexity.Sparse.recover
#print axioms ATL.Complexity.Sparse.complete
#print axioms ATL.Complexity.Sparse.extract
#print axioms ATL.Complexity.Sparse.inverse
#print axioms ATL.Complexity.Sparse.position
#print axioms ATL.Complexity.Sparse.first
#print axioms ATL.Complexity.Sparse.atomField
#print axioms ATL.Complexity.Sparse.number_bits
#print axioms ATL.Complexity.Sparse.bits_number
#print axioms ATL.Complexity.Sparse.digit_bound
#print axioms ATL.Complexity.Sparse.name_length
#print axioms ATL.Complexity.Sparse.names
#print axioms ATL.Complexity.Sparse.nodes_eq
#print axioms ATL.Complexity.Sparse.rename_nodes
#print axioms ATL.Complexity.Sparse.rename_inverse
#print axioms ATL.Complexity.Sparse.restore
#print axioms ATL.Complexity.Sparse.pull
#print axioms ATL.Complexity.Sparse.sat
#print axioms ATL.Complexity.Sparse.layout
#print axioms ATL.Complexity.Sparse.compress_eq
#print axioms ATL.Complexity.Sparse.emptyBit
#print axioms ATL.Complexity.Sparse.emitField
#print axioms ATL.Complexity.Sparse.compressEmit
#print axioms ATL.Complexity.Sparse.mentions
#print axioms ATL.Complexity.Sparse.support
#print axioms ATL.Complexity.Sparse.equivalent
#print axioms ATL.Complexity.Sparse.size
#print axioms ATL.Complexity.Sparse.exact
#print axioms ATL.Complexity.Sparse.timed
#print axioms ATL.Complexity.Sparse.embedding
#print axioms ATL.Complexity.Sparse.positions
#print axioms ATL.Complexity.Sparse.onTree
#print axioms ATL.Complexity.Sparse.identity
#print axioms ATL.Complexity.Sparse.selection
#print axioms ATL.Complexity.Sparse.chooseNat
#print axioms ATL.Complexity.Sparse.fetchEmit
#print axioms ATL.Complexity.Sparse.pieceEmit
#print axioms ATL.Complexity.Sparse.scanEmit
#print axioms ATL.Complexity.Sparse.reconstructEmit
#print axioms ATL.Complexity.Sparse.checkEmit
#print axioms ATL.Complexity.Sparse.totalTimed
#print axioms ATL.Complexity.Sparse.total_tree
#print axioms ATL.Complexity.Sparse.valid
#print axioms ATL.Complexity.Sparse.readSource
#print axioms ATL.Complexity.Sparse.allWords
#print axioms ATL.Complexity.Sparse.reduction
#print axioms ATL.Complexity.Sparse.membership
#print axioms ATL.Complexity.Sparse.raw_injective
#print axioms ATL.Complexity.Sparse.injective
#print axioms ATL.Complexity.Sparse.joined
#print axioms ATL.Complexity.Sparse.payload
#print axioms ATL.Complexity.Sparse.length
#print axioms ATL.Complexity.Sparse.onInput

-- ATL27-08. SingleGuard through SparseRuns.
#print axioms ATL.SingleArena.Guard.splitBoth
#print axioms ATL.SingleArena.Guard.step
#print axioms ATL.SingleArena.Guard.persist
#print axioms ATL.SingleArena.Guard.positive
#print axioms ATL.SingleArena.Guard.obstruction
#print axioms ATL.SingleArena.Guard.impossible
#print axioms ATL.SingleArena.Guard.guarded
#print axioms ATL.SingleArena.Guard.unguarded
#print axioms ATL.SingleArena.Guard.contrast
#print axioms ATL.Complexity.Sparse.usesBit
#print axioms ATL.Complexity.Sparse.identify
#print axioms ATL.Complexity.Sparse.found
#print axioms ATL.Complexity.Sparse.policy
#print axioms ATL.Complexity.Sparse.isName
#print axioms ATL.Complexity.Sparse.pairs
#print axioms ATL.Complexity.Sparse.hasName
#print axioms ATL.Complexity.Sparse.policyTest
#print axioms ATL.Complexity.Sparse.onSingle
#print axioms ATL.Complexity.Sparse.filterTimed
#print axioms ATL.Complexity.Sparse.filterCorrect
#print axioms ATL.Complexity.Sparse.singleUpper
#print axioms ATL.Complexity.Sparse.unused
#print axioms ATL.Complexity.Sparse.unchanged
#print axioms ATL.Complexity.Sparse.sole
#print axioms ATL.Complexity.Sparse.oneTree
#print axioms ATL.Complexity.Sparse.erase
#print axioms ATL.Complexity.Sparse.printedWord
#print axioms ATL.Complexity.Sparse.printAfter
#print axioms ATL.Complexity.Sparse.singleRun
#print axioms ATL.Complexity.Sparse.singleHard
#print axioms ATL.Complexity.Sparse.singleComplete
#print axioms ATL.Complexity.Sparse.fullHard
#print axioms ATL.Complexity.Sparse.fullComplete
#print axioms ATL.Complexity.Sparse.alternative
#print axioms ATL.Complexity.Sparse.translateTimed
#print axioms ATL.Complexity.Sparse.playerCount
#print axioms ATL.Complexity.Sparse.playerTree
#print axioms ATL.Complexity.Sparse.output
#print axioms ATL.Complexity.Sparse.selfCorrect
#print axioms ATL.Complexity.Sparse.selfReduction
#print axioms ATL.Complexity.Sparse.lower
#print axioms ATL.Complexity.Sparse.upper
#print axioms ATL.Complexity.Sparse.monotone
#print axioms ATL.Complexity.Sparse.targetSpec
#print axioms ATL.Complexity.Sparse.bitsBound
#print axioms ATL.Complexity.Sparse.uniform
#print axioms ATL.Complexity.Sparse.translate_tree
#print axioms ATL.Complexity.Sparse.satisfaction
#print axioms ATL.Complexity.Sparse.selfEmbedding
#print axioms ATL.Complexity.Sparse.nonempty
#print axioms ATL.Complexity.Sparse.rejected
#print axioms ATL.Complexity.Sparse.domain
#print axioms ATL.Complexity.Sparse.Masks.none
#print axioms ATL.Complexity.Sparse.Masks.more
#print axioms ATL.Complexity.Sparse.Masks.stretch
#print axioms ATL.Complexity.Sparse.Masks.silent
#print axioms ATL.Complexity.Sparse.Masks.blocks
#print axioms ATL.Complexity.Sparse.Masks.raised
#print axioms ATL.Complexity.Sparse.Masks.expanded
#print axioms ATL.Complexity.Sparse.Masks.renamed
#print axioms ATL.Complexity.Sparse.Masks.literal
#print axioms ATL.Complexity.Sparse.Masks.exact
#print axioms ATL.Complexity.Sparse.Reader.ok
#print axioms ATL.Complexity.Sparse.Reader.sound
#print axioms ATL.Complexity.Sparse.Reader.group_ok
#print axioms ATL.Complexity.Sparse.Reader.group_sound
#print axioms ATL.Complexity.Sparse.Reader.step_sound
#print axioms ATL.Complexity.Sparse.Reader.stack_sound
#print axioms ATL.Complexity.Sparse.Reader.stack_ok
#print axioms ATL.Complexity.Sparse.Reader.ok_tree
#print axioms ATL.Complexity.Sparse.Reader.exact
#print axioms ATL.Complexity.Sparse.Reader.all
#print axioms ATL.Complexity.Sparse.Reader.one
#print axioms ATL.Complexity.Sparse.Reader.player
#print axioms ATL.Complexity.Sparse.Reader.concat
#print axioms ATL.Complexity.Sparse.Reader.suffix
#print axioms ATL.Complexity.Sparse.Reader.prefixFree
#print axioms ATL.Complexity.Sparse.Reader.trailing
#print axioms ATL.Complexity.Sparse.Reader.domain
#print axioms ATL.Complexity.Sparse.Reader.reduction
#print axioms ATL.Complexity.Sparse.Reader.hardness
