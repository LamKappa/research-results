import Candidate.Offline2087.Final
import Candidate.Offline2087.RBounds
import Candidate.Offline2087.RJoin
import Candidate.Offline2087.SlopeSides
import Candidate.Offline2087.Waiting

/-! Offline single-vehicle release-time TSP. The joint result is
Offline2087.three_windows. The directly expanded rational statement is
Offline2087.offline_closed. Resource bounds and prices are exact. -/

/- Main existential theorem and the exact machine receipts. -/
#print axioms Offline2087.three_windows
#print axioms Offline2087.offline_closed
#print axioms Offline2087.threeWindows_spec
#print axioms Offline2087.full
#print axioms Offline2087.exact_output
#print axioms Offline2087.delivers
#print axioms Offline2087.descendant_variant
#print axioms Offline2087.alternate

/- Physical semantics and real service instants. -/
#print axioms Offline2087.optimum_characterization
#print axioms Offline2087.zero_output
#print axioms Offline2087.empty_output
#print axioms Offline2087.core_opt
#print axioms Offline2087.restore_full
#print axioms Offline2087.restore_cost
#print axioms Offline2087.transfer
#print axioms Offline2087.Time.attained
#print axioms Offline2087.Time.unrestricted
#print axioms Offline2087.Time.real_output
#print axioms Offline2087.continuous
#print axioms Offline2087.Waiting.correction
#print axioms Offline2087.Waiting.extra_wait

/- Bytes, fallback and root selection. -/
#print axioms Offline2087.input_fields
#print axioms Offline2087.input_length
#print axioms Offline2087.sameRun
#print axioms Offline2087.service_stamps
#print axioms Offline2087.tour_spec
#print axioms Offline2087.fallback_spec
#print axioms Offline2087.backup_machine
#print axioms Offline2087.benchmark
#print axioms Offline2087.selected_valid
#print axioms Offline2087.root_to_machine

/- Flow and time allocation. -/
#print axioms Offline2087.Ports.valid
#print axioms Offline2087.Ports.program
#print axioms Offline2087.Offer.Flow.Data.static_order
#print axioms Offline2087.Color.System.exists_flow
#print axioms Offline2087.Color.System.solve_spec
#print axioms Offline2087.Color.Supplied.answer
#print axioms Offline2087.Color.System.Schedule.timed
#print axioms Offline2087.Channel.Layers.Timed.static
#print axioms Offline2087.Channel.genuine_table
#print axioms Offline2087.Channel.charged

/- Three windows, deletion, parity and selection. -/
#print axioms Offline2087.Window.three
#print axioms Offline2087.Window.genuine
#print axioms Offline2087.Offer.Flow.executed
#print axioms Offline2087.Payment.actual
#print axioms Offline2087.Payment.matching
#print axioms Offline2087.Offer.Arc.Opposite.estimate
#print axioms Offline2087.Offer.Board.fulfilled
#print axioms Offline2087.Offer.Flow.Data.minimum_height
#print axioms Offline2087.Channel.run_spec

/- Full price tables and the two real inequalities. -/
#print axioms Offline2087.Price.charge_column
#print axioms Offline2087.Price.full_grid
#print axioms Offline2087.Price.price_bound_all
#print axioms Offline2087.Tax.sum_bound
#print axioms Offline2087.Completion.reflects
#print axioms Offline2087.Completion.exact_max
#print axioms Offline2087.Completion.signed
#print axioms Offline2087.Completion.first_line
#print axioms Offline2087.Completion.second_line
#print axioms Offline2087.Tail.arithmetic
#print axioms Offline2087.Tail.scalar_height

/- Actual pre-walk, reconnections, return, (12) and (13). -/
#print axioms Offline2087.Orbit.outer_slices
#print axioms Offline2087.Pre.fee
#print axioms Offline2087.Town.Ready.contacts
#print axioms Offline2087.Town.Ready.earlier
#print axioms Offline2087.Roll.Long.average
#print axioms Offline2087.Roll.Long.returned
#print axioms Offline2087.Roll.Long.output
#print axioms Offline2087.Roll.Base.simple
#print axioms Offline2087.Tail.actual_branch
#print axioms Offline2087.Town.Ready.find12
#print axioms Offline2087.Town.Ready.twelve
#print axioms Offline2087.Town.Ready.record
#print axioms Offline2087.InputTown.record

/- Rounded instance, recursive tables, simultaneous suffixes and bit program. -/
#print axioms Offline2087.Lattice.round_tri
#print axioms Offline2087.Lattice.stamp_top
#print axioms Offline2087.Lattice.total_le
#print axioms Offline2087.Lattice.suffix_le
#print axioms Offline2087.Rent.Ground.Sound.growth
#print axioms Offline2087.Rent.Ground.Sound.edges
#print axioms Offline2087.Rent.Ground.alternatives
#print axioms Offline2087.Blocks.compose
#print axioms Offline2087.Blocks.Grid.retain
#print axioms Offline2087.Blocks.Trial.improved
#print axioms Offline2087.Blocks.bisect
#print axioms Offline2087.Blocks.all_steps
#print axioms Offline2087.Blocks.page_width
#print axioms Offline2087.Blocks.universal
#print axioms Offline2087.Blocks.Ctx.uniform
#print axioms Offline2087.Root.chosen
#print axioms Offline2087.Root.realize
#print axioms Offline2087.Root.represents_all
#print axioms Offline2087.Root.menu_code
#print axioms Offline2087.Root.first_allowed_iff
#print axioms Offline2087.Root.can_depart
#print axioms Offline2087.Root.first_allowed_code
#print axioms Offline2087.Root.release_ok
#print axioms Offline2087.Blocks.cover_all
#print axioms Offline2087.Blocks.full_table

/- Appendix A. Directed path comparison. -/
#print axioms Offline2087.Color.System.route_spec
#print axioms Offline2087.Channel.Layers.Balanced.best
#print axioms Offline2087.Priority.Request.Valid.result
#print axioms Offline2087.Priority.Task.guarantee
#print axioms Offline2087.Auxiliary.binary_auxiliaries

/- Appendix B. Split and restore old rows. -/
#print axioms Offline2087.Split.eliminated
#print axioms Offline2087.Split.record_program
#print axioms Offline2087.Split.restore_spec
#print axioms Offline2087.Auxiliary.Elimination.run
#print axioms Offline2087.Split.Inputs.result
#print axioms Offline2087.Split.Code.extend
#print axioms Offline2087.Split.Premises.extension
#print axioms Offline2087.Split.Code.expansion
#print axioms Offline2087.Auxiliary.Instance.extension
#print axioms Offline2087.Auxiliary.Many.extension

/- Appendix C. A single dominated convex combination. -/
#print axioms Offline2087.Dominance.dominated
#print axioms Offline2087.Completion.convex_join
#print axioms Offline2087.Completion.affordable_join

/- Appendix D. Realized quota walk and bit complexity. -/
#print axioms Offline2087.Growth.Instance.outcome
#print axioms Offline2087.Growth.Instance.history_properties
#print axioms Offline2087.Growth.adjacent_runs
#print axioms Offline2087.Quota.neighbors_suffice
#print axioms Offline2087.Quota.use_two
#print axioms Offline2087.Quota.physical
#print axioms Offline2087.Quota.Request.D1
#print axioms Offline2087.Program.Given.quota_walk
#print axioms Offline2087.Auxiliary.Window.D1
#print axioms Offline2087.Auxiliary.Plain.D1
#print axioms Offline2087.Quota.Request.Valid.succeeds
#print axioms Offline2087.Program.Given.solver

/- Appendix F. Optional price and full program. -/
#print axioms Offline2087.Follow.expectation
#print axioms Offline2087.Follow.report
#print axioms Offline2087.Follow.in_component
#print axioms Offline2087.Follow.best_of_two
#print axioms Offline2087.Follow.variant
#print axioms Offline2087.Follow.alternate
#print axioms Offline2087.Follow.unit_code
#print axioms Offline2087.Root.represents_allF
#print axioms Offline2087.Root.menu_codeF

/- Appendix D.5. Direct affine comparisons, two calls and exact critical price. -/
#print axioms Offline2087.Parametric.Trace.longer
#print axioms Offline2087.Parametric.Program.result
#print axioms Offline2087.Parametric.two_calls
#print axioms Offline2087.Parametric.total_calls
#print axioms Offline2087.Parametric.bounds
#print axioms Offline2087.Parametric.paired_runs
#print axioms Offline2087.Parametric.locally_fixed
#print axioms Offline2087.Parametric.isolated
#print axioms Offline2087.Parametric.exact_history
#print axioms Offline2087.Parametric.bit_search
#print axioms Offline2087.Parametric.direct_search
#print axioms Offline2087.Parametric.direct_window
#print axioms Offline2087.Parametric.both_sides
