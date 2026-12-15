import Candidate.Dispatch

/-! Evidence supplement. Run the original Audit.lean as well.
This file prints the independent dated model and checks the bridge
and each numbered statement against its actual transitive axioms. -/
#print OBP.Dispatch.Trip
#print OBP.Dispatch.Safe
#print OBP.Dispatch.Complete
#print OBP.Dispatch.Loaded
#print OBP.Dispatch.Achievable
#print OBP.Dispatch.optimum
#print OBP.Dispatch.Persists
#print OBP.Dispatch.Rule
#print OBP.Dispatch.Rule.count
#print OBP.Dispatch.Rule.bound
#print OBP.Dispatch.before
#print OBP.Dispatch.sent
#print OBP.Dispatch.live
#print OBP.Dispatch.seen
#print OBP.Dispatch.Receives
#print OBP.Dispatch.records
#print OBP.Dispatch.Agrees
#print OBP.Dispatch.Eligible
#print OBP.Dispatch.Due
#print OBP.Dispatch.scan
#print OBP.Dispatch.Rule.First
#print OBP.Dispatch.Exact
#print OBP.Dispatch.Targets
#print OBP.Paper.VolumeBound
#print OBP.Paper.AnyFit
#print OBP.Paper.OneExposed
#check OBP.Dispatch.representation
#check OBP.Dispatch.attainable
#check OBP.Dispatch.Rule.arrival
#check OBP.Dispatch.Rule.nonanticipation
#check OBP.Dispatch.optimum_spec
#check OBP.Dispatch.optimum_eq
#check OBP.Dispatch.Agrees.first
#check OBP.Dispatch.archive
#check OBP.Dispatch.implement
#check OBP.Paper.theorem1
#check OBP.Paper.theorem2
#check OBP.Paper.theorem3
#check OBP.Paper.lemma1
#check OBP.Paper.theorem4
#check OBP.Paper.theorem5
#check OBP.Paper.theorem6
#check OBP.Paper.theorem7
#check OBP.Paper.one_third
#check OBP.Paper.dispatch_targets

#print axioms OBP.Dispatch.Loaded.sound
#print axioms OBP.Dispatch.assign
#print axioms OBP.Dispatch.Complete.loaded
#print axioms OBP.Dispatch.Achievable.pack
#print axioms OBP.Dispatch.timetable
#print axioms OBP.Dispatch.least_schedule
#print axioms OBP.Dispatch.optimum_eq
#print axioms OBP.Dispatch.optimum_spec
#print axioms OBP.Dispatch.volume_le
#print axioms OBP.Dispatch.Persists.departed
#print axioms OBP.Dispatch.Persists.earlier
#print axioms OBP.Dispatch.live_iff
#print axioms OBP.Dispatch.tied
#print axioms OBP.Dispatch.Rule.nonanticipation
#print axioms OBP.Dispatch.Rule.offline
#print axioms OBP.Dispatch.Rule.cost_floor
#print axioms OBP.Dispatch.Complete.empty
#print axioms OBP.Dispatch.Persists.placement
#print axioms OBP.Dispatch.Rule.update
#print axioms OBP.Dispatch.Rule.arrival
#print axioms OBP.Dispatch.Agrees.count
#print axioms OBP.Dispatch.Agrees.bound
#print axioms OBP.Dispatch.Rule.erase_agrees
#print axioms OBP.Dispatch.Rule.erase_count
#print axioms OBP.Dispatch.Rule.erase_bound
#print axioms OBP.Dispatch.deadline_spec
#print axioms OBP.Dispatch.wait_persists
#print axioms OBP.Dispatch.Realize.complete
#print axioms OBP.Dispatch.Realize.agrees
#print axioms OBP.Dispatch.Realize.due
#print axioms OBP.Dispatch.representation
#print axioms OBP.Dispatch.eligible_iff
#print axioms OBP.Dispatch.scan_correct
#print axioms OBP.Dispatch.Agrees.first
#print axioms OBP.Dispatch.Rule.first_erase
#print axioms OBP.Dispatch.firstFit_ok
#print axioms OBP.Dispatch.firstFit_run
#print axioms OBP.Dispatch.wait_unique
#print axioms OBP.Dispatch.Agrees.dates
#print axioms OBP.Dispatch.present_iff
#print axioms OBP.Dispatch.attainable
#print axioms OBP.Dispatch.timed_lower
#print axioms OBP.Dispatch.timed_upper
#print axioms OBP.Dispatch.timed_exact
#print axioms OBP.Dispatch.unit_input
#print axioms OBP.Dispatch.archive
#print axioms OBP.Dispatch.implement
#print axioms OBP.Paper.any_fit_pairs
#print axioms OBP.Paper.strict_ratio
#print axioms OBP.Paper.theorem1
#print axioms OBP.Paper.theorem2
#print axioms OBP.Paper.theorem3
#print axioms OBP.Paper.lemma1
#print axioms OBP.Paper.theorem4
#print axioms OBP.Paper.theorem5
#print axioms OBP.Paper.theorem6
#print axioms OBP.Paper.theorem7
#print axioms OBP.Paper.one_third
#print axioms OBP.Paper.dispatch_targets
