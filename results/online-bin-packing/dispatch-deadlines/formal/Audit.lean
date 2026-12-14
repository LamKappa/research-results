import Candidate
open OBP OBP.EF
#print OBP.Item
#print OBP.Valid
#print OBP.Can
#print OBP.Step
#print OBP.Pack
#print OBP.opt
#print OBP.Lower
#print OBP.Upper
#print OBP.Guarantee
#print OBP.Online
#print OBP.EF.IsEF
#print OBP.EF.Move
#print OBP.EF.Before
#print OBP.EF.Upper
#print OBP.EF.Lower
#print OBP.EF.Sharp
#print OBP.EF.Micro
#print OBP.EF.Protected
#print OBP.EF.Three
#print OBP.EF.Classes
#print OBP.EF.Binary.Two
#print OBP.EF.Binary.Tie
#check OBP.EF.exact_EF
#check OBP.EF.structure_bound
#check OBP.EF.threshold_absolute
#check OBP.EF.threshold
#check OBP.EF.exact_three
#check OBP.EF.minimum_classes
#print axioms OBP.EF.upper
#print axioms OBP.EF.lower
#print axioms OBP.EF.sharp
#print axioms OBP.EF.exact_EF
#print axioms OBP.EF.structure_bound
#print axioms OBP.EF.exact_scales
#print axioms OBP.EF.threshold
#print axioms OBP.EF.threshold_absolute
#print axioms OBP.EF.Switch.bad
#print axioms OBP.EF.exact_micro
#print axioms OBP.EF.classes_bound
#print axioms OBP.EF.two_test_bound
#print axioms OBP.EF.rank3
#print axioms OBP.EF.exact_three
#print axioms OBP.EF.Binary.two_fail
#print axioms OBP.EF.Binary.Low.repeatable
#print axioms OBP.EF.Binary.High.repeatable
#print axioms OBP.EF.minimum_classes

#print OBP.EF.Batch.select
#print OBP.EF.Batch.Plain
#print OBP.EF.Batch.Label
#print OBP.EF.Batch.MinTest
#print OBP.EF.Batch.smallest
#check OBP.EF.Batch.minima_characterization
#check OBP.EF.Batch.contrast
#check OBP.EF.Batch.strict_failure
#print axioms OBP.EF.Batch.minima_characterization
#print axioms OBP.EF.Batch.upper
#print axioms OBP.EF.Batch.strict_failure
#print axioms OBP.EF.Batch.criterion
#print axioms OBP.EF.Batch.contrast

#print OBP.BF.IsBF
#print OBP.BF.Upper
#print OBP.BF.Lower
#print OBP.BF.price
#check OBP.BF.example_counts
#check OBP.BF.exact_BF
#check OBP.absolute
#check OBP.asymptotic
#check OBP.classification
#print axioms OBP.opt_pack
#print axioms OBP.Online.packing
#print axioms OBP.lower
#print axioms OBP.firstFit_isFF
#print axioms OBP.ff_charge
#print axioms OBP.ff_upper
#print axioms OBP.upper
#print axioms OBP.absolute
#print axioms OBP.asymptotic
#print axioms OBP.BF.exists_bf
#print axioms OBP.BF.offline
#print axioms OBP.BF.heavy
#print axioms OBP.BF.invariant
#print axioms OBP.BF.uncovered
#print axioms OBP.BF.ordinary
#print axioms OBP.BF.upper
#print axioms OBP.BF.patterns
#print axioms OBP.BF.realize
#print axioms OBP.BF.example_counts
#print axioms OBP.BF.lower
#print axioms OBP.BF.exact_BF
#print axioms OBP.classification
#print OBP.EF.GapAbove
#check OBP.EF.cutoff_gap
#check OBP.EF.two_class_gap
#check OBP.EF.Batch.simultaneous
#print axioms OBP.EF.cutoff_gap
#print axioms OBP.EF.two_class_gap
#print axioms OBP.EF.Batch.simultaneous

-- Version 2. Print the promise, the classification, the two size ranges
-- and the main proofs that connect them to the actual timed problem.
#print OBP.FirstStep
#print OBP.IsFF
#print OBP.Param.Input
#print OBP.Param.Policy
#print OBP.Param.Policy.count
#print OBP.Param.Policy.First
#print OBP.Param.Policy.bound
#print OBP.Param.Band
#print OBP.Param.ratio
#print OBP.Param.Curve
#print OBP.Param.Upper
#print OBP.Param.Lower
#print OBP.Param.Exact
#print OBP.Param.Classification
#check OBP.Param.Policy.agree
#check OBP.Param.Policy.packing
#check OBP.Param.band_floor
#check OBP.Param.Band.index
#check OBP.Param.small_charge
#check OBP.above_third
#check OBP.Param.small_lower
#check OBP.Param.parametric
#check OBP.Param.formula
#check OBP.Param.third
#check OBP.all_results
#print axioms OBP.Param.Policy.agree
#print axioms OBP.Param.Policy.packing
#print axioms OBP.Param.Policy.total_first
#print axioms OBP.Param.restrict_first
#print axioms OBP.Param.band_floor
#print axioms OBP.Param.Band.index
#print axioms OBP.Param.curve_unique
#print axioms OBP.Param.curve_formula
#print axioms OBP.Param.size_bound
#print axioms OBP.Param.envelope
#print axioms OBP.Param.small_charge
#print axioms OBP.Param.upper
#print axioms OBP.Gap.moves
#print axioms OBP.Gap.points
#print axioms OBP.seed
#print axioms OBP.State.advance
#print axioms OBP.State.stop
#print axioms OBP.State.close
#print axioms OBP.runAdversary
#print axioms OBP.above_third
#print axioms OBP.Param.Scale.branches
#print axioms OBP.Param.Scale.offset
#print axioms OBP.Param.Scale.phases
#print axioms OBP.Param.Scale.pack
#print axioms OBP.Param.choose_grid
#print axioms OBP.Param.choose_stock
#print axioms OBP.Param.small_lower
#print axioms OBP.Param.lower
#print axioms OBP.Param.sharp
#print axioms OBP.Param.parametric
#print axioms OBP.Param.formula
#print axioms OBP.Param.third
#print axioms OBP.all_results
