import DD.Finish
import DD.Minimum
import DD.FixedVector
import DD.Universality

/-!
Closed targets for the long-stem revision. The algorithm, its output,
and its bit model are specified inside the checked declarations.
The comparison with any feasible group vector is a separate statement.
-/
namespace DD

theorem specified_machine :
    ∃ (p : KSum.BT.One.Turing.Machine) (d : ℕ), ∀ g : Input, valid g →
      KSum.BT.One.Turing.Runs p (encode g) (outputWord Price.offset g)
        (((encode g).length + 2)^d) ∧
      (∀ z t, KSum.BT.One.Turing.Runs p (encode g) z t → z = outputWord Price.offset g) ∧
      Output g (outputWord Price.offset g) :=
  precise_result Price.offset (by decide) Price.strict

theorem all_graphs : Names.General := Names.all_names steinerTree2318

end DD

#check DD.steinerTree2318
#print DD.Goal
#print DD.Names.General
#print DD.Delivers
#print DD.Output
#print DD.Quality
#print DD.Tree
#print DD.valid
#print DD.beta
#print DD.Price.offset
#print DD.Twig.Rates
#print DD.Clock.Valid
#check DD.specified_machine
#check DD.optimal_charge
#check DD.group_vector
#check DD.fixed_vector
#check DD.bounded_scale
#print axioms DD.steinerTree2318
#print axioms DD.all_graphs
#print axioms DD.specified_machine
#print axioms DD.artifact
#print axioms DD.physical
#print axioms DD.optimal_charge
#print axioms DD.group_vector
#print axioms DD.fixed_vector
#print axioms DD.bounded_scale
#print axioms DD.continuous_comparison
#print axioms DD.treeComparison
#print axioms DD.nominal_bound
#print axioms DD.Tile.Fan.exhaustive
#print axioms DD.Block.ten
#print axioms DD.Weave.Twins.proved
#print axioms DD.Weave.Wire.one_step
#print axioms DD.Scale.solve_ok
#print axioms DD.LLP.specified
#print axioms DD.Time.implement
#print axioms DD.decode_encode
#print axioms DD.substitute
