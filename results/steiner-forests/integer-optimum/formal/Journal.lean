import Candidate
import RP.SF165LP.Termination

/-!
Entry points for the revised manuscript.

The deterministic answer is R65.App.concrete. The extra object written
by the joint program is R65.Journal.Spar.compressed. The old Candidate
module is unchanged. The new theorem does not assume any previous LP ratio.
-/

#check R65.Journal.steiner_forest
#check R65.Journal.Relaxation
#check R65.Journal.Quality
#check R65.Journal.ratio
#check R65.Journal.binary_projection
#check R65.Journal.write_matrix
#check R65.Journal.all_executions

#print axioms R65.Journal.steiner_forest
#print axioms R65.Journal.ratio
#print axioms R65.Journal.binary_projection
#print axioms R65.Journal.write_matrix
#print axioms R65.Journal.all_executions
#print axioms R65.Journal.served_node
#print axioms R65.Journal.Spar.real_finite
#print axioms R65.Journal.Spar.observed_linear
#print axioms R65.Journal.Spar.local_linear
#print axioms R65.Journal.Spar.across_linear
