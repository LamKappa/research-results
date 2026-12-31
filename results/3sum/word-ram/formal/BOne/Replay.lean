import BOne.WordRAM

/-! Read-only theorem index for the deterministic integer Word RAM
candidate. All theorems below are proved in the imported closure.
The kernel should report at most the three standard Lean axioms. -/

#check BOne.Verified.main
#check BOne.Verified.threeWithSlack
#print BOne.Verified.OnThree
#print BOne.Verified.OnSingle
#print Word3.Admissible
#print Word3.Instance.matchesAt
#print Word3.Instance.Rows
#print BOne.Single.original
#print BOne.Single.rows
#print BOne.Single.symmetries
#print BOne.Single.compact
#print Word3.total
#print Word3.limit
#print Word3.Ram.Run
#print Word3.Ram.Instr.access

#print axioms Word3.Completion.deterministic
#print axioms BOne.Single.read_rows
#print axioms BOne.Single.read_symmetries
#print axioms BOne.Bend.Window.tangent_test
#print axioms BOne.Bend.Run.test
#print axioms BOne.Bend.curvature
#print axioms BOne.Verified.comparison
#print axioms BOne.Verified.sharp
#print axioms BOne.Verified.acute
#print axioms BOne.Verified.rank
#print axioms BOne.Verified.checked
#print axioms BOne.Verified.three
#print axioms BOne.Verified.single
#print axioms BOne.Verified.native
#print axioms BOne.Verified.complete
#print axioms BOne.Verified.threeWithSlack
#print axioms BOne.Verified.allTargets
#print axioms BOne.Verified.distinctPartners
#print axioms BOne.Verified.main
