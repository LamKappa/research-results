import MinPlus
import Evidence.TheoremB
import Evidence.ChargeProof
import Evidence.ControlWord
import Evidence.Local

/-! The v1 endpoints remain in MinPlus.lean. These are the v3 entry
points and the implementation lemmas used to interpret the charges. -/
#check MinPlus.TheoremA
#check MinPlus.TheoremB
#check MinPlus.Rate.threeHalves
#check MinPlus.Rate.exponent
#check MinPlus.Charged.prescribed
#print axioms MinPlus.TheoremA
#print axioms MinPlus.TheoremB
#print axioms MinPlus.Charged.prescribed
#print axioms MinPlus.Control.verified
#print axioms MinPlus.Control.headers
#print axioms MinPlus.Control.front_paid
#print axioms MinPlus.Control.Scalar.arithmetic_ok
#print axioms MinPlus.Control.Scalar.guarded_ok
#print axioms MinPlus.Control.Scalar.bitTape_ok
#print axioms MinPlus.PrimeWord.simulate
#print axioms MinPlus.PrimeWord.ap_exact
#print axioms MinPlus.PrimeWord.signed
#print axioms MinPlus.PrimeInverse.encoded
#print axioms MinPlus.PrimeSetup.correct
#print axioms MinPlus.PrimeSetup.cost
#print axioms MinPlus.Frame.answer_lt_modulus
#print axioms MinPlus.Rate.overhead
#print axioms MinPlus.lifted_contract
#print axioms Evidence.Fast.kernel_ok
#print axioms Evidence.Fast.kernel_price
#print axioms Evidence.Fast.address_bits
#print axioms Evidence.Fast.chirp_eq
#print axioms Evidence.Fast.lift_entry
#print axioms Evidence.Fast.generation
#print axioms Evidence.Fast.Net.execute_ok
#print axioms Evidence.Register.decoded_ok
#print axioms Evidence.Band.pass_funded
#print axioms Evidence.Band.selectors
#print axioms Evidence.Band.compute_ok
#print axioms Evidence.Band.solve_cost
#print axioms Evidence.Band.solve_ok
#print axioms MinPlus.survivors
#print axioms MinPlus.tables
#print axioms MinPlus.Control.batch_run
#print axioms MinPlus.Control.prescan_cost
#print axioms Evidence.Band.pass_cost
#print axioms Evidence.Band.metered
#print axioms Evidence.Band.recover
#print axioms Evidence.Register.chain_range
#print axioms Evidence.Register.ladder_ok
