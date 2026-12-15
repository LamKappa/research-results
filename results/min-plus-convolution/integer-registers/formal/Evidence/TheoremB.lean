import Evidence.TheoremA
import Evidence.Fixed
import Evidence.AllPages

namespace MinPlus
open Evidence
noncomputable section

def liftedEngine : Control.Engine := Band.solve Band.transforms

theorem lifted_contract : Control.Contract liftedEngine (fun n u => n*(u+10)^53) :=
  Band.product Band.transforms_ok Band.transforms_price

/-- A single fixed program. No hypotheses about the cost or availability
of a transform, a product routine, the input or the answer. -/
theorem TheoremB (a b : List Wire.Word) :
    let L := a.length+b.length
    let z := Wire.B a b
    (Control.run liftedEngine a b).val = (Wire.machine a b).val ∧
    Signed.Solved (a.map Wire.read) (b.map Wire.read)
      ((Control.run liftedEngine a b).val.map Wire.unpack) ∧
    Rate.threeHalves L (Control.run liftedEngine a b).cost
      (8*(10^20+3^53)*(z+10+10)^(53+5)) :=
  Charged.lifted (K:=10) (d:=53) lifted_contract a b

end
end MinPlus
