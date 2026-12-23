import Candidate.QuickTable
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

variable {a b h0 : Record16} {x0 y0 : Rat} {G0 : Area} {Q : Rat} {s t : Sheet}

def allowanceBy (rows : List Invoice) (m n z : Nat) :=
  decide (9*z<principal rows) &&
  boundedFees rows Invoice.vertices Invoice.weight m (principal rows-9*z-1) &&
  boundedFees rows Invoice.rays Invoice.weight n (principal rows+z) &&
  boundedFees rows Invoice.slots Invoice.weight slots.length (principal rows+z)

theorem dimensioned {r : Request} {o : List Nat} {vs : List Invoice}
    (v : Separated G0 Q s t) (j : AllPaid G0 Q r o vs) (z n : Nat) (d : access r o=some n)
    (m : vs.map Invoice.raw=unpackCombo 16 n) (p : allowanceBy vs s.size t.size z=true) :
    selectedCheck G0 Q r o=true := by
  have n0 : G0.corners.length=s.size := by
    rw [shape_eq,List.length_map];exact congrArg Sheet.size v.body.precise
  have n1 : (rays G0).length=t.size := congrArg Sheet.size v.ray.precise
  rw [←n0,←n1] at p
  exact collected_page j z n d m p

end OnlineRTSP.Deterministic.Columns

