import Candidate.HeadFrame
import Candidate.PriceFacet
import Candidate.RowsCover
namespace OnlineRTSP.HeadRule
open Bernstein Listing Deterministic

structure Raw where
  A : Int
  k : Int
  b : Int
  c : Int
  knots : List (Int × Int)
  deriving DecidableEq, Repr

def rateKnot (p : Int×Int) : Rat×Rat := ((p.1:Rat)/1000,(p.2:Rat)/10000000)

def Raw.read (s : Raw) : Model :=
  ⟨(s.A:Rat)/100, ⟨(s.k:Rat)/10000000,(s.b:Rat)/10000000,(s.c:Rat)/10000000⟩,s.knots.map rateKnot⟩

def raw : Nat → Raw
  | 0 => ⟨122,15869579,80083,2263,[(140,1127745),(210,1048927),(270,2543864),(325,1530984),(400,-6892464)]⟩
  | 1 => ⟨136,16244323,60030,2466,[(140,135301),(210,1765443),(270,2717906),(325,3218563),(400,23370349)]⟩
  | 2 => ⟨148,12910641,231151,76555,[(140,10522709),(210,-5460077),(270,-1059182),(325,12171026),(400,33466079)]⟩
  | 3 => ⟨161,17033009,56792,2299,[(140,1110928),(210,-883170),(270,4544729),(325,-3326666),(400,38184377)]⟩
  | 4 => ⟨177,19359177,-381799,36666,[(140,-525895),(210,-1581380),(270,4682005),(325,-1965030),(400,16509180)]⟩
  | 5 => ⟨0,16532915,27722,3441,[(140,281012),(210,1526080),(270,635267),(325,4485943),(400,39627999)]⟩

  | _ => ⟨200,20000000,0,0,[]⟩

theorem raw_exact (i : Nat) : (raw i).read=row i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => exact Enclose.agree_eq (by decide +kernel)
  | _+6 => apply Enclose.agree_eq;rw [raw,row] <;> first | omega | decide +kernel

theorem price_eq (i : Nat) : ((raw i).A:Rat)=100*(row i).price := by
  rw [←raw_exact];dsimp only [Raw.read];grind

end OnlineRTSP.HeadRule
