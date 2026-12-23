import Candidate.PriceBand0
import Candidate.PriceBand1
import Candidate.PriceBand2
import Candidate.PriceBand3
import Candidate.PriceBand4
import Candidate.PriceBand5
import Candidate.PriceBand6
import Candidate.PriceBand7
import Candidate.PriceBand8
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
theorem no_heavy : (bands 0).all (bandTest 0)=true := by
  change (bandTest 0 band0 && (bandTest 0 band1 && (bandTest 0 band2 && (bandTest 0 band3 &&
    (bandTest 0 band4 && (bandTest 0 band5 && (bandTest 0 band6 && (bandTest 0 band7 &&
    (bandTest 0 band8 && true)))))))))=true
  rw [B0.completes,B1.completes,B2.completes,B3.completes,B4.completes,B5.completes,B6.completes,
    B7.completes,B8.completes];rfl

end OnlineRTSP.Deterministic.Columns

