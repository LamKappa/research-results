import RP.SF165.Rate.Local
import RP.SF165.Rate.Subdivision

/-! Assemble the pointwise upper bounds before specializing to a large table.
The market boolean and the minimum structural price are checked independently. -/
namespace R65.Rate.Fast

def sealCell (k : Kind) (c : Cell) (p q r : Point) (pr : Bool) (h : ℚ)
    (A B C : Market) (X Y Z : Critical)
    (he : Evidence k (tri p q r) (tri ⟨A,X⟩ ⟨B,Y⟩ ⟨C,Z⟩) c)
    (flag : k.pr = pr) (low : minimum (tri p q r) = h)
    (ha : A.OK p pr) (hb : B.OK q pr) (hc : C.OK r pr)
    (hx : CriticalOK k p h X) (hy : CriticalOK k q h Y) (hz : CriticalOK k r h Z) :
    Checked k (tri p q r) := by
  subst pr h
  refine Checked.leaf c (he.sound ?_)
  intro i
  rcases three_cases i with rfl|rfl|rfl
  · exact ⟨ha,hx⟩
  · exact ⟨hb,hy⟩
  · exact ⟨hc,hz⟩

end R65.Rate.Fast
