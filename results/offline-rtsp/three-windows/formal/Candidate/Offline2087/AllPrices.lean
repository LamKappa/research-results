import Candidate.Offline2087.Cover
import Candidate.Offline2087.Units

namespace Offline2087.Price
open Offline2087.Tail (cov rentAt)

theorem ext3 {X Y Z W : Vector3} (h : ∀ j < 3, X j = Z j) (k : ∀ j < 3, Y j = W j)
    (i u v : Nat) : quote i u v X Y = quote i u v Z W := by
  simp only [quote,B,C,earlyPiece,latePiece,xy,sum3,award,residual,h 0 (by decide),
    h 1 (by decide),h 2 (by decide),k 0 (by decide),k 1 (by decide),k 2 (by decide)]

theorem table_transfer (t : Certified grid grid) (X Y : Column) (hx : ordered X) (hy : ordered Y)
    {i k l : Nat} (hi : i ≤ 3) (hk : k ≤ i) (hl : l ≤ i) (mode : Nat) :
    discount i mode * quote i k l (values X) (values Y) ≤
      rentAt i + (dPrice i X+dPrice i Y)/2 + cov := by
  apply interpolate_all
  intro s
  have u := roundCol_legal hx s
  have v := roundCol_legal hy s
  have a := t _ ((grid_spec _).mpr u) _ ((grid_spec _).mpr v) i hi k hk l hl mode
  rw [←ext3 (roll_eq X s) (roll_eq Y s) i k l]
  exact exact_grid u v a

end Offline2087.Price
