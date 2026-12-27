import Candidate.Offline2087.Strip00
import Candidate.Offline2087.AllPrices

namespace Offline2087.Price

theorem full_grid : Certified grid grid := by
  apply family_to_grid
  intro a h
  match a with
  | 0 => exact row_0
  | 1 => exact row_1
  | 2 => exact row_2
  | 3 => exact row_3
  | 4 => exact row_4
  | 5 => exact row_5
  | 6 => exact row_6
  | 7 => exact row_7
  | 8 => exact row_8
  | 9 => exact row_9
  | 10 => exact row_10
  | 11 => exact row_11
  | 12 => exact row_12
  | 13 => exact row_13
  | 14 => exact row_14
  | 15 => exact row_15
  | 16 => exact row_16
  | 17 => exact row_17
  | 18 => exact row_18
  | 19 => exact row_19
  | 20 => exact row_20
  | 21 => exact row_21
  | 22 => exact row_22
  | 23 => exact row_23
  | 24 => exact row_24
  | 25 => exact row_25
  | 26 => exact row_26
  | 27 => exact row_27
  | 28 => exact row_28
  | 29 => exact row_29
  | 30 => exact row_30
  | _+31 => omega

/-- §6.3, equation (7) for every rational pair of monotone triples.
For i=0 both discount choices have been checked, including negative charges. -/
theorem price_bound_all (X Y : Column) (hx : ordered X) (hy : ordered Y)
    {i k l : Nat} (hi : i ≤ 3) (hk : k ≤ i) (hl : l ≤ i) (m : Nat) :
    discount i m * quote i k l (values X) (values Y) ≤
      Tail.rentAt i + (dPrice i X+dPrice i Y)/2 + Tail.cov :=
  table_transfer full_grid X Y hx hy hi hk hl m

end Offline2087.Price
