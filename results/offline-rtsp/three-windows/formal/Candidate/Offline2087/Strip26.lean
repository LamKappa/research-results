import Candidate.Offline2087.Strips
namespace Offline2087.Price
set_option maxRecDepth 6000
set_option maxHeartbeats 4500000
theorem strip_30_30 : checkAll cache (strip 30 30) = true := by decide +kernel
theorem row_30 : checkAll cache (family 30) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => omega
  | 30 => exact strip_30_30
  | _+31 => omega
theorem strip_29_29 : checkAll cache (strip 29 29) = true := by decide +kernel
theorem strip_29_30 : checkAll cache (strip 29 30) = true := by decide +kernel
theorem row_29 : checkAll cache (family 29) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 => omega
  | 29 => exact strip_29_29
  | 30 => exact strip_29_30
  | _+31 => omega
theorem strip_28_28 : checkAll cache (strip 28 28) = true := by decide +kernel
theorem strip_28_29 : checkAll cache (strip 28 29) = true := by decide +kernel
theorem strip_28_30 : checkAll cache (strip 28 30) = true := by decide +kernel
theorem row_28 : checkAll cache (family 28) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => omega
  | 28 => exact strip_28_28
  | 29 => exact strip_28_29
  | 30 => exact strip_28_30
  | _+31 => omega
theorem strip_27_27 : checkAll cache (strip 27 27) = true := by decide +kernel
theorem strip_27_28 : checkAll cache (strip 27 28) = true := by decide +kernel
theorem strip_27_29 : checkAll cache (strip 27 29) = true := by decide +kernel
theorem strip_27_30 : checkAll cache (strip 27 30) = true := by decide +kernel
theorem row_27 : checkAll cache (family 27) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 => omega
  | 27 => exact strip_27_27
  | 28 => exact strip_27_28
  | 29 => exact strip_27_29
  | 30 => exact strip_27_30
  | _+31 => omega
theorem strip_26_26 : checkAll cache (strip 26 26) = true := by decide +kernel
theorem strip_26_27 : checkAll cache (strip 26 27) = true := by decide +kernel
theorem strip_26_28 : checkAll cache (strip 26 28) = true := by decide +kernel
theorem strip_26_29 : checkAll cache (strip 26 29) = true := by decide +kernel
theorem strip_26_30 : checkAll cache (strip 26 30) = true := by decide +kernel
theorem row_26 : checkAll cache (family 26) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 => omega
  | 26 => exact strip_26_26
  | 27 => exact strip_26_27
  | 28 => exact strip_26_28
  | 29 => exact strip_26_29
  | 30 => exact strip_26_30
  | _+31 => omega
end Offline2087.Price
