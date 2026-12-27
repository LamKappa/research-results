import Candidate.Offline2087.Strip26
namespace Offline2087.Price
set_option maxRecDepth 6000
set_option maxHeartbeats 4500000
theorem strip_25_25 : checkAll cache (strip 25 25) = true := by decide +kernel
theorem strip_25_26 : checkAll cache (strip 25 26) = true := by decide +kernel
theorem strip_25_27 : checkAll cache (strip 25 27) = true := by decide +kernel
theorem strip_25_28 : checkAll cache (strip 25 28) = true := by decide +kernel
theorem strip_25_29 : checkAll cache (strip 25 29) = true := by decide +kernel
theorem strip_25_30 : checkAll cache (strip 25 30) = true := by decide +kernel
theorem row_25 : checkAll cache (family 25) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => omega
  | 25 => exact strip_25_25
  | 26 => exact strip_25_26
  | 27 => exact strip_25_27
  | 28 => exact strip_25_28
  | 29 => exact strip_25_29
  | 30 => exact strip_25_30
  | _+31 => omega
theorem strip_24_24 : checkAll cache (strip 24 24) = true := by decide +kernel
theorem strip_24_25 : checkAll cache (strip 24 25) = true := by decide +kernel
theorem strip_24_26 : checkAll cache (strip 24 26) = true := by decide +kernel
theorem strip_24_27 : checkAll cache (strip 24 27) = true := by decide +kernel
theorem strip_24_28 : checkAll cache (strip 24 28) = true := by decide +kernel
theorem strip_24_29 : checkAll cache (strip 24 29) = true := by decide +kernel
theorem strip_24_30 : checkAll cache (strip 24 30) = true := by decide +kernel
theorem row_24 : checkAll cache (family 24) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => omega
  | 24 => exact strip_24_24
  | 25 => exact strip_24_25
  | 26 => exact strip_24_26
  | 27 => exact strip_24_27
  | 28 => exact strip_24_28
  | 29 => exact strip_24_29
  | 30 => exact strip_24_30
  | _+31 => omega
theorem strip_23_23 : checkAll cache (strip 23 23) = true := by decide +kernel
theorem strip_23_24 : checkAll cache (strip 23 24) = true := by decide +kernel
theorem strip_23_25 : checkAll cache (strip 23 25) = true := by decide +kernel
theorem strip_23_26 : checkAll cache (strip 23 26) = true := by decide +kernel
theorem strip_23_27 : checkAll cache (strip 23 27) = true := by decide +kernel
theorem strip_23_28 : checkAll cache (strip 23 28) = true := by decide +kernel
theorem strip_23_29 : checkAll cache (strip 23 29) = true := by decide +kernel
theorem strip_23_30 : checkAll cache (strip 23 30) = true := by decide +kernel
theorem row_23 : checkAll cache (family 23) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 => omega
  | 23 => exact strip_23_23
  | 24 => exact strip_23_24
  | 25 => exact strip_23_25
  | 26 => exact strip_23_26
  | 27 => exact strip_23_27
  | 28 => exact strip_23_28
  | 29 => exact strip_23_29
  | 30 => exact strip_23_30
  | _+31 => omega
theorem strip_22_22 : checkAll cache (strip 22 22) = true := by decide +kernel
theorem strip_22_23 : checkAll cache (strip 22 23) = true := by decide +kernel
theorem strip_22_24 : checkAll cache (strip 22 24) = true := by decide +kernel
theorem strip_22_25 : checkAll cache (strip 22 25) = true := by decide +kernel
theorem strip_22_26 : checkAll cache (strip 22 26) = true := by decide +kernel
theorem strip_22_27 : checkAll cache (strip 22 27) = true := by decide +kernel
theorem strip_22_28 : checkAll cache (strip 22 28) = true := by decide +kernel
theorem strip_22_29 : checkAll cache (strip 22 29) = true := by decide +kernel
theorem strip_22_30 : checkAll cache (strip 22 30) = true := by decide +kernel
theorem row_22 : checkAll cache (family 22) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => omega
  | 22 => exact strip_22_22
  | 23 => exact strip_22_23
  | 24 => exact strip_22_24
  | 25 => exact strip_22_25
  | 26 => exact strip_22_26
  | 27 => exact strip_22_27
  | 28 => exact strip_22_28
  | 29 => exact strip_22_29
  | 30 => exact strip_22_30
  | _+31 => omega
theorem strip_21_21 : checkAll cache (strip 21 21) = true := by decide +kernel
theorem strip_21_22 : checkAll cache (strip 21 22) = true := by decide +kernel
theorem strip_21_23 : checkAll cache (strip 21 23) = true := by decide +kernel
theorem strip_21_24 : checkAll cache (strip 21 24) = true := by decide +kernel
theorem strip_21_25 : checkAll cache (strip 21 25) = true := by decide +kernel
theorem strip_21_26 : checkAll cache (strip 21 26) = true := by decide +kernel
theorem strip_21_27 : checkAll cache (strip 21 27) = true := by decide +kernel
theorem strip_21_28 : checkAll cache (strip 21 28) = true := by decide +kernel
theorem strip_21_29 : checkAll cache (strip 21 29) = true := by decide +kernel
theorem strip_21_30 : checkAll cache (strip 21 30) = true := by decide +kernel
theorem row_21 : checkAll cache (family 21) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 => omega
  | 21 => exact strip_21_21
  | 22 => exact strip_21_22
  | 23 => exact strip_21_23
  | 24 => exact strip_21_24
  | 25 => exact strip_21_25
  | 26 => exact strip_21_26
  | 27 => exact strip_21_27
  | 28 => exact strip_21_28
  | 29 => exact strip_21_29
  | 30 => exact strip_21_30
  | _+31 => omega
theorem strip_20_20 : checkAll cache (strip 20 20) = true := by decide +kernel
theorem strip_20_21 : checkAll cache (strip 20 21) = true := by decide +kernel
theorem strip_20_22 : checkAll cache (strip 20 22) = true := by decide +kernel
theorem strip_20_23 : checkAll cache (strip 20 23) = true := by decide +kernel
theorem strip_20_24 : checkAll cache (strip 20 24) = true := by decide +kernel
theorem strip_20_25 : checkAll cache (strip 20 25) = true := by decide +kernel
theorem strip_20_26 : checkAll cache (strip 20 26) = true := by decide +kernel
theorem strip_20_27 : checkAll cache (strip 20 27) = true := by decide +kernel
theorem strip_20_28 : checkAll cache (strip 20 28) = true := by decide +kernel
theorem strip_20_29 : checkAll cache (strip 20 29) = true := by decide +kernel
theorem strip_20_30 : checkAll cache (strip 20 30) = true := by decide +kernel
theorem row_20 : checkAll cache (family 20) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => omega
  | 20 => exact strip_20_20
  | 21 => exact strip_20_21
  | 22 => exact strip_20_22
  | 23 => exact strip_20_23
  | 24 => exact strip_20_24
  | 25 => exact strip_20_25
  | 26 => exact strip_20_26
  | 27 => exact strip_20_27
  | 28 => exact strip_20_28
  | 29 => exact strip_20_29
  | 30 => exact strip_20_30
  | _+31 => omega
end Offline2087.Price
