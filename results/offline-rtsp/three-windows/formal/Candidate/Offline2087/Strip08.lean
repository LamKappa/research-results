import Candidate.Offline2087.Strip11
namespace Offline2087.Price
set_option maxRecDepth 6000
set_option maxHeartbeats 4500000
theorem strip_10_10 : checkAll cache (strip 10 10) = true := by decide +kernel
theorem strip_10_11 : checkAll cache (strip 10 11) = true := by decide +kernel
theorem strip_10_12 : checkAll cache (strip 10 12) = true := by decide +kernel
theorem strip_10_13 : checkAll cache (strip 10 13) = true := by decide +kernel
theorem strip_10_14 : checkAll cache (strip 10 14) = true := by decide +kernel
theorem strip_10_15 : checkAll cache (strip 10 15) = true := by decide +kernel
theorem strip_10_16 : checkAll cache (strip 10 16) = true := by decide +kernel
theorem strip_10_17 : checkAll cache (strip 10 17) = true := by decide +kernel
theorem strip_10_18 : checkAll cache (strip 10 18) = true := by decide +kernel
theorem strip_10_19 : checkAll cache (strip 10 19) = true := by decide +kernel
theorem strip_10_20 : checkAll cache (strip 10 20) = true := by decide +kernel
theorem strip_10_21 : checkAll cache (strip 10 21) = true := by decide +kernel
theorem strip_10_22 : checkAll cache (strip 10 22) = true := by decide +kernel
theorem strip_10_23 : checkAll cache (strip 10 23) = true := by decide +kernel
theorem strip_10_24 : checkAll cache (strip 10 24) = true := by decide +kernel
theorem strip_10_25 : checkAll cache (strip 10 25) = true := by decide +kernel
theorem strip_10_26 : checkAll cache (strip 10 26) = true := by decide +kernel
theorem strip_10_27 : checkAll cache (strip 10 27) = true := by decide +kernel
theorem strip_10_28 : checkAll cache (strip 10 28) = true := by decide +kernel
theorem strip_10_29 : checkAll cache (strip 10 29) = true := by decide +kernel
theorem strip_10_30 : checkAll cache (strip 10 30) = true := by decide +kernel
theorem row_10 : checkAll cache (family 10) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => omega
  | 10 => exact strip_10_10
  | 11 => exact strip_10_11
  | 12 => exact strip_10_12
  | 13 => exact strip_10_13
  | 14 => exact strip_10_14
  | 15 => exact strip_10_15
  | 16 => exact strip_10_16
  | 17 => exact strip_10_17
  | 18 => exact strip_10_18
  | 19 => exact strip_10_19
  | 20 => exact strip_10_20
  | 21 => exact strip_10_21
  | 22 => exact strip_10_22
  | 23 => exact strip_10_23
  | 24 => exact strip_10_24
  | 25 => exact strip_10_25
  | 26 => exact strip_10_26
  | 27 => exact strip_10_27
  | 28 => exact strip_10_28
  | 29 => exact strip_10_29
  | 30 => exact strip_10_30
  | _+31 => omega
theorem strip_9_9 : checkAll cache (strip 9 9) = true := by decide +kernel
theorem strip_9_10 : checkAll cache (strip 9 10) = true := by decide +kernel
theorem strip_9_11 : checkAll cache (strip 9 11) = true := by decide +kernel
theorem strip_9_12 : checkAll cache (strip 9 12) = true := by decide +kernel
theorem strip_9_13 : checkAll cache (strip 9 13) = true := by decide +kernel
theorem strip_9_14 : checkAll cache (strip 9 14) = true := by decide +kernel
theorem strip_9_15 : checkAll cache (strip 9 15) = true := by decide +kernel
theorem strip_9_16 : checkAll cache (strip 9 16) = true := by decide +kernel
theorem strip_9_17 : checkAll cache (strip 9 17) = true := by decide +kernel
theorem strip_9_18 : checkAll cache (strip 9 18) = true := by decide +kernel
theorem strip_9_19 : checkAll cache (strip 9 19) = true := by decide +kernel
theorem strip_9_20 : checkAll cache (strip 9 20) = true := by decide +kernel
theorem strip_9_21 : checkAll cache (strip 9 21) = true := by decide +kernel
theorem strip_9_22 : checkAll cache (strip 9 22) = true := by decide +kernel
theorem strip_9_23 : checkAll cache (strip 9 23) = true := by decide +kernel
theorem strip_9_24 : checkAll cache (strip 9 24) = true := by decide +kernel
theorem strip_9_25 : checkAll cache (strip 9 25) = true := by decide +kernel
theorem strip_9_26 : checkAll cache (strip 9 26) = true := by decide +kernel
theorem strip_9_27 : checkAll cache (strip 9 27) = true := by decide +kernel
theorem strip_9_28 : checkAll cache (strip 9 28) = true := by decide +kernel
theorem strip_9_29 : checkAll cache (strip 9 29) = true := by decide +kernel
theorem strip_9_30 : checkAll cache (strip 9 30) = true := by decide +kernel
theorem row_9 : checkAll cache (family 9) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => omega
  | 9 => exact strip_9_9
  | 10 => exact strip_9_10
  | 11 => exact strip_9_11
  | 12 => exact strip_9_12
  | 13 => exact strip_9_13
  | 14 => exact strip_9_14
  | 15 => exact strip_9_15
  | 16 => exact strip_9_16
  | 17 => exact strip_9_17
  | 18 => exact strip_9_18
  | 19 => exact strip_9_19
  | 20 => exact strip_9_20
  | 21 => exact strip_9_21
  | 22 => exact strip_9_22
  | 23 => exact strip_9_23
  | 24 => exact strip_9_24
  | 25 => exact strip_9_25
  | 26 => exact strip_9_26
  | 27 => exact strip_9_27
  | 28 => exact strip_9_28
  | 29 => exact strip_9_29
  | 30 => exact strip_9_30
  | _+31 => omega
theorem strip_8_8 : checkAll cache (strip 8 8) = true := by decide +kernel
theorem strip_8_9 : checkAll cache (strip 8 9) = true := by decide +kernel
theorem strip_8_10 : checkAll cache (strip 8 10) = true := by decide +kernel
theorem strip_8_11 : checkAll cache (strip 8 11) = true := by decide +kernel
theorem strip_8_12 : checkAll cache (strip 8 12) = true := by decide +kernel
theorem strip_8_13 : checkAll cache (strip 8 13) = true := by decide +kernel
theorem strip_8_14 : checkAll cache (strip 8 14) = true := by decide +kernel
theorem strip_8_15 : checkAll cache (strip 8 15) = true := by decide +kernel
theorem strip_8_16 : checkAll cache (strip 8 16) = true := by decide +kernel
theorem strip_8_17 : checkAll cache (strip 8 17) = true := by decide +kernel
theorem strip_8_18 : checkAll cache (strip 8 18) = true := by decide +kernel
theorem strip_8_19 : checkAll cache (strip 8 19) = true := by decide +kernel
theorem strip_8_20 : checkAll cache (strip 8 20) = true := by decide +kernel
theorem strip_8_21 : checkAll cache (strip 8 21) = true := by decide +kernel
theorem strip_8_22 : checkAll cache (strip 8 22) = true := by decide +kernel
theorem strip_8_23 : checkAll cache (strip 8 23) = true := by decide +kernel
theorem strip_8_24 : checkAll cache (strip 8 24) = true := by decide +kernel
theorem strip_8_25 : checkAll cache (strip 8 25) = true := by decide +kernel
theorem strip_8_26 : checkAll cache (strip 8 26) = true := by decide +kernel
theorem strip_8_27 : checkAll cache (strip 8 27) = true := by decide +kernel
theorem strip_8_28 : checkAll cache (strip 8 28) = true := by decide +kernel
theorem strip_8_29 : checkAll cache (strip 8 29) = true := by decide +kernel
theorem strip_8_30 : checkAll cache (strip 8 30) = true := by decide +kernel
theorem row_8 : checkAll cache (family 8) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
  | 8 => exact strip_8_8
  | 9 => exact strip_8_9
  | 10 => exact strip_8_10
  | 11 => exact strip_8_11
  | 12 => exact strip_8_12
  | 13 => exact strip_8_13
  | 14 => exact strip_8_14
  | 15 => exact strip_8_15
  | 16 => exact strip_8_16
  | 17 => exact strip_8_17
  | 18 => exact strip_8_18
  | 19 => exact strip_8_19
  | 20 => exact strip_8_20
  | 21 => exact strip_8_21
  | 22 => exact strip_8_22
  | 23 => exact strip_8_23
  | 24 => exact strip_8_24
  | 25 => exact strip_8_25
  | 26 => exact strip_8_26
  | 27 => exact strip_8_27
  | 28 => exact strip_8_28
  | 29 => exact strip_8_29
  | 30 => exact strip_8_30
  | _+31 => omega
end Offline2087.Price
