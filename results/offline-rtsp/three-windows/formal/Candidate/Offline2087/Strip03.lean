import Candidate.Offline2087.Strip05
namespace Offline2087.Price
set_option maxRecDepth 6000
set_option maxHeartbeats 4500000
theorem strip_4_4 : checkAll cache (strip 4 4) = true := by decide +kernel
theorem strip_4_5 : checkAll cache (strip 4 5) = true := by decide +kernel
theorem strip_4_6 : checkAll cache (strip 4 6) = true := by decide +kernel
theorem strip_4_7 : checkAll cache (strip 4 7) = true := by decide +kernel
theorem strip_4_8 : checkAll cache (strip 4 8) = true := by decide +kernel
theorem strip_4_9 : checkAll cache (strip 4 9) = true := by decide +kernel
theorem strip_4_10 : checkAll cache (strip 4 10) = true := by decide +kernel
theorem strip_4_11 : checkAll cache (strip 4 11) = true := by decide +kernel
theorem strip_4_12 : checkAll cache (strip 4 12) = true := by decide +kernel
theorem strip_4_13 : checkAll cache (strip 4 13) = true := by decide +kernel
theorem strip_4_14 : checkAll cache (strip 4 14) = true := by decide +kernel
theorem strip_4_15 : checkAll cache (strip 4 15) = true := by decide +kernel
theorem strip_4_16 : checkAll cache (strip 4 16) = true := by decide +kernel
theorem strip_4_17 : checkAll cache (strip 4 17) = true := by decide +kernel
theorem strip_4_18 : checkAll cache (strip 4 18) = true := by decide +kernel
theorem strip_4_19 : checkAll cache (strip 4 19) = true := by decide +kernel
theorem strip_4_20 : checkAll cache (strip 4 20) = true := by decide +kernel
theorem strip_4_21 : checkAll cache (strip 4 21) = true := by decide +kernel
theorem strip_4_22 : checkAll cache (strip 4 22) = true := by decide +kernel
theorem strip_4_23 : checkAll cache (strip 4 23) = true := by decide +kernel
theorem strip_4_24 : checkAll cache (strip 4 24) = true := by decide +kernel
theorem strip_4_25 : checkAll cache (strip 4 25) = true := by decide +kernel
theorem strip_4_26 : checkAll cache (strip 4 26) = true := by decide +kernel
theorem strip_4_27 : checkAll cache (strip 4 27) = true := by decide +kernel
theorem strip_4_28 : checkAll cache (strip 4 28) = true := by decide +kernel
theorem strip_4_29 : checkAll cache (strip 4 29) = true := by decide +kernel
theorem strip_4_30 : checkAll cache (strip 4 30) = true := by decide +kernel
theorem row_4 : checkAll cache (family 4) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 => omega
  | 4 => exact strip_4_4
  | 5 => exact strip_4_5
  | 6 => exact strip_4_6
  | 7 => exact strip_4_7
  | 8 => exact strip_4_8
  | 9 => exact strip_4_9
  | 10 => exact strip_4_10
  | 11 => exact strip_4_11
  | 12 => exact strip_4_12
  | 13 => exact strip_4_13
  | 14 => exact strip_4_14
  | 15 => exact strip_4_15
  | 16 => exact strip_4_16
  | 17 => exact strip_4_17
  | 18 => exact strip_4_18
  | 19 => exact strip_4_19
  | 20 => exact strip_4_20
  | 21 => exact strip_4_21
  | 22 => exact strip_4_22
  | 23 => exact strip_4_23
  | 24 => exact strip_4_24
  | 25 => exact strip_4_25
  | 26 => exact strip_4_26
  | 27 => exact strip_4_27
  | 28 => exact strip_4_28
  | 29 => exact strip_4_29
  | 30 => exact strip_4_30
  | _+31 => omega
theorem strip_3_3 : checkAll cache (strip 3 3) = true := by decide +kernel
theorem strip_3_4 : checkAll cache (strip 3 4) = true := by decide +kernel
theorem strip_3_5 : checkAll cache (strip 3 5) = true := by decide +kernel
theorem strip_3_6 : checkAll cache (strip 3 6) = true := by decide +kernel
theorem strip_3_7 : checkAll cache (strip 3 7) = true := by decide +kernel
theorem strip_3_8 : checkAll cache (strip 3 8) = true := by decide +kernel
theorem strip_3_9 : checkAll cache (strip 3 9) = true := by decide +kernel
theorem strip_3_10 : checkAll cache (strip 3 10) = true := by decide +kernel
theorem strip_3_11 : checkAll cache (strip 3 11) = true := by decide +kernel
theorem strip_3_12 : checkAll cache (strip 3 12) = true := by decide +kernel
theorem strip_3_13 : checkAll cache (strip 3 13) = true := by decide +kernel
theorem strip_3_14 : checkAll cache (strip 3 14) = true := by decide +kernel
theorem strip_3_15 : checkAll cache (strip 3 15) = true := by decide +kernel
theorem strip_3_16 : checkAll cache (strip 3 16) = true := by decide +kernel
theorem strip_3_17 : checkAll cache (strip 3 17) = true := by decide +kernel
theorem strip_3_18 : checkAll cache (strip 3 18) = true := by decide +kernel
theorem strip_3_19 : checkAll cache (strip 3 19) = true := by decide +kernel
theorem strip_3_20 : checkAll cache (strip 3 20) = true := by decide +kernel
theorem strip_3_21 : checkAll cache (strip 3 21) = true := by decide +kernel
theorem strip_3_22 : checkAll cache (strip 3 22) = true := by decide +kernel
theorem strip_3_23 : checkAll cache (strip 3 23) = true := by decide +kernel
theorem strip_3_24 : checkAll cache (strip 3 24) = true := by decide +kernel
theorem strip_3_25 : checkAll cache (strip 3 25) = true := by decide +kernel
theorem strip_3_26 : checkAll cache (strip 3 26) = true := by decide +kernel
theorem strip_3_27 : checkAll cache (strip 3 27) = true := by decide +kernel
theorem strip_3_28 : checkAll cache (strip 3 28) = true := by decide +kernel
theorem strip_3_29 : checkAll cache (strip 3 29) = true := by decide +kernel
theorem strip_3_30 : checkAll cache (strip 3 30) = true := by decide +kernel
theorem row_3 : checkAll cache (family 3) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 => omega
  | 3 => exact strip_3_3
  | 4 => exact strip_3_4
  | 5 => exact strip_3_5
  | 6 => exact strip_3_6
  | 7 => exact strip_3_7
  | 8 => exact strip_3_8
  | 9 => exact strip_3_9
  | 10 => exact strip_3_10
  | 11 => exact strip_3_11
  | 12 => exact strip_3_12
  | 13 => exact strip_3_13
  | 14 => exact strip_3_14
  | 15 => exact strip_3_15
  | 16 => exact strip_3_16
  | 17 => exact strip_3_17
  | 18 => exact strip_3_18
  | 19 => exact strip_3_19
  | 20 => exact strip_3_20
  | 21 => exact strip_3_21
  | 22 => exact strip_3_22
  | 23 => exact strip_3_23
  | 24 => exact strip_3_24
  | 25 => exact strip_3_25
  | 26 => exact strip_3_26
  | 27 => exact strip_3_27
  | 28 => exact strip_3_28
  | 29 => exact strip_3_29
  | 30 => exact strip_3_30
  | _+31 => omega
end Offline2087.Price
