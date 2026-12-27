import Candidate.Offline2087.Strip03
namespace Offline2087.Price
set_option maxRecDepth 6000
set_option maxHeartbeats 4500000
theorem strip_2_2 : checkAll cache (strip 2 2) = true := by decide +kernel
theorem strip_2_3 : checkAll cache (strip 2 3) = true := by decide +kernel
theorem strip_2_4 : checkAll cache (strip 2 4) = true := by decide +kernel
theorem strip_2_5 : checkAll cache (strip 2 5) = true := by decide +kernel
theorem strip_2_6 : checkAll cache (strip 2 6) = true := by decide +kernel
theorem strip_2_7 : checkAll cache (strip 2 7) = true := by decide +kernel
theorem strip_2_8 : checkAll cache (strip 2 8) = true := by decide +kernel
theorem strip_2_9 : checkAll cache (strip 2 9) = true := by decide +kernel
theorem strip_2_10 : checkAll cache (strip 2 10) = true := by decide +kernel
theorem strip_2_11 : checkAll cache (strip 2 11) = true := by decide +kernel
theorem strip_2_12 : checkAll cache (strip 2 12) = true := by decide +kernel
theorem strip_2_13 : checkAll cache (strip 2 13) = true := by decide +kernel
theorem strip_2_14 : checkAll cache (strip 2 14) = true := by decide +kernel
theorem strip_2_15 : checkAll cache (strip 2 15) = true := by decide +kernel
theorem strip_2_16 : checkAll cache (strip 2 16) = true := by decide +kernel
theorem strip_2_17 : checkAll cache (strip 2 17) = true := by decide +kernel
theorem strip_2_18 : checkAll cache (strip 2 18) = true := by decide +kernel
theorem strip_2_19 : checkAll cache (strip 2 19) = true := by decide +kernel
theorem strip_2_20 : checkAll cache (strip 2 20) = true := by decide +kernel
theorem strip_2_21 : checkAll cache (strip 2 21) = true := by decide +kernel
theorem strip_2_22 : checkAll cache (strip 2 22) = true := by decide +kernel
theorem strip_2_23 : checkAll cache (strip 2 23) = true := by decide +kernel
theorem strip_2_24 : checkAll cache (strip 2 24) = true := by decide +kernel
theorem strip_2_25 : checkAll cache (strip 2 25) = true := by decide +kernel
theorem strip_2_26 : checkAll cache (strip 2 26) = true := by decide +kernel
theorem strip_2_27 : checkAll cache (strip 2 27) = true := by decide +kernel
theorem strip_2_28 : checkAll cache (strip 2 28) = true := by decide +kernel
theorem strip_2_29 : checkAll cache (strip 2 29) = true := by decide +kernel
theorem strip_2_30 : checkAll cache (strip 2 30) = true := by decide +kernel
theorem row_2 : checkAll cache (family 2) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 => omega
  | 2 => exact strip_2_2
  | 3 => exact strip_2_3
  | 4 => exact strip_2_4
  | 5 => exact strip_2_5
  | 6 => exact strip_2_6
  | 7 => exact strip_2_7
  | 8 => exact strip_2_8
  | 9 => exact strip_2_9
  | 10 => exact strip_2_10
  | 11 => exact strip_2_11
  | 12 => exact strip_2_12
  | 13 => exact strip_2_13
  | 14 => exact strip_2_14
  | 15 => exact strip_2_15
  | 16 => exact strip_2_16
  | 17 => exact strip_2_17
  | 18 => exact strip_2_18
  | 19 => exact strip_2_19
  | 20 => exact strip_2_20
  | 21 => exact strip_2_21
  | 22 => exact strip_2_22
  | 23 => exact strip_2_23
  | 24 => exact strip_2_24
  | 25 => exact strip_2_25
  | 26 => exact strip_2_26
  | 27 => exact strip_2_27
  | 28 => exact strip_2_28
  | 29 => exact strip_2_29
  | 30 => exact strip_2_30
  | _+31 => omega
theorem strip_1_1 : checkAll cache (strip 1 1) = true := by decide +kernel
theorem strip_1_2 : checkAll cache (strip 1 2) = true := by decide +kernel
theorem strip_1_3 : checkAll cache (strip 1 3) = true := by decide +kernel
theorem strip_1_4 : checkAll cache (strip 1 4) = true := by decide +kernel
theorem strip_1_5 : checkAll cache (strip 1 5) = true := by decide +kernel
theorem strip_1_6 : checkAll cache (strip 1 6) = true := by decide +kernel
theorem strip_1_7 : checkAll cache (strip 1 7) = true := by decide +kernel
theorem strip_1_8 : checkAll cache (strip 1 8) = true := by decide +kernel
theorem strip_1_9 : checkAll cache (strip 1 9) = true := by decide +kernel
theorem strip_1_10 : checkAll cache (strip 1 10) = true := by decide +kernel
theorem strip_1_11 : checkAll cache (strip 1 11) = true := by decide +kernel
theorem strip_1_12 : checkAll cache (strip 1 12) = true := by decide +kernel
theorem strip_1_13 : checkAll cache (strip 1 13) = true := by decide +kernel
theorem strip_1_14 : checkAll cache (strip 1 14) = true := by decide +kernel
theorem strip_1_15 : checkAll cache (strip 1 15) = true := by decide +kernel
theorem strip_1_16 : checkAll cache (strip 1 16) = true := by decide +kernel
theorem strip_1_17 : checkAll cache (strip 1 17) = true := by decide +kernel
theorem strip_1_18 : checkAll cache (strip 1 18) = true := by decide +kernel
theorem strip_1_19 : checkAll cache (strip 1 19) = true := by decide +kernel
theorem strip_1_20 : checkAll cache (strip 1 20) = true := by decide +kernel
theorem strip_1_21 : checkAll cache (strip 1 21) = true := by decide +kernel
theorem strip_1_22 : checkAll cache (strip 1 22) = true := by decide +kernel
theorem strip_1_23 : checkAll cache (strip 1 23) = true := by decide +kernel
theorem strip_1_24 : checkAll cache (strip 1 24) = true := by decide +kernel
theorem strip_1_25 : checkAll cache (strip 1 25) = true := by decide +kernel
theorem strip_1_26 : checkAll cache (strip 1 26) = true := by decide +kernel
theorem strip_1_27 : checkAll cache (strip 1 27) = true := by decide +kernel
theorem strip_1_28 : checkAll cache (strip 1 28) = true := by decide +kernel
theorem strip_1_29 : checkAll cache (strip 1 29) = true := by decide +kernel
theorem strip_1_30 : checkAll cache (strip 1 30) = true := by decide +kernel
theorem row_1 : checkAll cache (family 1) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 => omega
  | 1 => exact strip_1_1
  | 2 => exact strip_1_2
  | 3 => exact strip_1_3
  | 4 => exact strip_1_4
  | 5 => exact strip_1_5
  | 6 => exact strip_1_6
  | 7 => exact strip_1_7
  | 8 => exact strip_1_8
  | 9 => exact strip_1_9
  | 10 => exact strip_1_10
  | 11 => exact strip_1_11
  | 12 => exact strip_1_12
  | 13 => exact strip_1_13
  | 14 => exact strip_1_14
  | 15 => exact strip_1_15
  | 16 => exact strip_1_16
  | 17 => exact strip_1_17
  | 18 => exact strip_1_18
  | 19 => exact strip_1_19
  | 20 => exact strip_1_20
  | 21 => exact strip_1_21
  | 22 => exact strip_1_22
  | 23 => exact strip_1_23
  | 24 => exact strip_1_24
  | 25 => exact strip_1_25
  | 26 => exact strip_1_26
  | 27 => exact strip_1_27
  | 28 => exact strip_1_28
  | 29 => exact strip_1_29
  | 30 => exact strip_1_30
  | _+31 => omega
end Offline2087.Price
