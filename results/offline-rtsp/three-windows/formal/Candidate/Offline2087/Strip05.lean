import Candidate.Offline2087.Strip08
namespace Offline2087.Price
set_option maxRecDepth 6000
set_option maxHeartbeats 4500000
theorem strip_7_7 : checkAll cache (strip 7 7) = true := by decide +kernel
theorem strip_7_8 : checkAll cache (strip 7 8) = true := by decide +kernel
theorem strip_7_9 : checkAll cache (strip 7 9) = true := by decide +kernel
theorem strip_7_10 : checkAll cache (strip 7 10) = true := by decide +kernel
theorem strip_7_11 : checkAll cache (strip 7 11) = true := by decide +kernel
theorem strip_7_12 : checkAll cache (strip 7 12) = true := by decide +kernel
theorem strip_7_13 : checkAll cache (strip 7 13) = true := by decide +kernel
theorem strip_7_14 : checkAll cache (strip 7 14) = true := by decide +kernel
theorem strip_7_15 : checkAll cache (strip 7 15) = true := by decide +kernel
theorem strip_7_16 : checkAll cache (strip 7 16) = true := by decide +kernel
theorem strip_7_17 : checkAll cache (strip 7 17) = true := by decide +kernel
theorem strip_7_18 : checkAll cache (strip 7 18) = true := by decide +kernel
theorem strip_7_19 : checkAll cache (strip 7 19) = true := by decide +kernel
theorem strip_7_20 : checkAll cache (strip 7 20) = true := by decide +kernel
theorem strip_7_21 : checkAll cache (strip 7 21) = true := by decide +kernel
theorem strip_7_22 : checkAll cache (strip 7 22) = true := by decide +kernel
theorem strip_7_23 : checkAll cache (strip 7 23) = true := by decide +kernel
theorem strip_7_24 : checkAll cache (strip 7 24) = true := by decide +kernel
theorem strip_7_25 : checkAll cache (strip 7 25) = true := by decide +kernel
theorem strip_7_26 : checkAll cache (strip 7 26) = true := by decide +kernel
theorem strip_7_27 : checkAll cache (strip 7 27) = true := by decide +kernel
theorem strip_7_28 : checkAll cache (strip 7 28) = true := by decide +kernel
theorem strip_7_29 : checkAll cache (strip 7 29) = true := by decide +kernel
theorem strip_7_30 : checkAll cache (strip 7 30) = true := by decide +kernel
theorem row_7 : checkAll cache (family 7) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
  | 7 => exact strip_7_7
  | 8 => exact strip_7_8
  | 9 => exact strip_7_9
  | 10 => exact strip_7_10
  | 11 => exact strip_7_11
  | 12 => exact strip_7_12
  | 13 => exact strip_7_13
  | 14 => exact strip_7_14
  | 15 => exact strip_7_15
  | 16 => exact strip_7_16
  | 17 => exact strip_7_17
  | 18 => exact strip_7_18
  | 19 => exact strip_7_19
  | 20 => exact strip_7_20
  | 21 => exact strip_7_21
  | 22 => exact strip_7_22
  | 23 => exact strip_7_23
  | 24 => exact strip_7_24
  | 25 => exact strip_7_25
  | 26 => exact strip_7_26
  | 27 => exact strip_7_27
  | 28 => exact strip_7_28
  | 29 => exact strip_7_29
  | 30 => exact strip_7_30
  | _+31 => omega
theorem strip_6_6 : checkAll cache (strip 6 6) = true := by decide +kernel
theorem strip_6_7 : checkAll cache (strip 6 7) = true := by decide +kernel
theorem strip_6_8 : checkAll cache (strip 6 8) = true := by decide +kernel
theorem strip_6_9 : checkAll cache (strip 6 9) = true := by decide +kernel
theorem strip_6_10 : checkAll cache (strip 6 10) = true := by decide +kernel
theorem strip_6_11 : checkAll cache (strip 6 11) = true := by decide +kernel
theorem strip_6_12 : checkAll cache (strip 6 12) = true := by decide +kernel
theorem strip_6_13 : checkAll cache (strip 6 13) = true := by decide +kernel
theorem strip_6_14 : checkAll cache (strip 6 14) = true := by decide +kernel
theorem strip_6_15 : checkAll cache (strip 6 15) = true := by decide +kernel
theorem strip_6_16 : checkAll cache (strip 6 16) = true := by decide +kernel
theorem strip_6_17 : checkAll cache (strip 6 17) = true := by decide +kernel
theorem strip_6_18 : checkAll cache (strip 6 18) = true := by decide +kernel
theorem strip_6_19 : checkAll cache (strip 6 19) = true := by decide +kernel
theorem strip_6_20 : checkAll cache (strip 6 20) = true := by decide +kernel
theorem strip_6_21 : checkAll cache (strip 6 21) = true := by decide +kernel
theorem strip_6_22 : checkAll cache (strip 6 22) = true := by decide +kernel
theorem strip_6_23 : checkAll cache (strip 6 23) = true := by decide +kernel
theorem strip_6_24 : checkAll cache (strip 6 24) = true := by decide +kernel
theorem strip_6_25 : checkAll cache (strip 6 25) = true := by decide +kernel
theorem strip_6_26 : checkAll cache (strip 6 26) = true := by decide +kernel
theorem strip_6_27 : checkAll cache (strip 6 27) = true := by decide +kernel
theorem strip_6_28 : checkAll cache (strip 6 28) = true := by decide +kernel
theorem strip_6_29 : checkAll cache (strip 6 29) = true := by decide +kernel
theorem strip_6_30 : checkAll cache (strip 6 30) = true := by decide +kernel
theorem row_6 : checkAll cache (family 6) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 => omega
  | 6 => exact strip_6_6
  | 7 => exact strip_6_7
  | 8 => exact strip_6_8
  | 9 => exact strip_6_9
  | 10 => exact strip_6_10
  | 11 => exact strip_6_11
  | 12 => exact strip_6_12
  | 13 => exact strip_6_13
  | 14 => exact strip_6_14
  | 15 => exact strip_6_15
  | 16 => exact strip_6_16
  | 17 => exact strip_6_17
  | 18 => exact strip_6_18
  | 19 => exact strip_6_19
  | 20 => exact strip_6_20
  | 21 => exact strip_6_21
  | 22 => exact strip_6_22
  | 23 => exact strip_6_23
  | 24 => exact strip_6_24
  | 25 => exact strip_6_25
  | 26 => exact strip_6_26
  | 27 => exact strip_6_27
  | 28 => exact strip_6_28
  | 29 => exact strip_6_29
  | 30 => exact strip_6_30
  | _+31 => omega
theorem strip_5_5 : checkAll cache (strip 5 5) = true := by decide +kernel
theorem strip_5_6 : checkAll cache (strip 5 6) = true := by decide +kernel
theorem strip_5_7 : checkAll cache (strip 5 7) = true := by decide +kernel
theorem strip_5_8 : checkAll cache (strip 5 8) = true := by decide +kernel
theorem strip_5_9 : checkAll cache (strip 5 9) = true := by decide +kernel
theorem strip_5_10 : checkAll cache (strip 5 10) = true := by decide +kernel
theorem strip_5_11 : checkAll cache (strip 5 11) = true := by decide +kernel
theorem strip_5_12 : checkAll cache (strip 5 12) = true := by decide +kernel
theorem strip_5_13 : checkAll cache (strip 5 13) = true := by decide +kernel
theorem strip_5_14 : checkAll cache (strip 5 14) = true := by decide +kernel
theorem strip_5_15 : checkAll cache (strip 5 15) = true := by decide +kernel
theorem strip_5_16 : checkAll cache (strip 5 16) = true := by decide +kernel
theorem strip_5_17 : checkAll cache (strip 5 17) = true := by decide +kernel
theorem strip_5_18 : checkAll cache (strip 5 18) = true := by decide +kernel
theorem strip_5_19 : checkAll cache (strip 5 19) = true := by decide +kernel
theorem strip_5_20 : checkAll cache (strip 5 20) = true := by decide +kernel
theorem strip_5_21 : checkAll cache (strip 5 21) = true := by decide +kernel
theorem strip_5_22 : checkAll cache (strip 5 22) = true := by decide +kernel
theorem strip_5_23 : checkAll cache (strip 5 23) = true := by decide +kernel
theorem strip_5_24 : checkAll cache (strip 5 24) = true := by decide +kernel
theorem strip_5_25 : checkAll cache (strip 5 25) = true := by decide +kernel
theorem strip_5_26 : checkAll cache (strip 5 26) = true := by decide +kernel
theorem strip_5_27 : checkAll cache (strip 5 27) = true := by decide +kernel
theorem strip_5_28 : checkAll cache (strip 5 28) = true := by decide +kernel
theorem strip_5_29 : checkAll cache (strip 5 29) = true := by decide +kernel
theorem strip_5_30 : checkAll cache (strip 5 30) = true := by decide +kernel
theorem row_5 : checkAll cache (family 5) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 | 1 | 2 | 3 | 4 => omega
  | 5 => exact strip_5_5
  | 6 => exact strip_5_6
  | 7 => exact strip_5_7
  | 8 => exact strip_5_8
  | 9 => exact strip_5_9
  | 10 => exact strip_5_10
  | 11 => exact strip_5_11
  | 12 => exact strip_5_12
  | 13 => exact strip_5_13
  | 14 => exact strip_5_14
  | 15 => exact strip_5_15
  | 16 => exact strip_5_16
  | 17 => exact strip_5_17
  | 18 => exact strip_5_18
  | 19 => exact strip_5_19
  | 20 => exact strip_5_20
  | 21 => exact strip_5_21
  | 22 => exact strip_5_22
  | 23 => exact strip_5_23
  | 24 => exact strip_5_24
  | 25 => exact strip_5_25
  | 26 => exact strip_5_26
  | 27 => exact strip_5_27
  | 28 => exact strip_5_28
  | 29 => exact strip_5_29
  | 30 => exact strip_5_30
  | _+31 => omega
end Offline2087.Price
