import Candidate.Offline2087.Strip01
namespace Offline2087.Price
set_option maxRecDepth 6000
set_option maxHeartbeats 4500000
theorem strip_0_0 : checkAll cache (strip 0 0) = true := by decide +kernel
theorem strip_0_1 : checkAll cache (strip 0 1) = true := by decide +kernel
theorem strip_0_2 : checkAll cache (strip 0 2) = true := by decide +kernel
theorem strip_0_3 : checkAll cache (strip 0 3) = true := by decide +kernel
theorem strip_0_4 : checkAll cache (strip 0 4) = true := by decide +kernel
theorem strip_0_5 : checkAll cache (strip 0 5) = true := by decide +kernel
theorem strip_0_6 : checkAll cache (strip 0 6) = true := by decide +kernel
theorem strip_0_7 : checkAll cache (strip 0 7) = true := by decide +kernel
theorem strip_0_8 : checkAll cache (strip 0 8) = true := by decide +kernel
theorem strip_0_9 : checkAll cache (strip 0 9) = true := by decide +kernel
theorem strip_0_10 : checkAll cache (strip 0 10) = true := by decide +kernel
theorem strip_0_11 : checkAll cache (strip 0 11) = true := by decide +kernel
theorem strip_0_12 : checkAll cache (strip 0 12) = true := by decide +kernel
theorem strip_0_13 : checkAll cache (strip 0 13) = true := by decide +kernel
theorem strip_0_14 : checkAll cache (strip 0 14) = true := by decide +kernel
theorem strip_0_15 : checkAll cache (strip 0 15) = true := by decide +kernel
theorem strip_0_16 : checkAll cache (strip 0 16) = true := by decide +kernel
theorem strip_0_17 : checkAll cache (strip 0 17) = true := by decide +kernel
theorem strip_0_18 : checkAll cache (strip 0 18) = true := by decide +kernel
theorem strip_0_19 : checkAll cache (strip 0 19) = true := by decide +kernel
theorem strip_0_20 : checkAll cache (strip 0 20) = true := by decide +kernel
theorem strip_0_21 : checkAll cache (strip 0 21) = true := by decide +kernel
theorem strip_0_22 : checkAll cache (strip 0 22) = true := by decide +kernel
theorem strip_0_23 : checkAll cache (strip 0 23) = true := by decide +kernel
theorem strip_0_24 : checkAll cache (strip 0 24) = true := by decide +kernel
theorem strip_0_25 : checkAll cache (strip 0 25) = true := by decide +kernel
theorem strip_0_26 : checkAll cache (strip 0 26) = true := by decide +kernel
theorem strip_0_27 : checkAll cache (strip 0 27) = true := by decide +kernel
theorem strip_0_28 : checkAll cache (strip 0 28) = true := by decide +kernel
theorem strip_0_29 : checkAll cache (strip 0 29) = true := by decide +kernel
theorem strip_0_30 : checkAll cache (strip 0 30) = true := by decide +kernel
theorem row_0 : checkAll cache (family 0) = true := by
  apply strips_to_family
  intro b hb k
  match b with
  | 0 => exact strip_0_0
  | 1 => exact strip_0_1
  | 2 => exact strip_0_2
  | 3 => exact strip_0_3
  | 4 => exact strip_0_4
  | 5 => exact strip_0_5
  | 6 => exact strip_0_6
  | 7 => exact strip_0_7
  | 8 => exact strip_0_8
  | 9 => exact strip_0_9
  | 10 => exact strip_0_10
  | 11 => exact strip_0_11
  | 12 => exact strip_0_12
  | 13 => exact strip_0_13
  | 14 => exact strip_0_14
  | 15 => exact strip_0_15
  | 16 => exact strip_0_16
  | 17 => exact strip_0_17
  | 18 => exact strip_0_18
  | 19 => exact strip_0_19
  | 20 => exact strip_0_20
  | 21 => exact strip_0_21
  | 22 => exact strip_0_22
  | 23 => exact strip_0_23
  | 24 => exact strip_0_24
  | 25 => exact strip_0_25
  | 26 => exact strip_0_26
  | 27 => exact strip_0_27
  | 28 => exact strip_0_28
  | 29 => exact strip_0_29
  | 30 => exact strip_0_30
  | _+31 => omega
end Offline2087.Price
