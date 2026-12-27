import Candidate.Offline2087.Cache
namespace Offline2087.Price

set_option maxRecDepth 7000
set_option maxHeartbeats 5000000

theorem verified1 : cache 1 = assemble (entry 1) (List.range 31) := by decide +kernel
theorem verified2 : cache 2 = assemble (entry 2) (List.range 31) := by decide +kernel
theorem verified3 : cache 3 = assemble (entry 3) (List.range 31) := by decide +kernel
theorem verified4 : cache 4 = assemble (entry 4) (List.range 31) := by decide +kernel
theorem verified5 : cache 5 = assemble (entry 5) (List.range 31) := by decide +kernel
theorem verified6 : cache 6 = assemble (entry 6) (List.range 31) := by decide +kernel
theorem verified7 : cache 7 = assemble (entry 7) (List.range 31) := by decide +kernel
theorem verified8 : cache 8 = assemble (entry 8) (List.range 31) := by decide +kernel
theorem verified9 : cache 9 = assemble (entry 9) (List.range 31) := by decide +kernel
theorem verified10 : cache 10 = assemble (entry 10) (List.range 31) := by decide +kernel
theorem verified11 : cache 11 = assemble (entry 11) (List.range 31) := by decide +kernel
theorem verified12 : cache 12 = assemble (entry 12) (List.range 31) := by decide +kernel
theorem verified14 : cache 14 = assemble (entry 14) (List.range 31) := by decide +kernel
theorem verified15 : cache 15 = assemble (entry 15) (List.range 31) := by decide +kernel
theorem verified16 : cache 16 = assemble (entry 16) (List.range 31) := by decide +kernel
theorem verified17 : cache 17 = assemble (entry 17) (List.range 31) := by decide +kernel
theorem verified18 : cache 18 = assemble (entry 18) (List.range 31) := by decide +kernel
theorem verified19 : cache 19 = assemble (entry 19) (List.range 31) := by decide +kernel
theorem verified20 : cache 20 = assemble (entry 20) (List.range 31) := by decide +kernel
theorem verified21 : cache 21 = assemble (entry 21) (List.range 31) := by decide +kernel
theorem verified22 : cache 22 = assemble (entry 22) (List.range 31) := by decide +kernel
theorem verified23 : cache 23 = assemble (entry 23) (List.range 31) := by decide +kernel

theorem cache_ok : IsTable grid cache := by
  intro k h
  have correct : cache k = assemble (entry k) (List.range 31) := by
    match k with
    | 0 => exact verified0
    | 1 => exact verified1
    | 2 => exact verified2
    | 3 => exact verified3
    | 4 => exact verified4
    | 5 => exact verified5
    | 6 => exact verified6
    | 7 => exact verified7
    | 8 => exact verified8
    | 9 => exact verified9
    | 10 => exact verified10
    | 11 => exact verified11
    | 12 => exact verified12
    | 13 => exact verified13
    | 14 => exact verified14
    | 15 => exact verified15
    | 16 => exact verified16
    | 17 => exact verified17
    | 18 => exact verified18
    | 19 => exact verified19
    | 20 => exact verified20
    | 21 => exact verified21
    | 22 => exact verified22
    | 23 => exact verified23
    | _+24 => omega
  exact correct.trans (assembled ..)

end Offline2087.Price
