import Lean
import Candidate.Offline2087.Block

/-! Internal numerals are generated for convenience only. The Lean kernel
validates each equality with the uncached list expression. -/
namespace Offline2087.Price
open Lean Elab Term
elab "cachedField" k:num : term => do
  let n := assemble (entry k.getNat) (List.range 31)
  return mkRawNatLit n

noncomputable def cache : Nat → Nat
  | 0 => cachedField 0
  | 1 => cachedField 1
  | 2 => cachedField 2
  | 3 => cachedField 3
  | 4 => cachedField 4
  | 5 => cachedField 5
  | 6 => cachedField 6
  | 7 => cachedField 7
  | 8 => cachedField 8
  | 9 => cachedField 9
  | 10 => cachedField 10
  | 11 => cachedField 11
  | 12 => cachedField 12
  | 13 => cachedField 13
  | 14 => cachedField 14
  | 15 => cachedField 15
  | 16 => cachedField 16
  | 17 => cachedField 17
  | 18 => cachedField 18
  | 19 => cachedField 19
  | 20 => cachedField 20
  | 21 => cachedField 21
  | 22 => cachedField 22
  | 23 => cachedField 23
  | _ => 0

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem verified0 : cache 0 = assemble (entry 0) (List.range 31) := by decide +kernel
theorem verified13 : cache 13 = assemble (entry 13) (List.range 31) := by decide +kernel
theorem singleX : checkX cache ⟨7,14,30⟩ = true := by decide +kernel
end Offline2087.Price
