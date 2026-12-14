import ST.Bank
import ST.Rows

/-! Independent bridge from packed integers to the rational action
formulae. Every lane and the bias row go through definitional reduction. -/
namespace ST.Kernel
open ST.Local

def cellOK (r i : Nat) : Bool :=
  let z := bank r / 2^(92*(i+1)) % radix
  decide (z ≤ 2*bias) && decide ((z:Rat)-bias = (den:Rat)*col r i)

def rowOK (r : Nat) : Bool :=
  decide (bank r % radix = 1) && (List.range 48).all (cellOK r)
def blockOK (i : Nat) := (List.range 25).all (fun j => rowOK (25*i+j))

def targetOK (i : Nat) : Bool :=
  let y := packet.offset / 2^(92*(i+1)) % radix
  decide (scale*(2*bias)+y < radix) && packet.mask.testBit (91+92*(i+1)) &&
    decide ((high:Int)-(scale:Int)*bias-y = (den:Int)*1000*rhs i)

set_option maxHeartbeats 30000000
set_option maxRecDepth 10000

theorem target_verified : (List.range 48).all targetOK = true := by decide +kernel
theorem offset_verified : scale*(2*bias)+packet.offset % radix < radix := by decide +kernel

theorem chunk0 : blockOK 0 = true := by decide +kernel
theorem chunk1 : blockOK 1 = true := by decide +kernel
theorem chunk2 : blockOK 2 = true := by decide +kernel
theorem chunk3 : blockOK 3 = true := by decide +kernel
theorem chunk4 : blockOK 4 = true := by decide +kernel
theorem chunk5 : blockOK 5 = true := by decide +kernel
theorem chunk6 : blockOK 6 = true := by decide +kernel
theorem chunk7 : blockOK 7 = true := by decide +kernel
theorem chunk8 : blockOK 8 = true := by decide +kernel
theorem chunk9 : blockOK 9 = true := by decide +kernel
theorem chunk10 : blockOK 10 = true := by decide +kernel
theorem chunk11 : blockOK 11 = true := by decide +kernel
theorem chunk12 : blockOK 12 = true := by decide +kernel
theorem chunk13 : blockOK 13 = true := by decide +kernel
theorem chunk14 : blockOK 14 = true := by decide +kernel
theorem chunk15 : blockOK 15 = true := by decide +kernel
theorem chunk16 : blockOK 16 = true := by decide +kernel
theorem chunk17 : blockOK 17 = true := by decide +kernel
theorem chunk18 : blockOK 18 = true := by decide +kernel
theorem chunk19 : blockOK 19 = true := by decide +kernel
theorem chunk20 : blockOK 20 = true := by decide +kernel
theorem chunk21 : blockOK 21 = true := by decide +kernel
theorem chunk22 : blockOK 22 = true := by decide +kernel
theorem chunk23 : blockOK 23 = true := by decide +kernel
theorem chunk24 : blockOK 24 = true := by decide +kernel
theorem chunk25 : blockOK 25 = true := by decide +kernel
theorem chunk26 : blockOK 26 = true := by decide +kernel
theorem chunk27 : blockOK 27 = true := by decide +kernel
theorem chunk28 : blockOK 28 = true := by decide +kernel
theorem chunk29 : blockOK 29 = true := by decide +kernel
theorem chunk30 : blockOK 30 = true := by decide +kernel
theorem chunk31 : blockOK 31 = true := by decide +kernel

theorem all_chunks : (List.range 32).all blockOK = true := by
  simp only [List.range_succ, List.all_append, List.all_cons, List.all_nil, List.range_zero,
    chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27, chunk28, chunk29, chunk30, chunk31, Bool.and_true]
end ST.Kernel
