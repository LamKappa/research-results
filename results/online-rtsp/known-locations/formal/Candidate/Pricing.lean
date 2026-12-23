import Candidate.Seeds

namespace OnlineRTSP.Pricing

/-- 40-bit lanes, low lane first. A chunk of 80 cells is a nonnegative
    integer, read by kernel reduction. No foreign computation oracle. -/
def radix : Nat := 1099511627776
def lane (x : Nat) : Nat := x % radix
def nextWord (x : Nat) : Nat := x / radix
def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,w => lane w :: unpack k (nextWord w)
def laneSum : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,w => lane w + laneSum k (nextWord w)

abbrev Vector := List Nat
def cells (v : Vector) := v.flatMap (unpack 80)
def gross : Vector → Nat
  | [] => 0
  | w :: ws => laneSum 80 w + gross ws

def peak : Vector → Nat
  | [] => 0
  | w::_ => lane w

theorem unpack_width (k w : Nat) : (unpack k w).length = k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp [unpack,ih]

theorem cells_width (v : Vector) : (cells v).length = v.length*80 :=
  flat_size _ _ _ (unpack_width 80)

theorem laneSum_spec (k w : Nat) : laneSum k w = (unpack k w).sum := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp [unpack,laneSum,ih]

theorem gross_spec (v : Vector) : gross v = (cells v).sum := by
  induction v with
  | nil => rfl
  | cons w v ih =>
    rw [gross,ih,laneSum_spec]
    unfold cells
    rw [List.flatMap_cons,List.sum_append]

theorem peak_spec (v : Vector) : peak v = (cells v).headD 0 := by
  cases v with
  | nil => rfl
  | cons w v => rfl

structure Side where
  income : Nat
  surcharge : Nat
  prices : Vector

structure Region where
  lo : Nat
  hi : Nat
  rho : Nat
  credited : Nat
  premium : Nat
  n : Nat
  left : Side
  right : Side
  extend : Bool

/-- Budget units: x on a million grid, gross on a billion grid, H on a
    two-billion grid. This test uses the computed sum, never the stored sum. -/
def endCheck (s : Side) (x w rho g e n : Nat) : Bool :=
  (s.prices.length * 80 == n) &&
  (64*1000000000*(3*g+2*s.income)*n +
    64*n*(x+1500*rho)*259999*(1000000+x) ≥
   64*1000000000*gross s.prices +
    64*n*(x+1500*rho)*1000000000000+n*259999*w*w) &&
  (1000*(peak s.prices + 2*s.surcharge + e) ≤
    3000*g + 2259999*(x+1500*rho))

def upper (v : Region) := if v.extend then 3000000 else v.hi
def rightSide (v : Region) := if v.extend then v.left else v.right

def verified (v : Region) : Bool :=
  let d := upper v - v.lo
  (0 < v.n) && (0 < v.rho) && (v.lo < v.hi) && (v.hi ≤ 1000000) &&
    (!v.extend || (v.hi == 1000000 && v.rho == 1000)) &&
    (endCheck v.left v.lo d v.rho v.credited v.premium v.n) &&
    (endCheck (rightSide v) (upper v) (7*d) v.rho v.credited v.premium v.n)

def chain : Nat → List Region → Bool
  | a, [] => a==3000000
  | a, v::vs => (a == v.lo) && verified v && chain (upper v) vs

end OnlineRTSP.Pricing
