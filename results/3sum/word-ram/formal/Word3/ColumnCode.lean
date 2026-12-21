import Word3.ColumnOrder
import Word3.ZeroFrame
import Word3.Subroutine
import Word3.StreamPower

/-!
Fixed control for batched column readback. Runtime header register 9
is the number d of internal carry bits; 10 points to the representative
array; 11 initially holds the high-label width h and is replaced by p^h;
12 points to column zero; 13 points to the count block; 14 is the binary
carry code. The signed block immediately follows the count block.
-/

namespace Word3.Columns

open Word3.Ram Word3.Kron
open Word3.Zero.Low

def base : ℕ := 64
def endAt (D K : ℕ) := base + Emit.footprint 0 D K
def startAt (K : ℕ) := base + Emit.start 0 K
def targetAt (D K : ℕ) := base + Emit.source 0 D K
def readAt (K : ℕ) := base + output (Emit.head 0 K) K

def repeatMul (acc src : ℕ) : ℕ → Code
  | 0 => .skip
  | k+1 => .seq (.atom (.bin acc .mul acc src)) (repeatMul acc src k)

def initial (b : ℕ) := line [
  .const 0 (base : ℤ), .const 17 1, .const 18 2, .const 19 (b : ℤ), .const 20 6,
  .bin 16 .add 9 17, .bin 20 .mul 20 16, .const 25 0, .input 2 25,
  .const 26 3, .input 27 26, .const 28 1]

def finishHeader := line [
  .bin 28 .mul 28 18, .bin 15 .mul 11 27, .copy 21 15, .const 29 4,
  .bin 26 .add 2 2, .bin 26 .add 26 26, .bin 29 .add 29 26]

def setup (b p κ : ℕ) :=
  Code.seq (initial b) (.seq (Stream.power p 11 11) (.seq (repeatMul 28 2 κ) finishHeader))

/-- The column cursor is advanced by the exact number of cells. For a
    fixed cell, copy only its signed readout and a fresh zero placeholder. -/
def fetch := line [
  .bin 26 .add 22 21, .load 27 26, .store 23 27, .bin 23 .add 23 17,
  .store 23 25, .bin 23 .add 23 17, .bin 22 .add 22 15, .bin 24 .sub 24 17]

def row (j : ℕ) := Code.seq (.atom (.const 24 1)) (.seq (repeatMul 24 20 j)
  (.seq (line [.store 23 24,.bin 23 .add 23 17]) (.loop 24 fetch)))

def group : List ℕ → Code
  | [] => .skip
  | j :: js => .seq (row j) (group js)

def gather (K : ℕ) := Code.seq (line [.copy 22 12,.const 23 (startAt K : ℤ)])
  (.seq (group (Emit.degrees K))
    (line [.bin 23 .add 23 18, .copy 64 16, .bin 65 .sub 23 0]))

def targetStart := line [
  .bin 26 .div 21 11, .bin 26 .add 29 26, .input 31 26, .bin 31 .add 31 28,
  .copy 32 14, .const 33 0, .copy 30 16]

def targetStep := line [
  .bin 34 .mod 32 18, .bin 35 .mod 31 19, .bin 36 .mul 19 34, .bin 36 .add 35 36,
  .bin 36 .sub 36 33, .store 23 36, .bin 23 .add 23 17, .bin 31 .div 31 19,
  .bin 32 .div 32 18, .copy 33 34, .bin 30 .sub 30 17]

def target := Code.seq targetStart (.loop 30 targetStep)

def write (K : ℕ) := line [
  .bin 26 .add 13 21, .store 26 (readAt K),
  .bin 26 .add 26 15, .store 26 (readAt K+1)]

/-- Preserve the original ID in 4, read the representative index at
    rep[j] and retain the high-label remainder. -/
def redirect := line [.copy 4 21,.bin 26 .div 21 11,.bin 26 .add 10 26,
    .load 27 26,.bin 27 .mul 27 11,.bin 26 .mod 21 11,.bin 21 .add 27 26]

def collect (K : ℕ) := Code.seq redirect (.seq (gather K) (.atom (.copy 21 4)))

def cell (b K : ℕ) :=
  Code.seq (.atom (.bin 21 .sub 21 17))
    (.seq (collect K) (.seq target (.seq (Relocate.program (Emit.process 0 K (2*b-1))) (write K))))

def program (b p κ K : ℕ) := Code.seq (setup b p κ) (.loop 21 (cell b K))

def groupTime (D : ℕ) : List ℕ → ℕ
  | [] => 1
  | j :: js => (58+17*j+141*(6*D)^j)+groupTime D js+1

def gatherTime (D K : ℕ) := 89+groupTime D (Emit.degrees K)
def targetTime (D : ℕ) := 124+192*D
def setupTime (κ h : ℕ) := 419+39*h+17*κ
def cellTime (D K terminal : ℕ) := 227+gatherTime D K+targetTime D+32*terminal

def budget (κ h D K count terminal : ℕ) :=
  setupTime κ h + (3 + (cellTime D K terminal+4)*count) + 1

/-- High interval frame outside the currently written section. Lower
    slots below 22 and the fixed digit parameters stay live. -/
def stable (i : ℕ) := i < 22 ∨ i = 25 ∨ i = 28 ∨ i = 29

def Guard (lo hi : ℕ) (m n : Store) :=
  ∀ i, stable i ∨ (base ≤ i ∧ (i < lo ∨ hi ≤ i)) → n i = m i

def Header (d h col out carry : ℕ) (m : Store) : Prop :=
  m 9 = (d : ℤ) ∧ m 11 = (h : ℤ) ∧ m 12 = (col : ℤ) ∧
    m 13 = (out : ℤ) ∧ m 14 = (carry : ℤ)

structure Params (D b H count col out carry off n : ℕ) (m : Store) : Prop where
  origin : m 0 = (base : ℤ)
  high : m 11 = (H : ℤ)
  source : m 12 = (col : ℤ)
  result : m 13 = (out : ℤ)
  mask : m 14 = (carry : ℤ)
  cells : m 15 = (count : ℤ)
  dim : m 16 = (D : ℤ)
  one : m 17 = 1
  two : m 18 = 2
  radix : m 19 = (b : ℤ)
  atoms : m 20 = (↑(6*D : ℕ))
  zero : m 25 = 0
  shift : m 28 = (↑(2*off : ℕ))
  input : m 29 = (↑(4+4*n : ℕ))

def Prefix (m n : Store) : Prop :=
  ∀ i, (9 ≤ i ∧ i ≤ 20) ∨ i = 25 ∨ i = 28 ∨ i = 29 → n i = m i

structure Room (s w D K count col out : ℕ) : Prop where
  src : endAt D K ≤ col
  dst : endAt D K ≤ out
  input : col + Word3.Zero.Low.Packet.requestCount D K * count ≤ s
  answer : out+2*count ≤ s
  apart : Stream.Far col out (Packet.requestCount D K * count) (2*count)
  short : s ≤ w

end Word3.Columns
