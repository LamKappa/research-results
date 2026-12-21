import Word3.Machine

/-!
Uniform integer Kronecker transforms on the shared Word RAM. The static
matrix and radix occur in the finite code tree. Depth and all base pointers
come from the data. Register 0 holds d, 1 and 2 point to the operands and 3
points to a disjoint work vector. Registers 4 through 15 are temporary.
-/

namespace Word3.Kron

open Word3.Ram

abbrev Mat (R : Nat) := Fin R → Fin R → Int

/-- A fixed sequence of n instructions costs 17n+1 in this encoding. -/
def line : List Instr → Code
  | [] => .skip
  | a :: as => .seq (.atom a) (line as)

def setup (R : Nat) : Code :=
  .seq (line [.const 5 1, .const 6 (R : Int), .const 4 1, .copy 7 0])
    (.seq (.loop 7 (line [.bin 4 .mul 4 6, .bin 7 .sub 7 5]))
      (line [.bin 8 .div 4 6, .copy 7 0]))

variable {R : Nat}

/-- One literal coefficient times one input word. The read base is 11.
    The running sum is 10. -/
def term (M : Mat R) (i j : Fin R) : Code :=
  line [.const 15 (j.val : Int), .bin 14 .add 11 15, .load 12 14,
        .const 13 (M i j), .bin 12 .mul 13 12, .bin 10 .add 10 12]

def dot (M : Mat R) (i : Fin R) : List (Fin R) → Code
  | [] => .skip
  | j :: js => .seq (term M i j) (dot M i js)

/-- The least significant digit is transformed and moved to the highest place.
    q is in 9, R^(d-1) in 8, and the new address is scratch+i*R^(d-1)+q. -/
def writeRow (i : Fin R) : Code :=
  line [.const 15 (i.val : Int), .bin 14 .mul 15 8, .bin 14 .add 14 9,
        .bin 14 .add 3 14, .store 14 10]

def row (M : Mat R) (i : Fin R) : Code :=
  .seq (.atom (.const 10 0)) (.seq (dot M i (List.finRange R)) (writeRow i))

def rowList (M : Mat R) : List (Fin R) → Code
  | [] => .skip
  | i :: is => .seq (row M i) (rowList M is)

def group (ptr : Nat) (M : Mat R) : Code :=
  .seq (line [.bin 9 .sub 9 5, .bin 11 .mul 9 6, .bin 11 .add ptr 11])
    (rowList M (List.finRange R))

def sweep (ptr : Nat) (M : Mat R) : Code :=
  .seq (.atom (.copy 9 8)) (.loop 9 (group ptr M))

def copyItem (ptr : Nat) : Code :=
  line [.bin 9 .sub 9 5, .bin 14 .add 3 9, .load 12 14,
        .bin 14 .add ptr 9, .store 14 12]

def copyBack (ptr : Nat) : Code :=
  .seq (.atom (.copy 9 4)) (.loop 9 (copyItem ptr))

def phase (ptr : Nat) (M : Mat R) : Code :=
  .seq (sweep ptr M) (.seq (copyBack ptr) (.atom (.bin 7 .sub 7 5)))

/-- ptr is a static slot, 1 or 2. The transform overwrites the addressed vector.
    The first four control words are preserved. -/
def transform (ptr : Nat) (M : Mat R) : Code :=
  .seq (setup R) (.loop 7 (phase ptr M))

def pointItem : Code :=
  line [.bin 9 .sub 9 5, .bin 14 .add 1 9, .load 12 14, .bin 15 .add 2 9,
        .load 13 15, .bin 12 .mul 12 13, .store 14 12]

def pointwise : Code :=
  .seq (.atom (.copy 9 4)) (.loop 9 pointItem)

/-- Read the answer at the first pointer. The second vector holds B applied
    to the second input. No temporary beyond one extra vector is needed. -/
def batch (A B C : Mat R) : Code :=
  .seq (transform 1 A) (.seq (transform 2 B) (.seq pointwise (transform 1 C)))

def rowsCost (R : Nat) := (104*R+106)*R+1
def transformFactor (R : Nat) := rowsCost R + 300
def batchFactor (R : Nat) := 3*transformFactor R + 150

end Word3.Kron
