import BOne.JoinTable

/-! The same schedule for counting and final readout. Prices at a
probe are abstract here and fixed in the two concrete applications. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)
variable {M : ℕ}

structure Task (T : Certificate p m J b) (n M : ℕ) where
  cost : ∀ d t, Seen T (n:=n) d t → GridSite p m n → ℕ
  value : ∀ d t, Seen T (n:=n) d t → GridSite p m n → Fin M → ℤ

variable (R : Task T n M)
    (D : Seven.Data p m n) (P : Certificate.Dye p m n)
    (d : ShiftWord p m J n) (t : Tag p m n) (v : Seen T d t)

def rowTotal := Fintype.card (GridSite p m n)+∑ j, R.cost d t v j
def rowValue (i : Fin M) := ∑ j, R.value d t v j i

def viewCost := if keep T D P d t v then rowTotal T R d t v else 0
def viewValue (i : Fin M) := if keep T D P d t v then rowValue T R d t v i else 0

def tagCost :=
  2*(length T d t * (depth p m n+1)) +
    (Fintype.card (Seen T d t)+∑ v, viewCost T R D P d t v)
def tagValue (i : Fin M) := ∑ v, viewValue T R D P d t v i

def shiftCost := Fintype.card (Tag p m n)+∑ t, tagCost T R D P d t
def shiftValue (i : Fin M) := ∑ t, tagValue T R D P d t i
def totalCost := Fintype.card (ShiftWord p m J n)+∑ d ∈ T.Active n, shiftCost T R D P d
def totalValue (i : Fin M) := ∑ d ∈ T.Active n, shiftValue T R D P d i

def countTask (D : Seven.Data p m n) (P : Certificate.Dye p m n) : Task T n 1 where
  cost _ _ _ _ := 1
  value d t v j _ := Join.hits T D P d t v j

end BOne.Join
