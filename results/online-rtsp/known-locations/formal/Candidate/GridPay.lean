import Candidate.CrossGrid
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}

def baseCost : Nat := 16*bound1+padding*step

def firstLine (l : List A) (f : A→Record16) (w : List B) (g : B→Record16) :=
  square l f w g features+repeatDigit baseCost (l.length*w.length)

def secondLine (l : List A) (f : A→Record16) (w : List B) (g : B→Record16) (cost : A→Nat) :=
  let N := rep w.length l.length
  let R := grid l (fun i => norm (f i))*N +
    repeatDigit 1 l.length*grid w (fun j => norm (g j)) l.length
  R*offset+grid l cost*N*step

theorem first_eq (l : List A) (f : A→Record16) (w : List B) (g : B→Record16) :
    firstLine l f w g=grid (table l w) (fun p => lineLeft (f p.1) (g p.2)) := by
  rw [firstLine,add_cross,←table_length l w,repeated,←grid_add]
  simp only [baseCost,lineLeft,Nat.add_assoc]

theorem second_eq (l : List A) (f : A→Record16) (w : List B) (g : B→Record16)
    (cost : A→Nat) (pos : 0<l.length) :
    secondLine l f w g cost=grid (table l w) (fun p => lineRight (f p.1) (g p.2) (cost p.1)) := by
  dsimp only [secondLine]
  rw [lift_first _ _ _ pos,lift_second,lift_first _ _ _ pos,
    ←grid_add,←grid_times,←grid_times,←grid_add]
  rfl

def rectangle (l : List A) (f : A→Record16) (w : List B) (g : B→Record16) (cost : A→Nat) :=
  checked (l.length*w.length) (firstLine l f w g) (secondLine l f w g cost)

theorem columns_paid {f : A→Record16} {g : B→Record16} {cost : A→Nat}
    (pos : 0<l.length) (lc : ∀ a∈l,covered (f a)=true)
    (rc : ∀ b∈w,covered (g b)=true)
    (budget : ∀ a∈l,cost a≤2*padding) (ok : rectangle l f w g cost=true) :
    ∀ i∈l,∀ j∈w,products (f i) (g j)≤priceAt (cost i) := by
  rw [rectangle,first_eq,second_eq _ _ _ _ _ pos,←table_length] at ok
  intro i mi j mj
  apply intake (lc i mi) (rc j mj)
  refine checked_le ?_ ?_ ok (i,j) (occurs.mpr ⟨mi,mj⟩)
  · rintro ⟨x,y⟩ h
    have m := occurs.mp h
    exact small_left (lc x m.1) (rc y m.2)
  · rintro ⟨x,y⟩ h
    have m := occurs.mp h
    exact small_right (lc x m.1) (rc y m.2) (budget x m.1)

end OnlineRTSP.Deterministic.Columns

