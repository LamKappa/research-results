import Candidate.SmallSurface
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

def Sheet.first (s t : Sheet) :=
  many t.size s.size s.cols t.cols+repeatDigit baseCost (s.size*t.size)
def Sheet.second (s t : Sheet) (cost : Nat) :=
  let balance := s.balance*rep t.size s.size +
    repeatDigit 1 s.size*expand t.size s.size t.balance
  balance*offset+cost*step
def Sheet.cert (s t : Sheet) (cost : Nat) :=
  checked (s.size*t.size) (s.first t) (s.second t cost)

theorem first_form (less : w.length<l.length) (d : ∀ j∈w,covered (G j)=true) (F : A→Record16) :
    (rolls l F).first (rolls w G)=
      grid (table l w) (fun e => lineLeft (F e.1) (G e.2)) := by
  rw [←first_eq]
  dsimp only [rolls,Sheet.first]
  rw [sparse_cross less d (List.Subset.refl features)];rfl

theorem second_form (less : w.length<l.length) (d : ∀ j∈w,covered (G j)=true)
    (F : A→Record16) (cost : A×B→Nat) :
    (rolls l F).second (rolls w G) (grid (table l w) cost) =
      grid (table l w) (fun e => lineRight (F e.1) (G e.2) (cost e)) := by
  have h : ∀ j∈w,norm (G j)<radix := fun _ m => sum_size (d _ m)
  dsimp only [rolls,Sheet.second,Sheet.balance]
  rw [add_columns,add_columns,expand_correct less h,lift_first _ _ _ (by omega),lift_second,
    ←grid_add,←grid_times,←grid_times,←grid_add]
  rfl

theorem settle (less : w.length<l.length) (d : ∀ j∈w,covered (G j)=true)
    (a : ∀ i∈l,covered (F i)=true) (cost : A×B→Nat)
    (maxi : ∀ t∈table l w,cost t≤2*padding)
    (ok : (rolls l F).cert (rolls w G) (grid (table l w) cost)=true) :
    ∀ i∈l,∀ j∈w,scalarUpper (up16 (F i) (G j))≤priceAt (cost (i,j)) := by
  rw [Sheet.cert,first_form less d,second_form less d] at ok
  change checked (l.length*w.length) _ _=true at ok
  rw [←table_length] at ok
  intro i mi j mj
  apply ceil_at (a i mi) (d j mj)
  refine checked_le ?_ ?_ ok (i,j) (occurs.mpr ⟨mi,mj⟩)
  · rintro ⟨x,y⟩ h
    have m := occurs.mp h
    exact small_left (a x m.1) (d y m.2)
  · rintro ⟨x,y⟩ h
    have m := occurs.mp h
    exact small_right (a x m.1) (d y m.2) (maxi _ h)

end OnlineRTSP.Deterministic.Columns

