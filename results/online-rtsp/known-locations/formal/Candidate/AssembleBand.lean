import Candidate.ByDimension
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
def Tested (w : Nat) (cs : List Cell) := cs.all (leafTest w)=true

theorem chosen_empty (w : Nat) : Tested w [] := rfl

theorem insert_cell {cs : List Cell} {w : Nat} {c : Cell}
    (h : leafTest w c=true) (t : Tested w cs) : Tested w (c::cs) := by
  rw [Tested,List.all_cons,h];exact t

theorem add_cells {cs ts : List Cell} {w : Nat}
    (a : Tested w cs) (b : Tested w ts) : Tested w (cs++ts) := by
  unfold Tested at *;rw [List.all_append,a,b];rfl

theorem band_known {cs : List Cell} {z : RootBand} {i : Index}
    (t : Tested i.val cs) (e : z.branch.boxes z.range (roots i)=cs) :
    bandTest i z=true := by rw [bandTest,e];exact t

theorem true_coverage
    (a : (bands 0).all (bandTest 0)=true) (b : (bands 1).all (bandTest 1)=true)
    (c : (bands 2).all (bandTest 2)=true) (d : (bands 3).all (bandTest 3)=true) :
    entireD=true := by simp only [entireD,universe4,List.all_cons,List.all_nil,a,b,c,d,Bool.and_true]

end OnlineRTSP.Deterministic.Columns

