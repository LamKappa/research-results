import Candidate.StackBranches
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

variable {a b h0 : Record16} {x0 y0 : Rat} {G0 : Area} {Q : Rat} {s t : Sheet}

variable {r : Request} {o : List Nat} {p0 : Invoice} {parts : List Sheet}

def labelFee (e : Invoice) (a : Nat) : Invoice :=
  ⟨a,e.vertices,e.rays,e.slots⟩

theorem same_terms (a : Area) (Q : Rat) (r r' : Request) (o o' : List Nat) (e : Invoice)
    (j : Nat) (eq : (translate r' j).forms o'=e.lines r o)
    (h : Supports a Q r o e) : Supports a Q r' o' (labelFee e j) := by
  have k : ∀ p,Invoice.charge r' o' Q p (labelFee e j)=Invoice.charge r o Q p e := by
    intro p
    change largest (((translate r' j).forms o').map _) = _
    rw [eq];rfl
  refine ⟨?_,?_,?_⟩ <;> intro v t m <;> rw [k]
  · exact h.edge m
  · exact h.ext m
  · exact h.cash m

theorem two_checks {a b : Bool} (x : a=true) (y : b=true) : (a && b)=true :=
  Bool.and_eq_true_iff.mpr ⟨x,y⟩

theorem join_bands {w : Nat} {s : Span} {q : Simplex} {a b : Tree}
    (x : (a.boxes s.lower q).all (leafTest w)=true)
    (y : (b.boxes s.upper q).all (leafTest w)=true) :
    ((Tree.time a b).boxes s q).all (leafTest w)=true := by
  rw [Tree.boxes,List.all_append,x,y];rfl

theorem join_masses {w : Nat} {s : Span} {q : Simplex} {a b : Tree} {i j : Index}
    (x : (a.boxes s (bisect q i j)).all (leafTest w)=true)
    (y : (b.boxes s (bisect q j i)).all (leafTest w)=true) :
    ((Tree.edge i j a b).boxes s q).all (leafTest w)=true := by
  rw [Tree.boxes,List.all_append,x,y];rfl

theorem package_leaf {w : Nat} {s : Span} {q : Simplex} {p : Target}
    (x : leafTest w ⟨p,s,q⟩=true) :
    ((Tree.leaf p).boxes s q).all (leafTest w)=true := by
  rw [Tree.boxes,List.all_cons,x];rfl

end OnlineRTSP.Deterministic.Columns

