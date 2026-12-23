import Candidate.PriceStacks
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

variable {a b h0 : Record16} {x0 y0 : Rat} {G0 : Area} {Q : Rat} {s t : Sheet}

def splitFit (s a b : Sheet) (u v x : Nat) :=
  coveredPair s a u && coveredPair s b v && jointFees s.size u v x

theorem child_close {j : Index} {d e : Sheet} {y : Status}
    (h : Separated G0 Q s t) (m : G0.corners[i]?=some y)
    (entry : ChildBlock j d e k) (ok : splitFit s d e u v x=true) :
    ∀ a∈childForms j,scalarUpper (up16 a.line (atStatus Q y))≤priceAt (read x i) := by
  obtain ⟨r,z⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp r
  have eq : (splitGrid G0).length=s.size := congrArg Sheet.size h.body.precise
  rw [←eq,←List.length_map (f:=accountFor G0),←shape_eq] at z
  intro f mm
  obtain ⟨a,t,j0⟩ := List.mem_flatMap.mp mm
  obtain ⟨g,w,rfl⟩ := List.mem_map.mp j0
  exact add_price (child_lines a g j) (close_enough h entry.first p m a t)
    (close_enough h entry.second q m g w) z (List.getElem?_eq_some_iff.mp m).1

theorem split_covers {r : Request} {o : List Nat} {i : Index}
    {v1 v2 : Sheet} {e : Invoice} {u v y z : Nat}
    (h : Separated G0 Q s t) (cond : e.lines r o=childForms i)
    (entry : ChildBlock i v1 v2 e.slots)
    (g : splitFit s v1 v2 u v e.vertices=true)
    (f : bothHalf t v1 v2 y z e.rays=true) :
    Supports G0 Q r o e := by
  constructor
  · intro x j m
    rw [Invoice.charge,cond]
    exact enough (not_blank _) (child_close h m entry g)
  · intro x j m
    rw [Invoice.charge,cond]
    exact enough (not_blank _) (child_apply h.ray m entry f)
  · intro x j m
    rw [Invoice.charge,cond]
    apply enough (not_blank _)
    intro l ml
    obtain ⟨a,t,p⟩ := List.mem_flatMap.mp ml
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp p
    rw [Probe.upper,child_coins]
    exact money_read (c:=childCash i) (v:=e.slots) entry.cash m

end OnlineRTSP.Deterministic.Columns

