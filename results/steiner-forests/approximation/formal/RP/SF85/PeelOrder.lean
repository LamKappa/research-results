import RP.SF85.FiniteRows
namespace R85.ForestDP
variable {V E R : Type} [DecidableEq V] [DecidableEq E]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {x y v : V} {i : E} {cost : V → R}

open Finset
variable {a : Input V E R} {f : Unary V R} {w : Leaf V E} {l : List (Leaf V E)}
    {F : Finset E} {S : Finset V} {z : V → V}


structure Valid (a : Input V E R) : Prop where
  full : ∀ v, v ∈ a.vertices
  default : ∀ v, v ∈ a.allowed v

structure CanPeel (a : Input V E R) (S : Finset V) (F : Finset E) (w : Leaf V E) : Prop where
  active : w.x ∈ S
  parent : w.y ∈ S
  different : w.x ≠ w.y
  edge : w.edge ∈ F
  endpoints : a.ends w.edge = (w.x,w.y) ∨ a.ends w.edge = (w.y,w.x)
  other : ∀ i ∈ F.erase w.edge, (a.ends i).1≠w.x ∧ (a.ends i).2≠w.x

inductive Order (a : Input V E R) : Finset V → Finset E → List (Leaf V E) → Prop
  | nil {S : Finset V} : Order a S ∅ []
  | step {S : Finset V} {F : Finset E} {w : Leaf V E} {l : List (Leaf V E)} (h : CanPeel a S F w)
      (tail : Order a (S.erase w.x) (F.erase w.edge) l) : Order a S F (w::l)

omit [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R] in
theorem Order.size (h : Order a S F l) : l.length=F.card := by
  induction h with
  | nil => simp
  | step h _ ih => rw [List.length_cons,ih,card_erase_add_one h.edge]

def admissible (a : Input V E R) (S : Finset V) (z : V → V) := ∀ v ∈ S, z v ∈ a.allowed v
def pair (a : Input V E R) (z : V → V) (i : E) :=
  a.pairCost i (z (a.ends i).1) (z (a.ends i).2)
def energy (a : Input V E R) (S : Finset V) (F : Finset E)
    (f : Unary V R) (z : V → V) :=
  (∑ v ∈ S, f v (z v)) + ∑ i ∈ F, pair a z i

def optimal (a : Input V E R) (S : Finset V) (F : Finset E)
    (f : Unary V R) (z : V → V) :=
  admissible a S z ∧ ∀ d, admissible a S d → energy a S F f z ≤ energy a S F f d

namespace CanPeel
variable (h : CanPeel a S F w)
include h
omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem pair_eq (f : Unary V R) (z : V → V) :
    f w.x (z w.x)+pair a z w.edge = fee a f w (z w.y) (z w.x) := by
  rcases h.endpoints with he|he
  · simp [pair,fee,he]
  simp [pair,fee,he,h.different.symm]

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem separate (f : Unary V R) (z : V → V) :
    energy a S F f z =
      energy a (S.erase w.x) (F.erase w.edge) f z + fee a f w (z w.y) (z w.x) := by
  unfold energy
  rw [← add_sum_erase S _ h.active,← add_sum_erase F _ h.edge,← h.pair_eq]
  ac_rfl

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem skipped (f : Unary V R) (z : V → V) (table : Table V R) :
    energy a (S.erase w.x) (F.erase w.edge) f (readRow w table z) =
    energy a (S.erase w.x) (F.erase w.edge) f z := by
  unfold energy
  refine congrArg₂ (·+·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro v hv
    simp [readRow,(mem_erase.mp hv).1]
  · intro i hi
    simp [readRow,pair,(h.other i hi).1,(h.other i hi).2]

end CanPeel
end R85.ForestDP

