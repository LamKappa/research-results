import Candidate.CrossSheet
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

variable {a b h0 : Record16} {x0 y0 : Rat} {G0 : Area} {Q : Rat} {s t : Sheet}

def ample (n u : Nat) := u-repeatDigit tolerance n
def coveredPair (s t : Sheet) (u : Nat) :=
  s.tests t (ample s.size u) && decide (repeatDigit tolerance s.size≤u) && payable s.size u

theorem loose_ok (low : repeatDigit tolerance n≤u)
    (loose : payable n (ample n u)=true) (ready : payable n u=true)
    (hit : i<n) :
    priceAt (read (ample n u) i)+(tolerance:Rat)/1000000000000 ≤ priceAt (read u i) := by
  let l := List.range n
  have a : checked l.length (grid l (fun j => read (ample n u) j+tolerance)) (grid l (read u))=true := by
    unfold l
    rw [grid_add,read_complete loose,read_complete ready,←repeated,List.length_range,
      ample,Nat.sub_add_cancel low]
    simp [checked]
  have b : ∀ j∈l,read (ample n u) j+tolerance<flag :=
    fun j h => Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (read_size loose (List.mem_range.mp h)) tolerance) (by decide +kernel)
  have c : ∀ j∈l,read u j<radix :=
    fun j h => Nat.lt_of_le_of_lt (read_size ready (List.mem_range.mp h)) (by decide +kernel)
  have p := Rat.natCast_le_natCast.mpr (checked_le b c a i (List.mem_range.mpr hit))
  rw [Rat.natCast_add] at p
  unfold priceAt;grind

structure Separated (a : Area) (Q : Rat) (s t : Sheet) : Prop where
  body : Sealed (splitGrid a) (proxy a Q) s
  ray : Sealed (rays a) Ray.raw t

theorem assembly {r : Sheet}
    (base : ReadyHalf (stencil G0) (fixedPart Q) 4 t)
    (frame : ReadyHalf universe4 (variablePart G0.space) 1 s)
    (ray : Sealed (rays G0) Ray.raw r) :
    Separated G0 Q (s.times t) r :=
  ⟨build_sheet frame base (by decide +kernel),ray⟩

theorem close_enough {v : Status} {r : Sheet}
    (group : Separated G0 Q s t) (lines : Sealed w G r) (ok : coveredPair s r u=true)
    (m : G0.corners[i]?=some v) :
    ∀ j∈w,scalarUpper (up16 (G j) (atStatus Q v))≤priceAt (read u i) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨k,p⟩ := Bool.and_eq_true_iff.mp a
  have lo := (Bool.and_eq_true_iff.mp k).1
  obtain ⟨y,e,rfl⟩ := surrogate m
  have size : (splitGrid G0).length=s.size := congrArg Sheet.size group.body.precise
  have atx : i<s.size := by rw [←size];exact (List.getElem?_eq_some_iff.mp e).1
  have u0 := loose_ok (of_decide_eq_true p) lo b atx
  intro j y0
  have use := group.body.pay lines k e j y0
  rw [account_at]
  exact Rat.le_trans (simple_allowance (lines.ready j y0) _ _)
    (Rat.le_trans (Rat.add_le_add_right.mpr use) u0)

end OnlineRTSP.Deterministic.Columns

