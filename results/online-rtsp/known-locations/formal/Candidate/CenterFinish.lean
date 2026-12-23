import Candidate.VisitResult
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

def centerList (need : Bool) (o : V) := if need then [o] else []
def promises (need : Bool) (o : V) (l : List V) := centerList need o++l

def checkCenter (o : V) (π : V → Rat) (need : Bool) (t : Rat) :=
  if need then Drive.centerJob o π t else []

def unpaidCenter (o : V) (π : V → Rat) (need : Bool) (t : Rat) :=
  if π o≤t then [] else centerList need o

def addCenter (o : V) (π : V → Rat) (need : Bool) (v : Refill.Episode V) : Refill.Episode V :=
  (v.1,v.2.1++checkCenter o π need v.1,unpaidCenter o π need v.1++v.2.2)

def settleArea (d : Space V) (o : V) (π : V → Rat) (need : Bool) (v : Refill.Episode V) :=
  addCenter o π need (Refill.finishHere d o π v)

variable {i0 : Refill.Episode V} {need : Bool}

omit [DecidableEq V] in
theorem check_here (d : Space V) (o : V) (π : V → Rat) (need : Bool) (t : Rat) :
    Drive.Runs d π o t (checkCenter o π need t) o t ∧
    Drive.done (checkCenter o π need t)++unpaidCenter o π need t=centerList need o := by
  cases need
  · refine ⟨Drive.noOp ..,?_⟩
    simp [unpaidCenter,centerList,checkCenter,Drive.done]
  · refine ⟨Drive.center_run ..,?_⟩
    simp only [unpaidCenter,centerList,checkCenter,ite_true,Drive.center_done]
    split <;> rfl

omit [DecidableEq V] in
theorem appended_center (a : Refill.Closed d o left π time i0) (need : Bool) :
    Refill.Closed d o (promises need o left) π time (addCenter o π need i0) := by
  have j := check_here d o π need i0.1
  refine ⟨a.1.thenRun j.1,?_⟩
  dsimp only [addCenter,promises];rw [Drive.done_append]
  have h : (Drive.done i0.2.1++centerList need o).Perm (centerList need o++Drive.done i0.2.1) :=
    List.perm_append_comm
  rw [List.append_assoc,←List.append_assoc (Drive.done (checkCenter o π need i0.1)),
    j.2,←List.append_assoc]
  refine (h.append_right _).trans ?_
  rw [List.append_assoc];exact a.2.append_left _

omit [DecidableEq V] in
theorem same_ring (d : Space V) (o : V) (π : V → Rat) (need : Bool) (i0 : Refill.Episode V) :
    via d o o (addCenter o π need i0).2.2=via d o o i0.2.2 := by
  simp only [addCenter,unpaidCenter,centerList];split
  · rfl
  · cases need
    · rfl
    · change via d o o (o::i0.2.2)=_
      rw [via_step,d.diag,Rat.zero_add]

omit [DecidableEq V] in
theorem missed_here (u : Refill.Closed d o left π time i0)
    (h : (Refill.finishHere d o π i0).2.2≠[]) :
    ∃ x ∈ (Refill.finishHere d o π i0).2.2, (Refill.finishHere d o π i0).1<π x := by
  have k := u.settle.2.2.2 h
  unfold Refill.finishHere at h ⊢
  split at h
  · contradiction
  · rename_i e;rw [ite_eq_right e];exact k

omit [DecidableEq V] in
theorem settled_area (u : Refill.Closed d o left π time i0) (need : Bool) :
    let j := settleArea d o π need i0
    Refill.Closed d o (promises need o left) π time j ∧
    i0.1≤j.1 ∧ j.1+via d o o j.2.2=i0.1+via d o o i0.2.2 ∧
    (j.2.2≠[] → ∃ x ∈ j.2.2, j.1<π x) := by
  have h := u.settle
  refine ⟨appended_center h.1 need,h.2.1,?_,?_⟩
  · dsimp only [settleArea];rw [same_ring];exact h.2.2.1
  intro f
  let v := Refill.finishHere d o π i0
  by_cases k : v.2.2=[]
  · change unpaidCenter o π need v.1++v.2.2≠[] at f
    change ∃ x ∈ unpaidCenter o π need v.1++v.2.2, v.1<π x
    cases need <;> simp [unpaidCenter,centerList,k] at f ⊢
    grind
  · obtain ⟨x,m,e⟩ := missed_here u k
    exact ⟨x,List.mem_append_right _ m,e⟩

end OnlineRTSP.Listing

