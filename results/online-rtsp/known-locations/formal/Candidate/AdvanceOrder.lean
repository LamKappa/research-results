import Candidate.StopAssignments
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem seen_entry (m : Dock V) (i : Index) (v : i.val∈m.order) :
    i.val∈m.seenAt (m.chair i) := by
  obtain ⟨a,b,_⟩ := (m.is_heard i).mp v
  exact (ticket_at ..).mpr ⟨i,rfl,a,b,rfl⟩

theorem index_earlier {l : List Nat} {x y : Nat} (sub : l<+:m.order)
    (v : y∈l) (k : m.order.idxOf x<m.order.idxOf y) : x∈l := by
  obtain ⟨z,e⟩ := sub
  by_cases h : x∈l
  · exact h
  · rw [←e,List.idxOf_append,List.idxOf_append,ite_eq_right h,ite_eq_left v] at k
    have := List.idxOf_lt_length_of_mem v
    omega

theorem Starts.both (_h : Starts m r C) {i j : Index} (here : i.val∈m.order)
    (allowed : NextHead m.order i j) :
    m.chair i ∈ m.former (m.chair j)++[m.chair j] := by
  have b := valid_head here allowed
  have site := (m.is_heard j).mp b
  let p := m.former (m.chair j)++[m.chair j]
  have front : p<+:m.P := ⟨m.following (m.chair j),by
    rw [show p=m.former (m.chair j)++[m.chair j] from rfl,List.append_assoc]
    exact (m.old_front site.2.2).symm⟩
  have closed : p.flatMap m.seenAt<+:m.order := by
    obtain ⟨l,e⟩ := front
    exact ⟨l.flatMap m.seenAt,by rw [←List.flatMap_append,e];rfl⟩
  have mem : j.val∈p.flatMap m.seenAt :=
    List.mem_flatMap.mpr ⟨m.chair j,List.mem_append_right _ (.head _),seen_entry m j b⟩
  have hit : i.val∈p.flatMap m.seenAt := by
    rcases allowed with a|⟨_,t⟩
    · rw [a];exact mem
    · exact index_earlier closed mem t
  obtain ⟨x,v,u⟩ := List.mem_flatMap.mp hit
  rwa [single_visit (seen_entry m i here) u]

def visitedAt (m : Dock V) (a : Decision V) (x : V) :=
  arrives m.d (m.before a (fun _ => false)) m.o m.time
    (a.pre.takeWhile (fun y => decide (y≠x))) x

def flags (m : Dock V) (a : Decision V) (r : V→Rat) (x : V) :=
  decide (x∈a.pre ∧ m.rings x=[] ∧ r x≤m.visitedAt a x)

theorem charged_flag (m : Dock V) (a : Decision V) (r : V→Rat) (x : V) :
    m.flags a r x=true ↔ x∈a.pre ∧ m.rings x=[] ∧ r x≤m.visitedAt a x :=
  ⟨of_decide_eq_true,decide_eq_true⟩

end OnlineRTSP.Advance.Dock

