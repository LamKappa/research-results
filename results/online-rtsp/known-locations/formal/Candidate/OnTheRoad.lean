import Candidate.AccountLaws
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

open Batch
def idsOf (m : Dock V) (i : Index) := ids (bag m.groups i)
def chair (m : Dock V) (i : Index) := (m.idsOf i).headD m.o
def requests (m : Dock V) := declaredAt m.groups m.launch m.offer
def seenAt (m : Dock V) (x : V) :=
  (universe4.filter (fun i => decide (i.val<m.requests.menu.ask) &&
    decide (0<m.launch.remain i) && decide (m.chair i=x))).map Fin.val

def order (m : Dock V) := m.P.flatMap m.seenAt

theorem ticket_at {k : Nat} (m : Dock V) (x : V) :
    k∈m.seenAt x ↔ ∃ i : Index, i.val=k ∧ i.val<m.requests.menu.ask ∧
      0<m.launch.remain i ∧ m.chair i=x := by
  simp only [seenAt,List.mem_map,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨j,⟨_,⟨a,b⟩,v⟩,p⟩;exact ⟨j,p,a,b,v⟩
  · rintro ⟨j,p,a,b,v⟩;exact ⟨j,⟨all4 j,⟨a,b⟩,v⟩,p⟩

theorem single_visit {k : Nat} (u : k∈m.seenAt x) (v : k∈m.seenAt y) : x=y := by
  obtain ⟨a,h,_,_,q⟩ := (ticket_at m x).mp u
  obtain ⟨b,j,_,_,t⟩ := (ticket_at m y).mp v
  have e : a=b := Fin.ext (h.trans j.symm)
  rw [←q,←t,e]

theorem order_simple (m : Dock V) (h : pre.Nodup) :
    (pre.flatMap m.seenAt).Nodup := by
  induction pre with
  | nil => simp
  | cons x l ih =>
    obtain ⟨off,n⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_,ih n,?_⟩
    · have u : universe4.Nodup := by decide +kernel
      exact nodup_map_injective (u.filter _) Fin.val (fun _ _ h => Fin.ext h)
    · intro i a j b e
      subst j
      obtain ⟨v,q,k⟩ := List.mem_flatMap.mp b
      exact off ((single_visit a k).symm ▸ q)

theorem Starts.attend (a : Starts m r C) : Reachable m.requests.menu.ask m.order := by
  refine ⟨m.order_simple a.appointments.clear1,?_⟩
  intro i g
  obtain ⟨x,_,q⟩ := List.mem_flatMap.mp g
  obtain ⟨k,h,t,_,_⟩ := (ticket_at m x).mp q
  rw [←h];exact t

theorem is_heard (m : Dock V) (k : Index) :
    k.val∈m.order ↔ k.val<m.requests.menu.ask ∧ 0<m.launch.remain k ∧ m.chair k∈m.P := by
  constructor
  · intro v
    obtain ⟨x,q,u⟩ := List.mem_flatMap.mp v
    obtain ⟨i,e,w,t,p⟩ := (ticket_at ..).mp u
    have b : i=k := Fin.ext e
    subst i;rw [p];exact ⟨w,t,q⟩
  · rintro ⟨a,b,c⟩
    exact List.mem_flatMap.mpr ⟨_,c,(ticket_at ..).mpr ⟨k,rfl,a,b,rfl⟩⟩

end OnlineRTSP.Advance.Dock

