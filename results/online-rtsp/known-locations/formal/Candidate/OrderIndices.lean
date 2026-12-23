import Candidate.HeadClock
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem earlier_idx {l : List Nat} {i j : Nat} (nd : l.Nodup) (m : j∈l) (a : i∈heard j l) :
    i=j ∨ l.idxOf i < l.idxOf j := by
  induction l with
  | nil => contradiction
  | cons h l ih =>
    obtain ⟨no,u⟩ := List.nodup_cons.mp nd
    by_cases e : h=j
    · rw [heard,ite_eq_left e] at a
      exact .inl ((List.mem_singleton.mp a).trans e)
    · have b := (List.mem_cons.mp m).resolve_left (Ne.symm e)
      rw [heard,ite_eq_right e] at a
      rcases List.mem_cons.mp a with rfl|p
      · right;simp [List.idxOf_cons,e]
      · have k := (heard_prefix _ _).subset p
        have t : h≠i := fun u => no (u.symm ▸ k)
        rcases ih u b p with eq|q
        · exact .inl eq
        · right;simp [List.idxOf_cons,t,e,q]

theorem earlier_pair {l : List Nat} {i j : Nat} (nd : l.Nodup)
    (m : [i,j].Sublist l) : l.idxOf i<l.idxOf j := by
  induction l with
  | nil => simp at m
  | cons x l ih =>
    obtain ⟨off,q⟩ := List.nodup_cons.mp nd
    cases m with
    | cons _ p =>
      have a : x ≠ i := fun z => off (z.symm ▸ p.subset (.head _))
      have b : x ≠ j := fun z => off (z.symm ▸ p.subset (.tail _ (.head _)))
      simp [List.idxOf_cons,a,b,ih q p]
    | cons_cons _ p =>
      have b : i≠j := fun z => off (z.symm ▸ p.subset (.head _))
      simp [List.idxOf_cons,b]

def due (m : Dock V) : Option Index→Rat
  | none => m.time
  | some i => m.reading (m.chair i)

theorem Starts.monotone (h : Starts m r C) {i j : Index} (k : i.val∈m.order) (u : j.val∈m.order)
    (e : NextHead m.order i j) : m.reading (m.chair i)≤m.reading (m.chair j) :=
  h.previous (m.is_heard j |>.mp u).2.2 (h.both k e)

theorem Licensed.read_early (h : Licensed m r C) {i j : Index} (m0 : j.val∈m.order)
    (v : i.val∈heard j.val m.order) :
    m.reading (m.chair i)≤m.reading (m.chair j) := by
  have a := earlier_idx h.toStarts.attend.1 m0 v
  exact h.toStarts.monotone ((heard_prefix _ _).subset v) m0
    (a.imp Fin.ext (fun u => ⟨m0,u⟩))

end OnlineRTSP.Advance.Dock

