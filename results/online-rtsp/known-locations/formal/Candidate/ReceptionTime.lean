import Candidate.OrderIndices
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

variable {i0 j0 : Index} {s : Option Index}

set_option maxHeartbeats 48000
theorem Licensed.sorted (h : Licensed m r C) :
    (timetable m.order).Pairwise (fun i j => m.due i≤m.due j) := by
  rw [timetable,List.pairwise_cons,List.pairwise_map]
  constructor
  · intro v mem
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    have b := h.clocking (m.chair (ix k))
    change m.time≤m.reading (m.chair (ix k))
    have := m.d.pos m.o (m.chair (ix k));grind
  · apply List.pairwise_iff_forall_sublist.mpr
    intro i j p
    have u := p.subset (.head _)
    have v := p.subset (.tail _ (.head _))
    have s := h.toStarts.attend
    have a : (ix i).val=i := ix_ok (after_in_range h.scoped.1 s u)
    have b : (ix j).val=j := ix_ok (after_in_range h.scoped.1 s v)
    change m.reading (m.chair (ix i))≤m.reading (m.chair (ix j))
    apply h.toStarts.monotone (i:=ix i) (j:=ix j) (by rw [a];exact u) (by rw [b];exact v)
    exact .inr ⟨by rw [b];exact v,by rw [a,b];exact earlier_pair s.1 p⟩

end OnlineRTSP.Advance.Dock
