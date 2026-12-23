import Candidate.FirstSegments
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem Starts.guarded (h : Starts m r C) (m0 : x∈m.P) :
    Fits m.d r x m.time (m.baseline x) := by
  rw [baseline]
  split
  · exact ⟨by rw [via_nil,m.d.diag];exact Rat.le_refl,by simp⟩
  · rename_i rear
    refine ⟨?_,h.only_pre m0 rear⟩
    have eq := (tariff_length m r (h.appointments.fit1 m0)).1
    change via m.d x x (Geo.jobsAt m.d m.seeds m.late m.done m.left x)≤m.groups.residual x
    rw [Geo.jobsAt,eq]
    split
    · exact Rat.le_refl
    · rw [List.cons_append,List.nil_append,via_step,m.d.diag,Rat.zero_add];exact Rat.le_refl

theorem Starts.previous (h : Starts m r C) (v : y∈m.P) (early : x∈m.former y++[y]) :
    m.reading x≤m.reading y := by
  rcases List.mem_append.mp early with a|a
  · have old := m.old_front v
    have sub : m.former y⊆m.P := fun i e => by
      have p := List.mem_append_left (y::m.following y) e
      rwa [←old] at p
    obtain ⟨l,k,p⟩ := List.append_of_mem a
    have q : m.former y<+:m.P := ⟨_,old.symm⟩
    have i : m.former x=l := front_sub h.appointments.clear1 q p
    have ua : AtEach m.d r m.baseline m.o m.time (m.former y) := by
      intro pre x post e
      have point : x∈m.former y := by rw [e];exact List.mem_append_right _ (.head _)
      have lower : m.time≤arrives m.d m.baseline m.o m.time pre x := by
        have a : 0≤workOf m.baseline pre := by
          apply nn_sum
          intro j mj
          have t : j∈m.former y := by rw [e];exact List.mem_append_left _ mj
          exact Rat.le_trans (Route.via_pos ..) (h.guarded (sub t)).1
        have := Route.via_pos m.d m.o x pre;unfold arrives;grind
      obtain ⟨a,b⟩ := h.guarded (sub point)
      exact ⟨a,fun i z => Rat.le_trans (b i z) lower⟩
    rw [p] at ua
    rw [reading,i,reading,p]
    have due := ua.arrival (pre:=l) (y:=x) (l:=k) y
    rw [column_cost] at due
    exact due
  · obtain rfl := List.mem_singleton.mp a;exact Rat.le_refl

end OnlineRTSP.Advance.Dock

