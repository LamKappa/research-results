import Candidate.Offline2087.Doors
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V} {r : C × V}
    {K Q : Nat} {A B : Rat}


omit [DecidableEq V] in
theorem attach_inside (p : Post C V) (g : Routes C V) (T : Side V) (i : C)
    (a : attached (pins p i) (paint g i)) :
    attached (pins (doors p g T) i) (paint (inner T g) i) := by
  intro X h t e m
  let Y := fun x => !T x || X x
  have k : ConstantOn Y (paint g i) := by
    intro f n
    unfold Y
    cases v : T f.1 <;> cases w : T f.2
    · rfl
    · rw [h _ (touch_two n v w)];rfl
    · rw [h _ (touch_one n v w)];rfl
    · rw [t f (inside_iff.mpr ⟨n,v,w⟩)]
  have b (v) (q : v ∈ pins p i) : Y v=true := by
    by_cases u : T v=true
    · unfold Y;rw [h v (door_iff.mpr ⟨u,.inl q⟩),Bool.or_true]
    · unfold Y;grind
  obtain ⟨inside,u,v⟩ := inside_iff.mp m
  have d := a Y b k _ inside
  simpa only [Y,u,v,Bool.not_true,Bool.false_or] using d

theorem inner_legal (m : Legal f S p g) (k : WithinSet T S) :
    Legal f T (doors p g T) (inner T g) := by
  refine ⟨fun _ q => doors_in q,fun _ h => (inner_iff.mp h).2,?_,
    fun i => attach_inside _ _ _ i (m.connected i),?_⟩
  · intro v t
    obtain ⟨i,u,h⟩ := m.served _ (k v t)
    refine ⟨i,u,?_⟩
    rcases List.mem_append.mp h with a|a
    · exact List.mem_append_left _ (door_iff.mpr ⟨t,.inl a⟩)
    · exact expose t a
  · intro i v odd
    have inside : T v=true := by
      have a := odd_is_inside (endpoints _) odd
      obtain ⟨e,n,d⟩ := (vertex_iff ..).mp a
      obtain ⟨_,x,y⟩ := inside_iff.mp n
      grind
    by_cases t : v ∈ pins (doors p g T) i
    · exact t
    rw [proper_odd p inside t] at odd
    exact door_iff.mpr ⟨inside,.inl (m.odd i v odd)⟩

omit [DecidableEq V] [DecidableEq C] in
theorem root_edges (m : ∀ e∈g, S e.2.1=true ∧ S e.2.2=true) : inner S g=g :=
  List.filter_eq_self.mpr (fun e k => by simp only [internal,Bool.and_eq_true];exact m _ k)

theorem Legal.root_doors (m : Legal f S p g) : doors p g S=p := by
  have a : hits g S=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e w
    obtain ⟨t,h⟩ := hit_iff.mp w
    exact h ((m.roads _ t).1.trans (m.roads _ t).2.symm)
  rw [doors,a,List.map_nil,List.append_nil]
  exact List.filter_eq_self.mpr m.posts

omit [DecidableEq V] in
theorem inpaint (m : e∈g) : e.2∈paint g e.1 := painted.mpr m
omit [DecidableEq V] in
theorem pin_at (m : r∈p) : r.2∈pins p r.1 := has_pin.mpr m

omit [DecidableEq V] [DecidableEq C] in
theorem no_exit {S : Side V} (z : hits g S=[]) (m : e ∈ g) :
    S e.2.1=S e.2.2 := by
  by_cases t : S e.2.1=S e.2.2
  · exact t
  · have := hit_iff.mpr ⟨m,t⟩
    rw [z] at this;contradiction
end Offline2087.Blocks
