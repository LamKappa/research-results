import Candidate.Offline2087.Field
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type}
def internal (T : Side V) (e : C × Edge V) := T e.2.1 && T e.2.2
def inner (T : Side V) (g : Routes C V) := g.filter (internal T)
def port (T : Side V) (e : C × Edge V) := (e.1,if T e.2.1 then e.2.1 else e.2.2)
def doors (p : Post C V) (g : Routes C V) (T : Side V) :=
  (p.filter (fun t => T t.2)) ++ (hits g T).map (port T)
def atBoundary [DecidableEq C] (g : Routes C V) (T : Side V) (i : C) (x : V) :=
  ∃ e ∈ select g i, (e.1=x ∧ T e.2=false) ∨ (e.2=x ∧ T e.1=false)

variable {g h : Routes C V} {S T : Side V} {p : Post C V} {i : C} {x : V}
    {e : C × Edge V} {u : Edge V} {r : C × V}

theorem inner_iff : e ∈ inner T g ↔ e ∈ g ∧ T e.2.1=true ∧ T e.2.2=true := by
  simp only [inner,List.mem_filter,internal,Bool.and_eq_true]
theorem post_size : (doors p g T).length ≤ p.length+(hits g T).length := by
  rw [doors,List.length_append,List.length_map]
  exact Nat.add_le_add (List.length_filter_le ..) (Nat.le_refl _)

theorem hit_iff : e ∈ hits g T ↔ e ∈ g ∧ T e.2.1≠T e.2.2 := by
  simp only [hits,List.mem_filter,Rent.crosses];grind
theorem inner_subset (g : Routes C V) (S : Side V) : inner S g ⊆ g :=
  fun _ m => (inner_iff.mp m).1
theorem inner_size (g : Routes C V) (T : Side V) : (inner T g).length ≤ g.length :=
  List.length_filter_le ..
theorem doors_in (m : r∈doors p g T) : T r.2=true := by
  rcases List.mem_append.mp m with q|q
  · exact (List.mem_filter.mp q).2
  obtain ⟨w,wm,rfl⟩ := List.mem_map.mp q
  have t := (hit_iff.mp wm).2;unfold port;dsimp only;grind
theorem inner_inner (s : Rent.WithinSet T S) : inner T (inner S g)=inner T g := by
  rw [inner,inner,List.filter_filter]
  have f : (fun e : C × Edge V => internal T e && internal S e)=internal T := by
    funext e
    have := s e.2.1;have := s e.2.2;unfold internal;grind
  rw [f];rfl

variable [DecidableEq C]
theorem inside_iff :
    u ∈ paint (inner T g) i ↔ u∈paint g i ∧ T u.1=true ∧ T u.2=true := by
  rw [painted,inner_iff,painted]

theorem door_iff :
    x ∈ pins (doors p g T) i ↔ T x=true ∧ (x∈pins p i ∨ atBoundary g T i x) := by
  rw [has_pin,doors,List.mem_append,List.mem_filter,List.mem_map]
  constructor
  · rintro (⟨m,t⟩|⟨⟨j,y,z⟩,m,v⟩)
    · exact ⟨t,.inl (has_pin.mpr m)⟩
    rw [hit_iff] at m
    simp only [port,Prod.mk.injEq] at v
    have f : (y,z) ∈ paint g i := painted.mpr (v.1 ▸ m.1)
    have a : T y ≠ T z := m.2
    refine ⟨?_,.inr ⟨(y,z),f,?_⟩⟩ <;> (try dsimp only) <;> grind
  · rintro ⟨k,t|⟨e,m,q⟩⟩
    · exact .inl ⟨has_pin.mp t,k⟩
    refine .inr ⟨(i,e),hit_iff.mpr ⟨painted.mp m,?_⟩,?_⟩ <;>
      simp only [port,Prod.mk.injEq] <;> grind

theorem touch_one (m : u ∈ paint g i) (t : T u.1=true) (d : T u.2=false) :
    u.1 ∈ pins (doors p g T) i :=
  door_iff.mpr ⟨t,.inr ⟨u,m,.inl ⟨rfl,d⟩⟩⟩
theorem touch_two (m : u ∈ paint g i) (t : T u.1=false) (d : T u.2=true) :
    u.2 ∈ pins (doors p g T) i :=
  door_iff.mpr ⟨d,.inr ⟨u,m,.inr ⟨rfl,t⟩⟩⟩

theorem expose (n : T x=true) (z : x ∈ vertices (paint g i)) :
    x ∈ offered (pins (doors p g T)) (paint (inner T g)) i := by
  obtain ⟨e,m,k⟩ := (vertex_iff ..).mp z
  by_cases v : T e.1=true ∧ T e.2=true
  · exact List.mem_append_right _ ((vertex_iff ..).mpr ⟨e,inside_iff.mpr ⟨m,v⟩,k⟩)
  · apply List.mem_append_left
    exact door_iff.mpr ⟨n,.inr ⟨e,m,by grind⟩⟩

theorem proper_odd [DecidableEq V] (p : Post C V) (n : T x=true)
    (h : x∉pins (doors p g T) i) :
    Network.odd x (paint (inner T g) i) = Network.odd x (paint g i) := by
  have t : ¬atBoundary g T i x := fun v => h (door_iff.mpr ⟨n,.inr v⟩)
  clear h
  induction g with
  | nil => rfl
  | cons a g ih =>
    have u (q : Routes C V) (b : C × Edge V) :
        paint (b::q) i=if b.1=i then b.2::paint q i else paint q i := by
      simp [paint,select,List.filter_cons];split <;> rfl
    have q := ih (fun ⟨e,m,k⟩ => t ⟨e,painted.mpr (.tail _ (painted.mp m)),k⟩)
    rw [inner,List.filter_cons,u]
    change Network.odd x (paint (if internal T a then a::inner T g else inner T g) i)=_
    split
    · rw [u];split <;> simp only [Network.odd,q]
    · next k =>
      rw [q];split
      · next v =>
        have m : a.2∈paint (a::g) i := painted.mpr (by rw [←v];exact .head _)
        have d := fun z => t ⟨a.2,m,z⟩
        unfold internal at k
        have y : x≠a.2.1 := by grind
        have z : x≠a.2.2 := by grind
        rw [Network.odd,endsOdd,beq_eq_false_iff_ne.mpr y,beq_eq_false_iff_ne.mpr z]
        simp
      · rfl
end Offline2087.Blocks
