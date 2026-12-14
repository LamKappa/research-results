import ST.Masks
namespace ST.Branch
open KSum Deal

variable {V : Type} [DecidableEq V] {w : World V} {v u z : V} {l r : Branch V}
    {p q : ℝ} {i j : ℕ} {x : Reading V}

omit [DecidableEq V] in
theorem well_address (h : x∈sampleList l p r q) : addressOK x.obs := by
  rcases List.mem_append.mp h with h|h <;> exact wing_address h (by decide)

omit [DecidableEq V] in
theorem level_one (h : x∈sampleList l p r q) (k : x.obs.lane=.p ∨ x.obs.lane=.q) :
    x.key = l.root ∨ x.key=r.root := by
  rcases List.mem_append.mp h with h|h
  · rcases wing_form h with ⟨_,_,e⟩|⟨a,_,n⟩
    · exact .inl e
    unfold Obs.lane at k;split_ifs at k <;> grind
  rcases wing_form h with ⟨_,_,e⟩|⟨a,_,n⟩
  · exact .inr e
  unfold Obs.lane at k;split_ifs at k <;> grind

theorem positive_lock {o : Obs} (h : addressOK o) (i j) : 1 ≤ o.lock i j := by
  unfold addressOK Local.slotCount at h
  unfold Obs.lock
  split_ifs at * <;> omega

theorem guard_fee (v u : V) (l : Branch V) (p : ℝ) (r : Branch V) (q : ℝ) (i j : ℕ) :
    3+(install v u l p r q i j).guard.card ≤ (install v u l p r q i j).d := by
  have a := (List.toFinset_card_le (l.guards i)).trans (l.guards_le i)
  have b := (List.toFinset_card_le (r.guards j)).trans (r.guards_le j)
  have c := Finset.card_union_le (l.guards i).toFinset (r.guards j).toFinset
  simp only [install];omega

namespace Site
variable (s : Site w v u l p r q i j)
include s

theorem head (hx : z ∈ (install v u l p r q i j).area)
    (k : (install v u l p r q i j).lane z = .p ∨
      (install v u l p r q i j).lane z = .q) :
    w.on z ⊆ (install v u l p r q i j).keys := by
  obtain ⟨x,h,rfl⟩ := get_slot hx
  rw [(left_slot s.env.fresh h u).1] at k
  have a := (install v u l p r q i j).key
  rcases level_one h k with e|e
  · rw [e,s.left.raw_on]
    exact Finset.insert_subset (a .a) (Finset.singleton_subset_iff.mpr (a .b))
  rw [e,s.right.raw_on]
  exact Finset.singleton_subset_iff.mpr (a .a)

theorem guarded (h : z∈(install v u l p r q i j).guard) :
    ∃ y ∈ (install v u l p r q i j).area, z∈w.on y := by
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨y,k,t⟩ := s.left.guard_use s.top.1 (List.mem_toFinset.mp h)
    exact ⟨y,area_iff.mpr (.inl k),t⟩
  obtain ⟨y,k,t⟩ := s.right.guard_use s.top.2.1 (List.mem_toFinset.mp h)
  exact ⟨y,area_iff.mpr (.inr k),t⟩

theorem floor (hh : z∈(install v u l p r q i j).area) :
    let m := install v u l p r q i j
    1 ≤ m.floor z ∧ m.floor z ≤ (w.on z ∩ (m.keys ∪ m.guard)).card := by
  obtain ⟨x,h,rfl⟩ := get_slot hh
  dsimp only
  rw [(left_slot s.env.fresh h u).2]
  refine ⟨positive_lock (well_address h) _ _,?_⟩
  let t := install v u l p r q i j
  have k (f : Role) : t.id f ∈ t.keys ∪ t.guard := Finset.mem_union_left _ (t.key f)
  rcases List.mem_append.mp h with h|h
  · apply s.left.wing_guard s.top.1 (by decide : 0<2) (Finset.insert_nonempty ..)
      (Finset.insert_subset (k .a) (Finset.singleton_subset_iff.mpr (k .b))) (k .c) i j _ h
    exact fun y h => Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr h))
  apply s.right.wing_guard s.top.2.1 (by decide : 1<2) (Finset.singleton_nonempty _)
    (Finset.singleton_subset_iff.mpr (k .a)) (k .e) i j _ h
  exact fun y h => Finset.mem_union_right _ (Finset.mem_union_right _ (List.mem_toFinset.mpr h))

theorem valid : Mode.Valid w.board w.live (install v u l p r q i j) :=
  ⟨s.shape,fun _ => s.area,fun _ => s.data,fun _ => s.far,fun _ => s.head,fun _ => s.guarded,
    guard_fee ..,fun _ h => (s.floor h).1,fun _ h => (s.floor h).2⟩

theorem loads (h : x∈sampleList l p r q) :
    pop w.board w.live x.key = x.obs.initial := by
  rcases List.mem_append.mp h with h|h
  · have nv : v ∉ ({u} : Finset V) := s.env.missing
    exact s.left.wing_pop s.top.1 (by decide : 0<2)
      (by rw [Finset.card_insert_of_notMem nv,Finset.card_singleton]) h
  exact s.right.wing_pop s.top.2.1 (by decide : 1<2) (by simp) h

theorem booked {c : V → V → ℝ} (pr : (node v (.discount i j) l p r q).Prices c) :
    (install v u l p r q i j).entries w.board w.live (price w.map c) =
      (fan l p r q).book i j := by
  funext fld
  rw [Mode.entries,many,Fan.book,quote,←sample_obs,value,List.map_map]
  let t := install v u l p r q i j
  let z := fun k => ((t.lane k).record t.d (pop w.board w.live k) (t.floor k) fld) * price w.map c k
  change (∑ k ∈ slots (sampleList l p r q), z k) = _
  rw [sum_slots (sample_nd s.env.fresh)]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro x hx
  obtain ⟨aa,bb⟩ := left_slot s.env.fresh hx u
  dsimp only [z,t,Function.comp_apply]
  rw [aa,bb,s.loads hx,sample_price s.env.built pr hx,Lane.record]
  exact congrArg (fun t : ℚ => (t:ℝ)*price w.map c x.key) (x.obs.exact (well_address hx) i j fld)

theorem priced {c : V → V → ℝ} (pr : (node v (.discount i j) l p r q).Prices c) :
    (install v u l p r q i j).cutback w.board w.live (price w.map c) =
      (fan l p r q).discount i j := by
  rw [Mode.cutback,s.booked pr];rfl
end Site
end ST.Branch
