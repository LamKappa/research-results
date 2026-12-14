import ST.Site
namespace ST.Branch.Site
open KSum Deal
variable {V : Type} [DecidableEq V] {w : World V} {v u z : V} {l r : Branch V}
    {p q : ℝ} {i j : ℕ} {x : Reading V}
variable (s : Site w v u l p r q i j)
include s

omit s in
theorem names (k : z∈(install v u l p r q i j).area) : z∈l.names ∪ r.names :=
  Finset.mem_union.mpr (area_iff.mp k |>.imp halo_in halo_in)

theorem area (k : z∈(install v u l p r q i j).area) : z∈w.rows := s.env.rows (names k)

theorem data_at (k : x ∈ sampleList l p r q) :
    Mode.Mask x.obs.lane (ink w.map x.key) w.live (install v u l p r q i j) := by
  obtain ⟨y,z,left,right⟩ := s.endpoints
  have away : ink w.map x.key ((install v u l p r q i j).away w.live) = false :=
    s.env.built.off (Finset.mem_insert_of_mem (names (v:=v) (u:=u) (i:=i) (j:=j) (mem_slots k))) s.outer
  unfold Mode.Mask
  rw [y,z,left,away]
  simp only [true_and]
  rcases List.mem_append.mp k with L|R
  · have n := halo_in (wing_halo L)
    have a := s.left.built.wing_mask s.left.fresh L
    have b := s.left.built.off n s.env.fresh.r_out
    have c := s.left.built.off n (Finset.disjoint_right.mp s.env.fresh.sep r.alt_in)
    have ru : (x.obs.lane=.r ∨ x.obs.lane=.u) → (install v u l p r q i j).id .e ∈ w.live.used := by
      rcases wing_form L with ⟨h,d,_⟩|⟨h,_,d|d⟩ <;> simp [Obs.lane,d] <;> grind
    refine ⟨?_,?_,?_,?_,ru⟩
    · rw [a.1]
      rcases wing_form L with ⟨h,d,_⟩|⟨h,_,d|d⟩ <;> simp [Obs.lane,d]; grind
    · rw [b]
      rcases wing_form L with ⟨h,d,_⟩|⟨h,_,d|d⟩ <;> simp [Obs.lane,d] <;> grind
    · rw [a.2]
      rcases wing_form L with ⟨h,d,_⟩|⟨h,_,d|d⟩ <;> simp [Obs.lane,d] <;> grind
    intro h
    rw [right h,c]
    rcases wing_form L with ⟨g,d,_⟩|⟨g,_,d|d⟩ <;> simp [Obs.lane,d] <;> grind
  have n := halo_in (wing_halo R)
  have a := s.right.built.wing_mask s.right.fresh R
  have b := s.right.built.off n s.env.fresh.l_out
  have c := s.right.built.off n (Finset.disjoint_left.mp s.env.fresh.sep l.alt_in)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [b]
    rcases wing_form R with ⟨h,d,_⟩|⟨h,_,d|d⟩ <;> simp [Obs.lane,d] <;> grind
  · rw [a.1]
    rcases wing_form R with ⟨h,d,_⟩|⟨h,_,d|d⟩ <;> simp [Obs.lane,d]; grind
  · rw [c]
    rcases wing_form R with ⟨h,d,_⟩|⟨h,_,d|d⟩ <;> simp [Obs.lane,d] <;> grind
  · intro e
    rw [right e,a.2]
    rcases wing_form R with ⟨h,d,_⟩|⟨h,_,d|d⟩ <;> simp [Obs.lane,d] <;> grind
  rcases wing_form R with ⟨h,d,_⟩|⟨_,f,_⟩
  · simp [Obs.lane,h,d]
  exact fun _ => s.right.fork f

theorem data (k : z∈(install v u l p r q i j).area) :
    Mode.Mask ((install v u l p r q i j).lane z) (w.board.ink z)
      w.live (install v u l p r q i j) := by
  obtain ⟨x,h,rfl⟩ := get_slot k
  rw [(left_slot s.env.fresh h u).1]
  exact s.data_at h

theorem outside (h : z∈w.rows) (k : z∉(install v u l p r q i j).area) :
    ink w.map z l.anchor = ink w.map z r.anchor ∧
    ink w.map z l.anchor = ink w.map z l.alternate ∧
    ink w.map z r.anchor = ink w.map z r.alternate := by
  by_cases hh : z ∈ (node v (.discount i j) l p r q).edges
  · rw [area_iff,not_or] at k
    rcases Finset.mem_union.mp hh with m|m
    · have t := s.left.built.out_halo s.left.fresh m k.1
      rw [t.1,t.2,s.left.built.off m s.env.fresh.r_out,
        s.left.built.off m (Finset.disjoint_right.mp s.env.fresh.sep r.alt_in)]
      exact ⟨rfl,rfl,rfl⟩
    have t := s.right.built.out_halo s.right.fresh m k.2
    rw [t.1,t.2,s.right.built.off m s.env.fresh.l_out,
      s.right.built.off m (Finset.disjoint_left.mp s.env.fresh.sep l.alt_in)]
    exact ⟨rfl,rfl,rfl⟩
  have eq := s.env.uniform z h hh
  have L := Finset.mem_union_left r.leaves l.anchor_in
  have R := Finset.mem_union_right l.leaves r.anchor_in
  exact ⟨eq _ L _ R,eq _ L _ (Finset.mem_union_left _ l.alt_in),
    eq _ R _ (Finset.mem_union_right _ r.alt_in)⟩

theorem far (h : z∈w.rows) (k : z∉(install v u l p r q i j).area)
    (y : V) (hy : y∈(install v u l p r q i j).privateKeys) (act : y ∈ w.live.used) :
    ¬uses w.board w.live z y := by
  obtain ⟨a,c,e⟩ := s.outside h k
  obtain ⟨f,g,t,d⟩ := s.endpoints
  have sh := s.shape
  simp only [Mode.privateKeys,Mode.triple,Triple.support,Finset.mem_insert,
    Finset.mem_singleton] at hy
  unfold uses
  rw [ne_eq,not_not]
  unfold Mode.y at f
  unfold Mode.z at g
  unfold Mode.x at t
  rcases hy with hy|hy|hy
  · rw [hy,f,g];exact a
  · rw [hy,sh.cy,Mode.y,f,t];exact c
  rw [hy] at act ⊢
  specialize d act
  unfold Mode.tip at d
  rw [sh.ez act,Mode.z,g,d];exact e
end ST.Branch.Site
