import Candidate.Offline2087.Partition
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Payment Quota
variable {V : Type} {vs : List V} {g : Graph V} {a l : Parts V}
    {e : Edge V} {X Y C : Side V}

def except (C D : Side V) : Side V := fun v => C v && !(D v)

theorem Partition.fused (h : Partition a) (p : Merge a e X Y l) : Partition (fuse a e) := by
  have k := h.perm p.old
  have z := k.sep (C:=X) (.head _) (D:=Y) (.tail _ (.head _))
    (by intro eq;have t := p.Xs;rw [eq,p.Ys] at t;contradiction)
  rw [p.next]
  constructor
  · intro S m;rcases List.mem_cons.mp m with rfl|t
    · exact ⟨e.1,by rw [join,p.Xs];rfl⟩
    · exact k.nonempty _ (.tail _ (.tail _ t))
  · intro v
    have m := k.one v
    have d := z v
    simp only [partsAt,List.filter_cons,join] at *
    by_cases q : X v=true <;> by_cases r : Y v=true <;> simp [q,r] at m d ⊢ <;> grind

theorem Merge.pair (p : Merge a e X Y l) : X ∈ a ∧ Y ∈ a :=
  ⟨p.old.mem_iff.mpr (.head _),p.old.mem_iff.mpr (.tail _ (.head _))⟩

theorem Merge.separate (p : Merge a e X Y l) (ok : Partition a) : disjoint X Y :=
  ok.sep p.pair.1 p.pair.2 (by intro eq;have u := p.Xs;rw [eq,p.Ys] at u;contradiction)

theorem Merge.old_member (p : Merge a e X Y l) {S : Side V} (m : S ∈ l) : S ∈ a :=
  p.old.mem_iff.mpr (.tail _ (.tail _ m))

theorem Merge.length (p : Merge a e X Y l) : (fuse a e).length+1=a.length := by
  rw [p.next,p.old.length_eq];rfl

theorem volume_cut (vs : List V) (S X : Side V) :
    volume vs S=volume vs (meet S X)+volume vs (except S X) := by
  unfold volume
  rw [←sumOn_add]
  apply sumOn_congr;intro v _
  unfold meet except Quota.bit;grind

theorem volume_plus (vs : List V) (p : disjoint X Y) :
    volume vs (join X Y)=volume vs X+volume vs Y := by
  unfold volume;rw [←sumOn_add];apply sumOn_congr
  intro v _
  have := p v;unfold join Quota.bit;grind

theorem internal_cut (X S : Side V) (k : ConstantOn X g) :
    internal g S=internal g (meet S X)+internal g (except S X) := by
  unfold internal;rw [←sumOn_add];apply sumOn_congr
  intro e m
  have := k e m
  unfold endsIn meet except Quota.bit;grind

theorem internal_plus (p : disjoint X Y) (k : ConstantOn X g) :
    internal g (join X Y)=internal g X+internal g Y := by
  unfold internal;rw [←sumOn_add];apply sumOn_congr
  intro e m
  have := k e m
  have := p e.1;have := p e.2
  unfold endsIn join Quota.bit;grind

theorem new_rank (p : Merge a e X Y l) (ok : Partition a) (k : ConstantOn X g)
    (b : PackedRank vs g X) (c : PackedRank vs g Y) :
    PackedRank vs (e::g) (join X Y) := by
  have u := p.separate ok
  unfold PackedRank at *
  rw [volume_plus vs u]
  change _ ≤ Quota.bit (endsIn (join X Y) e)+internal g (join X Y)+1
  have h : endsIn (join X Y) e=true := by simp [endsIn,join,p.Xs,p.Yt]
  rw [h,internal_plus u k,show Quota.bit true=1 by rfl]
  grind

theorem preserve_sparse (p : Merge a e X Y l) (full : ∀ v, v ∈ vs)
    (s : Sparse vs g 1) (k : ConstantOn X g) : Sparse vs (e::g) 1 := by
  intro S t
  change Quota.bit (endsIn S e)+internal g S+1 ≤ _
  by_cases b : endsIn S e=true
  · have r := Bool.and_eq_true _ _ |>.mp b
    have m := s (meet S X) ⟨e.1,full _,by simp [meet,r.1,p.Xs]⟩
    have n := s (except S X) ⟨e.2,full _,by simp [except,r.2,p.Xt]⟩
    rw [b,show Quota.bit true=1 by rfl,volume_cut vs S X,internal_cut X S k];grind
  · rw [Quota.bit,ite_eq_right b,Rat.zero_add];exact s _ t

def Cohesive (C : Side V) (g : Graph V) :=
  ∀ f : V → Bool, ConstantOn f g → ∀ v w, C v=true → C w=true → f v=f w

structure Forest (vs : List V) (a : Parts V) (g : Graph V) : Prop where
  parts : Partition a
  nodup : g.Nodup
  sparse : Sparse vs g 1
  confined : ∀ C ∈ a, ConstantOn C g
  dense : ∀ C ∈ a, PackedRank vs g C
  paths : ∀ C ∈ a, Cohesive C g

theorem Forest.merge (h : Forest vs a g) (full : ∀ v, v ∈ vs) (openE : openEdge a e) :
    Forest vs (fuse a e) (e::g) := by
  obtain ⟨X,Y,l,p⟩ := h.parts.split openE
  obtain ⟨m,t⟩ := p.pair
  have x := h.confined _ m
  have y := h.confined _ t
  have unused : e ∉ g := by
    intro k;have a := x _ k;rw [p.Xs,p.Xt] at a;contradiction
  refine ⟨h.parts.fused p,List.nodup_cons.mpr ⟨unused,h.nodup⟩,
    preserve_sparse p full h.sparse x,?_,?_,?_⟩
  · rw [p.next]
    intro C c v q
    rcases List.mem_cons.mp c with rfl|cb
    · rcases List.mem_cons.mp q with rfl|k
      · simp [join,p.Xs,p.Yt]
      · rw [join,join,x v k,y v k]
    · rcases List.mem_cons.mp q with rfl|k
      · obtain ⟨u,w⟩ := p.neither _ cb;exact u.trans w.symm
      · exact h.confined _ (p.old_member cb) _ k
  · rw [p.next]
    intro C c
    rcases List.mem_cons.mp c with rfl|k
    · exact new_rank p h.parts x (h.dense _ m) (h.dense _ t)
    · exact Rat.le_trans (h.dense _ (p.old_member k))
        (Rat.add_le_add_right.mpr (internal_le (fun _ h => .tail _ h) h.nodup _))
  · rw [p.next]
    intro C c f t' u v a b
    have same : ConstantOn f g := fun _ m => t' _ (.tail _ m)
    rcases List.mem_cons.mp c with rfl|k
    · have link : f e.1=f e.2 := t' _ (.head _)
      have mark (w) (h₀ : join X Y w=true) : f w=f e.1 := by
        rcases Bool.or_eq_true _ _ |>.mp h₀ with z|z
        · exact h.paths _ m _ same _ _ z p.Xs
        · exact (h.paths _ t _ same _ _ z p.Yt).trans link.symm
      exact (mark u a).trans (mark v b).symm
    · exact h.paths _ (p.old_member k) f same u v a b

end Offline2087.Growth
