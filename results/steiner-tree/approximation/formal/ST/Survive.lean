import ST.After
/-! The marked state after a simultaneous transaction. No hypothesis
that the surviving links are a fresh anchor tree is made. -/
namespace ST
open KSum Deal

variable {I R M V : Type} [DecidableEq I] {g g' : LiveSet V I} {s : Sheet V R}
    {F : Finset I} {u : Mode I R} {m : Family I R M} {r : R} {out : M → Outcome}

theorem partition_count (A B : Finset I) : A.card = (A \ B).card + (A ∩ B).card := by
  rw [←Finset.card_union_of_disjoint
    (show Disjoint (A \ B) (A ∩ B) by
      exact Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp k).2)]
  congr 1
  ext; simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff];grind

theorem Reply.changed (q : Reply g g' F m out) (ok : Valid s g m)
    {k} (hk : k ∈ m.live) (hr : r ∈ (m.spec k).area) :
    ((m.spec k).lane r).Changed ((m.spec k).flags (g.used \ F)) (out k)
      (pop s g r) (users s g r ∩ (g.used \ F)).card (pop s g' r) := by
  have a := ok.mode k hk
  let X := (m.spec k).keys
  have p : users s g' r \ X ⊆ users s g r \ X := by
    intro i hi
    obtain ⟨b,n⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨((q.outside ok hk hr n).mp b).1,n⟩
  have e : (users s g r ∩ (g.used \ F)) \ X = (users s g r \ X) \ (users s g' r \ X) := by
    ext i
    by_cases n : i ∈ X
    · simp [n]
    have t := q.outside ok hk hr n
    have v : i ∈ users s g r → i ∈ g.used := fun h => users_sub _ _ _ h
    simp only [Finset.mem_sdiff,Finset.mem_inter,t]
    grind
  refine ⟨_,_,Finset.card_le_card p,?_,?_,?_⟩
  · rw [pop,partition_count (users s g r) X,show X=(m.spec k).keys by rfl,a.count hr]
  · rw [partition_count _ X,e,Finset.card_sdiff_of_subset p]
    exact congrArg (_ + ·) (a.lost_count hr _)
  rw [pop,partition_count (users s g' r) X]
  exact congrArg (_ + ·) ((q.here k hk).count q.subset a hr)

def Mode.stays (u : Mode I R) (D : Finset I) := Disjoint D (u.keys ∪ u.guard)

def Family.next (m : Family I R M) (D : Finset I) : Family I R M :=
  ⟨m.live.filter (fun k => Disjoint D ((m.spec k).keys ∪ (m.spec k).guard)),m.spec⟩

theorem mem_next {D : Finset I} {k} :
    k ∈ (m.next D).live ↔ k ∈ m.live ∧ (m.spec k).stays D := Finset.mem_filter

theorem Mode.stays.keys {D} (p : u.stays D) (x) : u.id x ∉ D :=
  fun h => Finset.disjoint_left.mp p h (Finset.mem_union_left _ (u.key x))

theorem Mode.stays.flag {D} (p : u.stays D) :
    u.flags D = ⟨false,false,false,false⟩ := by simp [Mode.flags,p.keys]

theorem LocalReply.no_change {o} (q : LocalReply g g' F u o) (h : u.stays (g.used \ F)) :
    o = .plain := by
  have r := q.rule
  rw [h.flag] at r
  cases o <;> simp [Allowed] at r ⊢

theorem Reply.keep (q : Reply g g' F m out) (ok : Valid s g m)
    {k} (hk : k ∈ m.live) (h : (m.spec k).stays (g.used \ F)) :
    Mode.Valid s g' (m.spec k) := by
  let v := m.spec k
  have a : Mode.Valid s g v := ok.mode k hk
  have t := q.here k hk
  have e := t.no_change h
  rw [e] at t
  have same (x) : g'.net.ends (v.id x) = g.net.ends (v.id x) := t.ends x
  have persist {i} (hi : i ∈ v.keys ∪ v.guard) (x : i ∈ g.used) : i ∈ F :=
    by_contra fun n => Finset.disjoint_left.mp h (Finset.mem_sdiff.mpr ⟨x,n⟩) hi
  have stay (x) : v.id x ∈ g'.used ↔ v.id x ∈ g.used :=
    (t.kept x).trans ⟨fun k => q.subset k,
      fun k => persist (Finset.mem_union_left _ (v.key _)) k⟩
  have Y : v.y g' = v.y g := congrArg Prod.fst (same .a)
  have Z : v.z g' = v.z g := congrArg Prod.snd (same .a)
  have X : v.x g' = v.x g := congrArg Prod.snd (same .c)
  have O : v.away g' = v.away g := congrArg Prod.fst (same .b)
  have U : v.tip g' = v.tip g := congrArg Prod.snd (same .e)
  have sh : Mode.Shape g' v := by
    refine ⟨a.unique,(stay _).mpr a.a,(stay _).mpr a.b,(stay _).mpr a.c,?_,?_,?_⟩
    · rw [same,Y];exact a.by_
    · rw [same,Y];exact a.cy
    intro j
    rw [same,Z];exact a.ez ((stay _).mp j)
  have less {r} (hr : r ∈ v.area) : users s g' r = users s g r ∩ F := q.plain ok hk hr e
  change Mode.Valid s g' v
  refine ⟨sh,a.area,?_,?_,?_,?_,a.fee,a.positive,?_⟩
  · intro r hr
    simp only [Mode.Mask,Y,Z,X,O,U,stay]
    exact a.data r hr
  · intro r hr n i hi gi
    have z := t.plain (v.private_sub hi)
    unfold uses
    rw [z.2]
    exact a.far _ hr n i hi (q.subset (z.1.mp gi))
  · intro r hr hj;rw [less hr]
    exact Finset.inter_subset_left.trans (a.head _ hr hj)
  · intro i hi
    obtain ⟨r,hr,pr⟩ := a.guard i hi
    refine ⟨r,hr,?_⟩
    rw [less hr]
    exact Finset.mem_inter.mpr ⟨pr,persist (Finset.mem_union_right _ hi) (users_sub _ _ _ pr)⟩
  intro r hr
  rw [less hr]
  apply (a.cover r hr).trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨x,y⟩ := Finset.mem_inter.mp hi
  exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨x,persist y (users_sub _ _ _ x)⟩,y⟩

theorem Reply.next (q : Reply g g' F m out) (ok : Valid s g m) :
    Valid s g' (m.next (g.used \ F)) := by
  refine ⟨fun k hk => q.keep ok (mem_next.mp hk).1 (mem_next.mp hk).2,?_,?_⟩
  · exact fun k hk l hl => ok.separate k (mem_next.mp hk).1 l (mem_next.mp hl).1
  exact fun k hk l hl => ok.apart k (mem_next.mp hk).1 l (mem_next.mp hl).1

end ST
