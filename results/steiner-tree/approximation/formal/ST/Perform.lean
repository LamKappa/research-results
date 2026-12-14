import ST.Request
namespace ST
open KSum Physical Deal

theorem scatter {I L Y : Type} (S : Finset L) (key : L → I) (f : L → Y)
    (base : I → Y) (uniq : ∀ k ∈ S, ∀ l ∈ S, key k = key l → k=l) :
    ∃ h : I → Y, (∀ k ∈ S, h (key k) = f k) ∧
      (∀ i, (∀ k ∈ S, i ≠ key k) → h i = base i) := by
  classical
  refine ⟨fun i => if q : ∃ k ∈ S, i = key k then f q.choose else base i,?_,?_⟩
  · intro k hk
    dsimp only
    split
    · rename_i q
      rw [uniq _ q.choose_spec.1 _ hk q.choose_spec.2.symm]
    rename_i q
    exact (q ⟨k,hk,rfl⟩).elim
  intro i ni
  exact dite_eq_right (by rintro ⟨k,hk,e⟩; exact ni k hk e)

variable {I R M V : Type} [DecidableEq I] {g : LiveSet V I}
    {F X J : Finset I} {m : Family I R M}
    {p : M → Instruction} {H B : Network V I} {U T : Finset V}

def indexSet (m : Family I R M) (p : M → Instruction) (a : Instruction) (r : Role) :=
  (Team m p a).image (fun k => (m.spec k).id r)

theorem Program.index (a : Program g F m p) {k} (hk : k ∈ m.live)
    (u : Instruction) (r t : Role) :
    (m.spec k).id r ∈ indexSet m p u t ↔ p k = u ∧ r=t := by
  constructor
  · intro h
    obtain ⟨l,hl,e⟩ := Finset.mem_image.mp h
    obtain ⟨v,w⟩ := mem_team.mp hl
    obtain ⟨rfl,rfl⟩ := a.uncross hk v e.symm
    exact ⟨w,rfl⟩
  rintro ⟨v,rfl⟩
  exact Finset.mem_image.mpr ⟨k,mem_team.mpr ⟨hk,v⟩,rfl⟩

structure Second (g : LiveSet V I) (X J : Finset I) (m : Family I R M)
    (p : M → Instruction) (H : Network V I) : Prop where
  acyclic : Forest H (X ∪ J)
  pivot : ∀ k ∈ Team m p .pivot,
    H.ends ((m.spec k).id .e) = ((m.spec k).y g,(m.spec k).z g) ∨
    H.ends ((m.spec k).id .e) = ((m.spec k).y g,(m.spec k).tip g)
  others : ∀ i ∉ indexSet m p .pivot .e, H.ends i = g.net.ends i

theorem Program.second (a : Program g F m p) (z : First g F J X m p) :
    ∃ H, Second g X J m p H := by
  have sub : indexSet m p .pivot .e ⊆ X ∪ J := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨u,v⟩ := mem_team.mp hk
    exact Finset.mem_union_left J ((z.same a u _ (.inl (by rw [v];decide))).mpr (a.pivot_rule hk))
  obtain ⟨t,ht,_⟩ := scatter (Team m p .pivot) (fun k => (m.spec k).id .e)
    (fun k => (m.spec k).y g) (fun i => (g.net.ends i).1)
    (fun _ h _ k e => (a.uncross (mem_team.mp h).1 (mem_team.mp k).1 e).1)
  obtain ⟨K,h,r⟩ := pivot_many z.join.acyclic _ sub t
  refine ⟨_,h,?_,r.2⟩
  intro k hk
  have e := z.join.old ((z.same a (mem_team.mp hk).1 .e
    (.inl (by rw [(mem_team.mp hk).2];decide))).mpr (a.pivot_rule hk))
  have q := r.1 _ (Finset.mem_image.mpr ⟨k,hk,rfl⟩)
  rw [ht k hk,(a.shape k (mem_team.mp hk).1).ez e] at q
  exact q

structure Third (g : LiveSet V I) (X J : Finset I) (m : Family I R M)
    (p : M → Instruction) (H B : Network V I) : Prop where
  slides : Slides H B (X ∪ J)
  slip : ∀ k ∈ Team m p .slip,
    B.ends ((m.spec k).id .b) = ((m.spec k).away g,(m.spec k).z g)
  others : ∀ i ∉ indexSet m p .slip .b, B.ends i = H.ends i

theorem Program.third (a : Program g F m p) (z : First g F J X m p) (q : Second g X J m p H) :
    ∃ B, Third g X J m p H B := by
  obtain ⟨h,k,e⟩ := scatter (Team m p .slip) (fun k => (m.spec k).id .b)
    (fun k => ((m.spec k).away g,(m.spec k).z g)) H.ends
    (fun _ t _ w e => (a.uncross (mem_team.mp t).1 (mem_team.mp w).1 e).1)
  have other (i) (out : i ∉ indexSet m p .slip .b) : h i = H.ends i :=
    e i fun j hj eq => out (Finset.mem_image.mpr ⟨j,hj,eq.symm⟩)
  refine ⟨⟨h⟩,?_,k,other⟩
  intro i _
  by_cases t : i ∈ indexSet m p .slip .b
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp t
    obtain ⟨l,w⟩ := mem_team.mp hj
    have xc : (m.spec j).id .a ∈ X :=
      (z.same a l _ (.inl (by rw [w];decide))).mpr (a.slip_rule hj).1
    have atA : H.ends ((m.spec j).id .a) = g.net.ends ((m.spec j).id .a) :=
      q.others _ (by rw [a.index l];simp)
    have atB : H.ends ((m.spec j).id .b) = g.net.ends ((m.spec j).id .b) :=
      q.others _ (by rw [a.index l];simp)
    right
    refine ⟨(m.spec j).id .a,Finset.mem_union_left J xc,
      other _ (by rw [a.index l];simp),?_,?_⟩
    · rw [atA,atB];exact (a.shape j l).by_
    rw [atA,atB]; exact k j hj
  exact Or.inl (other i t)

theorem Third.left (a : Program g F m p) (q : Second g X J m p H)
    (b : Third g X J m p H B) {k} (hk : k ∈ m.live) {r}
    (hs : p k = .slip → r ≠ .b) (hv : p k = .pivot → r ≠ .e) :
    B.ends ((m.spec k).id r) = g.net.ends ((m.spec k).id r) := by
  rw [b.others _ (by rw [a.index hk];exact fun h => hs h.1 h.2)]
  exact q.others _ (by rw [a.index hk];exact fun h => hv h.1 h.2)

end ST
