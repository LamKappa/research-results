import ST.SwapAll
/-! Projecting the final tree proves both the cardinality test and all
the disjointness tests of the actual neighborhood. -/
namespace ST.Rack
open KSum Physical Structure
variable {A Q V E : Type} [DecidableEq A] [DecidableEq Q] [DecidableEq V] [DecidableEq E]
    [Fintype A] {r : Rack A Q V} {J : Finset (V×V)} {U T : Finset V}
    {g : Problem V E} {a b : A} {y : Atom V E}

def listed (r : Rack A Q V) (g : Problem V E) (a : A) :=
  g.project (r.item a) (r.pos a)

def records (r : Rack A Q V) (g : Problem V E) := Finset.univ.image (r.listed g)

omit [DecidableEq E] in
theorem Completed.local_card (k : Completed r J T) (a : A) :
    (Problem.links (r.item a) (r.pos a)).card=(r.item a).current.used.card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj eq
  apply own_inj (V:=V) a
  exact forest_inj k.tree (Finset.mem_union_left _ (live_mem.mpr hi))
    (Finset.mem_union_left _ (live_mem.mpr hj)) eq

omit [DecidableEq E] in
theorem Completed.assigned {z : Rack A Q V} {F : A → Finset Q}
    (h : Completed r J T)
    (old : ∀ a, g.Attached (z.item a) (r.pos a))
    (act : ∀ a, g.Repriced (z.item a) (r.pos a) (F a) (r.item a)) :
    ∀ a, g.Attached (r.item a) (r.pos a) := by
  intro a
  obtain ⟨_,q,p,x,w,_⟩ := act a
  refine ⟨q,?_,h.local_card a,?_⟩
  · rw [Problem.vertices,p];exact (old a).accepts.1
  intro i hi
  rw [Problem.row,x]
  rw [w] at hi
  exact (old a).accepts.2.2 _ hi

theorem Completed.between (h : Completed r J T) (g : Problem V E) (ne : a ≠ b) :
    Disjoint (r.listed g a).1 (r.listed g b).1 := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨x,hx,h1⟩ := Finset.mem_image.mp hi
  obtain ⟨z,hz,h2⟩ := Finset.mem_image.mp hj
  have e : own (V:=V) a x = own b z :=
    forest_inj h.tree (Finset.mem_union_left _ (live_mem.mpr hx))
      (Finset.mem_union_left _ (live_mem.mpr hz)) (h1.trans h2.symm)
  exact ne (congrArg Prod.fst (Sum.inl.inj e))

theorem Completed.new_sep (h : Completed r J T) (g : Problem V E) (a : A) :
    Disjoint J (r.listed g a).1 := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hj
  have e : own (V:=V) a x = new i := forest_inj h.tree
    (Finset.mem_union_left _ (live_mem.mpr hx))
    (Finset.mem_union_right _ (Finset.mem_image_of_mem new hi)) eq
  contradiction

theorem edges_eq (r : Rack A Q V) (g : Problem V E) :
    edges (r.records g) = imageLinks r.network r.live.used := by
  rw [edges,records,live,project_total]
  ext i
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨a,ha,e⟩
  intro h
  obtain ⟨a,ha,e⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem (r.listed g) ha,e⟩

theorem Completed.sound (h : Completed r y.1 g.terms) :
    Sound g.terms (insert y (r.records g)) := by
  have eq : edges (insert y (r.records g)) =
      imageLinks r.network (r.live.used ∪ fresh A Q y.1) := by
    rw [edges,Finset.biUnion_insert,imageLinks,Finset.image_union]
    change y.1 ∪ edges (r.records g) = _
    rw [edges_eq]
    rw [show (fresh A Q y.1).image r.network.ends=y.1 from project_new _ _,Finset.union_comm]
    rfl
  refine ⟨?_,eq ▸ ?_,?_⟩
  · intro j hj k hk
    rcases Finset.mem_insert.mp hj with e|hj <;> rcases Finset.mem_insert.mp hk with d|hk
    · exact .inl (e.trans d.symm)
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hk
      rw [e];exact .inr (h.new_sep g _)
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
      rw [d];exact .inr (h.new_sep g _).symm
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hk
    by_cases z : a=b
    · exact .inl (congrArg _ z)
    exact .inr (h.between g z)
  · exact (Finset.card_image_of_injOn (forest_inj h.tree)).trans h.size
  rw [eq];exact span_image.mpr h.span

end ST.Rack
