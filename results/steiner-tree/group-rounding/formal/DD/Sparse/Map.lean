import DD.Target
import DD.Tree

/-! Only vertex IDs mentioned by the input need to be materialized.
Adapted to the current binary arc-list format from ST.Sparse (Edition2).
Every original physical edge keeps its exact input index. -/
namespace DD.Sparse
open KSum Physical Finset
variable (g : Input)

def edges := List.finRange g.2.1.length

def mentions := g.2.2 ++ ((edges g).map fun i => ((graph g).ends i).1) ++
    ((edges g).map fun i => ((graph g).ends i).2)

abbrev Support := ↥(mentions g).toFinset

def net : Network (Support g) (Edges g) :=
  ⟨fun i => (⟨((graph g).ends i).1, List.mem_toFinset.mpr (List.mem_append.mpr
    (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)))))⟩,
    ⟨((graph g).ends i).2,List.mem_toFinset.mpr (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)))⟩)⟩

def promote (l : List (Fin g.1)) (h : l ⊆ mentions g) : List (Support g) :=
  l.attach.map fun v => ⟨v.val,List.mem_toFinset.mpr (h v.property)⟩

theorem included : g.2.2 ⊆ mentions g :=
  fun _ h => List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h)))

def terms := promote g g.2.2 (included g)
def vertices := promote g (mentions g) (List.Subset.refl _)

theorem demote (l : List (Fin g.1)) (h : l ⊆ mentions g) :
    (promote g l h).map Subtype.val = l := by
  simp [promote,List.map_map,Function.comp_def]

theorem vertex_full (v : Support g) : v ∈ vertices g := by
  refine List.mem_map.mpr ⟨⟨v.val,List.mem_toFinset.mp v.property⟩,List.mem_attach ..,?_⟩
  rfl
theorem edge_full (i : Edges g) : i ∈ edges g := List.mem_finRange i

theorem term_image : (terms g).toFinset.image Subtype.val = g.2.2.toFinset := by
  have h := demote g g.2.2 (included g)
  change (terms g).map Subtype.val = _ at h
  exact (show (terms g).toFinset.image Subtype.val =
    ((terms g).map Subtype.val).toFinset by ext;simp).trans (congrArg List.toFinset h)

variable {g : Input} {F : Finset (Edges g)} {x y : Support g}

theorem reaches (p : Reach (net g) F x y) : Reach (graph g) F x.val y.val := by
  induction p with
  | refl => exact .refl
  | tail _ m ih =>
    obtain ⟨i,u,q⟩ := m
    refine .tail ih ⟨i,u,?_⟩
    rcases q with e|e
    · exact Or.inl (congrArg (Prod.map Subtype.val Subtype.val) e)
    · exact Or.inr (congrArg (Prod.map Subtype.val Subtype.val) e)

theorem walks {v : Fin g.1} (p : Reach (graph g) F x.val v) :
    ∃ z : Support g, z.val = v ∧ Reach (net g) F x z := by
  induction p with
  | refl => exact ⟨x,rfl,.refl⟩
  | @tail u v _ m ih =>
    obtain ⟨i,k,e⟩ := m
    obtain ⟨w,t,r⟩ := ih
    rcases e with e|e
    · have eq : w = ((net g).ends i).1 := Subtype.ext (t.trans (congrArg Prod.fst e).symm)
      refine ⟨((net g).ends i).2,congrArg Prod.snd e,.tail r ⟨i,k,?_⟩⟩
      rw [eq];exact Or.inl rfl
    · have eq : w = ((net g).ends i).2 := Subtype.ext (t.trans (congrArg Prod.snd e).symm)
      refine ⟨((net g).ends i).1,congrArg Prod.fst e,.tail r ⟨i,k,?_⟩⟩
      rw [eq];exact Or.inr rfl

theorem pullback (p : Reach (graph g) F x.val y.val) : Reach (net g) F x y := by
  obtain ⟨z,h,r⟩ := walks p
  exact (Subtype.ext h : z = y) ▸ r

theorem transports {T : Finset (Support g)} :
    spans (graph g) F (T.image Subtype.val) ↔ spans (net g) F T := by
  constructor
  · exact fun h _ m _ n => pullback (h _ (mem_image_of_mem _ m) _ (mem_image_of_mem _ n))
  · intro h x m y n
    obtain ⟨u,hu,rfl⟩ := mem_image.mp m
    obtain ⟨v,hv,rfl⟩ := mem_image.mp n
    exact reaches (h u hu v hv)

theorem feasible : spans (graph g) F g.2.2.toFinset ↔ spans (net g) F (terms g).toFinset := by
  rw [←term_image g];exact transports

theorem recovery (p : Tree (net g) (terms g).toFinset F) :
    Tree (graph g) g.2.2.toFinset F := by
  refine ⟨feasible.mpr p.1,?_,?_,?_⟩
  · intro i h q
    exact p.2.1 i h (pullback (x:=((net g).ends i).1) (y:=((net g).ends i).2) q)
  · have h := transports.mpr p.2.2.1
    rw [DD.vertices,image_union,image_union,term_image,image_image,image_image] at h
    exact h
  · intro e
    refine p.2.2.2 ?_
    rw [←term_image g,card_image_of_injective _ Subtype.val_injective] at e
    exact e
end DD.Sparse
