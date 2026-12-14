import ST.UnionPlan
namespace ST
open KSum Physical

variable {I V : Type} [DecidableEq I] [DecidableEq V]
    {G : Network V I} {U T : Finset V} {S : Finset I}

def imageLinks (G : Network V I) (S : Finset I) := S.image G.ends

omit [DecidableEq V] in
theorem forest_inj (h : Forest G S) : Set.InjOn G.ends ↑S := by
  intro i hi j hj e
  by_contra ne
  apply h i hi
  rw [e]
  exact step (Finset.mem_erase.mpr ⟨fun e => ne e.symm,hj⟩)

theorem walk_image {x y} :
    Reach (pairs V) (imageLinks G S) x y ↔ Reach G S x y := by
  constructor
  · apply lift_witness_reach G (pairs V)
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact step hi
  apply lift_witness_reach (pairs V) G
  intro i hi
  exact step (G:=pairs V) (Finset.mem_image_of_mem G.ends hi)

theorem span_image : spans (pairs V) (imageLinks G S) T ↔ spans G S T :=
  ⟨fun h _ a _ b => walk_image.mp (h _ a _ b),fun h _ a _ b => walk_image.mpr (h _ a _ b)⟩

omit [DecidableEq I] in
theorem inside_image : inside (imageLinks G S) T ↔ internal G S T := by
  constructor
  · exact fun h i hi => h _ (Finset.mem_image_of_mem _ hi)
  intro h i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact h j hj

theorem lift_forest (inj : Set.InjOn G.ends ↑S)
    (h : Forest (pairs V) (imageLinks G S)) : Forest G S := by
  intro i hi p
  have s : imageLinks G (S.erase i) ⊆ (imageLinks G S).erase (G.ends i) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_erase.mpr ⟨fun k => ne (inj m hi k),Finset.mem_image_of_mem _ m⟩
  exact h _ (Finset.mem_image_of_mem G.ends hi) (reach_mono _ s (walk_image.mpr p))

namespace Rack
variable {A Q : Type} [DecidableEq A] [DecidableEq Q] [Fintype A]
    {r : Rack A Q V} {F : A → Finset Q} {J : Finset (V×V)}

omit [Fintype A] in
theorem project_new (r : Rack A Q V) (J : Finset (V×V)) :
    imageLinks r.network (fresh A Q J) = J := by
  rw [imageLinks,fresh,Finset.image_image]
  exact Finset.image_id ..

omit [Fintype A] in
theorem new_injOn (r : Rack A Q V) (J : Finset (V×V)) :
    Set.InjOn r.network.ends ↑(fresh A Q J) := by
  intro i hi j hj e
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hj
  exact congrArg new (show x=y from e)

theorem project_total (r : Rack A Q V) (F : A → Finset Q) :
    imageLinks r.network (total V F) = Finset.univ.biUnion
      fun a => (F a).image (Problem.link (r.item a) (r.pos a)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,t,ht,rfl⟩ := mem_local hi
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_image_of_mem _ ht⟩
  intro h
  obtain ⟨a,_,z⟩ := Finset.mem_biUnion.mp h
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp z
  exact Finset.mem_image.mpr ⟨own a t,mem_total.mpr ht,rfl⟩

theorem inj_union {J : Finset (V×V)} (h : Set.InjOn r.network.ends ↑(total V F))
    (d : Disjoint (imageLinks r.network (total V F)) J) :
    Set.InjOn r.network.ends ↑(total V F ∪ fresh A Q J : Finset _) := by
  have e {i j} (hi : i∈total V F) (hj : j∈fresh A Q J) (eq : r.network.ends i=r.network.ends j) :
      False := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.disjoint_left.mp d (Finset.mem_image_of_mem _ hi) (eq.symm ▸ hx)
  intro i hi j hj he
  rcases Finset.mem_union.mp hi with a|a <;> rcases Finset.mem_union.mp hj with b|b
  · exact h a b he
  · exact (e a b he).elim
  · exact (e b a he.symm).elim
  exact new_injOn r J a b he

theorem joined (h : Set.InjOn r.network.ends ↑r.live.used)
    (sub : ∀ a, F a ⊆ r.active a)
    (d : Disjoint (imageLinks r.network (total V F)) J)
    (f : Forest (pairs V) (imageLinks r.network (total V F) ∪ J))
    (c : (imageLinks r.network (total V F) ∪ J).card =
      (imageLinks r.network r.live.used).card) :
    Join r.network r.live.used (fresh A Q J) (total V F) := by
  have v : total V F ⊆ r.live.used := lift_subset sub
  have vf : Set.InjOn r.network.ends ↑(total V F) := h.mono (fun _ hx => v hx)
  have inj := inj_union vf d
  have e : imageLinks r.network (total V F ∪ fresh A Q J) =
      imageLinks r.network (total V F) ∪ J := by
    rw [imageLinks,Finset.image_union]
    exact congrArg (_ ∪ ·) (project_new r J)
  refine ⟨v,lift_forest inj (e.symm ▸ f),?_⟩
  exact (Finset.card_image_of_injOn inj).symm.trans
    ((congrArg Finset.card e).trans (c.trans (Finset.card_image_of_injOn h)))
end Rack
end ST
