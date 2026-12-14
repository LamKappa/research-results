import ST.Complete
namespace ST.Rack
open KSum Physical Structure
variable {A Q V E : Type} [DecidableEq A] [DecidableEq Q] [DecidableEq V] [DecidableEq E]
    [Fintype A] [Fintype Q] [Fintype V]

structure Index (g : Problem V E) (s : State V E) (r : Rack A Q V) : Prop where
  ready : g.Feasible Q s
  attached : ∀ a, g.Attached (r.item a) (r.pos a)
  full : r.records g=s
  uniq : Function.Injective (r.listed g)

variable {s : State V E} {g : Problem V E} {r : Rack A Q V} {T : Finset V}

theorem index (h : g.Feasible Q s) : ∃ r : Rack {x // x ∈ s} Q V, Index g s r := by
  choose v f hv using fun i : {x // x∈s} => Problem.mem_menu.mp (h.1 i.2)
  let r : Rack {x // x ∈ s} Q V := ⟨v,f⟩
  have e (a : {x // x ∈ s}) : r.listed g a = a.val := (hv a).2
  refine ⟨r,h,fun a => (hv a).1,?_,fun a b he =>
    Subtype.ext ((e a).symm.trans (he.trans (e b)))⟩
  ext x
  rw [records,Finset.mem_image]
  exact ⟨fun ⟨a,_,z⟩ => z ▸ (e a).symm ▸ a.2,fun z =>
    ⟨⟨x,z⟩,Finset.mem_univ _,e _⟩⟩

namespace Index
variable (h : Index g s r)
include h

omit [DecidableEq A] in
theorem item (a) : r.listed g a ∈ s := h.full ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)

omit [DecidableEq A] in
theorem apart {a b} (ne : a ≠ b) : Disjoint (r.listed g a).1 (r.listed g b).1 :=
  h.ready.separate (h.item a) (h.item b) (h.uniq.ne ne)

theorem proj : imageLinks r.network r.live.used = edges s := by
  rw [←edges_eq r g,h.full]

theorem inj : Set.InjOn r.network.ends ↑r.live.used := by
  intro i hi j hj e
  obtain ⟨a,x,hx,rfl⟩ := mem_local hi
  obtain ⟨b,y,hy,rfl⟩ := mem_local hj
  change Problem.link (r.item a) (r.pos a) x = Problem.link (r.item b) (r.pos b) y at e
  by_cases t : a=b
  · subst b
    exact congrArg _ ((h.attached _).inj hx hy e)
  exact (Finset.disjoint_left.mp (h.apart t)
    (Finset.mem_image_of_mem (Problem.link (r.item a) (r.pos a)) hx)
    (Finset.mem_image.mpr ⟨y,hy,e.symm⟩)).elim

theorem begin (nt : g.terms.Nonempty) :
    internal r.network r.live.used g.terms ∧ r.live.used.card=g.terms.card-1 ∧
    Forest r.network r.live.used := by
  refine ⟨inside_image.mp (by rw [h.proj];exact h.ready.inside),?_,lift_forest h.inj
    (by rw [h.proj];exact h.ready.tree nt)⟩
  exact (Finset.card_image_of_injOn h.inj).symm.trans
    ((congrArg Finset.card h.proj).trans h.ready.2.2.1)

omit [DecidableEq A] in
theorem totals (c : Atom V E → ℚ) :
    ((∑ a∈s, c a:ℚ):ℝ) = ∑ i, (c (r.listed g i):ℝ) := by
  rw [←h.full,records,Finset.sum_image h.uniq.injOn,Rat.cast_sum]

end Index

def kept (r : Rack A Q V) (D : Finset (V×V)) (a : A) :=
  (r.active a).filter (fun i => Problem.link (r.item a) (r.pos a) i∉D)

omit [Fintype A] [Fintype Q] [Fintype V] [DecidableEq A] [DecidableEq Q] in
theorem kept_sub (r : Rack A Q V) (D : Finset (V×V)) (a : A) :
    r.kept D a ⊆ r.active a := Finset.filter_subset ..

omit [Fintype Q] [Fintype V] in
theorem proj_kept (r : Rack A Q V) (D : Finset (V×V)) :
    imageLinks r.network (total V (r.kept D)) = imageLinks r.network r.live.used \ D := by
  ext z
  constructor
  · intro hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a,i,hi,rfl⟩ := mem_local hj
    have k := Finset.mem_filter.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem r.network.ends (mem_total.mpr k.1),k.2⟩
  intro hz
  obtain ⟨j,n⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp j
  obtain ⟨a,i,hi,rfl⟩ := mem_local hj
  exact Finset.mem_image.mpr ⟨own a i,mem_total.mpr (Finset.mem_filter.mpr ⟨hi,n⟩),rfl⟩

namespace Index
variable (h : Index g s r)
include h

theorem legal {D J} (sep : Disjoint (edges s \ D) J)
    (forest : Forest (pairs V) ((edges s \ D) ∪ J))
    (size : ((edges s \ D) ∪ J).card=(edges s).card) :
    Join r.network r.live.used (fresh A Q J) (total V (r.kept D)) := by
  exact joined h.inj (r.kept_sub D)
    (by rw [proj_kept,h.proj];exact sep) (by rw [proj_kept,h.proj];exact forest)
    (by rw [proj_kept,h.proj];exact size)
end Index
end ST.Rack
