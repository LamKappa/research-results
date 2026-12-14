import ST.Opening
namespace ST.Rack
open KSum Structure
variable {A Q V E : Type} [DecidableEq A] [DecidableEq Q] [DecidableEq V] [DecidableEq E]
    [Fintype A] [Fintype Q] [Fintype V]
    {s : State V E} {g : Problem V E} {r : Rack A Q V}
    {D : Finset (V×V)} {j : Atom V E} {y : A → Item Q}

def affected (r : Rack A Q V) (D : Finset (V×V)) :=
  Finset.univ.filter fun a => r.kept D a ≠ r.active a

omit [DecidableEq A] in
theorem Index.radius (h : Index g s r) (D : Finset (V×V)) :
    (r.affected D).card ≤ D.card := by
  let f (a) := (r.listed g a).1 ∩ D
  have ht (a) (u : a∈r.affected D) : 1 ≤ (f a).card := by
    obtain ⟨_,ne⟩ := Finset.mem_filter.mp u
    have v : ¬ r.active a ⊆ r.kept D a := fun t =>
      ne (Finset.Subset.antisymm (r.kept_sub D a) t)
    obtain ⟨i,hi,out⟩ := Finset.not_subset.mp v
    have d : Problem.link (r.item a) (r.pos a) i ∈ D :=
      by_contra fun n => out (Finset.mem_filter.mpr ⟨hi,n⟩)
    exact Finset.card_pos.mpr ⟨_,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hi,d⟩⟩
  have sub : (r.affected D).biUnion f ⊆ D := by
    intro i hi
    obtain ⟨a,_,k⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_inter.mp k).2
  apply le_trans _ (Finset.card_le_card sub)
  rw [Finset.card_biUnion,Finset.card_eq_sum_ones (r.affected D)]
  · exact Finset.sum_le_sum ht
  intro a _ b _ ne
  exact (h.apart ne).mono Finset.inter_subset_left Finset.inter_subset_left

omit [DecidableEq A] in
theorem Index.near (h : Index g s r) (adj : ∀ a, g.Repriced (r.item a) (r.pos a) (r.kept D a) (y a))
    (ok : ∀ a, g.Attached (y a) (r.pos a)) (jn : j ∈ g.menu Q)
    (radius : D.card ≤ Fintype.card Q) :
    insert j ((Rack.mk y r.pos).records g) ∈ neighbors (g.menu Q) s (Fintype.card Q) := by
  classical
  let z := Rack.mk y r.pos
  let a := r.affected D
  have small : a.card ≤ Fintype.card Q := (h.radius D).trans radius
  have intact (i) (u : i∉a) : z.listed g i=r.listed g i := by
    have k : r.kept D i = r.active i :=
      by_contra fun v => u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩)
    change g.project (y i) _ = _
    rw [(adj i).1 k];rfl
  refine mem_neighbors.mpr ⟨a.image (r.listed g),?_,Finset.card_image_le.trans small,
    insert j (a.image (z.listed g)),?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact h.item i
  · refine Finset.insert_subset jn ?_
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (ok i).offered
  · exact (Finset.card_insert_le ..).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans small))
  ext x
  constructor
  · intro k
    rcases Finset.mem_union.mp k with u|u
    · obtain ⟨xs,no⟩ := Finset.mem_sdiff.mp u
      rw [←h.full] at xs
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp xs
      have ni : i∉a := fun a => no (Finset.mem_image_of_mem _ a)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,intact i ni⟩)
    exact Finset.insert_subset_insert _ (Finset.image_mono (z.listed g) (Finset.subset_univ _)) u
  intro k
  rcases Finset.mem_insert.mp k with e|u
  · exact Finset.mem_union_right _ (Finset.mem_insert.mpr (.inl e))
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp u
  by_cases ai : i∈a
  · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ai))
  change z.listed g i ∈ _
  rw [intact i ai]
  apply Finset.mem_union_left
  refine Finset.mem_sdiff.mpr ⟨h.item _,?_⟩
  intro ins
  obtain ⟨k,hk,e⟩ := Finset.mem_image.mp ins
  exact ai (h.uniq e ▸ hk)
end ST.Rack
