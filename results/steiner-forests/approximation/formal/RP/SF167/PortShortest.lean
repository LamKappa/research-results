import RP.SF167.PortDevice
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical
variable {I J V : Type} [DecidableEq I] {m n : ℕ} {d e : J}
    {P M R l : List J} {f : J → Note I}

namespace Device
variable {D : Device V I J} {w : Memory J m} {x y z : V} {A : Finset (List J)}

omit [DecidableEq I] in
theorem cheapest_mem (h : l ∈ D.cheapest A) : l ∈ A := by
  unfold cheapest at h
  split at h
  next hn =>
    rw [mem_singleton.mp h]
    exact (exists_min_image A D.fee hn).choose_spec.1
  next => contradiction

omit [DecidableEq I] in
theorem cheapest_one (D : Device V I J) (A : Finset (List J)) :
    (D.cheapest A).card ≤ 1 := by unfold cheapest; split <;> simp

omit [DecidableEq I] in
theorem cheapest_cost (D : Device V I J) (h : l ∈ A) :
    ∃ r ∈ D.cheapest A, D.fee r ≤ D.fee l := by
  have hn : A.Nonempty := ⟨_,h⟩
  rw [cheapest,dite_eq_left hn]
  exact ⟨_,mem_singleton_self _,(exists_min_image _ _ hn).choose_spec.2 _ h⟩

variable [Fintype J]
omit [DecidableEq I] in
theorem routes_one (D : Device V I J) (w : Memory J m) (x y : V) (n : ℕ) :
    (D.routes m n x y w).card ≤ 1 := by
  cases n with
  | zero => rw [routes,vacant]; split <;> simp
  | succ n => rw [routes]; exact D.cheapest_one _

omit [DecidableEq I] in
theorem correct (h : l ∈ D.routes m n x y w) : D.Valid w x y n l := by
  induction n generalizing x y w l with
  | zero => rw [routes] at h; exact vacant_valid h
  | succ n ih =>
    rw [routes] at h
    rcases mem_union.mp (cheapest_mem h) with hv|ho
    · exact vacant_valid hv
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp ho
      split at hi
      next he =>
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
        exact Valid.right he.1 he.2 (ih hs)
      next => contradiction

omit [DecidableEq I] in
theorem best (h : D.Valid w x y n l) :
    ∃ r ∈ D.routes m n x y w, D.fee r ≤ D.fee l := by
  induction n generalizing x y w l with
  | zero => exact ⟨l,h.zero,le_rfl⟩
  | succ n ih =>
    rw [routes]
    cases l with
    | nil =>
      obtain ⟨h1,_,_⟩ := h
      cases h1
      exact D.cheapest_cost (mem_union_left _ (in_vacant.mpr ⟨rfl,rfl⟩))
    | cons i l =>
      obtain ⟨he,ha,hv⟩ := h.left
      obtain ⟨r,hr,hc⟩ := ih hv
      have h1 : i::r ∈ D.offer w x y (D.routes m n) := by
        refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩)
        rw [ite_eq_left (And.intro he ha)]
        exact mem_image_of_mem _ hr
      obtain ⟨s,hs,hq⟩ := D.cheapest_cost h1
      refine ⟨s,hs,hq.trans ?_⟩
      simp only [fee,List.map_cons,price_cons] at hc ⊢
      exact add_le_add le_rfl hc

omit [DecidableEq I] in
theorem any_clean (m : ℕ) (hp : Path D x y l)
    (hd : (l.map D.info).Pairwise fun a b => Disjoint a.keys b.keys) (hl : l.length ≤ n) :
    ∃ r ∈ D.routes m n x y (fun _ => none), D.fee r ≤ D.fee l :=
  best ⟨hp,unique_guard hd (by simp),hl⟩

omit [DecidableEq I] in
theorem state_count (J V : Type) [Fintype J] [Fintype V] (n m : ℕ) :
    Fintype.card (Fin (n+1) × V × V × Memory J m) =
      (n+1) * (Fintype.card V * (Fintype.card V * (Fintype.card J + 1)^m)) := by
  simp [Memory]

end Device
end
end R67.Parcel
