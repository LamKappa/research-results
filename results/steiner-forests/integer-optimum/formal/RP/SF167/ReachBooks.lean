import RP.SF167.Receipts
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Docket
variable (a : Docket g P F h Y T)
open Parcel
variable [DecidableEq D] {c : Finset (Mask D)} {H : Finset E}

theorem carries {d : D} (hd : d ∈ a.wordsAt J I) (he : e ∈ F) (hp : a.paths e d ≠ 0) :
    g.walk (a.used J I) (g.ask d).1 (g.ends e).1 := by
  have hw : g.walk (a.used J I) (g.ask d).1 (g.ask d).2 := connected a.routing hd
  have hpath : e ∈ g.path (a.used J I) (g.ask d).1 (g.ask d).2 := by
    rw [Net.in_path]
    refine ⟨mem_union_right _ (mem_filter.mpr ⟨he,d,hd,hp⟩),?_⟩
    obtain ⟨l,h1,h2,h3,_⟩ := g.min_cut a.minimal he
    have hl : g.closed ((a.used J I).erase e) l := by
      intro i hi
      obtain ⟨hn,ht⟩ := mem_erase.mp hi
      rcases mem_union.mp ht with h|h
      · exact h1 _ h
      exact h2 _ (mem_erase.mpr ⟨hn,(mem_filter.mp h).1⟩)
    intro h
    have h4 := g.unique_row a.routing he h1 (ne_zero_of_eq_one h3)
      (fun i hi hi' => sub_eq_zero.mpr (h2 _ (mem_erase.mpr ⟨hi',hi⟩)))
    apply hp
    rw [←h4]
    exact sub_eq_zero.mpr (g.walk_const h hl)
  exact g.walk_symm (g.path_origin hw hpath).2

theorem arrives_side (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ht : a.pertains I J r U) (k : Width) :
    let d := a.packet (word g U) k
    ∃ x ∈ g.important (a.wordsAt J I),
      g.walk (a.used J (insert (word g U) I)) (g.ask d).1 x := by
  let i := word g U
  let d := a.packet i k
  obtain ⟨e,he,he'⟩ := a.touches hr hu (a.mark J i ht.1 k)
  have h₁ : e ∈ F := (mem_filter.mp he).1
  have hd : d ∈ a.wordsAt J (insert i I) :=
    mem_union_right _ (Pouch.enters.mpr ⟨i,mem_inter.mpr ⟨mem_insert_self ..,ht.1⟩,k,rfl⟩)
  have hW := a.carries hd h₁ he'
  obtain ⟨_,d',hd',h₃⟩ := mem_filter.mp (ht.2.2.2.2 he)
  exact ⟨_,(g.important_ends hd').1,g.walk_trans hW (g.walk_symm
    (g.lift_walk (a.carries hd' h₁ h₃)
      (union_subset_union (Subset.refl _) (a.grow (subset_insert ..)))))⟩

theorem arrives (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ht : a.pertains I J r U) (z : Net.Arm) :
    g.connectedTo (a.used J (insert (word g U) I)) (g.important (a.wordsAt J I))
      (g.endsAt a.packet (word g U,z)) := by
  rcases z with ⟨k,b⟩
  obtain ⟨v,hv,hw⟩ := a.arrives_side hr hu ht k
  refine ⟨v,hv,?_⟩
  cases b
  · exact hw
  have hd : a.packet (word g U) k ∈ a.wordsAt J (insert (word g U) I) :=
    mem_union_right _ (Pouch.enters.mpr ⟨_,mem_inter.mpr ⟨mem_insert_self ..,ht.1⟩,k,rfl⟩)
  exact g.walk_trans (g.walk_symm (connected a.routing hd)) hw

theorem cash_cross (he : e ∈ a.labelEdges J U) (ht : a.pertains c J r U) :
    e ∈ a.goods J c := ht.2.2.2.2 (a.label_sub J U he)
end Docket
end Era
end
end R67
