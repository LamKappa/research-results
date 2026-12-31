import RP.SF165.Rate.Graph.Source
import RP.SF167.OldCuts

/-! A cographic code for ordinary-history regions after retaining the
actual named coordinates R. No true-edge routing matrix occurs in the
construction; in particular the distinguished row need not be a
physical label. -/
namespace R65.Supply.Bias
noncomputable section
open Finset
open R67
open scoped Classical

open R67.Hierarchy (laminar vector Paint tone below above regions)
open R67.Guard (limited clip)
open Rate.Graph (Ends Code reflect_code)

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq D] [Fintype D]
    {g : R67.Net V E D} {P F : Finset E} {R : Finset D}
    {h : History E} {A : Finset (Finset V)}

abbrev words (g : R67.Net V E D) (R : Finset D) (A : Finset (Finset V)) (e : ↥A) :=
  vector (limited R g) e.val

omit [DecidableEq E] [Fintype D] [Fintype V] in
theorem projection (g : R67.Net V E D) (R : Finset D) (U : Finset V) :
    vector (limited R g) U=clip R (vector g U) := by
  funext d
  by_cases hd : d ∈ R <;> simp [vector,limited,R67.Net.sig,clip,hd]

omit [DecidableEq E] [Fintype D] in
theorem represent (ha : laminar A) (hu : ∀ e ∈ A,vector (limited R g) e ≠ 0)
    (hi : Set.InjOn (vector (limited R g)) A) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (G : Ends X ↥A),
      Code G (words g R A) := by
  let m := limited R g
  let X := Paint m (A ∪ ∅) → Bit
  let G : Ends X ↥A := ⟨fun e => tone m (A ∪ ∅) (below (A ∪ ∅) e.val),
    fun e => tone m (A ∪ ∅) (R67.Hierarchy.above (A ∪ ∅) e.val)⟩
  let L := (rows (vector m) ∅).mkQ
  have h₀ : Function.Injective L := by
    rw [←LinearMap.ker_eq_bot]
    simp [L]
  have h₁ : PotentialCode (L ∘ words g R A) G.a G.b :=
    Hierarchy.code (g:=m) (disjoint_empty_right A) (by simpa using ha)
  obtain ⟨K,hk,hc⟩ := G.coalesce (reflect_code h₀ h₁)
  refine ⟨X,inferInstance,inferInstance,K,hk,fun i => hu _ i.property,?_,hc⟩
  intro i j he
  exact Subtype.ext (hi i.property j.property he)

def visible (g : R67.Net V E D) (P : Finset E) (h : History E) (R : Finset D) :=
  ((g.labels P h).image (clip R)).erase 0

theorem appearance {i : Mask D} (hi : i ∈ g.labels P h) (hx : clip R i ≠0) :
    clip R i ∈ visible g P h R := mem_erase.mpr ⟨hx,mem_image_of_mem _ hi⟩

theorem public_code (g : R67.Net V E D) (P : Finset E) (h : History E) (R : Finset D) :
    ∃ A : Finset (Finset V), A.image (vector (limited R g))=visible g P h R ∧
      ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (G : Ends X ↥A),
        Code G (words g R A) := by
  let U := (regions g h P).filter fun e => vector (limited R g) e ∈ visible g P h R
  have hs : Set.SurjOn (vector (limited R g)) U ↑(visible g P h R) := by
    intro i hi
    obtain ⟨j,hj,hx⟩ := mem_image.mp (mem_erase.mp hi).2
    obtain ⟨e,he,rfl⟩ := Hierarchy.realizes hj
    have heq := (projection g R e).trans hx
    exact ⟨e,mem_filter.mpr ⟨he,heq.symm ▸ hi⟩,heq⟩
  obtain ⟨A,ha,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have h₀ : A ⊆ U := ha
  have hl := (Hierarchy.nested g P h).sub (h₀.trans (filter_subset ..))
  exact ⟨A,he,represent hl (fun _ hx => (mem_erase.mp (mem_filter.mp (ha hx)).2).1) hi⟩

end
end R65.Supply.Bias
