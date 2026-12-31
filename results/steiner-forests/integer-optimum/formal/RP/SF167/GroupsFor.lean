import RP.SF167.ChargeBranches
import RP.SF167.TwoPort
import RP.SF167.GroupPay
import RP.SF167.RowsEarly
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

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}


open Clusters
abbrev Partition (V : Type) := Finset (Finset (Finset V))

def together (g : Net V E D) (P F : Finset E) (Q : Partition V) (i : Mask D) :=
  ∃ Z ∈ Q,owners g P F i ⊆ Z

def classes (f : Finset V → Finset V) : Partition V :=
  univ.image fun J => univ.filter fun J' => f J'=J

omit tune in
theorem by_class {f : Finset V → Finset V} {n : ℕ} (hf : Tags univ n f) :
    Grouped V n (classes f) := by
  constructor
  · intro X hx Y hy hn
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    apply disjoint_left.mpr
    intro z hb hb'
    have he := (mem_filter.mp hb).2.symm.trans (mem_filter.mp hb').2
    subst v
    exact hn rfl
  · ext x
    refine ⟨fun _ => mem_univ x,fun _ => ?_⟩
    exact mem_biUnion.mpr ⟨_,mem_image.mpr ⟨f x,mem_univ _,rfl⟩,mem_filter.mpr ⟨mem_univ x,rfl⟩⟩
  intro X hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  exact hf.size u

omit tune [DecidableEq D] [Fintype E] in
theorem class_pair {f : Finset V → Finset V} (hi : owners g P F i={J,J'})
    (he : f J=f J') : together g P F (classes f) i := by
  refine ⟨_,mem_image.mpr ⟨f J,mem_univ _,rfl⟩,?_⟩
  rw [hi]
  exact insert_subset (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,he.symm⟩))

omit tune in
theorem grow_groups {Q : Partition V} {m n : ℕ} (hq : Grouped V m Q) (hm : m≤n) :
    Grouped V n Q :=
  ⟨hq.separate,hq.whole,fun _ hx => (hq.small _ hx).trans hm⟩

def baseGroups (a : Scene g P F h Y T) : Partition V := univ.image a.group

omit [DecidableEq D] [Fintype E] in
theorem group_base (a : Scene g P F h Y T) : Grouped V limit a.baseGroups := by
  constructor
  · intro X hx Y hy hn
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact zone_disjoint a.clock hn
  · ext x
    exact ⟨fun _ => mem_univ x,fun h => mem_biUnion.mpr ⟨_,mem_image.mpr ⟨x,h,rfl⟩,zone_self ..⟩⟩
  intro X hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  exact zone_size a.clock _ _ _

omit [DecidableEq D] [Fintype E] in
theorem ordinary_group (a : Scene g P F h Y T) (hr : r ∈ T)
    (hu : U ∈ g.active r.old) (hn : a.normal r U) :
    a.known (word g U) ∧ together g P F a.baseGroups (word g U) := by
  obtain ⟨J,hj⟩ := owner_nonempty (P:=P) (F:=F) hu
  obtain ⟨h₁,h₂⟩ := a.usual hr hu hn hj
  exact ⟨h₁,_,mem_image.mpr ⟨J,mem_univ _,rfl⟩,h₂⟩

omit tune in
theorem bi_cost {X I : Type} [DecidableEq X] [DecidableEq I]
    (w : X → ℚ) (hw : ∀ x,0 ≤ w x) (H : I → Finset X) (Z : Finset I) :
    ∑ x ∈ Z.biUnion H,w x ≤ ∑ y ∈ Z, ∑ x ∈ H y,w x := by
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert y Z hy ih =>
    rw [biUnion_insert,sum_insert hy]
    exact le_trans (le_add_of_nonneg_right (sum_nonneg (f:=w)
      (s:=H y ∩ Z.biUnion H) (fun _ _ => hw _))) (sum_union_inter.trans_le (add_le_add le_rfl ih))
end Scene
end Season
end Era
end
end R67
