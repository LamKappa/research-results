import RP.SF85.DocketGoods
namespace R85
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

def labelEdges (J U : Finset V) :=
  if g.width F (Net.tag U)=2 ∧ a.visiting J U then
    g.crossingSet F (Net.tag U)
  else g.crossingSet (a.road (word g U)) (Net.tag U)

def rootSpan (J : Finset V) (i : Mask D) :=
  P ∪ (a.trunk J ∪ a.road i)


def fold (J U : Finset V) := g.width F (Net.tag U)=2 ∧ a.visiting J U
def slope (J U : Finset V) := if g.width F (Net.tag U)=2 ∧ a.visiting J U then
   a.rate (word g U) else min (a.rate (word g U)) p

def pertains (c : Finset (Mask D)) (J : Finset V) (_ : Era V E) (U : Finset V) :=
  word g U ∈ a.entries J ∧ word g U ∉ c ∧ g.width F (Net.tag U)≤2 ∧
    ¬a.edgeCase J U ∧ a.holdsAll J c U
def claimCost (c : Finset (Mask D)) (J : Finset V) (r : Era V E) (U : Finset V) :=
   if a.pertains c J r U then a.slope J U else 0

theorem pertains_or (c : Finset (Mask D)) (J : Finset V) (r : Era V E) (U : Finset V) :
    a.pertains c J r U ∨ a.claimCost c J r U=0 := by
  rw [claimCost];split
  next h => exact Or.inl h
  next => exact Or.inr rfl

theorem claim_bound (hr : r ∈ T) (hu : U ∈ g.active r.old) (c : Finset (Mask D)) (J : Finset V) :
    0 ≤ a.claimCost c J r U ∧ a.claimCost c J r U ≤ a.rate (word g U) := by
  have hh := (a.limit _ (appears_public a.clock hr hu)).1
  unfold claimCost
  split
  · unfold slope
    split
    · exact ⟨hh,le_rfl⟩
    exact ⟨le_min hh p_pos.le,min_le_left ..⟩
  exact ⟨le_rfl,hh⟩
omit [DecidableEq D] in
theorem label_sub (J U : Finset V) :
    a.labelEdges J U ⊆ g.crossingSet F (Net.tag U) := by
  rw [labelEdges]
  split
  · exact Subset.refl _
  · exact filter_subset_filter _ (filter_subset _ _)

omit [DecidableEq D] in
theorem one_on_road (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hw' : word g U ∈ a.entries J) (hw : g.width F (Net.tag U) ≤ 2) :
    g.width (a.road (word g U)) (Net.tag U)=1 := by
  have hd := a.mark J _ hw' center
  obtain ⟨e,he,hm⟩ := a.touches hr hu hd
  apply le_antisymm
  · apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hm,hx'⟩ := mem_filter.mp hx
    obtain ⟨hk,hy'⟩ := mem_filter.mp hy
    exact a.once_only hr hu hd hw
      (mem_filter.mpr ⟨(mem_filter.mp hm).1,hx'⟩) (mem_filter.mpr ⟨(mem_filter.mp hk).1,hy'⟩)
      (mem_filter.mp hm).2 (mem_filter.mp hk).2
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he).1,hm⟩,
    (mem_filter.mp he).2⟩⟩


theorem crossIn (h₁ : a.pertains c J r U) :
    g.crossingSet F (Net.tag U) ⊆ tree g P F J :=
  fun _ he => a.includes (h₁.2.2.2.2 he)

theorem allowed_sub (_hr : r ∈ T) (_hu : U ∈ g.active r.old)
    (h₁ : a.pertains c J r U) :
    a.labelEdges J U ⊆ tree g P F J := (a.label_sub ..).trans (a.crossIn h₁)

theorem enough_units (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (h₁ : a.pertains c J r U) :
    1 ≤ (a.labelEdges J U).card ∧
      a.claimCost c J r U ≤ (a.labelEdges J U).card * p := by
  have hcost : a.claimCost c J r U=a.slope J U := ite_eq_left h₁
  rw [hcost,labelEdges,slope]
  split
  next h =>
    have h₀ : (g.crossingSet F (Net.tag U)).card=2 := h.1
    rw [h₀,Nat.cast_ofNat]
    exact ⟨by decide,(a.limit _ (appears_public a.clock hr hu)).2.trans
      (by norm_num [R85.J,p])⟩
  next =>
    have h₀ : (g.crossingSet (a.road (word g U)) (Net.tag U)).card=1 :=
      a.one_on_road hr hu h₁.1 h₁.2.2.1
    rw [h₀,Nat.cast_one,one_mul]
    exact ⟨le_rfl,min_le_right ..⟩

def piece (c : Finset (Mask D)) (J : Finset V) (r : Era V E) (U : Finset V) (e : E) :=
  if e ∈ a.labelEdges J U then a.claimCost c J r U / (a.labelEdges J U).card else 0

theorem split_bill (hr : r ∈ T) (hu : U ∈ g.active r.old) (c : Finset (Mask D)) (J : Finset V) :
    ∑ e ∈ tree g P F J,a.piece c J r U e=a.claimCost c J r U := by
  rcases a.pertains_or c J r U with h₁|hz
  · have hpos : (0:ℚ) < (a.labelEdges J U).card := by exact_mod_cast (a.enough_units hr hu h₁).1
    have he : (tree g P F J).filter (fun e => e ∈ a.labelEdges J U)=a.labelEdges J U := by
      ext e
      exact mem_filter.trans (and_iff_right_of_imp (fun h => a.allowed_sub hr hu h₁ h))
    simp only [piece,←sum_filter,he,sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ _ hpos.ne'
  · simp [piece,hz]
end Docket
end Era
end
end R85
