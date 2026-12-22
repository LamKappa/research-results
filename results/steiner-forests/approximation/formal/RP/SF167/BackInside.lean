import RP.SF167.SecondExit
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



omit [DecidableEq D] in
omit [DecidableEq E] [Fintype V] [Fintype D] in
theorem jump_between (hS : S ⊆ U) (ht : word g S d ≠ 0) (he : word g U d = 0) :
    ((g.ask d).1 ∈ S ∧ (g.ask d).2 ∈ U ∧ (g.ask d).2 ∉ S) ∨
    ((g.ask d).2 ∈ S ∧ (g.ask d).1 ∈ U ∧ (g.ask d).1 ∉ S) := by
  have hv := Net.tagged.mp (sub_eq_zero.mp he)
  have hn : ¬((g.ask d).1 ∈ S ↔ (g.ask d).2 ∈ S) :=
    fun hh => ht (sub_eq_zero.mpr (Net.tagged.mpr hh))
  by_cases hx : (g.ask d).1 ∈ S
  · exact Or.inl ⟨hx,hv.mp (hS hx),fun h => hn (iff_of_true hx h)⟩
  have hy : (g.ask d).2 ∈ S := by
    by_contra hi
    exact hn (iff_of_false hx hi)
  exact Or.inr ⟨hy,hv.mpr (hS hy),hx⟩

include a in
omit [DecidableEq D] in
theorem inside_age (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (h₁ : (g.ask d).1 ∈ U) (h₂ : (g.ask d).2 ∈ U) :
    g.death P h d ≤ g.lastVisit P h (word g U) := by
  have hw : ¬waits g r d := fun hn => hn (g.same_part (parent_part hu) h₁ h₂)
  rw [wait_test a.clock hr] at hw
  rw [Net.death,use_name a.clock a.history]
  exact (le_of_not_ge hw).trans (late_bound a.clock a.history hr hu)

theorem teammate (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ht : a.pertains c J r U) (h₀ : a.single = true)
    (hd : d ∈ a.wordsAt J c) (hw : word g (a.sector J I U x) d ≠ 0) :
    ∃ x₀ ∈ a.sector J I U x, ∃ z ∈ U, z ∉ a.sector J I U x ∧
      (prepaid g P).within x₀ z ((2*Sweep.reach)*g.publicTime P h (word g U)) ∧
      word g (a.sector J I U z) d ≠ 0 := by
  have hx : d ∉ a.roots J := by
    intro h₁
    exact hw (a.unmarked (J:=J) (fun ⟨v,hv,hu'⟩ => ht.2.2.2.1
      ⟨v,hv,(mem_inter.mp hu').1⟩) h₁)
  obtain ⟨j,hj,k,rfl⟩ := Pouch.enters.mp ((mem_union.mp hd).resolve_left hx)
  let n := a.packet j k
  let i := word g U
  let S := a.sector J I U x
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
  have hi := a.publicRow _ ht.1
  have hj' := a.publicRow _ h₂
  have hv := a.mark J j h₂ k
  have hp := a.priority h₀ J i ht.1
  have he : i n=0 := by
    by_contra hn
    exact ht.2.1 ((Net.exclusive a.history hi hj' ((Pricing.preferred a.history hi).mp hp)
      ((Pricing.preferred a.history hj').mp (a.priority h₀ J j h₂)) hn hv).symm ▸ h₁)
  have hdy (hy : (g.ask n).1 ∈ U) (hz : (g.ask n).2 ∈ U) :
      (prepaid g P).within (g.ask n).1 (g.ask n).2 ((2*Sweep.reach)*g.publicTime P h i) := by
    have hh := a.inside_age hr hu hy hz
    rw [Pricing.priority,decide_eq_true_eq] at hp
    have hw' : g.publicTime P h j ≤ 2*g.publicTime P h i :=
      (Net.named_max a.history hj' hv).trans
        (mul_le_mul_of_nonneg_left (hh.trans hp.le) (by norm_num))
    exact (a.localFee J j h₂ (k,false) (k,true)).mono
      ((mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg Sweep.reach)).trans_eq (by ring))
  have hsep (z : V) (hz : z ∈ U) (hn : z ∉ S) (v) (hv : v ∈ S) :
      v ∉ a.sector J I U z := by
    intro h'
    exact hn (mem_inter.mpr ⟨hz,g.in_block.mpr (g.walk_trans
      (g.walk_symm (g.in_block.mp (mem_inter.mp h').2)) (g.in_block.mp (mem_inter.mp hv).2))⟩)
  rcases jump_between (show S ⊆ U from inter_subset_left) hw he with ⟨hl,hr,hn⟩|⟨hl,hr,hn⟩
  · refine ⟨_,hl,_,hr,hn,hdy (mem_inter.mp hl).1 hr,?_⟩
    exact fun hh => hsep _ hr hn _ hl ((Net.tagged.mp (sub_eq_zero.mp hh)).mpr
      (a.inside_sector hr _ _))
  refine ⟨_,hl,_,hr,hn,(hdy hr (mem_inter.mp hl).1).symm,?_⟩
  exact fun hh => hsep _ hr hn _ hl ((Net.tagged.mp (sub_eq_zero.mp hh)).mp
    (a.inside_sector hr _ _))

end Docket
end Era
end
end R67
