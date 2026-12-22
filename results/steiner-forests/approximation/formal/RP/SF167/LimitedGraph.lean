import RP.SF167.SeparateSpan
import RP.SF167.Protect
/-! Restrict the actual input demands to a set of guard names. Zeroed
demands become loops, and unused comparison edges disappear. -/
namespace R67.Guard
open Finset Submodule
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq D] (R : Finset D)
def clip : Mask D →ₗ[Bit] Mask D where
  toFun z d := if d ∈ R then z d else 0
  map_add' x y := by funext d;by_cases h : d ∈ R <;> simp [h]
  map_smul' x y := by funext d;by_cases h : d ∈ R <;> simp [h]

theorem clip_eq {x y : Mask D} : clip R x = clip R y ↔ agrees R x y := by
  constructor
  · intro he d hd
    simpa [clip,hd] using congrFun he d
  intro h
  funext d
  by_cases hd : d ∈ R
  · simp [clip,hd,h d hd]
  simp [clip,hd]

theorem preserve {Q : Finset D} (hq : Q ⊆ R) {L : Submodule Bit (Mask D)}
    (hf : faithful (clip Q) L) : faithful (clip R) L := by
  intro x hx he
  apply hf _ hx
  rw [← map_zero (clip Q),clip_eq]
  exact restrict ((clip_eq R).mp (he.trans (map_zero _).symm)) hq

def limited (g : Net V E D) : Net V E D :=
  {g with ask := fun d => if d ∈ R then g.ask d else ((g.ask d).1,(g.ask d).1)}

def pool (F : Finset E) (v : E → Mask D) :=
  F.filter fun e => clip R (v e) ≠ 0

variable [DecidableEq E] {g : Net V E D} {P F : Finset E} {v : E → Mask D}

omit [DecidableEq E] in
theorem routing (hr : g.Routing P F v) :
    (limited R g).Routing P (pool R F v) (clip R ∘ v) := by
  intro l hl d
  change _ = ∑ e ∈ pool R F v,g.jump l e * (clip R (v e)) d
  have hh : ∑ e ∈ pool R F v,g.jump l e * (clip R (v e)) d =
      ∑ e ∈ F,g.jump l e * (clip R (v e)) d := by
    apply sum_subset (filter_subset ..)
    intro e he hen
    have h₀ : clip R (v e) = 0 := by
      by_contra h'
      exact hen (mem_filter.mpr ⟨he,h'⟩)
    simp [h₀]
  rw [hh]
  by_cases hd : d ∈ R
  · simpa only [limited,Net.sig,clip,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left hd]
      using hr l hl d
  simp [limited,Net.sig,clip,hd]

theorem minimal (hm : g.Minimal P F) (hr : g.Routing P F v) :
    (limited R g).Minimal P (pool R F v) := by
  have hr' := routing R hr
  refine ⟨(limited R g).completion_of_routes hr',?_⟩
  intro i hi hc
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  obtain ⟨l,hp,hf,hv,_⟩ := g.min_cut hm h₁
  have hh : (limited R g).closed ((pool R F v).erase i) l := fun _ h =>
    hf _ (erase_subset_erase _ (filter_subset _ _) h)
  have he : (limited R g).sig l = clip R (v i) := (limited R g).unique_row hr' hi hp
    (by change g.jump l i ≠ 0;rw [hv];exact one_ne_zero)
    (fun j hj h => sub_eq_zero.mpr (hh _ (mem_erase.mpr ⟨h,hj⟩)))
  exact h₂ (he.symm.trans ((limited R g).serves_iff.mp hc l
    ((limited R g).closed_union.mpr ⟨hp,hh⟩)))

end
end R67.Guard
