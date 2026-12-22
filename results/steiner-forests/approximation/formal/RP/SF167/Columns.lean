import RP.SF167.ShadowSpace
import RP.SF167.Bids

namespace R67.Guard
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {V E D M : Type} [AddCommGroup M] [Module Bit M]
  [Fintype D] [DecidableEq D] [DecidableEq E]
  {g : Net V E D} {P F : Finset E} {v : E → Mask D}

omit [DecidableEq D] in
theorem finite_image {L : Mask D →ₗ[Bit] M} {U : Submodule Bit (Mask D)}
    (h : faithful L U) :
    ∃ f : Mask D →ₗ[Bit] Mask (Fin (dim U)), faithful f U ∧
      ∀ x, L x=0 → f x=0 := by
  have hf : (L.comp U.subtype).ker = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    rw [Submodule.mem_bot]
    exact Subtype.ext (h _ x.property hx)
  obtain ⟨T,ht⟩ := LinearMap.exists_leftInverse_of_injective _ hf
  let B := (Module.finBasis Bit U).equivFun
  refine ⟨B.toLinearMap.comp (T.comp L),?_,?_⟩
  · intro x hx he
    have hu : T (L x)=(⟨x,hx⟩ : U) := LinearMap.congr_fun ht ⟨x,hx⟩
    change B (T (L x)) = 0 at he
    rw [hu] at he
    exact congrArg Subtype.val (B.injective (he.trans B.map_zero.symm))
  intro x hx
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hx,map_zero,map_zero]

def single (i : D) : Mask D := fun u => if u=i then 1 else 0
theorem expand (z : Mask D) : ∑ d, z d • single d = z := by
  funext j
  rw [sum_apply]
  simp [single]

def columns {ι : Type} (f : Mask D →ₗ[Bit] Mask ι) (i : ι) : Mask D :=
  fun d => f (single d) i

theorem column_pair {ι : Type} (f : Mask D →ₗ[Bit] Mask ι) (z : Mask D) (i : ι) :
    pair z (columns f i) = f z i := by
  have he := congrArg f (expand z)
  rw [map_sum] at he
  rw [← he,sum_apply]
  simp only [map_smul,pair,columns,Pi.smul_apply,smul_eq_mul]

def purchase {ι : Type} (F : Finset E) (v : E → Mask D)
    (f : Mask D →ₗ[Bit] Mask ι) (S : Finset (Mask D)) [Fintype ι] : Bid E D :=
  ⟨F.filter fun e => f (v e) ≠ 0,univ.image (columns f),S⟩

theorem certifies {ι : Type} [Fintype ι] {f : Mask D →ₗ[Bit] Mask ι}
    (hr : g.Routing P F v) {S : Finset (Mask D)} (hf : faithful f (rows id S)) :
    Bid.certified g P (purchase F v f S) := by
  constructor
  · intro m hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    apply g.join_mono (g.support_join hr _)
    intro e he
    obtain ⟨hh,hz⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hh,fun hx => hz ((column_pair ..).trans (by rw [hx];rfl))⟩
  intro x hx he
  apply hf x hx
  funext i
  rw [← column_pair]
  let y : ↥(purchase F v f S).masks := ⟨columns f i,mem_image_of_mem _ (mem_univ i)⟩
  exact congrFun he y

omit [DecidableEq E] in
theorem width_bound {ι : Type} [Fintype ι] (F : Finset E) (v : E → Mask D)
    (f : Mask D →ₗ[Bit] Mask ι) (S : Finset (Mask D)) :
    (purchase F v f S).masks.card ≤ Fintype.card ι := card_image_le.trans_eq (card_univ ..)

end
end R67.Guard
