import RP.SF165.Rate.Graph.Base
import RP.SF167.Columns

namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {M N I : Type} [AddCommGroup M] [Module Bit M] [AddCommGroup N] [Module Bit N]

theorem separate {U : Submodule Bit M} {x : M} (hx : x ∉ U) :
    ∃ f : M →ₗ[Bit] Bit, f x = 1 ∧ ∀ y ∈ U, f y = 0 := by
  obtain ⟨f,hf,hu⟩ := Submodule.exists_le_ker_of_notMem hx
  exact ⟨f,(bit_cases _).resolve_left hf,fun _ hy => hu hy⟩

theorem factor [AddCommGroup I] [Module Bit I] {L : I →ₗ[Bit] M} {J : I →ₗ[Bit] N} (h : L.ker ≤ J.ker) :
    ∃ f : M →ₗ[Bit] N, ∀ i, f (L i) = J i := by
  let g := (L.ker.liftQ J h).comp L.quotKerEquivRange.symm.toLinearMap
  obtain ⟨f,hf⟩ := g.exists_extend
  refine ⟨f,?_⟩
  intro i
  let a : L.range := ⟨L i,LinearMap.mem_range_self _ _⟩
  have hs : f (L i) = g a := LinearMap.congr_fun hf a
  rw [hs]
  change L.ker.liftQ J h (L.quotKerEquivRange.symm ⟨L i,_⟩) = J i
  rw [L.quotKerEquivRange_symm_apply_image]
  rfl

variable [Fintype I]
theorem lift_values (v : I → M) (w : I → N)
    (h : ∀ c, combine v c = 0 → combine w c = 0) :
    ∃ f : M →ₗ[Bit] N, ∀ i, f (v i) = w i := by
  have hh : (combine v).ker ≤ (combine w).ker := fun c hc => h c hc
  obtain ⟨f,hf⟩ := factor hh
  refine ⟨f,?_⟩
  intro i
  have he : f (combine v (Pi.single i 1)) = combine w (Pi.single i 1) := hf _
  simpa [combine,Pi.single_apply,ite_smul] using he

end
end R65.Rate.Graph
