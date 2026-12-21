import Word3.RankMean
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.Index

/-!
The good-evaluation part of the row menu. A nonzero linear functional
ρ on a field extension supplies all prescribed values with equal multiplicity
as the multiplier ranges through the extension.
-/

namespace Word3.Rank
open Finset

variable {p : ℕ} [Fact p.Prime]
variable {E I : Type} [Field E] [Algebra (ZMod p) E]

def probe (ρ : E →ₗ[ZMod p] ZMod p) (y : I → E) : E →ₗ[ZMod p] (I → ZMod p) :=
  LinearMap.pi fun i => ρ.comp (LinearMap.mulRight (ZMod p) (y i))

@[simp] theorem probe_apply (ρ : E →ₗ[ZMod p] ZMod p) (y : I → E) (v : E) (i : I) :
    probe ρ y v i = ρ (v * y i) := rfl

variable [Fintype I] {ρ : E →ₗ[ZMod p] ZMod p} {y : I → E}

theorem probe_surjective (hρ : ∃ r, ρ r ≠ 0) (hy : LinearIndependent (ZMod p) y) :
    Function.Surjective (probe ρ y) := by
  let f : I → E → ZMod p := fun i v => ρ (v * y i)
  have hf : LinearIndependent (ZMod p) f := by
    rw [Fintype.linearIndependent_iff] at hy ⊢
    intro c hc
    apply hy c
    by_contra hz
    obtain ⟨r,hr⟩ := hρ
    let z := ∑ i, c i • y i
    have h (v : E) : ρ (v * z) = 0 := by
      unfold z
      rw [mul_sum, map_sum]
      simp only [mul_smul_comm, map_smul]
      simpa [f, Finset.sum_apply] using congrFun hc v
    apply hr
    simpa [div_mul_cancel₀ r (show z ≠ 0 from hz)] using h (r / z)
  rw [← LinearMap.range_eq_top, ← Submodule.span_eq (LinearMap.range (probe ρ y))]
  exact span_flip_eq_top_iff_linearIndependent.mpr hf

theorem probe_uniform [Fintype E] [DecidableEq I]
    (hρ : ∃ r, ρ r ≠ 0) (hy : LinearIndependent (ZMod p) y) (t : I → ZMod p) :
    (univ.filter fun v => probe ρ y v = t).card * p ^ Fintype.card I = Fintype.card E := by
  have onto := probe_surjective hρ hy
  have hf (u : I → ZMod p) : (univ.filter fun v => probe ρ y v = u).card =
      (univ.filter fun v => probe ρ y v = t).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range (probe ρ y) (onto u) (onto t)
  have hsum := sum_card_fiberwise_eq_card_filter univ univ (probe ρ y)
  rw [sum_const_nat (fun u _ => hf u), card_univ, Fintype.card_fun, ZMod.card] at hsum
  rw [mul_comm]
  simpa using hsum

end Word3.Rank
