module

public import OFT.Flow
public import OFT.Law

/-! Finite input weights commute with real time integration and with integration
over an arbitrary, independent probability space of policy tapes. -/
@[expose] public section

noncomputable section
namespace OFT
open MeasureTheory Finset

namespace Law

variable {α : Type} [Fintype α] (P : Law α)
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

theorem avg_integrable {f : α → Ω → ℝ} (h : ∀ a, Integrable (f a) ν) :
    Integrable (fun ω => P.E fun a => f a ω) ν :=
  integrable_finsetSum univ (fun a _ => (h a).const_mul (P.w a))

theorem avg_integral {f : α → Ω → ℝ} (h : ∀ a, Integrable (f a) ν) :
    (∫ ω, P.E (fun a => f a ω) ∂ν) = P.E (fun a => ∫ ω, f a ω ∂ν) := by
  simp only [E]
  rw [integral_finsetSum _ (fun a _ => (h a).const_mul (P.w a))]
  simp only [integral_const_mul]

/-- A pointwise lower bound on the average backlog gives a lower
bound on the actual average total flow cost. -/
theorem average_area {ι : Type} [Fintype ι] {r : ι → ℝ} {p : α → ι → ℝ}
    {A : α → Run ι} (ha : ∀ a, Feasible r (p a) (A a)) {s t z : ℝ} (hst : s ≤ t)
    (h : ∀ x, s ≤ x → x < t → z ≤ P.E (fun a => (A a).queue r x)) :
    (t-s)*z ≤ P.E (fun a => (A a).flow r) := by
  have hi := fun a => (A a).queue_integrable r
  have hh : P.E (fun a => (A a).flow r) = ∫ x, P.E (fun a => (A a).queue r x) := by
    rw [P.avg_integral hi]
    exact P.congr fun a => (ha a).flow_eq
  rw [hh]
  exact area_floor (P.avg_integrable hi) (fun x => P.nonneg fun a => (A a).queue_nonneg r x) hst h

/-- A deterministic distributional gap for every valid tape gives a *fixed*
input with the claimed gap in expected flow. No finiteness of the tape space
or mutual independence of the decisions on different jobs is imposed. -/
theorem yao [IsProbabilityMeasure ν] {f : α → Ω → ℝ} {g : α → ℝ} {C b : ℝ}
    (hf : ∀ a, Integrable (f a) ν)
    (h : ∀ᵐ ω ∂ν, b ≤ P.E (fun a => f a ω))
    (gap : C * P.E g < b) :
    ∃ a, C * g a < ∫ ω, f a ω ∂ν := by
  by_contra! hn
  have he : P.E (fun a => ∫ ω, f a ω ∂ν) ≤ C * P.E g := by
    rw [← P.scale]
    exact P.mono hn
  have h' : (∫ _ : Ω, b ∂ν) ≤ (∫ ω, P.E (fun a => f a ω) ∂ν) :=
    integral_mono_ae (integrable_const b) (P.avg_integrable hf) h
  rw [integral_const,P.avg_integral hf] at h'
  simp [Measure.real] at h'
  exact gap.not_ge (h'.trans he)

end Law
end OFT
