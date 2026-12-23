module

public import OFT.SRPT
public import OFT.Menu

/-! Offline minimization and the extended cost convention. We use
C = 0 to encode a missing first hit. Every actual hit is strictly
after a nonnegative release. -/
@[expose] public section

noncomputable section
namespace OFT
open MeasureTheory Finset
open scoped Classical ENNReal

variable {ι : Type} [Fintype ι] {r p : ι → ℝ} {A : Run ι}

def Run.Serial (A : Run ι) := ∀ t : ℝ, 0 ≤ t →
  ∃ u : ℝ, t < u ∧ ∃ a : Option ι, ∀ i v, t ≤ v → v ≤ u →
    A.y i v = A.y i t + inc a (v-t) i

theorem Executes.serial {I : Instance ι} {R : Rule ι} (h : Executes I R A) (hs : Stable I R) :
    A.Serial := by
  intro t ht
  obtain ⟨u,hu,he⟩ := h.follows hs t ht
  exact ⟨u,hu,_,he⟩

theorem opt_attained (I : Instance ι) {slot : Bool}
    (hg : slot = true → ∀ i, NatTime (I.r i) ∧ NatTime (I.p i)) :
    (srpt I).Serial ∧ Legal slot I.r I.p (srpt I) ∧
      (srpt I).flow I.r = opt I.r I.p ∧
      IsLeast {c | ∃ B, Legal slot I.r I.p B ∧ B.Serial ∧ B.flow I.r = c} (opt I.r I.p) := by
  have ha := (close_exec I.known).serial (nearest_stable _)
  have hb : Legal slot I.r I.p (srpt I) := ⟨srpt_feasible I,fun h => srpt_grid I (hg h)⟩
  exact ⟨ha,hb,(opt_eq I).symm,⟨_,hb,ha,(opt_eq I).symm⟩,by
    rintro _ ⟨B,h,_,rfl⟩;exact opt_le h.1⟩

structure Attempt (slot : Bool) (r p : ι → ℝ) (A : Run ι) : Prop where
  service : PartialService r p A.y
  hit : ∀ i, (A.C i = 0 ∧ ∀ t, A.y i t < p i) ∨
    ∀ t, (A.y i t = p i ↔ A.C i ≤ t)
  slots : slot = true → A.Slots

theorem Legal.attempt {slot : Bool} (h : Legal slot r p A) : Attempt slot r p A :=
  ⟨h.1.partialService,fun i => Or.inr (h.1.hits i),h.2⟩

def Run.ends (A : Run ι) := ∀ i, 0 < A.C i

def Run.eFlow (A : Run ι) (r : ι → ℝ) : ℝ≥0∞ :=
  if A.ends then ENNReal.ofReal (A.flow r) else ⊤

theorem Feasible.ends (h : Feasible r p A) : A.ends :=
  fun i => (h.release i).trans_lt (h.finish_gt _)

theorem Feasible.eFlow (h : Feasible r p A) :
    A.eFlow r = ENNReal.ofReal (A.flow r) := by rw [Run.eFlow,ite_eq_left h.ends]

theorem Attempt.success {slot : Bool} (h : Attempt slot r p A)
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 < p i) (hf : A.eFlow r < ⊤) :
    Legal slot r p A := by
  have he : A.ends := by
    by_contra hn;rw [Run.eFlow,ite_eq_right hn] at hf;exact lt_irrefl _ hf
  exact ⟨⟨hr,hp,h.service.start,h.service.mono,h.service.le,h.service.cap,
    fun i => (h.hit i).resolve_left (fun hx => (he _).ne hx.1.symm)⟩,h.slots⟩

/-- Finite extended expectation implies almost sure completion and
ordinary integrability. These properties are deduced only after
assuming a finite bound on a *fixed* instance. -/
theorem finite_expected {slot : Bool} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → Run ι} (h : ∀ w, Attempt slot r p (f w))
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 < p i)
    (hm : Measurable fun w => (f w).eFlow r)
    (hn : (∫⁻ w, (f w).eFlow r ∂ν) ≠ ⊤) :
    (∀ᵐ w ∂ν, Legal slot r p (f w)) ∧ Integrable (fun w => (f w).flow r) ν ∧
      (∫ w, (f w).flow r ∂ν) = (∫⁻ w, (f w).eFlow r ∂ν).toReal := by
  have ha := ae_lt_top hm hn
  have he : ∀ᵐ w ∂ν, Legal slot r p (f w) := ha.mono fun w hw => (h _).success hr hp hw
  have hh : (fun w => ((f w).eFlow r).toReal) =ᵐ[ν] (fun w => (f w).flow r) := by
    filter_upwards [he] with w hw
    simp only [hw.1.eFlow,ENNReal.toReal_ofReal hw.1.cost_nn]
  exact ⟨he,(integrable_toReal_of_lintegral_ne_top hm.aemeasurable hn).congr hh,
    (integral_congr_ae hh.symm).trans (integral_toReal hm.aemeasurable ha)⟩

end OFT
