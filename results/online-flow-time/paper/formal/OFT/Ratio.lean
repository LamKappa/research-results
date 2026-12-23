module

public import OFT.Information

/-! Competitive factors are extended-real suprema over fixed inputs,
followed by infima over policies. Expected cost precedes the supremum. -/
@[expose] public section

noncomputable section
namespace OFT
open MeasureTheory
open scoped Classical ENNReal
universe u

def Policy.worst (P : Policy) (K : Problem) : ℝ≥0∞ :=
  ⨆ (ι : Type) (_ : Fintype ι) (I : Input ι) (_ : K.accepts I),
    (P.run I).eFlow I.r / ENNReal.ofReal (opt I.r I.p)

def Randomized.worst {K : Problem} (Z : Randomized K) : ℝ≥0∞ :=
  ⨆ (ι : Type) (_ : Fintype ι) (I : Input ι) (_ : K.accepts I),
    Z.mean I / ENNReal.ofReal (opt I.r I.p)

def detCR (K : Problem) : ℝ≥0∞ := ⨅ (P : Policy) (_ : Admissible K P), P.worst K
def randCR (K : Problem) : ℝ≥0∞ := ⨅ Z : Randomized.{u} K, Z.worst

variable {K : Problem} {P : Policy} {C L : ℝ}

theorem rand_le_det (K : Problem) : randCR.{u} K ≤ detCR K := by
  apply le_iInf
  intro P
  apply le_iInf
  intro hp
  have he : (deterministic.{u} hp).worst = P.worst K := by
    simp only [Randomized.worst,Policy.worst,deterministic_mean]
  exact (iInf_le (fun Z : Randomized.{u} K => Z.worst) (deterministic hp)).trans_eq he

theorem det_le (hp : Admissible K P) : detCR K ≤ P.worst K :=
  (iInf_le (fun Q : Policy => ⨅ (_ : Admissible K Q), Q.worst K) P).trans
    (iInf_le _ hp)

theorem worst_le (hc : 0 ≤ C)
    (h : ∀ {ι : Type} [Fintype ι] (I : Input ι), K.accepts I →
      Feasible I.r I.p (P.run I) ∧ (P.run I).flow I.r ≤ C*opt I.r I.p) :
    P.worst K ≤ ENNReal.ofReal C := by
  refine iSup_le fun ι => iSup_le fun ft => iSup_le fun I => iSup_le fun hi => ?_
  obtain ⟨ha,he⟩ := h I hi
  rw [ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    ha.eFlow,← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal he

theorem Randomized.fixed {Z : Randomized K} (h : Z.worst ≤ ENNReal.ofReal C)
    (hc : 0 ≤ C) {ι : Type} [ft : Fintype ι] (I : Input ι) (hi : K.accepts I) :
    Z.mean I ≤ ENNReal.ofReal (C*opt I.r I.p) := by
  have h' : Z.mean I / ENNReal.ofReal (opt I.r I.p) ≤ ENNReal.ofReal C := by
    refine le_trans ?_ h
    unfold worst
    exact le_iSup_of_le ι (le_iSup_of_le ft (le_iSup_of_le I (le_iSup_of_le hi le_rfl)))
  rwa [ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hc] at h'

theorem Randomized.finite {Z : Randomized K} (h : Z.worst ≤ ENNReal.ofReal C)
    (hc : 0 ≤ C) {ι : Type} [ft : Fintype ι] (I : Input ι) (hi : K.accepts I) :
    (∀ᵐ w ∂Z.ν, Legal K.slot I.r I.p ((Z.alg w).run I)) ∧
    Integrable (fun w => ((Z.alg w).run I).flow I.r) Z.ν ∧
    (∫ w, ((Z.alg w).run I).flow I.r ∂Z.ν) ≤ C*opt I.r I.p := by
  have he := Randomized.fixed h hc I hi
  have hh := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  have hn := (opt_eq I.toInstance).symm
  have hn' : 0 ≤ opt I.r I.p := (srpt_feasible I.toInstance).cost_nn.trans_eq hn
  obtain ⟨ha,hb,hf⟩ := finite_expected (ν:=Z.ν) (fun w => (Z.valid w).legal I hi)
    I.rn I.pp (Z.cost I hi) hh
  exact ⟨ha,hb,hf.le.trans ((ENNReal.le_ofReal_iff_toReal_le hh (mul_nonneg hc hn')).mp he)⟩

theorem rand_lower (h : ∀ (C : ℝ), 0 ≤ C → C < L →
    ∀ Z : Randomized.{u} K, ¬ Z.worst ≤ ENNReal.ofReal C) :
    ENNReal.ofReal L ≤ randCR.{u} K := by
  refine le_iInf fun Z => ?_
  by_contra! he
  have hn := ne_top_of_lt he
  have hx : Z.worst.toReal < L := by
    by_contra! hn'
    exact he.not_ge ((ENNReal.ofReal_le_ofReal hn').trans_eq (ENNReal.ofReal_toReal hn))
  exact h _ ENNReal.toReal_nonneg hx Z (ENNReal.ofReal_toReal hn).ge

end OFT
