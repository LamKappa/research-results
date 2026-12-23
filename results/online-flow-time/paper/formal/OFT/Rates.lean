module

public import OFT.Attempts
public import OFT.Area

/-! Continuous comparisons allow measurable processor sharing.
The finite-interval capacity used in the proof is derived from the
pointwise rate budget (permitting null exceptions). -/
@[expose] public section

noncomputable section
namespace OFT
open MeasureTheory Finset
variable {ι : Type} [Fintype ι] {r p : ι → ℝ} {A : Run ι}

theorem rate_budget {f : ι → ℝ → ℝ}
    (hm : ∀ i, AEStronglyMeasurable (f i) volume)
    (hn : ∀ᵐ v ∂volume, ∀ i, 0 ≤ f i v)
    (hc : ∀ᵐ v ∂volume, (∑ i, f i v) ≤ 1)
    (hy : ∀ i s t, s ≤ t → A.y i t - A.y i s = ∫ v in Set.Ico s t, f i v)
    (hr : ∀ i t, t ≤ r i → A.y i t = 0)
    (hp : ∀ i t, A.y i t ≤ p i) :
    PartialService r p A.y := by
  refine ⟨hr,?_,hp,?_⟩
  · intro i s t h
    apply sub_nonneg.mp
    rw [hy _ _ _ h]
    exact integral_nonneg_of_ae (ae_restrict_of_ae (hn.mono fun _ hv => hv i))
  · intro s t h
    have one := Area.constant h 1
    have hi (i : ι) : IntegrableOn (f i) (Set.Ico s t) volume := by
      apply one.1.mono' (hm i).restrict
      apply ae_restrict_of_ae
      filter_upwards [hn,hc] with v hv hv'
      rw [Real.norm_eq_abs,abs_of_nonneg (hv i)]
      exact (single_le_sum (f:=fun j => f j v) (fun j _ => hv j) (mem_univ i)).trans hv'
    simp only [fun i => hy i _ _ h]
    rw [←integral_finsetSum _ (fun i _ => hi i)]
    exact (setIntegral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) one.1 hc).trans_eq
      (one.2.trans (mul_one _))

theorem measurable_sharing {f : ι → ℝ → ℝ}
    (hm : ∀ i, Measurable (f i))
    (hn : ∀ᵐ v ∂volume, ∀ i, 0 ≤ f i v)
    (hc : ∀ᵐ v ∂volume, (∑ i, f i v) ≤ 1)
    (hy : ∀ i s t, s ≤ t → A.y i t - A.y i s = ∫ v in Set.Ico s t, f i v)
    (hr : ∀ i t, t ≤ r i → A.y i t = 0)
    (hp : ∀ i t, A.y i t ≤ p i)
    (hit : ∀ i, (A.C i = 0 ∧ ∀ t, A.y i t < p i) ∨
      ∀ t, (A.y i t = p i ↔ A.C i ≤ t)) :
    Attempt false r p A :=
  ⟨rate_budget (fun i => (hm i).aestronglyMeasurable) hn hc hy hr hp,hit,by simp⟩

end OFT
