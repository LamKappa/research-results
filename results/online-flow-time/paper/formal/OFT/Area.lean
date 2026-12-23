module

public import OFT.Flow

/-! A real half-open interval, with an integrable function and a
specified integral. This suffices for the finite-interval argument
also when the schedule is defined on an integer grid. -/
@[expose] public section

noncomputable section
namespace OFT
open MeasureTheory Set

def Area (f : ℝ → ℝ) (s t a : ℝ) : Prop :=
  IntegrableOn f (Ico s t) volume ∧ (∫ u in Ico s t, f u) = a

namespace Area
variable {f g : ℝ → ℝ} {s t w a b : ℝ}

theorem refl (f : ℝ → ℝ) (s : ℝ) : Area f s s 0 := by simp [Area]

theorem constant (h : s ≤ t) (a : ℝ) : Area (fun _ => a) s t ((t-s)*a) := by
  refine ⟨integrableOn_const measure_Ico_lt_top.ne,?_⟩
  rw [setIntegral_const,Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr h),smul_eq_mul]

theorem congr (h : Area f s t a) (he : EqOn f g (Ico s t)) : Area g s t a :=
  ⟨h.1.congr_fun he measurableSet_Ico,(setIntegral_congr_fun measurableSet_Ico he).symm.trans h.2⟩

theorem add (h : Area f s t a) (h' : Area g s t b) : Area (fun v => f v+g v) s t (a+b) :=
  ⟨h.1.add h'.1,by rw [integral_add h.1 h'.1,h.2,h'.2]⟩

theorem sub (h : Area f s t a) (h' : Area g s t b) : Area (fun v => f v-g v) s t (a-b) :=
  ⟨h.1.sub h'.1,by rw [integral_sub h.1 h'.1,h.2,h'.2]⟩

theorem join (h : Area f s t a) (h' : Area f t w b) (h1 : s ≤ t) (h2 : t ≤ w) :
    Area f s w (a+b) := by
  unfold Area
  rw [←Ico_union_Ico_eq_Ico h1 h2]
  have he : Disjoint (Ico s t) (Ico t w) :=
    Set.disjoint_left.mpr fun _ hu hv => hu.2.not_ge hv.1
  exact ⟨h.1.union h'.1,by rw [setIntegral_union he measurableSet_Ico h.1 h'.1,h.2,h'.2]⟩

theorem global (h : Area f s t a) (hz : ∀ v, v ∉ Ico s t → f v = 0) :
    Integrable f volume ∧ (∫ v, f v) = a := by
  have hs : Function.support f ⊆ Ico s t :=
    fun v hv => by_contra fun h' => hv (hz _ h')
  exact ⟨(integrableOn_iff_integrable_of_support_subset hs).mp h.1,
    (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm.trans h.2⟩

theorem mirror (c : ℝ) : MeasurePreserving (fun x : ℝ => c-x) volume volume := by
  have hm : Measurable (fun x : ℝ => c-x) := (measurable_const (a:=c)).sub (measurable_id (α:=ℝ))
  refine ⟨hm,(Measure.ext_of_Ico _ _ ?_).symm⟩
  intro a b _
  rw [Measure.map_apply hm measurableSet_Ico,preimage_const_sub_Ico,Real.volume_Ico,Real.volume_Ioc]
  congr 1;ring

/-- Evaluate the first moment by reflection, with endpoints exchanged
on a null set. This avoids importing a calculus library. -/
theorem time (h : s ≤ t) : Area (fun v => v) s t ((t^2-s^2)/2) := by
  have hi : IntegrableOn (fun v => v) (Ico s t) volume :=
    continuous_id.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have he := (mirror (s+t)).setIntegral_preimage_emb
    (MeasurableEquiv.subLeft (s+t)).measurableEmbedding (fun v => v) (Ico s t)
  rw [preimage_const_sub_Ico,add_sub_cancel_right,add_sub_cancel_left,←integral_Ico_eq_integral_Ioc,
    integral_sub (constant h (s+t)).1 hi,(constant h (s+t)).2] at he
  exact ⟨hi,by linarith⟩

theorem decline (h : s ≤ t) (p x : ℝ) :
    Area (fun v => p-(x+(v-s))) s t (((p-x)^2-(p-(x+(t-s)))^2)/2) := by
  have he := (constant h (p-x)).sub ((time h).sub (constant h s))
  rw [show ((p-x)^2-(p-(x+(t-s)))^2)/2 =
    (t-s)*(p-x) - ((t^2-s^2)/2-(t-s)*s) by ring]
  exact he.congr fun _ _ => by ring

end Area
end OFT
