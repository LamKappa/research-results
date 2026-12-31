import BOne.WidthBase

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 840000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Width
open OAI.LinearAlgebra.SpectralBooks Filter MeasureTheory ProbabilityTheory Finset

/-! Common translations and opposite endpoints. Translation uses the
same linear-integral argument as AngularWidth.lean, openai/math
d8a83e95f2784780115951f4e26343f0de305676 (Apache-2.0). -/
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S U : Finset E}

theorem shift (hs : S.Nonempty) (a : E) : price (S.image (· + a))=price S := by
  have he (u : E) : support (S.image (· + a)) (hs.image _) u =
      support S hs u + ⟪u,a⟫ := by
    simp only [support,Finset.sup'_image,Function.comp_apply,inner_add_right,Finset.sup'_add]
  have ht : (∫ u, ⟪u,a⟫ ∂stdGaussian E)=0 := by
    simpa only [innerSL_apply_apply,real_inner_comm a] using
      integral_strongDual_stdGaussian (innerSL ℝ a)
  rw [price_of (hs.image _),price_of hs]
  simp only [meanWidth,he,integral_add (integrable_support _ _)
    ((IsGaussian.integrable_fun_id (μ:=stdGaussian E)).inner_const a),ht,add_zero]

theorem both (h : 0 ∈ S) (x : E) :
    price (insert x S) + price (insert (-x) S) =
    price (insert x (insert (-x) S))+price S := by
  have hs : S.Nonempty := ⟨0,h⟩
  have hl (u : E) :
      support (insert x S) (insert_nonempty ..) u + support (insert (-x) S) (insert_nonempty ..) u =
      support (insert x (insert (-x) S)) (insert_nonempty ..) u + support S hs u := by
    simp only [support_insert S hs,support_insert _ (insert_nonempty _ _),inner_neg_right]
    have := support_nonneg_of_zero_mem h u
    simp only [max_def]
    split_ifs <;>linarith
  simp only [price_of (insert_nonempty ..),price_of hs,meanWidth,←mul_add,
    ←integral_add (integrable_support _ _) (integrable_support _ _)]
  exact congrArg (Real.sqrt (2*Real.pi)*·) (integral_congr_ae (Eventually.of_forall hl))

omit [BorelSpace E] in
theorem free (h : 0 ∈ S) (x : E) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    price (insert ((t+r) • x) (insert (t • x) S)) = price (insert ((t+r) • x) S) := by
  have hs : S.Nonempty := ⟨0,h⟩
  have he : support (insert ((t+r) • x) (insert (t • x) S)) (insert_nonempty ..) =
      support (insert ((t+r) • x) S) (insert_nonempty ..) := by
    funext u
    simp only [support_insert S hs,support_insert _ (insert_nonempty _ _),real_inner_smul_right]
    have hn := support_nonneg_of_zero_mem h u
    rcases le_total (⟪u,x⟫:ℝ) 0 with h0|h0
    · rw [max_eq_right ((mul_nonpos_of_nonneg_of_nonpos ht h0).trans hn)]
    rw [←max_assoc,max_eq_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr) h0)]
  simp only [price_of (insert_nonempty ..),meanWidth,he]

def past (S : Finset E) (t : ℝ) (x : E) :=
  insert 0 (S.image (· + -(t • x)))

theorem step (h : 0 ∈ S) (x : E) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    price (insert ((t+r) • x) S) = price (insert (r • x) (past S t x)) := by
  rw [←free h x ht hr,←shift (insert_nonempty _ _) (-(t • x)),image_insert,
    image_insert,add_smul,add_neg_cancel,add_comm (t • x),add_assoc,add_neg_cancel,add_zero,past]

def ticket (S : Finset E) (x : E) (t : ℝ) := price (insert (t • x) S)

theorem right (h : 0 ∈ S) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (ticket S x) (shade (past S t x) x) (Set.Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
  have hv := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
    (derivative (mem_insert_self 0 (S.image (· + -(t • x)))) x)
  have hshift : Tendsto (fun u => u-t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [sub_self,id_eq] using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun u => u) (𝓝[>] t) (𝓝 t)).sub_const t)
    filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.mpr (show t < u from hu)
  refine (hv.comp hshift).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have he := step h x ht (sub_pos.mpr (show t < u from hu)).le
  have e0 := step h x ht (show (0:ℝ) ≤ 0 from le_rfl)
  rw [show t+(u-t)=u by ring] at he
  rw [add_zero] at e0
  simp only [Function.comp_apply,slope_def_field,ticket,he,e0,past,sub_zero]

end BOne.Width
