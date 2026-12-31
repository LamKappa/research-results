import BOne.GainSlope

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

/-! One-dimensional marginalization by minimizing over bounded
displacements. This is a finite-slope alternative to layer integration. -/
variable {f : ℝ → ℝ} {c p u B l t : ℝ}

def value (f : ℝ → ℝ) (p : ℝ) := f p⁻¹ - f 0
def cost (f : ℝ → ℝ) (p c t l : ℝ) := c^2 * value f (p+l) + t*l

def Chosen (f : ℝ → ℝ) (p c B t l : ℝ) :=
  l ∈ Icc 0 B ∧ ∀ z ∈ Icc (0:ℝ) B, cost f p c t l ≤ cost f p c t z

variable (L : Leg f)
include L

theorem Leg.cont : ContinuousOn f (Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K:=1) ?_).continuousOn
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (L.mono hx hy h))]
    simpa only [neg_sub] using L.move _ _ hx h
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (L.mono hy hx h))]
  exact L.move _ _ hy h

theorem Leg.cost_min (hp : 0 < p) (c : ℝ) (hB : 0 ≤ B) (t : ℝ) :
    ∃ l, Chosen f p c B t l := by
  have hc : ContinuousOn (fun v => (p+v)⁻¹) (Icc 0 B) :=
    (continuousOn_const.add continuousOn_id).inv₀
      (fun _ h => (add_pos_of_pos_of_nonneg hp h.1).ne')
  have hd : ContinuousOn (fun v => f (p+v)⁻¹) (Icc 0 B) :=
    L.cont.comp hc (fun _ h => (inv_pos.mpr (add_pos_of_pos_of_nonneg hp h.1)).le)
  have he : ContinuousOn (cost f p c t) (Icc 0 B) := by
    unfold cost value
    exact (continuousOn_const.mul (hd.sub continuousOn_const)).add
      (continuousOn_const.mul continuousOn_id)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_rfl,hB⟩ he
  exact ⟨x,hx,fun _ hz => hm hz⟩

theorem Leg.val_bounds (hp : 0 < p) :
    0 ≤ value f p ∧ value f p ≤ p⁻¹ ∧ value f p * p ≤ slopeR f p⁻¹ := by
  have hq := inv_pos.mpr hp
  have h0 : (0:ℝ) ∈ Ici (0:ℝ) := by simp
  refine ⟨sub_nonneg.mpr (L.mono h0 hq.le hq.le),?_,?_⟩
  · exact (L.move 0 _ le_rfl hq.le).trans_eq (sub_zero _)
  simpa only [sec,sub_zero,zero_add,div_inv_eq_mul,value] using L.after le_rfl hq

theorem Leg.inverse_bound (hp : 0 < p) (hu : p < u) :
    slopeR f u⁻¹ * ((p:ℝ)⁻¹-u⁻¹) ≤ value f p - value f u := by
  have h := inv_strictAnti₀ hp hu
  have hs := (le_div_iff₀ (sub_pos.mpr h)).mp (L.below (inv_pos.mpr (hp.trans hu)).le
      (sub_pos.mpr h))
  rw [show u⁻¹+(p⁻¹-u⁻¹)=p⁻¹ by ring] at hs
  unfold value
  linarith only [hs]

theorem Leg.at_least (hp : 0 < p) (h : Chosen f p c B t l) (ht : 0 < t)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) B)
    (q : t*(p+z)^2 ≤ c^2*slopeR f (p+z)⁻¹) : z ≤ l := by
  by_contra! bad
  have h0 := add_pos_of_pos_of_nonneg hp h.1.1
  have h1 := add_pos_of_pos_of_nonneg hp hz.1
  have h2 : p+l < p+z := by linarith
  have lo := L.inverse_bound h0 h2
  have hh := mul_le_mul_of_nonneg_left lo (sq_nonneg c)
  have up := mul_le_mul_of_nonneg_right q (sub_nonneg.mpr (inv_strictAnti₀ h0 h2).le)
  have he : t*(p+z)^2*((p+l)⁻¹-(p+z)⁻¹) = t*(z-l)+t*(z-l)^2/(p+l) := by
    field_simp
    ring
  rw [he] at up
  have hc := h.2 z hz
  unfold cost at hc
  have ht' : 0 < t*(z-l)^2/(p+l) := by have := sub_pos.mpr bad;positivity
  linarith only [ht',hc,up,hh]

end BOne.Gain
