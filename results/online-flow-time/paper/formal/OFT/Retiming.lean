module

public import OFT.Transfer

/-! Changing the unit of time on an entire announced instance. The
input is scaled before sampling. Any competing policy on the new plan
can be run on the old clock, including policies that idle or share time. -/
@[expose] public section

noncomputable section
namespace OFT
open MeasureTheory Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {r p : ι → ℝ} {A B : Run ι} {k : ℝ}

def stretch (k : ℝ) (v : ι → ℝ) := fun i => k * v i
def Run.dilate (A : Run ι) (k : ℝ) : Run ι :=
  ⟨fun i t => k * A.y i (t/k),fun i => k * A.C i⟩

theorem Run.dilate_flow (A : Run ι) (r : ι → ℝ) (k : ℝ) :
    (A.dilate k).flow (stretch k r) = k*A.flow r := by
  simp only [flow,dilate,stretch,mul_sum,mul_sub]

theorem Feasible.dilate (a : Feasible r p A) (hk : 0 < k) :
    Feasible (stretch k r) (stretch k p) (A.dilate k) := by
  refine ⟨fun i => mul_nonneg hk.le (a.release i),fun i => mul_pos hk (a.size i),?_,?_,?_,?_,?_⟩
  · intro i t h
    simp only [Run.dilate,a.start i _ ((div_le_iff₀' hk).mpr h),mul_zero]
  · exact fun i _ _ h => mul_le_mul_of_nonneg_left (a.mono i (div_le_div_of_nonneg_right h hk.le)) hk.le
  · exact fun i _ => mul_le_mul_of_nonneg_left (a.upper _ _) hk.le
  · intro s t h
    simp only [Run.dilate,←mul_sub,←mul_sum]
    exact (mul_le_mul_of_nonneg_left (a.capacity (s/k) (t/k)
      (div_le_div_of_nonneg_right h hk.le)) hk.le).trans_eq (by rw [←sub_div,mul_div_cancel₀ _ hk.ne'])
  · intro i t
    simp only [Run.dilate,stretch,mul_right_inj' hk.ne',a.hits,le_div_iff₀' hk]

omit [Fintype ι] in
theorem shrink_stretch (hk : 0 < k) (p : ι → ℝ) : stretch k⁻¹ (stretch k p) = p := by
  funext i;rw [stretch,stretch,inv_mul_cancel_left₀ hk.ne']

theorem Feasible.shrink (a : Feasible (stretch k r) (stretch k p) A) (hk : 0 < k) :
    Feasible r p (A.dilate k⁻¹) := by
  have h := a.dilate (inv_pos.mpr hk)
  rwa [shrink_stretch hk,shrink_stretch hk] at h

omit [Fintype ι] in
theorem blind_dilate (hb : ∀ t, BlindUntil A B t) (hk : 0 < k) (t : ℝ) :
    BlindUntil (A.dilate k) (B.dilate k) t := by
  intro u _ h i
  have hh : SameFeedback A B (u/k) := by
    intro j hj
    have he := h j (hj.imp (fun e => (lt_div_iff₀' hk).mp e) (fun e => (lt_div_iff₀' hk).mp e))
    exact mul_left_cancel₀ hk.ne' he
  exact congrArg (k * ·) (hb _ _ le_rfl hh i)

namespace Menu
variable {M : Menu ι} {C : ℝ}

def dilate (M : Menu ι) (k : ℝ) : Menu ι := ⟨stretch k M.r,fun i => scale k (M.g i)⟩

omit [Fintype ι] in
theorem Has.dilate (h : M.Has p) (k : ℝ) : (M.dilate k).Has (stretch k p) :=
  fun i => scale_entry (h i)

universe u
theorem Hard.slots (h : M.Hard.{u} false C) (hc : 0 ≤ C) (hk : 0 < k)
    (hv : (M.dilate k).Valid true) : (M.dilate k).Hard.{u} true C := by
  intro Ω space ν prob D ha hb hi
  let f (p : ι → ℝ) (w) := (D (stretch k p) w).dilate k⁻¹
  have hf (p) (hp : M.Has p) : ∀ᵐ w ∂ν, Feasible M.r p (f p w) :=
    (ha _ (hp.dilate k)).mono fun _ e => Feasible.shrink e hk
  have hb' (p q) (hp : M.Has p) (hq : M.Has q) :
      ∀ᵐ w ∂ν, ∀ t, BlindUntil (f p w) (f q w) t :=
    (hb _ _ (hp.dilate k) (hq.dilate k)).mono fun _ e => blind_dilate e (inv_pos.mpr hk)
  have he (p : ι → ℝ) (w) :
      (f p w).flow M.r = k⁻¹ * (D (stretch k p) w).flow (M.dilate k).r := by
    have e := (D (stretch k p) w).dilate_flow (stretch k M.r) k⁻¹
    rw [shrink_stretch hk] at e;exact e
  have hi' (p) (hp : M.Has p) : Integrable (fun w => (f p w).flow M.r) ν := by
    simp only [he];exact (hi _ (hp.dilate k)).const_mul _
  obtain ⟨p,hp,B,hB,hgap⟩ := h ν f hf hb' hi'
  have ht := hp.dilate k
  let J := realize hv ht
  have hg : J.toInstance.Grid := (realize_listed hv ht).grid rfl
  have hl := (close_exec J.known).legal (slot:=true)
    (fun _ => J.toInstance.known_grid hg.rp)
  have hc' : Legal true (M.dilate k).r (stretch k p) (srpt J.toInstance) := by
    have hx : Legal true J.r J.p (srpt J.toInstance) := by
      simpa only [Instance.known_r,Instance.known_p,srpt] using hl
    rw [show J.p = stretch k p from realize_p hv ht] at hx
    exact hx
  have hB' : Feasible J.r J.p (B.dilate k) := by
    rw [show J.p = stretch k p from realize_p hv ht]
    exact hB.1.dilate hk
  refine ⟨_,ht,_,hc',?_⟩
  have hh : (srpt J.toInstance).flow (M.dilate k).r ≤ k*B.flow M.r :=
    (srpt_optimal J.toInstance hB').trans_eq (B.dilate_flow _ _)
  simp only [he,integral_const_mul] at hgap
  rw [←div_eq_inv_mul,lt_div_iff₀ hk] at hgap
  exact (mul_le_mul_of_nonneg_left hh hc).trans_lt (by linarith)

end Menu
end OFT
