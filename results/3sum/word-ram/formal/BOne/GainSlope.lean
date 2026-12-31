import BOne.GainMean

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

/-! Finite secants and the right radial slope. The limit is one-sided
and can be zero. -/
def sec (f : ℝ → ℝ) (r h : ℝ) := (f (r+h)-f r)/h
def slopeR (f : ℝ → ℝ) (r : ℝ) :=
  sInf (sec f r '' Ioi (0:ℝ))

variable {f : ℝ → ℝ} (L : Leg f) {r s h u : ℝ}
include L

theorem Leg.sec_bounds (hr : 0 ≤ r) (hh : 0 < h) :
    0 ≤ sec f r h ∧ sec f r h ≤ 1 := by
  have hq := le_add_of_nonneg_right (a:=r) hh.le
  exact ⟨div_nonneg (sub_nonneg.mpr (L.mono hr (hr.trans hq) hq)) hh.le,
    (div_le_one hh).mpr ((L.move _ _ hr hq).trans_eq (by ring))⟩

theorem Leg.next_bounds (hh : 0 < h) :
    0 ≤ k f h/h ∧ k f h/h ≤ 1+h := by
  have q := L.sec_bounds (show 0 ≤ 1+h by positivity) hh
  rw [show k f h/h = (1+h)*sec f (1+h) h by
    unfold k sec;rw [show 1+h+h = 1+2*h by ring];ring]
  exact ⟨mul_nonneg (by positivity) q.1,mul_le_of_le_one_right (by positivity) q.2⟩

theorem Leg.sec_mono (hr : 0 ≤ r) (hh : 0 < h) (hu : h ≤ u) :
    sec f r h ≤ sec f r u := by
  have hs := slope_step L.convex hr (le_add_of_nonneg_right hh.le)
    (add_le_add le_rfl hu)
  rw [sec,sec,div_le_div_iff₀ hh (hh.trans_le hu)]
  linarith only [hs]

theorem Leg.lower (hr : 0 ≤ r) : 0 ∈ lowerBounds (sec f r '' Ioi (0:ℝ)) := by
  rintro _ ⟨h,hh,rfl⟩
  exact (L.sec_bounds hr hh).1

theorem Leg.below (hr : 0 ≤ r) (hh : 0 < h) : slopeR f r ≤ sec f r h :=
  csInf_le ⟨0,L.lower hr⟩ ⟨h,hh,rfl⟩

theorem Leg.slope_bounds (hr : 0 ≤ r) :
    0 ≤ slopeR f r ∧ slopeR f r ≤ 1 :=
  ⟨le_csInf ⟨_,⟨1,(one_pos : (0:ℝ)<1),rfl⟩⟩ (L.lower hr),
    (L.below hr one_pos).trans (L.sec_bounds hr one_pos).2⟩

theorem Leg.limit (hr : 0 ≤ r) :
    Tendsto (sec f r) (𝓝[>] 0) (𝓝 (slopeR f r)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with h hh using ha.trans_le (L.below hr hh)
  intro b hb
  obtain ⟨_,⟨u,hu,rfl⟩,h⟩ := exists_lt_of_csInf_lt
    (show (sec f r '' Ioi (0:ℝ)).Nonempty from ⟨_,⟨1,(one_pos : (0:ℝ)<1),rfl⟩⟩) hb
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)]
    with t ht h1 using (L.sec_mono hr ht (le_of_lt h1)).trans_lt h

theorem Leg.limit_next :
    Tendsto (fun h => k f h / h) (𝓝[>] 0) (𝓝 (slopeR f 1)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [mul_zero] using ht.const_mul 2,
      by filter_upwards [self_mem_nhdsWithin] with t h using mul_pos two_pos (show 0 < t from h)⟩
  have h := L.limit zero_le_one
  have q := (ht.const_add 1).mul (((h.comp hu).const_mul 2).sub h)
  rw [show (1+0)*(2*slopeR f 1-slopeR f 1)=slopeR f 1 by ring] at q
  refine q.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hx : 0 < t := ht'
  simp only [Function.comp_apply,sec,k]
  field_simp
  ring

theorem Leg.after (hr : 0 ≤ r) (hl : r < s) :
    sec f r (s-r) ≤ slopeR f s := by
  have hp := sub_pos.mpr hl
  unfold slopeR
  refine le_csInf ⟨_,⟨1,(one_pos : (0:ℝ)<1),rfl⟩⟩ ?_
  rintro _ ⟨h,hh,rfl⟩
  have hh : 0 < h := hh
  rw [sec,sec,show r+(s-r)=s by ring,div_le_div_iff₀ hp hh]
  have hq := slope_step L.convex hr hl.le (le_add_of_nonneg_right hh.le)
  linarith only [hq]

end BOne.Gain
