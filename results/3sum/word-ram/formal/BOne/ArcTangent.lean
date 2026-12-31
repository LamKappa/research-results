import BOne.ArcChord

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Arc
open Filter Set Real Gauss

/-! The sector has a supporting line at the meeting angle of
the two arcs. Its slope depends just on the circle radius. -/
variable {d x y z a b c t R : ℝ}

theorem sector_continuous (d x y : ℝ) : Continuous (sector d x y) :=
  sector_cont continuous_const continuous_const continuous_const continuous_id'

theorem secant (d x y : ℝ) (ha : 0 < a) (hb : b < π) (h : a < b) :
    ∃ u ∈ Ioo a b, integrand d x y u * (b-a) = sector d x y b - sector d x y a := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (sector d x y) (integrand d x y) h
    (sector_continuous _ _ _).continuousOn
    (fun t ht => angle_slope _ _ _ ⟨ha.trans ht.1,ht.2.trans hb⟩)
  exact ⟨u,hu,(eq_div_iff (sub_ne_zero.mpr h.ne')).mp he⟩

theorem support (hd : d ∈ Icc (0:ℝ) 1) (hx : x=R*cos b) (hy : y=R*cos c)
    (hb : b ∈ Ioo (0:ℝ) π) (hc : c ∈ Ioo (0:ℝ) π)
    (hg : gap b c ∈ Ioo (0:ℝ) π) (ht : t ∈ Ioo (0:ℝ) π)
    (hw : 0 ≤ cos t+cos (b-c)) :
    sector d x y (gap b c) + edge d R*(t-gap b c) ≤ sector d x y t := by
  rcases lt_trichotomy (gap b c) t with h|e|h
  · obtain ⟨u,hu,he⟩ := secant d x y hg.1 ht.2 h
    linarith only [he,mul_le_mul_of_nonneg_right (right hd hx hy hg.1 ht.2 hw hu)
      (sub_nonneg.mpr h.le)]
  · rw [e,sub_self,mul_zero,add_zero]
  obtain ⟨u,hu,he⟩ := secant d x y ht.1 hg.2 h
  linarith only [he,mul_le_mul_of_nonneg_right
    (left hd hx hy hg.2 ht.1 (cross_pos hb hc).le hu) (sub_nonneg.mpr h.le)]

theorem two_support (hd : d ∈ Icc (0:ℝ) 1)
    (hx : x=R*cos a) (hy : y=R*cos b) (hz : z=R*cos c)
    (ha : a ∈ Ioo (0:ℝ) (π/2)) (hb : b ∈ Ioo (0:ℝ) π)
    (hc : c ∈ Ioo (0:ℝ) π) (e : a+b+c=π)
    (ht : t ∈ Ioo (0:ℝ) (π/2)) (hw : 0 ≤ cos t+cos (b-c)) :
    2*sector d y z a + sector d x x (gap a a) ≤
      2*sector d y z t + sector d x x (gap t t) := by
  have he : gap b c=a := by unfold gap;linarith
  have h1 := support hd hy hz hb hc
    (show gap b c ∈ Ioo (0:ℝ) π from inside hb.1 hc.1 (by linarith only [ha.1,e]))
    ⟨ht.1,by linarith only [ht.2,pi_pos]⟩ hw
  have ha' : a ∈ Ioo (0:ℝ) π := ⟨ha.1,by linarith only [ha.2,pi_pos]⟩
  have h2 := support hd hx hx ha' ha' (inside ha.1 ha.1 (by linarith only [ha.2]))
    (inside ht.1 ht.1 (by linarith only [ht.2])) (by
      rw [sub_self,cos_zero]; linarith only [neg_one_le_cos (gap t t)])
  rw [he] at h1
  unfold gap at h2 ⊢
  linarith only [h1,h2]

end BOne.Arc
