import BOne.BendLink

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! Strict curvature along the level tangent, stable under
simultaneous motion of the angles and a vanishing penalty. -/

theorem curvature : Cell.Curvature := by
  intro d a b x y D A B X Y E h hd ha hb hx hy he h'
  have g : Run Cell.lane D (fun i => mid (X i) (Y i)) (fun i => off (X i) (Y i))
      (fun i => tip (A i)) (fun i => tip (B i)) E d (mid x y) (off x y) (tip a) (tip b) :=
    ⟨hd,(hx.add hy).div_const 2,(hx.sub hy).div_const 2,
      (tip_cont_closed (Ioo_subset_Icc_self h.angle)).tendsto.comp ha,
      (tip_cont_closed (tip_permitted h)).tendsto.comp hb,he,
      h'.mono (fun _ h => bisector h),bisector h⟩
  filter_upwards [g.test,h'] with n hn hv
  obtain ⟨k,hk,ha⟩ := hn
  exact unlock hv hk ha

end BOne.Bend
