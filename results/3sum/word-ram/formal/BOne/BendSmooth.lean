import BOne.BendLine

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! Continuity away from the singular endpoint. -/
variable {d p q k t T U a b x y ε : ℝ}

abbrev Quad := ℝ × ℝ × ℝ × ℝ
abbrev Fn := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
def slice (F : Fn) (v : Quad) := F v.1 v.2.1 v.2.2.1 v.2.2.2
def segment (d p q k u : ℝ) : Quad := (d,p-k*u,q+u,k)
theorem pos_den (d p q t : ℝ) : 0 < 1+trim d*rad p q t :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (in_trim d).1 (rad_nn ..))

theorem Z_meas (d p q : ℝ) : Measurable (Z d p q) := by
  unfold Z
  simp only [kernel_H]
  unfold rad
  fun_prop

theorem M_meas (d p q : ℝ) : Measurable (M d p q) := by
  unfold M Gauss.slope rad
  fun_prop

theorem Z_cont {S : Type*} [TopologicalSpace S] {w p q r : S → ℝ} {s : S}
    (hw : ContinuousAt w s) (hp : ContinuousAt p s) (hq : ContinuousAt q s)
    (hr : ContinuousAt r s) (hs : 0 < r s) :
    ContinuousAt (fun x => Z (w x) (p x) (q x) (r x)) s := by
  have hc : ContinuousAt (fun x => rad (p x) (q x) (r x)) s := by
    unfold rad;fun_prop (disch:=positivity)
  have ht : ContinuousAt (fun x => trim (w x)) s := by unfold trim;fun_prop
  have hH : ContinuousAt (fun x => H (w x) (p x) (q x) (r x)) s :=
    (density_cont (pos_den (w s) (p s) (q s) (r s))).comp
      (f:=fun x => (trim (w x),rad (p x) (q x) (r x))) (x:=s) (ht.prodMk hc)
  exact hH.div (hr.pow 2) (pow_ne_zero _ hs.ne')

theorem M_cont {S : Type*} [TopologicalSpace S] {w p q r : S → ℝ} {s : S}
    (hw : ContinuousAt w s) (hp : ContinuousAt p s) (hq : ContinuousAt q s)
    (hr : ContinuousAt r s) (hs : 0 < r s) :
    ContinuousAt (fun x => M (w x) (p x) (q x) (r x)) s := by
  have hc : ContinuousAt (fun x => rad (p x) (q x) (r x)) s := by
    unfold rad;fun_prop (disch:=positivity)
  have ht : ContinuousAt (fun x => trim (w x)) s := by unfold trim;fun_prop
  exact ((continuousAt_const.add (continuousAt_const.mul ht)).mul hc).div
    (continuousAt_const.add (ht.mul hc)) (pos_den (w s) (p s) (q s) (r s)).ne'

theorem first_cont {S : Type*} [TopologicalSpace S] {w p q k r : S → ℝ} {s : S}
    (hw : ContinuousAt w s) (hp : ContinuousAt p s) (hq : ContinuousAt q s)
    (hk : ContinuousAt k s) (hr : ContinuousAt r s) (hs : 0 < r s) :
    ContinuousAt (fun x => first (w x) (p x) (q x) (k x) (r x)) s :=
  (Z_cont hw hp hq hr hs).mul ((hq.mul (hr.pow 2)).sub (hk.mul hp))

theorem second_cont {S : Type*} [TopologicalSpace S] {w p q k r : S → ℝ} {s : S}
    (hw : ContinuousAt w s) (hp : ContinuousAt p s) (hq : ContinuousAt q s)
    (hk : ContinuousAt k s) (hr : ContinuousAt r s) (hs : 0 < r s) (h0 : 0 < p s) :
    ContinuousAt (fun x => second (w x) (p x) (q x) (k x) (r x)) s := by
  have h1 := Z_cont hw hp hq hr hs
  have h2 := M_cont hw hp hq hr hs
  have h3 := (hq.mul (hr.pow 2)).sub (hk.mul hp)
  have h4 : 0 < (p s)^2+(q s)^2*(r s)^2 := by positivity
  exact (h1.mul ((hr.pow 2).add (hk.pow 2))).sub ((h1.mul h2).mul
    ((h3.pow 2).div ((hp.pow 2).add ((hq.pow 2).mul (hr.pow 2))) h4.ne'))

end BOne.Bend
