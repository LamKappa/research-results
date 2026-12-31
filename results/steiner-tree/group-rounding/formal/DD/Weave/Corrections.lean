import DD.Weave.Signed
namespace DD.Weave
open Tile Tile.Kind KSum Budget Price Early Twig
noncomputable section

def diffOne (b : Geo) (d f : ℝ) :=
  (d+f)*b.g+f*b.v-d*b.z+d*(b.r/2+3*b.q/4)-f*(b.v/2+3*b.g/4)

def diffTwo (a : Job) (b : Geo) (d f h : ℝ) :=
  (d+h+(if a.i = Z then δ₃-f else 0))*b.g+
    f*b.u/2+h*b.v/2-d*b.z+d*(b.r/2+3*b.q/4)

theorem debit {d : ℝ} (v : ℝ) (lo : 0 ≤ d) (hi : d ≤ δ₃) :
    d*v ≤ δ₃*max 0 v :=
  (mul_le_mul_of_nonneg_left (le_max_right ..) lo).trans
    (mul_le_mul_of_nonneg_right hi (le_max_left ..))

theorem take_one (a : Job) {b : Geo} (m : b.Legal) {d f : ℝ}
    (d0 : 0 ≤ d) (d1 : d ≤ δ₃) (l : a.j = Z → d ≤ f) (h : a.j ≠ Z → f = 0) :
    δ*b.H-δ₃*max 0 (a.power b) ≤ diffOne b d f + (δ-d)*b.H := by
  have e := debit (a.power b) d0 d1
  unfold diffOne
  have n : 0 ≤ b.v/2+b.g/4 := by linarith only [m.v0,m.g0]
  by_cases c : a.j = Z
  · have p := mul_le_mul_of_nonneg_right (l c) n
    rw [Job.power,ite_eq_left (beq_iff_eq.mpr c)] at e ⊢
    unfold Geo.H Geo.W Geo.r Geo.g
    unfold Geo.g at e p
    linarith only [e,p]
  · rw [h c]
    rw [Job.power,ite_eq_right (mt beq_iff_eq.mp c)] at e ⊢
    unfold Geo.H Geo.W Geo.r Geo.g
    unfold Geo.g at e
    linarith only [e]

theorem fee_near {u g d f : ℝ} (d1 : d ≤ f) (f1 : f ≤ δ₃) :
    δ₃*min g (u/2) + d*max 0 (u/2-g) ≤ (δ₃-f)*g + f*u/2 := by
  rcases le_total (u/2) g with l|l
  · rw [min_eq_right l,max_eq_left (sub_nonpos.mpr l)]
    linarith only [mul_nonneg (sub_nonneg.mpr f1) (sub_nonneg.mpr l)]
  · rw [min_eq_left l,max_eq_right (sub_nonneg.mpr l)]
    linarith only [mul_le_mul_of_nonneg_right d1 (sub_nonneg.mpr l)]

theorem take_two (a : Job) {b : Geo} (m : b.Legal) {d f h : ℝ}
    (d0 : 0 ≤ d) (d1 : d ≤ δ₃) (l : a.i = Z → d ≤ f ∧ f ≤ δ₃)
    (i0 : a.i ≠ Z → f = 0) (r : a.j = Z → d ≤ h) (j0 : a.j ≠ Z → h = 0) :
    (if a.i == Z then δ₃*min b.g (b.u/2) else 0) -
      δ₃*max 0 (a.lowCharge b) ≤ diffTwo a b d f h := by
  have re : d*(if a.j == Z then b.v/2+b.g else 0) ≤ h*(b.v/2+b.g) := by
    by_cases e : a.j = Z
    · rw [ite_eq_left (beq_iff_eq.mpr e)]
      exact mul_le_mul_of_nonneg_right (r e) (by linarith [m.v0,m.g0])
    · simp [j0 e,e]
  have e := debit (a.lowCharge b) d0 d1
  rw [Job.lowCharge] at e
  rw [diffTwo,Job.lowCharge]
  by_cases k : a.i = Z
  · have p := fee_near (u:=b.u) (g:=b.g) (l k).1 (l k).2
    simp only [k,BEq.rfl,ite_true] at e ⊢
    linarith only [e,p,re]
  · simp only [ite_eq_right k,ite_eq_right (mt beq_iff_eq.mp k),i0 k] at e ⊢
    linarith only [e,re]
end
end DD.Weave
