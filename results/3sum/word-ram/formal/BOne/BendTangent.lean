import BOne.BendCorrection

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! The unpenalized slope is linear in the tilt. No positivity
of the numerator is used. -/
variable {d p q k t T U a b x y ε : ℝ} {r m s : ℝ}


theorem first_formula (hp : 0 < p) (hT : Span T) (hU : U ∈ Icc (0:ℝ) T) (d q k : ℝ) :
    both first (d,p,q,k) T U = q*sumSq d p q T U - k*p*weight d p q T U := by
  have hi := (int_Z hp hT d q).const_mul (k*p)
  have hj := (int_moment hp hT d q).const_mul q
  have h : slice first (d,p,q,k) = fun t =>
      q*(Z d p q t*t^2)-k*p*Z d p q t := by
    funext t
    simp only [slice,first,drift]
    ring
  rw [combo_def,h,combo_sub hj hi hU,combo_mul,combo_mul]
  rfl

theorem Window.tangent (w : Window p q T U) (d : ℝ) :
    both first (d,p,q,q*mean d p q T U/p) T U=0 := by
  rw [first_formula w.hp w.Tspan ⟨w.lo,w.hi⟩,div_mul_cancel₀ _ w.hp.ne',mul_assoc,mean,
    div_mul_cancel₀ _ (w.weight d).ne',sub_self]

theorem Window.tangent_test (w : Window p q T U) (d : ℝ) :
    ∃ k, both first (d,p,q,k) T U=0 ∧ 0 < both second (d,p,q,k) T U :=
  ⟨_,w.tangent d,w.positive d⟩

end BOne.Bend
