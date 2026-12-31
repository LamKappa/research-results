import BOne.MedianDisk
import Word3.PlacementTheorem

/-! All cases with a missing arm, including coincident sites. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8200
namespace BOne.Median
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3
open scoped Classical

variable {X : Type} [MetricSpace X] {a b c D : ℝ}

theorem two_tips (h : CATZero X) (x y z : X) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hD : 0 < D) (hab : b ≤ D) (hac : c ≤ D)
    (edge_ok : ∀ s t, b*s+c*t ≤ D*edge b c a s t)
    (hxy : dist x y ≤ 1) (hxz : dist x z ≤ 1) (hyz : dist y z ≤ 1)
    (hm : ∀ w, b*dist x y + c*dist x z ≤ a*dist w x + b*dist w y + c*dist w z) :
    b*dist x y + c*dist x z ≤ D := by
  rcases (dist_nonneg (x:=x) (y:=y)).eq_or_lt with h0|hs
  · rw [←h0,mul_zero,zero_add]
    exact (mul_le_of_le_one_right hc.le hxz).trans hac
  rcases (dist_nonneg (x:=x) (y:=z)).eq_or_lt with h0|ht
  · rw [←h0,mul_zero,add_zero]
    exact (mul_le_of_le_one_right hb.le hxy).trans hab
  have he := edge_bound hb hc hs ht dist_nonneg (vertex h ha.le hb hc x y z hs ht hm)
  exact (edge_ok _ _).trans (mul_le_of_le_one_right hD.le (he.trans hyz))

theorem distances {F : Type} [Field F] (A : Prices.Atlas F X) (v : Fin 3 → X)
    (hv : A.price v 2 ≤ 1) : ∀ i j, dist (v i) (v j) ≤ 1 := by
  intro i j
  rw [←Diagonal.diagonal A v] at hv
  rw [←Diagonal.pair A]
  exact (Diagonal.mono_cost A (by simp [Finset.insert_subset_iff])).trans hv

theorem interior (h : CATZero X) (v : Fin 3 → X) (hv : ∀ i j, dist (v i) (v j) ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hac : a^2 < 2*b^2) (o : X)
    (hm : ∀ w, load a b v o ≤ load a b v w)
    (hbad : Acute.diameter a b < load a b v o) :
    0 < dist o (v 0) ∧ 0 < dist o (v 1) ∧ 0 < dist o (v 2) := by
  obtain ⟨la,lb⟩ := side_bounds ha hb hac
  have hd := diameter_pos hb hac
  unfold load at hm hbad
  rcases (dist_nonneg (x:=o) (y:=v 0)).eq_or_lt with he|h0
  · have hh := dist_eq_zero.mp he.symm
    subst o
    simp only [dist_self,mul_zero,zero_add] at hm hbad
    exact False.elim (hbad.not_ge
      (two_tips h _ _ _ ha hb hb hd lb lb (short_short hb hac)
        (hv 0 1) (hv 0 2) (hv 1 2) hm))
  rcases (dist_nonneg (x:=o) (y:=v 1)).eq_or_lt with he|h1
  · have hh := dist_eq_zero.mp he.symm
    subst o
    simp only [dist_self,mul_zero,add_zero] at hm hbad
    exact False.elim (hbad.not_ge
      (two_tips h _ _ _ hb ha hb hd la lb (long_short ha hb hac)
        (hv 1 0) (hv 1 2) (hv 0 2) (fun w => by linarith only [hm w])))
  rcases (dist_nonneg (x:=o) (y:=v 2)).eq_or_lt with he|h2
  · have hh := dist_eq_zero.mp he.symm
    subst o
    simp only [dist_self,mul_zero,add_zero] at hm hbad
    exact False.elim (hbad.not_ge
      (two_tips h _ _ _ hb ha hb hd la lb (long_short ha hb hac)
        (hv 2 0) (hv 2 1) (hv 0 1) (fun w => by linarith only [hm w])))
  exact ⟨h0,h1,h2⟩

end BOne.Median
