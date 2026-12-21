import Word3.Cone0
import Word3.Cone1
import Word3.Cone2
import Word3.Cone3
import Word3.Cone4
import Word3.Cone5

/-! The fan is cut first by (9,1,6), then by one additional ray in
each sector. The check includes common faces and the origin. -/
namespace Word3.Price

theorem polynomial_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ P x y z := by
  by_cases h1 : x ≤ 9*y ∧ 2*x ≤ 3*z
  · obtain ⟨hxy,hxz⟩ := h1
    by_cases a : x ≤ 6*y
    · convert region5 (x := y-x/6) (y := z-2*x/3) (z := x/6)
        (by linarith) (by linarith) (by linarith) using 2 <;> ring
    · convert region4 (x := 3*y-x/3) (y := z-2*x/3) (z := x/3-2*y)
        (by linarith) (by linarith) (by linarith) using 2 <;> ring
  by_cases h2 : 9*y ≤ x ∧ 6*y ≤ z
  · obtain ⟨hyx,hyz⟩ := h2
    by_cases a : x ≤ z + 3*y
    · convert region2 (x := x-9*y) (y := z-x+3*y) (z := y)
        (by linarith) (by linarith) hy using 2 <;> ring
    · convert region3 (x := x-z-3*y) (y := z-6*y) (z := y)
        (by linarith) (by linarith) hy using 2 <;> ring
  have zx : 3*z ≤ 2*x := by
    by_contra h
    have u : 9*y < x := lt_of_not_ge fun h' => h1 ⟨h',by linarith⟩
    exact h2 ⟨u.le,by linarith⟩
  have zy : z ≤ 6*y := by
    by_contra h
    exact h2 ⟨by linarith,by linarith⟩
  by_cases a : z ≤ 2*y
  · convert region1 (x := x-3*z/2) (y := y-z/2) (z := z/2)
      (by linarith) (by linarith) (by linarith) using 2 <;> ring
  · convert region0 (x := x-3*z/2) (y := (6*y-z)/4) (z := (z-2*y)/4)
      (by linarith) (by linarith) (by linarith) using 2 <;> ring

end Word3.Price
