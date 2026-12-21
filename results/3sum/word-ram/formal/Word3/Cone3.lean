import Word3.ConePoly

namespace Word3.Price

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 12000 in
theorem region3 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ P (x+y+9*z) (z) (y+6*z) := by
  unfold P D J A B K H T excess S den
  ring_nf
  positivity

end Word3.Price
