import DD.Tile.Dial
namespace DD.Tile

/-! The hinge representation is exactly the interpolation declared in
the input: the two active raw table entries with barycentric coefficients.
This proof does not assume a positive stem or avoid knot equalities. -/
theorem interpolate (k j : ℕ) (hj : j < 6) {t r : ℝ} (t0 : 0 ≤ t)
    (lo : j*t ≤ 6*r) (hi : 6*r ≤ (j+1:ℕ)*t) :
    price k t r =
      (freePrice k j:ℝ)*(((j+1:ℕ):ℝ)*t-6*r) +
      (freePrice k (j+1):ℝ)*(6*r-j*t) := by
  have d : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num [price,ramp,marginQ] at lo hi ⊢
    rw [max_eq_left (show 6*r-t ≤ 0 by linarith),
      max_eq_left (show 6*r-2*t ≤ 0 by linarith),
      max_eq_left (show 6*r-3*t ≤ 0 by linarith),
      max_eq_left (show 6*r-4*t ≤ 0 by linarith),
      max_eq_left (show 6*r-5*t ≤ 0 by linarith)]
    ring
  · norm_num [price,ramp,marginQ] at lo hi ⊢
    rw [max_eq_right (show 0 ≤ 6*r-t by linarith),
      max_eq_left (show 6*r-2*t ≤ 0 by linarith),
      max_eq_left (show 6*r-3*t ≤ 0 by linarith),
      max_eq_left (show 6*r-4*t ≤ 0 by linarith),
      max_eq_left (show 6*r-5*t ≤ 0 by linarith)]
    ring
  · norm_num [price,ramp,marginQ] at lo hi ⊢
    rw [max_eq_right (show 0 ≤ 6*r-t by linarith),
      max_eq_right (show 0 ≤ 6*r-2*t by linarith),
      max_eq_left (show 6*r-3*t ≤ 0 by linarith),
      max_eq_left (show 6*r-4*t ≤ 0 by linarith),
      max_eq_left (show 6*r-5*t ≤ 0 by linarith)]
    ring
  · norm_num [price,ramp,marginQ] at lo hi ⊢
    rw [max_eq_right (show 0 ≤ 6*r-t by linarith),
      max_eq_right (show 0 ≤ 6*r-2*t by linarith),
      max_eq_right (show 0 ≤ 6*r-3*t by linarith),
      max_eq_left (show 6*r-4*t ≤ 0 by linarith),
      max_eq_left (show 6*r-5*t ≤ 0 by linarith)]
    ring
  · norm_num [price,ramp,marginQ] at lo hi ⊢
    rw [max_eq_right (show 0 ≤ 6*r-t by linarith),
      max_eq_right (show 0 ≤ 6*r-2*t by linarith),
      max_eq_right (show 0 ≤ 6*r-3*t by linarith),
      max_eq_right (show 0 ≤ 6*r-4*t by linarith),
      max_eq_left (show 6*r-5*t ≤ 0 by linarith)]
    ring
  · norm_num [price,ramp,marginQ] at lo hi ⊢
    rw [max_eq_right (show 0 ≤ 6*r-t by linarith),
      max_eq_right (show 0 ≤ 6*r-2*t by linarith),
      max_eq_right (show 0 ≤ 6*r-3*t by linarith),
      max_eq_right (show 0 ≤ 6*r-4*t by linarith),
      max_eq_right (show 0 ≤ 6*r-5*t by linarith)]
    ring

theorem zero_price (k : ℕ) {t : ℝ} (t0 : 0 ≤ t) :
    price k t 0 = (freePrice k 0:ℝ)*t := by
  simpa using interpolate k 0 (by decide) (r:=0) t0 (by simp)  (by simpa using t0)

theorem mesh_knot (k : ℕ) {i : ℕ} (hi : i ≤ 6) :
    meshPrice k (node (mesh 6) i) = freePrice k i := by
  have d : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [meshPrice,marginQ,rampQ,Line.test,stopLine,node,mesh,max_def] <;> ring

end DD.Tile
