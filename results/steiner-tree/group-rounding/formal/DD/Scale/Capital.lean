import DD.Scale.Track
/-! Two clipped intervals at the ends of a path. A whole old edge
belongs to at least one. No metric infinitesimals or general-position
assumptions are required. -/
namespace DD.Scale
open KSum Physical Finset
noncomputable section

def front (a p l : ℝ) := min l (max 0 (a/2-p))

theorem front0 {l : ℝ} (p : 0 ≤ l) (a x : ℝ) : 0 ≤ front a x l := le_min p (le_max_left ..)
theorem front_upper {a : ℝ} (z : 0 ≤ a) (l : ℝ) : front a 0 l ≤ a/2 := by
  rw [front,sub_zero,max_eq_right (by linarith : 0 ≤ a/2)];exact min_le_right ..
theorem front_mono {l w : ℝ} (n : 0 ≤ w) (a p : ℝ) :
    front a p l ≤ front a p (l+w) := min_le_min (le_add_of_nonneg_right n) le_rfl

theorem back_mono {l w : ℝ} (n : 0 ≤ w) (a q : ℝ) :
    front a (w+q) l ≤ front a q (l+w) :=
  min_le_min (le_add_of_nonneg_right n) (max_le_max le_rfl
    (sub_le_sub_left (le_add_of_nonneg_left n) _))

theorem front_all {p l w a : ℝ} (z : p+l+w ≤ a/2) :
    w + front a p l ≤ front a p (l+w) := by
  have u : l+w ≤ max 0 (a/2-p) := le_max_of_le_right (by linarith)
  rw [front,front,min_eq_left u,add_comm w]
  exact add_le_add (min_le_left ..) le_rfl

theorem back_all {l w q a : ℝ} (z : w+q ≤ a/2) :
    w + front a (w+q) l ≤ front a q (l+w) := by
  rw [front,front,max_eq_right (by linarith : 0 ≤ a/2-(w+q)),←min_add_add_left]
  exact min_le_min (le_of_eq (add_comm ..)) (le_max_of_le_right (by linarith))

theorem patch {a w p l q y : ℝ} (wn : 0 ≤ w)
    (hh : y ≤ front a p l + front a (w+q) l)
    (m : p+l+w ≤ a/2 ∨ w+q ≤ a/2) :
    w+y ≤ front a p (l+w)+front a q (l+w) := by
  rcases m with h|h
  · linarith only [hh,front_all h,back_mono (l:=l) wn a q]
  · linarith only [hh,back_all (l:=l) h,front_mono (l:=l) wn a p]
end
end DD.Scale
