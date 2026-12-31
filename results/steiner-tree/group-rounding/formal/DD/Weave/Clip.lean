import DD.Late.Arm
/-! The unshortened and shortened clearance at a direct-leaf descent.
The same formula governs the two-level correction. -/
namespace DD.Weave
open KSum Twig Early
noncomputable section

def reachCost (x w y : ℝ) := min x (max 0 (max x y - w))
def ordinary (x w : ℝ) := max 0 (x-w)
def savings (x w y : ℝ) := reachCost x w y - ordinary x w
variable {x u v w y d : ℝ}

theorem exact_reach (nx : 0 ≤ x) (_nw : 0 ≤ w) (y : ℝ) :
    max 0 (x-DD.reduced w y x) = reachCost x w y := by
  unfold reachCost DD.reduced
  rcases le_total y x with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),min_eq_right _nw,sub_zero,max_eq_left h,
      min_eq_right (max_le nx (sub_le_self _ _nw))]
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_right h]
    rcases le_total w (y-x) with e|e
    · rw [min_eq_left e,sub_self,sub_zero,max_eq_right nx,
       min_eq_left (le_max_of_le_right (by linarith))]
    · rw [min_eq_right e,show x-(w-(y-x)) = y-w by ring,
        min_eq_right (max_le nx (by linarith))]

theorem cherry_stop (nx : 0 ≤ x) (nw : 0 ≤ w) (y : ℝ) :
    reachCost x w y = max (ordinary x w) (min x (max 0 (y-w))) := by
  rw [reachCost,←max_sub_sub_right,show max 0 (max (x-w) (y-w)) =
    max (max 0 (x-w)) (max 0 (y-w)) by simp [max_assoc,max_left_comm,max_comm],
    min_max_distrib_left,min_eq_right (max_le nx (sub_le_self x nw))]
  rfl

theorem cost_increasing (w y : ℝ) : Monotone (fun t => reachCost t w y) :=
  fun _ _ h => min_le_min h (max_le_max le_rfl
    (sub_le_sub_right (max_le_max h le_rfl) _))

theorem cost_backup (x w : ℝ) : Monotone (reachCost x w) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl
    (sub_le_sub_right (max_le_max le_rfl h) _))

theorem cost_loss (w x : ℝ) (p : 0 ≤ d) (h : y ≤ v+d) :
    reachCost x w y ≤ reachCost x w v + d := by
  rw [reachCost,reachCost,←min_add_add_right,←max_add_add_right]
  exact min_le_min (by linarith) (max_le_max (by linarith) (by
    have k := max_le_max (le_add_of_nonneg_right p : x ≤ x+d) h
    rw [max_add_add_right] at k;linarith))

theorem extra_nn (nx : 0 ≤ x) (nw : 0 ≤ w) (y : ℝ) : 0 ≤ savings x w y := by
  rw [savings,cherry_stop nx nw]
  exact sub_nonneg.mpr (le_max_left ..)

/-- The difference is increasing up to w and decreasing from w onward. -/
theorem end_gain (l : u ≤ x) (r : x ≤ v) (w y : ℝ) :
    min (savings u w y) (savings v w y) ≤ savings x w y := by
  rcases le_total x w with a|a
  · apply le_trans (min_le_left ..)
    have q := cost_increasing w y l
    rw [savings,savings,ordinary,ordinary,max_eq_left (sub_nonpos.mpr a),
       max_eq_left (sub_nonpos.mpr (l.trans a))]
    exact sub_le_sub_right q _
  · apply le_trans (min_le_right ..)
    have q : reachCost v w y ≤ reachCost x w y + (v-x) := by
      have z : 0 ≤ v-x := sub_nonneg.mpr r
      have p : max v y ≤ max x y + (v-x) := by
        rw [←max_add_add_right]
        exact max_le_max (by linarith) (by linarith)
      rw [reachCost,reachCost,←min_add_add_right,←max_add_add_right]
      exact min_le_min (by linarith) (max_le_max (by linarith) (by linarith))
    rw [savings,savings,ordinary,ordinary,max_eq_right (sub_nonneg.mpr a),
      max_eq_right (sub_nonneg.mpr (a.trans r))]
    linarith

theorem far_stem (p : 0 ≤ x) (ny : y ≤ w) (nw : 0 ≤ w) :
    reachCost x w y = ordinary x w ∧ savings x w y = 0 := by
  rw [savings,cherry_stop p nw,max_eq_left (sub_nonpos.mpr ny),min_eq_right p,
    max_eq_left (show 0 ≤ ordinary x w from le_max_left ..),sub_self]
  exact ⟨rfl,rfl⟩

variable {V : Type} {t : BTree V}
theorem floor_pair (c : Late.cherry t) (w : ℝ) : floorLeaf t w = t.near := by
  obtain ⟨a,b,d,x,y,rfl⟩ := Late.cherry_eq c
  simp [floorLeaf,BTree.near]

end
end DD.Weave
