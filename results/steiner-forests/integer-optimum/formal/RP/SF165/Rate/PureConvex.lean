import RP.SF165.Rate.Strip

namespace R65.Rate
variable {m : W3} {s f q : Three ℚ}

theorem Strip.core_avg (hs : Strip f q) (hm : m.Good) (s : Three ℚ) (P : Plan) :
    m.avg (fun i => core (s i) (f i) (q i) P) = core (m.avg s) (m.avg f) (m.avg q) P := by
  simp only [core,W3.avg_add,W3.avg_sub,W3.avg_mul',W3.avg_div,W3.avg_const hm,hs.hinge hm]

theorem cap_avg (hm : m.Good) (q : Three ℚ) (last : Bool) (P : Plan) :
    ordinaryCapDue (m.avg q) last P ≤ m.avg (fun i => ordinaryCapDue (q i) last P) := by
  have a : P.half+P.L+m.avg q*(P.z/2-P.rho) =
      m.avg (fun i => P.half+P.L+q i*(P.z/2-P.rho)) := by
    simp only [W3.avg_add,W3.avg_mul',W3.avg_const hm]
  cases last
  · exact a.le
  exact W3.max_le hm a.le (m.avg_const hm _).ge

theorem Strip.regular_avg (hs : Strip f q) (hm : m.Good) (h : ℚ) (last sc : Bool) (P : Plan) :
    regularDue h (m.avg f) (m.avg q) last sc P ≤
      m.avg (fun i => regularDue h (f i) (q i) last sc P) := by
  let b := fun u v => (u-min v u)*B1 h sc P + min v u*B2 sc P + P.lam*Rate.back u v
  let e := fun u v => (u-min v u)*E1 h sc P + min v u*E2 sc P
  have hb : b (m.avg f) (m.avg q) = m.avg (fun i => b (f i) (q i)) := by
    simp only [b,W3.avg_add,W3.avg_mul',W3.avg_mul,W3.avg_sub,hs.first hm,hs.back hm]
  have he : e (m.avg f) (m.avg q) = m.avg (fun i => e (f i) (q i)) := by
    simp only [e,W3.avg_add,W3.avg_mul',W3.avg_sub,hs.first hm]
  have hj : m.avg f*(P.half+P.J) = m.avg (fun i => f i*(P.half+P.J)) :=
    (m.avg_mul' _ _).symm
  have hx := W3.max_le hm hb.le he.le
  unfold regularDue
  simp only [W3.avg_sub,W3.avg_mul',W3.avg_const hm,hs.spare hm]
  refine sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl
  cases last
  · exact hx
  exact W3.max_le hm hx hj.le

theorem Strip.pure_avg (hs : Strip f q) (hm : m.Good) (k : Kind) (h : ℚ)
    (s : Three ℚ) (last sc : Bool) (P : Plan) :
    pureCost k (m.avg s) (m.avg f) h (m.avg q) last sc P ≤
      m.avg (fun i => pureCost k (s i) (f i) h (q i) last sc P) := by
  unfold pureCost
  rw [W3.avg_add,hs.core_avg hm]
  refine add_le_add le_rfl (W3.max_le hm ?_ ?_)
  · exact (m.avg_mul' f P.half).ge
  rw [W3.avg_add,W3.avg_mul']
  refine add_le_add le_rfl ?_
  by_cases he : (k == .capOrd) = true
  · simp only [he,ite_true]
    exact cap_avg hm _ _ _
  simp only [he,Bool.false_eq_true,ite_false]
  exact hs.regular_avg hm _ _ _ _

theorem pure_drop_last (k : Kind) (s f h q : ℚ) (last sc : Bool) (P : Plan) :
    pureCost k s f h q false sc P ≤ pureCost k s f h q last sc P := by
  cases last
  · exact le_rfl
  unfold pureCost
  apply add_le_add le_rfl
  apply max_le_max le_rfl
  apply add_le_add le_rfl
  split
  · exact le_max_left _ _
  exact sub_le_sub (sub_le_sub (le_max_left _ _) le_rfl) le_rfl

end R65.Rate
