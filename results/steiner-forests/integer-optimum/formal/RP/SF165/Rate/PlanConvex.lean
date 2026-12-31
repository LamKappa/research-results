import RP.SF165.Rate.PureConvex
import RP.SF165.Rate.Shape

/-! Jensen inequalities in the opposing plan, including negative b. This is
a different argument from price interpolation: the nonnegative coefficients
of B and E have now been fixed, and the lambda term is affine. -/
namespace R65.Rate
open Cfg
variable {m : W3} {P : Three Plan}
section
attribute [local simp] Plan.avg Plan.half Plan.rest target W3.avg_add W3.avg_sub
  W3.avg_mul W3.avg_mul' W3.avg_div W3.avg_neg

theorem ds_avg (hm : m.Good) (h : ℚ) (P : Three Plan) :
    m.avg (fun i => ds h (P i)) ≤ ds h (Plan.avg m P) := by
  unfold ds
  apply W3.min_ge hm <;> simp

theorem psi_avg (hm : m.Good) (h : ℚ) (P : Three Plan) :
    m.avg (fun i => psi h (P i)) ≤ psi h (Plan.avg m P) := by
  unfold psi
  apply W3.min_ge hm <;> simp

theorem A1_avg (hm : m.Good) (h : ℚ) (sc : Bool) (P : Three Plan) :
    A1 h sc (Plan.avg m P) ≤ m.avg (fun i => A1 h sc (P i)) := by
  cases sc
  · simp only [A1,Bool.false_eq_true,ite_false]
    refine W3.max_le hm (W3.max_le hm (W3.max_le hm ?_ ?_) (W3.max_le hm ?_ ?_))
      (W3.max_le hm ?_ ?_) <;> simp [W3.avg_const hm]
  simp only [A1,ite_true]
  refine W3.max_le hm (W3.max_le hm ?_ ?_) (W3.max_le hm ?_ ?_) <;> simp [W3.avg_const hm]

theorem A2_avg (hm : m.Good) (sc : Bool) (P : Three Plan) :
    A2 sc (Plan.avg m P) ≤ m.avg (fun i => A2 sc (P i)) := by
  cases sc
  · simp only [A2,Bool.false_eq_true,ite_false]
    refine W3.max_le hm (W3.max_le hm ?_ ?_) ?_ <;> simp [W3.avg_const hm]
  simp only [A2,ite_true]
  apply W3.max_le hm <;> simp [W3.avg_const hm]

theorem B1_avg (hm : m.Good) (h : ℚ) (sc : Bool) (P : Three Plan) :
    B1 h sc (Plan.avg m P) ≤ m.avg (fun i => B1 h sc (P i)) := by
  unfold B1
  refine W3.max_le hm (A1_avg hm h sc P) ?_
  rw [W3.avg_add,W3.avg_sub]
  refine add_le_add (sub_le_sub ?_ (ds_avg hm h P)) le_rfl
  simp [W3.avg_const hm]

theorem B2_avg (hm : m.Good) (sc : Bool) (P : Three Plan) :
    B2 sc (Plan.avg m P) ≤ m.avg (fun i => B2 sc (P i)) := by
  unfold B2
  refine W3.max_le hm (A2_avg hm sc P) ?_
  simp [W3.avg_const hm]

theorem E1_avg (hm : m.Good) (h : ℚ) (sc : Bool) (P : Three Plan) :
    E1 h sc (Plan.avg m P) ≤ m.avg (fun i => E1 h sc (P i)) := by
  cases sc
  · simp only [E1,Bool.false_eq_true,ite_false]
    refine W3.max_le hm (A1_avg hm h false P) ?_
    simp [W3.avg_const hm]
  exact A1_avg hm h true P

theorem E2_avg (hm : m.Good) (sc : Bool) (P : Three Plan) :
    E2 sc (Plan.avg m P) ≤ m.avg (fun i => E2 sc (P i)) := by
  cases sc
  · simp only [E2,Bool.false_eq_true,ite_false]
    refine W3.max_le hm (A2_avg hm false P) ?_
    simp [W3.avg_const hm]
  exact A2_avg hm true P

theorem ordCap_plan (hm : m.Good) (q : ℚ) (last : Bool) (P : Three Plan) :
    ordinaryCapDue q last (Plan.avg m P) ≤ m.avg (fun i => ordinaryCapDue q last (P i)) := by
  cases last
  · simp [ordinaryCapDue,W3.avg_const hm]
  simp only [ordinaryCapDue,ite_true]
  apply W3.max_le hm <;> simp [W3.avg_const hm]

theorem regular_plan (hm : m.Good) {f q : ℚ} (hf : 0 ≤ f) (hq : 0 ≤ q)
    (h : ℚ) (last sc : Bool) (P : Three Plan) :
    regularDue h f q last sc (Plan.avg m P) ≤
      m.avg (fun i => regularDue h f q last sc (P i)) := by
  have hm₀ := le_min hq hf
  have hm₁ := sub_nonneg.mpr (min_le_right q f)
  let b (p : Plan) := (f-min q f)*B1 h sc p + min q f*B2 sc p + p.lam*back f q
  let e (p : Plan) := (f-min q f)*E1 h sc p + min q f*E2 sc p
  have hb : b (Plan.avg m P) ≤ m.avg (fun i => b (P i)) := by
    simp only [b,W3.avg_add,W3.avg_mul,W3.avg_mul',Plan.avg]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (B1_avg hm h sc P) hm₁)
      (mul_le_mul_of_nonneg_left (B2_avg hm sc P) hm₀)) le_rfl
  have he : e (Plan.avg m P) ≤ m.avg (fun i => e (P i)) := by
    simp only [e,W3.avg_add,W3.avg_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (E1_avg hm h sc P) hm₁)
      (mul_le_mul_of_nonneg_left (E2_avg hm sc P) hm₀)
  have hj : f*((Plan.avg m P).half+(Plan.avg m P).J) =
      m.avg (fun i => f*((P i).half+(P i).J)) := by simp [W3.avg_const hm]
  have ht := W3.max_le hm hb he
  unfold regularDue
  simp only [W3.avg_sub,W3.avg_mul]
  refine sub_le_sub (sub_le_sub ?_ le_rfl)
    (mul_le_mul_of_nonneg_left (sub_le_sub (psi_avg hm h P) le_rfl) (le_max_left _ _))
  cases last
  · exact ht
  exact W3.max_le hm ht hj.le

theorem pure_plan (hm : m.Good) {f q : ℚ} (hf : 0 ≤ f) (hq : 0 ≤ q)
    (k : Kind) (s h : ℚ) (last sc : Bool) (P : Three Plan) :
    pureCost k s f h q last sc (Plan.avg m P) ≤
      m.avg (fun i => pureCost k s f h q last sc (P i)) := by
  unfold pureCost
  rw [W3.avg_add]
  refine add_le_add ?_ (W3.max_le hm ?_ ?_)
  · simp [core]
  · simp [W3.avg_const hm]
  rw [W3.avg_add,W3.avg_mul]
  refine add_le_add le_rfl ?_
  by_cases he : (k == .capOrd) = true
  · simp only [he,ite_true]
    exact ordCap_plan hm q last P
  simp only [he,Bool.false_eq_true,ite_false]
  exact regular_plan hm hf hq h last sc P
end

theorem priority_cost_bound {role : Role} {P : Plan} (hp : Permits role P) (hr : role ≠ .ordinary)
    {k : Kind} {s f h q z : ℚ} {last sc : Bool} (hf : 0 ≤ f) (hq : 0 ≤ q)
    (hz : ∀ p ∈ primary, pureCost k s f h q last sc p ≤ z) :
    pureCost k s f h q last sc P ≤ z := by
  induction hp with
  | atom ht =>
    apply hz
    unfold primary
    cases role
    · exact (hr rfl).elim
    · exact List.mem_append.mpr (.inl ht)
    · exact List.mem_append.mpr (.inr ht)
  | combine hm _ ih =>
    exact (pure_plan hm hf hq k s h last sc _).trans (W3.avg_le hm ih)

end R65.Rate
