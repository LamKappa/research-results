import RP.SF85.AucIncrease
namespace Rates.Desk
open Finset
variable {I X : Type} [DecidableEq I] (m : Desk I)
    {s w : I → ℚ} {r : Trade I X}

def lower (s : I → ℚ) (r : Trade I X) :=
  fun i => if i ∈ r.names then s i - m.step else s i

omit [DecidableEq I] in
theorem below {i : I} (hi : i ∈ m.keys) : m.y i ≤ m.Y :=
  single_le_sum (s:=m.keys) (f:=m.y) (fun j hj => (m.positive j hj).le) hi

theorem lower_ok (hs : pricesOK m s) (hr : m.Used s r) : pricesOK m (m.lower s r) := by
  intro i hi
  unfold lower
  split
  · next h =>
    have hx := hr.2.2.2.1 i h
    have hv := (m.positive i hi)
    rw [m.tol_eq] at hx
    have hstep := m.step_pos
    have hle := mul_le_mul_of_nonneg_left (m.below hi) hstep.le
    have h₁ : m.step ≤ s i := by
      apply le_of_mul_le_mul_right _ hv
      linarith only [hx,hle,mul_nonneg hstep.le hv.le]
    exact ⟨sub_nonneg.mpr h₁, (sub_le_self _ hstep.le).trans (hs _ hi).2⟩
  · exact hs _ hi

omit [DecidableEq I] in
theorem income_bound (hs : pricesOK m s) (hr : m.Used s r) :
    p*r.cost ≤ J*∑ i ∈ r.names, m.y i := by
  have h0 : 0 ≤ m.tol := by
    rw [m.tol_eq]
    have := m.step_pos
    have := m.volume
    positivity
  refine (le_add_of_nonneg_right h0).trans (hr.2.2.2.2.trans ?_)
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hs i (hr.1 hi)).2
    (m.positive i (hr.1 hi)).le

theorem change (s w : I → ℚ) (r : Trade I X) {i : I} (hi : i ∈ r.names)
    (hm : i ∈ m.keys) :
    m.node (m.lower s r) w i - m.node s w i =
      m.step^2*m.y i +2*m.step*(J*w i-s i*m.y i)+
         2*m.step/ε*(if m.far i then m.y i else 0) := by
  have hh : m.y i ≠ 0 := (m.positive i hm).ne'
  have hh' := eps_pos
  unfold node fee lower
  rw [ite_eq_left hi]
  by_cases h : m.far i <;> simp [h] <;> field_simp <;> ring

theorem change_total (hr : m.Used s r) (w : I → ℚ) :
    m.pot (m.lower s r) w - m.pot s w =
    m.step^2*(∑ i ∈ r.names, m.y i)+2*m.step*(J*share w r-m.reaches s r)+
       2*m.step/ε*m.farVolume r := by
  unfold pot share reaches farVolume
  rw [←sum_sub_distrib]
  have h1 : (∑ i ∈ r.names, (m.node (m.lower s r) w i - m.node s w i)) =
      ∑ i ∈ m.keys, (m.node (m.lower s r) w i - m.node s w i) := by
    apply sum_subset hr.1
    intro i _ hi
    simp [node,fee,lower,hi]
  rw [←h1]
  rw [mul_sum, mul_sum, ←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl (fun i hi => m.change s w r hi (hr.1 hi))

theorem lowering (hr : m.Used s r) (hd : m.Remote r) (w : I → ℚ) :
    m.pot (m.lower s r) w ≤ m.pot s w + 2*m.step*(J*share w r-(1-ε)*p*r.cost) := by
  have h0 := m.step_pos
  have hv := m.volume
  have hh := hr.2.2.2.2
  rw [m.tol_eq] at hh
  have hy : (∑ i ∈ r.names, m.y i) ≤ m.Y :=
    sum_le_sum_of_subset_of_nonneg hr.1 (fun i hi _ => (m.positive i hi).le)
  have hm : 2*m.step/ε*m.farVolume r ≤ 2*m.step*ε*p*r.cost := by
    have h₁ := eps_pos
    apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*m.step/ε)).trans
    apply Eq.le
    field_simp
  linarith only [m.change_total hr w,mul_le_mul_of_nonneg_left hy (sq_nonneg m.step),
      mul_le_mul_of_nonneg_left hh h0.le,hm,mul_nonneg (sq_nonneg m.step) hv.le]
end Rates.Desk
