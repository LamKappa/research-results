import RP.SF167.Notifications

namespace R67.Price
open Finset
open scoped Classical
noncomputable section
def transfer (known pure : Bool) (j : State) (k : Kind) (t : Base) (s f : ℚ) :=
  if pure then
    if known then t.bonus j else
      (if j.hit then t.D j else 0)-t.pay j f+alert k s
  else -t.loan j - (if known then 0 else t.grant j f)

namespace Board
variable {I : Type} [DecidableEq I] (M : Board I) (T : Atlas)
    (C : Split I) (A : Finset I)
def net (i : I) :=
  transfer (C.known i) (C.pure i) (M.state A i) (M.kind T A i) (M.base T i)
    (M.s i) (M.f i)*M.y i

set_option maxHeartbeats 1500000 in
theorem net_eq (ha : A ⊆ M.eligible) (i : I) :
    M.net T C A i = M.received T C A i - M.taken T C A i +
      slope*(M.bonus T C A i - M.lent T C A i) + M.charge T C A i - M.dues T C A i := by
  have h0 : i ∈ A → i ∈ M.eligible := fun h => ha h
  have h1 : i ∈ A → M.hit A i := fun h => M.hit_self ha h
  unfold net transfer received taken bonus lent charge dues leftPrice rightCost
  by_cases h : i ∈ A
  · rw [show M.state A i = .A by simp [state,h]]
    cases hs : C.known i <;> cases hp : C.pure i <;>
      simp [Split.early,Split.basic,Split.mixed,h,h0 h,h1 h,hs,hp,Base.pay,Base.bonus,
        Base.loan,Base.grant,State.hit,State.debit] <;> ring
  by_cases he : i ∈ M.eligible <;> by_cases hh : M.hit A i <;>
    cases hs : C.known i <;> cases hp : C.pure i <;>
      simp [Split.early,Split.basic,Split.mixed,h,he,hh,hs,hp,state,Base.pay,Base.bonus,Base.D,
        Base.loan,Base.grant,Base.charge,State.hit,State.debit,State.present] <;> ring

theorem account_max (ha : M.Optimal T A) :
    (∑ i ∈ M.rows, M.net T C A i) ≤
      (1+slope)*(∑ i ∈ M.rows, M.bad T C i) +
      slope*(∑ i ∈ M.rows, M.missing T C i) + ∑ i ∈ M.rows, M.cutException C i := by
  have hd := sum_le_sum (s:=M.rows) fun i hi => M.drop_point T C A ha.1 hi
  have hu := sum_le_sum (s:=M.rows) fun i hi => M.add_point T C A hi
  simp only [sum_add_distrib] at hd hu
  have hx := M.max_sum T A ha (Z:=C.delete A) ((filter_subset _ _).trans ha.1)
  have he := M.max_sum T A ha (Z:=M.add C A)
    (union_subset ha.1 (filter_subset _ _))
  have hw : 0 ≤ slope := by norm_num [slope,grid]
  rw [sum_congr rfl (fun i _ => M.net_eq T C A ha.1 i)]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum]
  linarith only [hd,hx,M.no_double_charge T C A ha.1,mul_le_mul_of_nonneg_left hu hw,
    mul_nonneg hw he]

theorem money_bound {i : I} (hi : i ∈ M.rows) :
    M.bad T C i ≤ 2*M.cutException C i ∧ M.missing T C i ≤ 2*M.absent C i := by
  obtain ⟨_,_,_,hh,_,ht⟩ := base_range T (M.prices _ hi)
  have hp : M.rightCost T i ≤ 2*M.y i := by
    apply mul_le_mul_of_nonneg_right _ (M.pos _ hi).le
    unfold base
    split
    · exact hh
    exact ht
  constructor
  · unfold bad cutException
    split
    · exact hp
    simp
  unfold missing absent
  split
  · exact hp
  simp

theorem bounded (ha : M.Optimal T A) :
    (∑ i ∈ M.rows, M.net T C A i) ≤
      7*(∑ i ∈ M.rows, M.cutException C i)+4*∑ i ∈ M.rows, M.absent C i := by
  apply (M.account_max T C A ha).trans
  have hd := sum_le_sum (s:=M.rows) (fun i hi => (M.money_bound T C hi).1)
  have hu := sum_le_sum (s:=M.rows) (fun i hi => (M.money_bound T C hi).2)
  rw [←mul_sum] at hd hu
  have hx : 0 ≤ ∑ i ∈ M.rows, M.cutException C i := by
    apply sum_nonneg
    intro i hi
    unfold cutException
    split <;> first | exact (M.pos i hi).le | exact le_rfl
  have hy : 0 ≤ ∑ i ∈ M.rows, M.absent C i := by
    apply sum_nonneg
    intro i hi
    unfold absent
    split <;> first | exact (M.pos i hi).le | exact le_rfl
  unfold slope grid
  linarith only [hd,hu,hx,hy]

end Board
end
end R67.Price
