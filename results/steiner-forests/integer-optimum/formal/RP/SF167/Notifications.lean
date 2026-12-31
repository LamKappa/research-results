import RP.SF167.Variation
namespace R67.Price.Board
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] (M : Board I) (T : Atlas)
  (C : Split I) (A : Finset I)

def dues (i : I) := if C.known i = false then
  (M.base T i).charge (M.state A i) (M.f i)*M.y i else 0
def charge (j : I) := if C.early j then alert (M.kind T A j) (M.s j)*M.y j else 0
def contribution (i j : I) :=
  if C.known i = false ∧ M.send T A i ∧ M.notice i j then μ*floorV*M.y j else 0
def cutException (i : I) := if M.exception C i then M.y i else 0
def absent (i : I) := if M.lost C i then M.y i else 0

omit [DecidableEq I] in
theorem tax_nn {i j : I} (hj : j ∈ M.rows) : 0 ≤ M.contribution T C A i j := by
  unfold contribution
  split
  · exact mul_nonneg (by norm_num [μ,floorV,grid]) (M.pos _ hj).le
  exact le_rfl

theorem paid_sender (ha : A ⊆ M.eligible) {i : I} (hi : i ∈ M.rows) :
    ∑ j ∈ M.rows, M.contribution T C A i j ≤ M.dues T C A i := by
  by_cases hu : C.known i = false ∧ M.send T A i
  · obtain ⟨he,hs⟩ := hu
    have hl := M.time i (ha hs.1) (M.true_flag T hi hs.2)
    have hx : M.state A i = .A := by simp [state,hs.1]
    simp only [contribution,he,hs,true_and,dues,ite_true,hx,Base.charge,hs.2,
      beq_self_eq_true,Bool.and_self]
    rw [←sum_filter,←mul_sum,mul_assoc (μ*floorV)]
    exact mul_le_mul_of_nonneg_left hl (by norm_num [μ,floorV,grid])
  have hl : ∀ j, M.contribution T C A i j = 0 := fun _ =>
    ite_eq_right (fun h => hu ⟨h.1,h.2.1⟩)
  rw [sum_eq_zero (fun j _ => hl j)]
  unfold dues Base.charge
  split
  · apply mul_nonneg _ (M.pos _ hi).le
    split
    · exact mul_nonneg (by norm_num [μ,floorV,grid]) (M.prices _ hi).2.2.1
    exact le_rfl
  exact le_rfl

theorem receiver_told {j : I} (he : M.kind T A j = .alerted) :
    M.told T A j ∧ M.pref j = false := by
  by_cases hh : M.told T A j ∧ j ∈ M.eligible
  · by_cases hp : M.pref j = true
    · simp [kind,chooseKind,hp] at he
      split at he <;> contradiction
    exact ⟨hh.1,Bool.eq_false_iff.mpr hp⟩
  simp only [kind,chooseKind,decide_eq_false hh,Bool.false_eq_true,ite_false] at he
  split_ifs at he

theorem receiver (ha : A ⊆ M.eligible) {j : I} (hj : j ∈ M.rows) :
    M.charge T C A j ≤ (∑ i ∈ M.rows, M.contribution T C A i j) + M.cutException C j := by
  have hy := (M.pos _ hj).le
  have hn : 0 ≤ M.cutException C j := by unfold cutException; split <;> first | exact hy | rfl
  have hu : 0 ≤ ∑ i ∈ M.rows, M.contribution T C A i j :=
    sum_nonneg fun _ _ => M.tax_nn T C A hj
  by_cases he : M.kind T A j = .alerted
  · obtain ⟨⟨i,hi,hh⟩,hp⟩ := M.receiver_told T A he
    have hcost := (M.prices j hj).2.1
    rw [hp] at hcost
    change M.s j ≤ R at hcost
    have hv : M.charge T C A j ≤ μ*floorV*M.y j := by
      unfold charge alert
      rw [he]
      split
      · simp only [beq_self_eq_true,ite_true]
        apply mul_le_mul_of_nonneg_right _ hy
        apply mul_le_mul_of_nonneg_right _ (by norm_num [floorV,grid])
        linarith only [hcost,show R = r+μ by norm_num [R,r,μ,quoteCap,grid]]
      exact mul_nonneg (by norm_num [μ,floorV,grid]) hy
    by_cases hk : C.known i = false
    · have hc : M.contribution T C A i j = μ*floorV*M.y j := ite_eq_left ⟨hk,hi,hh⟩
      exact (hv.trans_eq hc.symm).trans ((single_le_sum (s:=M.rows)
        (f:=fun a => M.contribution T C A a j) (fun _ _ => M.tax_nn T C A hj)
        (M.sub (ha hi.1))).trans (le_add_of_nonneg_right hn))
    by_cases hq : C.early j
    · have ht : M.exception C j := ⟨hq,i,mem_filter.mpr
        ⟨ha hi.1,by simpa using hk⟩,(M.advances _ (ha hi.1) _ hj hh).1⟩
      rw [cutException,ite_eq_left ht]
      exact (hv.trans (mul_le_of_le_one_left hy (by norm_num [μ,floorV,grid]))).trans
        (le_add_of_nonneg_left hu)
    rw [charge,ite_eq_right hq]
    exact add_nonneg hu hn
  have h₀ : M.charge T C A j = 0 := by simp [charge,alert,he]
  exact h₀.trans_le (add_nonneg hu hn)

theorem no_double_charge (ha : A ⊆ M.eligible) :
    (∑ j ∈ M.rows, M.charge T C A j) ≤
       (∑ i ∈ M.rows, M.dues T C A i) + ∑ i ∈ M.rows, M.cutException C i := by
  have hr := sum_le_sum (s:=M.rows) fun j hj => M.receiver T C A ha hj
  rw [sum_add_distrib,sum_comm] at hr
  exact hr.trans (add_le_add_left (sum_le_sum fun i hi => M.paid_sender T C A ha hi) _)

end
end R67.Price.Board
