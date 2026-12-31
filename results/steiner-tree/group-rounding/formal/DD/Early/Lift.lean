import DD.Early.Trigger
namespace DD.Early
open Clock Price Budget KSum
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}

namespace Site
variable (c : Site V)

def lead := if c.v' ≤ c.u then trigger c.i else trigger c.j
def follow := if c.v' ≤ c.u then trigger c.j else trigger c.i

theorem lead_live (A : World V ι) (h : c.OK A) :
    c.lead ∈ A.U ∧ c.follow ∈ A.U := by
  have i := h.part.left.sub (hits _)
  have j := h.part.right.sub (hits _)
  rw [lead,follow];split
  · exact ⟨i,j⟩
  · exact ⟨j,i⟩

omit [DecidableEq V] in
theorem VleU : c.V' ≤ c.U :=
  max_le_max le_rfl (sub_le_sub_right (min_le_left ..) _)

theorem small : ∀ S, c.after S ≤ c.U :=
  fun _ => max_le_max le_rfl (sub_le_sub_right (min_le_left ..) _)

variable {c}
theorem OK.high (h : c.OK A) {S : Finset V} (x : missed c.lead S = 1) :
    c.V' ≤ c.after S := by
  apply max_le_max le_rfl
  apply sub_le_sub_right
  apply min_le_min le_rfl
  rw [lead] at x
  split at x <;> rename_i e
  · rw [max_eq_left e]
    have v := clipped h.part.left h.part.legal.2.1 S x
    exact v.ge.trans (le_add_of_nonneg_right
      (carry_range S h.part.right.sorted h.part.right.legal h.part.legal.2.2.2).1)
  · rw [max_eq_right (le_of_not_ge e)]
    have v := clipped h.part.right h.part.legal.2.2.2 S x
    exact v.ge.trans (le_add_of_nonneg_left
      (carry_range S h.part.left.sorted h.part.left.legal h.part.legal.2.1).1)

theorem OK.full (h : c.OK A) {S : Finset V} (x : missed c.lead S = 1)
    (y : missed c.follow S = 1) : c.after S = c.U := by
  have both : hit c.i S = 1 ∧ hit c.j S = 1 := by
    rw [lead] at x;rw [follow] at y
    split at x <;> rename_i e
    · rw [ite_eq_left e] at y;exact ⟨x,y⟩
    · rw [ite_eq_right e] at y;exact ⟨y,x⟩
  have z : c.sumY S = c.u+c.v' := by
    exact congrArg₂ (·+·) (clipped h.part.left h.part.legal.2.1 S both.1)
      (clipped h.part.right h.part.legal.2.2.2 S both.2)
  have k : c.k ≤ c.u+c.v' := (min_le_right ..).trans (min_le_left ..)
  rw [after,limited,z,min_eq_left k];rfl

/-- (4), including a deduction d before taking the positive part. -/
theorem OK.lift (h : c.OK A) (d : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    p l*(c.V'-d)+(p l)^2*(c.U-c.V') ≤
    A.mean l (usable c.tree c.w d) := by
  let α := missed c.lead
  let β := missed c.follow
  obtain ⟨x,y⟩ := c.lead_live A h
  have app := A.positive_joint hl (missed_mono c.lead) (missed_mono c.follow)
  have l1 : A.mean l α = p l := missPrice _ x _
  have l2 : A.mean l β = p l := missPrice _ y _
  change A.mean l α*A.mean l β ≤ A.mean l (fun S => α S*β S) at app
  rw [l1,l2,←pow_two] at app
  calc
    _ ≤ A.mean l α * (c.V'-d) + A.mean l (fun S => α S*β S)*(c.U-c.V') := by
      rw [l1]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right app (sub_nonneg.mpr c.VleU))
    _ ≤ _ := by
      rw [←Lin.times,←Lin.times,←Lin.add]
      refine A.lower hl fun S _ => ?_
      change α S * (c.V'-d) + α S*β S*(c.U-c.V') ≤ max 0 (c.after S - d)
      have av : α S = 0 ∨ α S = 1 := by unfold α missed;split <;> simp
      have bv : β S = 0 ∨ β S = 1 := by unfold β missed;split <;> simp
      rcases av with a|a
      · simp [a]
      rcases bv with b|b
      · rw [a,b];apply le_max_of_le_right;linarith [h.high a]
      · rw [a,b,h.full a b];apply le_max_of_le_right;linarith
end Site
end
end DD.Early
