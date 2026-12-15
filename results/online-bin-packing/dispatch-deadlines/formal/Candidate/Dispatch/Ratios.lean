import Candidate.Dispatch.FirstFit
import Param.Sharp

/-! Dated policies and permanent records attain the same additive
guarantees, with no restriction on the real coefficient or constant. -/
namespace OBP.Dispatch
variable {η R p C : ℝ} {xs : List Item}

theorem attainable (η p C : ℝ) :
    (∃ A : Rule η, A.bound p C) ↔ ∃ P : Param.Policy η, P.bound p C := by
  constructor
  · rintro ⟨A,h⟩
    exact ⟨_,(A.erase_bound p C).mpr h⟩
  · rintro ⟨P,h⟩
    exact ⟨_,((Realize.agrees P).bound p C).mpr h⟩

theorem timed_lower (hc : Param.Curve η R) (A : Rule η) (hp : p < R)
    (C : ℝ) (m : ℕ) : ∃ (xs : List Item) (h : Param.Input η xs),
      m ≤ optimum xs ∧ p * optimum xs + C < A.count xs h := by
  obtain ⟨ys,h,ho,hw⟩ := Param.lower hc A.erase p C m hp
  refine ⟨ys,h,?_⟩
  rw [optimum_eq h.1,← A.erase_count h]
  exact ⟨ho,hw⟩

theorem timed_upper (hc : Param.Curve η R) (A : Rule η) (hf : A.First)
    (h : Param.Input η xs) :
    (A.count xs h : ℝ) ≤ optimum xs + (R-1)*vol (xs : Bin) ∧
    (optimum xs : ℝ) + (R-1)*vol (xs : Bin) ≤ R * optimum xs := by
  have nn : 0 ≤ R-1 := by
    rcases hc with ⟨_,rfl⟩ | ⟨r,band,rfl⟩
    · norm_num
    · linarith [Param.ratio_gt band.1]
  refine ⟨?_,by linarith only [mul_le_mul_of_nonneg_left (volume_le h.1) nn]⟩
  rw [optimum_eq h.1,← A.erase_count h]
  exact (Param.upper hc).2 _ (Rule.first_erase hf) _ h

theorem timed_exact (hc : Param.Curve η R) : Exact η R where
  lower A _ C m hp := timed_lower hc A hp C m
  existsFirst := ⟨_,firstFit_ok η⟩
  upper A hf _ h := timed_upper hc A hf h
  absolute p := (attainable η p 0).trans ((Param.sharp hc).absolute p)
  asymptotic p := by
    rw [show (∃ (A : Rule η) (C : ℝ), A.bound p C) ↔
        (∃ (P : Param.Policy η) (C : ℝ), P.bound p C) from
      exists_comm.trans ((exists_congr (fun C => attainable η p C)).trans exists_comm)]
    exact (Param.sharp hc).asymptotic p
  first A hf p := by
    have same := (Param.sharp hc).first A.erase (Rule.first_erase hf) p
    exact ⟨(A.erase_bound p 0).symm.trans same.1,
      (exists_congr fun C => (A.erase_bound p C).symm).trans same.2⟩

theorem unit_input : Param.Input 1 xs ↔ Valid xs := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  induction xs with
  | nil => simp
  | cons x xs ih => exact List.forall_mem_cons.mpr ⟨h.2.2.2.2,ih h.1⟩

/-- With no size restriction, the same trajectories are available to
the original unrestricted quantifiers. This applies even to early rules. -/
theorem archive (B : Rule 1) : ∃ A : Online, ∀ xs (h : Valid xs),
    let k := unit_input.mpr h
    records (B.plan xs k) = A.run xs ∧ B.count xs k = cost A xs ∧
      optimum xs = opt xs := by
  refine ⟨B.erase.total,?_⟩
  intro ys hv
  have hy := unit_input.mpr hv
  exact ⟨(B.erase_agrees ys hy).trans (B.erase.agree hy).symm,
    (B.erase_count hy).symm.trans (B.erase.total_cost hy).symm,optimum_eq hv⟩

/-- Any unrestricted record rule, in particular any of the rules of
Theorems 2--6, has this implementation with no voluntary departures. -/
theorem implement (A : Online) : ∃ B : Rule 1, ∀ xs (h : Valid xs),
    let k := unit_input.mpr h
    Due (B.plan xs k) ∧ records (B.plan xs k) = A.run xs ∧
    B.count xs k = cost A xs ∧ optimum xs = opt xs := by
  let P := Param.restrict A 1
  exact ⟨Realize.waiting P,fun _ h =>
    ⟨Realize.due P (unit_input.mpr h),Realize.agrees P _ (unit_input.mpr h),
      (Realize.agrees P).count (unit_input.mpr h),optimum_eq h⟩⟩

end OBP.Dispatch
