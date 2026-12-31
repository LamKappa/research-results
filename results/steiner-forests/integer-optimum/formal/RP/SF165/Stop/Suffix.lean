import RP.SF165.Stop.Double
import RP.SF165.Stop.Last

/-! Exact suffix charging. The owner upper endpoint b is unchanged
even when a different event removes the port's external eligibility. -/

namespace R65.Stop
noncomputable section
open Finset
open scoped Classical

namespace Mesh
variable {m : Mesh} {x y : ℚ}

theorem window (hx : m.fits x) (hy : m.fits y) (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y) :
    m.duration (fun n => x ≤ m.time n ∧ m.time n < y) = max 0 (y-x) := by
  rcases le_total x y with h|h
  · have he (n : ℕ) : mark (x ≤ m.time n ∧ m.time n < y) =
        mark (m.time n < y) - mark (m.time n < x) := by
      by_cases hl : m.time n < x
      · rw [mark_yes hl,mark_yes (hl.trans_le h),sub_self,
          mark_no (fun h' => hl.not_ge h'.1)]
      simp [mark,hl,not_lt.mp hl]
    rw [max_eq_right (sub_nonneg.mpr h)]
    refine Eq.trans ?_ (congrArg₂ (· - ·) (duration_exact hy hy₀) (duration_exact hx hx₀))
    unfold duration
    rw [← area_sub]
    exact sum_congr rfl fun _ _ => congrArg _ (he _)
  rw [max_eq_left (sub_nonpos.mpr h)]
  unfold duration area
  apply sum_eq_zero
  intro n _
  dsimp only
  rw [mark_no (show ¬(x ≤ m.time n ∧ m.time n < y) from fun he => he.2.not_ge (h.trans he.1)),mul_zero]

theorem ordered {P : ℕ → Prop} {i j : ℕ}
    (he : ∀ n ∈ m.points, P n ↔ n ∈ Ico i j) (hj : j ≤ m.size) (Q : ℕ → Prop) :
    m.duration (fun n => P n ∧ Q n) =
      ∑ n ∈ Ico i j, m.step * mark (Q n) := by
  have ht : m.points.filter P = Ico i j := by
    ext n
    exact mem_filter.trans ⟨fun h => (he _ h.1).mp h.2,fun h =>
      have hn : n ∈ m.points := mem_range.mpr ((mem_Ico.mp h).2.trans_le hj)
      ⟨hn,(he _ hn).mpr h⟩⟩
  calc
    _ = ∑ n ∈ m.points, if P n then m.step * mark (Q n) else 0 :=
      sum_congr rfl fun n _ => by by_cases h : P n <;> simp [mark,h]
    _ = _ := by rw [← sum_filter,ht]

theorem span {P : ℕ → Prop} {i j : ℕ}
    (he : ∀ n ∈ m.points, P n ↔ n ∈ Ico i j) (hj : j ≤ m.size) (hi : i ≤ j) :
    m.duration P = m.time j - m.time i := by
  have h := ordered he hj (fun _ => True)
  simp only [and_true,mark_yes trivial,mul_one,sum_const,nsmul_eq_mul,Nat.card_Ico,
    Nat.cast_sub hi] at h
  rw [h,time,time,sub_mul]

end Mesh

namespace Cut.Scan
open R67.Net
variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {a : Scan V I} {x : V} {b : ℚ} {P : ℕ → Prop}

theorem suffix (ha : a.Sound) (hb : a.mesh.fits b)
    (hp : ∀ v ∈ a.names, v ≠ a.root → a.p v ≤ b)
    (he : ∀ i, P i → x ∈ a.names ∧ a.mesh.time i < b ∧ b ≤ a.q x)
    (hkeep : ∀ i, P i → ∀ j ≥ i, a.mesh.time j < b → P j) :
    2*a.mesh.duration (fun i => P i ∧ a.blank x i) ≤ a.mesh.duration P := by
  let Z := a.mesh.points.filter P
  rcases Z.eq_empty_or_nonempty with hz|hn
  · have hn (i) (hi : i ∈ a.mesh.points) : ¬P i :=
      fun h => notMem_empty _ (hz ▸ (show i ∈ Z from mem_filter.mpr ⟨hi,h⟩))
    have h₁ : a.mesh.duration P = 0 := by
      unfold Mesh.duration Mesh.area
      apply sum_eq_zero
      intro i hi
      dsimp only
      rw [mark_no (hn i hi),mul_zero]
    have h₂ : a.mesh.duration (fun i => P i ∧ a.blank x i) = 0 := by
      unfold Mesh.duration Mesh.area
      apply sum_eq_zero
      intro i hi
      simp [mark,hn i hi]
    rw [h₁,h₂,mul_zero]
  obtain ⟨i,hi,hmin⟩ := exists_min_image Z id hn
  obtain ⟨_,hpi⟩ := mem_filter.mp hi
  obtain ⟨hx,hb',hq⟩ := he _ hpi
  obtain ⟨j,hj⟩ := Mesh.exact_time hb.1 ((a.mesh.nonnegative i).trans hb'.le)
  have hij := a.mesh.rising.lt_iff_lt.mp (hb'.trans_eq hj)
  have ht := a.mesh.rising.le_iff_le.mp (hj.ge.trans hb.2)
  have hu : ∀ n ∈ a.mesh.points, P n ↔ n ∈ Ico i j := by
    intro n h₀
    refine ⟨fun h => mem_Ico.mpr ⟨hmin _ (mem_filter.mpr ⟨h₀,h⟩),
      a.mesh.rising.lt_iff_lt.mp ((he _ h).2.1.trans_eq hj)⟩,fun h => ?_⟩
    exact hkeep i hpi n (mem_Ico.mp h).1 ((a.mesh.rising (mem_Ico.mp h).2).trans_eq hj.symm)
  rw [Mesh.ordered hu ht,Mesh.span hu ht hij.le]
  exact double_cut ha hx (hj.ge.trans hq) (fun _ hv hne => (hp _ hv hne).trans_eq hj) hij.le
end Cut.Scan

end
end R65.Stop
