import BOne.Distinct
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Symmetry applies to the counts and to symmetric partner weights.
The factor three in the total is for the unweighted count only. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace BOne.Single
open Finset
variable (x : Single) (k : x.Pos)
def oriented (k : x.Pos) := (x.pairs k).filter (fun u => u.1 < u.2)

theorem oriented_iff (i j : x.Pos) : (i,j) ∈ x.oriented k ↔
    x.val i + x.val j + x.val k = 0 ∧ i < j ∧ i ≠ k ∧ j ≠ k := by
  rw [oriented,mem_filter,x.mem,admissiblePair]
  simp only
  constructor
  · rintro ⟨⟨a,_,c,d⟩,e⟩;exact ⟨a,e,c,d⟩
  · rintro ⟨a,b,c,d⟩;exact ⟨⟨a,b.ne,c,d⟩,b⟩

theorem halves (f g : x.Pos → ℤ) (sy : ∀ i j, f i*g j = f j*g i) :
    x.sum k f g = 2 * ∑ ij ∈ x.oriented k, f ij.1 * g ij.2 := by
  rw [sum,←sum_filter_add_sum_filter_not _ (fun ij => ij.1 < ij.2),two_mul]
  refine congrArg (fun a => (∑ ij ∈ x.oriented k, f ij.1*g ij.2) + a) ?_
  refine sum_bij' (fun q _ => q.swap) (fun q _ => q.swap) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun q _ => sy q.1 q.2)
  · rintro ⟨i,j⟩ h
    obtain ⟨e,b⟩ := mem_filter.mp h
    obtain ⟨v,u,c,d⟩ := (x.mem k i j).mp e
    exact (x.oriented_iff k j i).mpr ⟨by omega,lt_of_le_of_ne (le_of_not_gt b) u.symm,d,c⟩
  · rintro ⟨i,j⟩ h
    obtain ⟨v,u,c,d⟩ := (x.oriented_iff k i j).mp h
    exact mem_filter.mpr ⟨(x.mem k j i).mpr ⟨by omega,u.ne.symm,d,c⟩,not_lt_of_ge u.le⟩

theorem two : (x.triples k).length = 2 * (x.oriented k).card := by
  have e := x.halves k (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)
  rw [x.count] at e
  simp only [mul_one,sum_const,nsmul_eq_mul] at e
  exact_mod_cast e

theorem half_weight (h : ∀ i j, x.f i*x.g j = x.f j*x.g i) :
    ((x.triples k).map (fun (i,j) => x.f i*x.g j)).sum / 2 =
      ∑ ij ∈ x.oriented k, x.f ij.1 * x.g ij.2 := by
  rw [←x.weights,x.halves _ _ _ h]
  exact Int.mul_ediv_cancel_left _ (by decide)

abbrev Tr (x : Single) := Σ _ : x.Pos, x.Pos × x.Pos
def anchored : Finset x.Tr := univ.sigma x.oriented
def sorted : Finset x.Tr := x.anchored.filter (fun t => t.1 < t.2.1)
def after : Finset x.Tr := x.anchored.filter (fun t => ¬ t.1 < t.2.1)

theorem anchored_iff (k i j : x.Pos) : (⟨k,i,j⟩ : x.Tr) ∈ x.anchored ↔
    x.val i + x.val j + x.val k = 0 ∧ i < j ∧ i ≠ k ∧ j ≠ k := by
  simp only [anchored,mem_sigma,mem_univ,true_and,x.oriented_iff]

theorem sorted_iff (k i j : x.Pos) : (⟨k,i,j⟩ : x.Tr) ∈ x.sorted ↔
    x.val k + x.val i + x.val j = 0 ∧ k < i ∧ i < j := by
  rw [sorted,mem_filter,x.anchored_iff]
  simp only
  constructor
  · rintro ⟨⟨h,u,_⟩,v⟩;exact ⟨by omega,v,u⟩
  · rintro ⟨h,u,v⟩;exact ⟨⟨by omega,v,u.ne.symm,(lt_trans u v).ne.symm⟩,u⟩

theorem after_iff (k i j : x.Pos) : (⟨k,i,j⟩ : x.Tr) ∈ x.after ↔
    x.val k + x.val i + x.val j = 0 ∧ i < j ∧ i < k ∧ j ≠ k := by
  rw [after,mem_filter,x.anchored_iff]
  simp only
  constructor
  · rintro ⟨⟨h,u,c,d⟩,v⟩;exact ⟨by omega,u,lt_of_le_of_ne (le_of_not_gt v) c,d⟩
  · rintro ⟨h,u,v,d⟩;exact ⟨⟨by omega,u,v.ne,d⟩,not_lt_of_ge v.le⟩

theorem three : (∑ k, (x.oriented k).card) = 3*x.sorted.card := by
  have mid : (x.after.filter (fun t => t.1 < t.2.2)).card = x.sorted.card := by
    refine card_bij' (fun t _ => ⟨t.2.1,t.1,t.2.2⟩) (fun t _ => ⟨t.2.1,t.1,t.2.2⟩)
      ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨k,i,j⟩ h
      obtain ⟨h,e⟩ := mem_filter.mp h
      obtain ⟨v,_,u,_⟩ := (x.after_iff k i j).mp h
      exact (x.sorted_iff i k j).mpr ⟨by omega,u,e⟩
    · rintro ⟨i,k,j⟩ h
      obtain ⟨v,u,e⟩ := (x.sorted_iff i k j).mp h
      exact mem_filter.mpr ⟨(x.after_iff k i j).mpr ⟨by omega,lt_trans u e,u,e.ne.symm⟩,e⟩
  have late : (x.after.filter (fun t => ¬t.1 < t.2.2)).card = x.sorted.card := by
    refine card_bij' (fun t _ => ⟨t.2.1,t.2.2,t.1⟩) (fun t _ => ⟨t.2.2,t.1,t.2.1⟩)
      ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨k,i,j⟩ h
      obtain ⟨h,e⟩ := mem_filter.mp h
      obtain ⟨v,u,_,d⟩ := (x.after_iff k i j).mp h
      exact (x.sorted_iff i j k).mpr ⟨by omega,u,lt_of_le_of_ne (le_of_not_gt e) d⟩
    · rintro ⟨i,j,k⟩ h
      obtain ⟨v,u,e⟩ := (x.sorted_iff i j k).mp h
      exact mem_filter.mpr ⟨(x.after_iff k i j).mpr ⟨by omega,u,lt_trans u e,e.ne⟩,not_lt_of_ge e.le⟩
  have h : x.sorted.card + x.after.card = x.anchored.card :=
    card_filter_add_card_filter_not _
  have g := card_filter_add_card_filter_not (s:=x.after) (fun t => t.1 < t.2.2)
  rw [mid,late] at g
  rw [anchored,card_sigma] at h
  omega

theorem six : (∑ k, (x.triples k).length) = 6*x.sorted.card := by
  simp_rw [x.two]
  rw [← Finset.mul_sum,x.three,←mul_assoc]
  rfl

end BOne.Single
