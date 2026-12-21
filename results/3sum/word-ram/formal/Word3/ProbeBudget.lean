import Word3.ProbePressure

/-! Aggregated scan work. All construction and empty-query costs are
included even when the final validity tests reject every ticket.
The displayed cost is in directory events as defined in ProbeWork. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {α G T H A J I Y : Type} {k d j : ℕ}
  [Fintype G] [DecidableEq G]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  [Fintype I] [DecidableEq I] [AddCommGroup Y] [DecidableEq Y]
  (b : Block G T H (A × J) A k) (ids : I → Fin b.batches)
  (R : Rows I (ell p d) k) (g : Name p d) (t : I → Tag k)
  (L : Lanes α (Direct p d) (Hi I H A) (Band I T J) Y)
  (τ : Origin d)

open Phys
variable [DecidableEq α]
   (r : Codec (Direct p d × Phys.Inter I G))
   (l : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) Y))


def passWork (full : Bool) (s : Pass b I d) :=
  effort L (adapter p b s.2.1 R g s.2.2) s.1 g r l full

def totalWork (hj : j ≤ ell p d) (full : Bool) :=
  ∑ v ∈ moves hj, ∑ s : Pass b I d, passWork b R v L r l full s

def emptyWork := 2 + L.right.card + L.target.card * 2^ell p d

theorem pass_preparation (s : Pass b I d) :
    passWork b R g L r l false s ≤ widthWork r.width l.width *
      (emptyWork L + copies b R g L s + matchRows b R g L s) := by
  have h := work_bound L (adapter p b s.2.1 R g s.2.2) s.1 g r l false
  simp only [Bool.false_eq_true,ite_false,add_zero] at h
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  unfold emptyWork copies matchRows planned
  rw [ticket_rows]
  have he := Nat.mul_le_mul_left L.target.card
    (Nat.pow_le_pow_right (n:=2) (by decide) (Nat.sub_le (ell p d) (Shifts.weight g)))
  omega

theorem count_work (hj : j ≤ ell p d) :
    totalWork b R L r l hj false ≤
      widthWork r.width l.width *
       (2^j * Fintype.card (Pass b I d) * emptyWork L + allCopies b R L hj + allMatches b R L hj) := by
  have hs (v : Name p d) : (∑ s, passWork b R v L r l false s) ≤
      widthWork r.width l.width * (Fintype.card (Pass b I d) * emptyWork L +
        (∑ s, copies b R v L s) + (∑ s, matchRows b R v L s)) := by
    refine (sum_le_sum (fun s _ => pass_preparation b R v L r l s)).trans_eq ?_
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul]
  refine (sum_le_sum (s:=moves hj) (fun v _ => hs v)).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,←mul_assoc]
  have hu : (moves hj).card ≤ 2^j := by have ht := moves_count hj;omega
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)) _) _)

theorem full_work (hj : j ≤ ell p d) :
    totalWork b R L r l hj true = totalWork b R L r l hj false + W b R L r l hj := by
  unfold totalWork passWork W readPass
  simp only [expansion_count,sum_add_distrib]

variable [Fintype T] [Fintype H] [Fintype A] [Fintype J]

theorem count_selected (hj : j ≤ ell p d) {B : ℕ}
    (hy : Caps L.right L.y B) (hz : Caps L.target L.z B) (hf : Simultaneous b.design R) :
    (totalWork b R L r l hj false:ℝ) ≤ (widthWork r.width l.width:ℝ) *
      ((2:ℝ)^j * Fintype.card (Pass b I d) * emptyWork L +
        (L.left.card:ℝ) * (Fintype.card (Pass b I d) *
          (2 * ((3:ℝ)^ell p d * moment 2 b.design ^ Fintype.card I))) +
        (matchBudget p d G I T J B:ℝ) * (Fintype.card (Pass b I d) *
          (2 * ((3/2:ℝ)^ell p d * moment (1/2) b.design ^ Fintype.card I)))) := by
  obtain ⟨hl,hu⟩ := subset_bounds b.design R hf (zero_notMem_moves hj)
  have hh : (totalWork b R L r l hj false:ℝ) ≤ _ := Nat.cast_le.mpr (count_work b R L r l hj)
  push_cast at hh
  rw [bound32 b R L hj] at hh
  refine hh.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    ((bound30 b R L hy hz hj).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))

end Word3.Probe
