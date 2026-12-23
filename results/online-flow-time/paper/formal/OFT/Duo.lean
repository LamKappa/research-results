module

public import OFT.Round

/-! Each branch admits an explicit two-job packing inside the round.
The remaining job waits until after the unit stream. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Finset Role
open scoped Classical

structure Duo (b : Round) where
  first : Role
  second : Role
  sep : first ≠ second
  u : ℝ
  nat : NatTime u
  at_zero : b.start first = 0
  can : b.start second ≤ u
  before : b.amount first ≤ u
  done : u + b.amount second ≤ b.dur

namespace Round
variable (b : Round)

theorem Z_case (he : b.byLong = true ∨ b.bzLong = false) : Nonempty (Duo b) := by
  let u := if b.byLong then b.test.t+b.test.c else b.test.t
  have hu : NatTime u := by
    unfold u;split
    · exact b.test.nt.add b.test.nc
    · exact b.test.nt
  have hv : b.test.t ≤ u := by unfold u;split <;> linarith [b.test.nc.nn]
  have hd : u+b.amount Z ≤ b.dur := by
    rw [amount,dur,span]
    unfold u zSize
    split_ifs <;> first | linarith | grind
  have hh := b.test.old
  by_cases h : b.test.big
  · rw [ite_eq_left h] at hh
    refine ⟨⟨Y,Z,by decide,u,hu,rfl,hv,?_,hd⟩⟩
    rw [amount,Ysize]
    unfold u;split
    · exact hh.2
    · exact hh.1
  · rw [ite_eq_right h] at hh
    exact ⟨⟨X,Z,by decide,u,hu,rfl,hv,by rw [amount,Xsize,ite_eq_right h];exact hh.trans hv,hd⟩⟩

theorem XY_case (hy : b.byLong = false) (hz : b.bzLong = true) : Nonempty (Duo b) := by
  have hd : b.dur = Xsize b.test.big + 100 := by
    simp [dur,span,hy,hz,Test.W]
  by_cases h : b.test.big
  · refine ⟨⟨Y,X,by decide,100,⟨100,by norm_num⟩,rfl,by rw [start];norm_num,?_,?_⟩⟩
    · simp [amount,Ysize,hy]
    · rw [amount,hd,add_comm]
  · refine ⟨⟨X,Y,by decide,95,⟨95,by norm_num⟩,rfl,by rw [start];norm_num,?_,?_⟩⟩
    · simp [amount,Xsize,h]
    · simp [amount,Ysize,Xsize,hy,hd,h]

theorem packable : Nonempty (Duo b) := by
  by_cases h : b.byLong = true ∨ b.bzLong = false
  · exact b.Z_case h
  · have hy : b.byLong = false := by cases he : b.byLong <;> simp_all
    have hz : b.bzLong = true := by cases he : b.bzLong <;> simp_all
    exact b.XY_case hy hz

def pack : Duo b := Classical.choice b.packable

end Round
namespace Duo
variable {b : Round} (d : Duo b)

def late := (univ : Finset Role) \ {d.first,d.second}
def st (i : Role) := if i = d.first then (0:ℝ) else d.u

theorem late_card : d.late.card = 1 := by
  rw [late,card_sdiff_of_subset (subset_univ _),card_univ,role_card,card_pair d.sep]

theorem late_unique {i j : Role} (hi : i ∈ d.late) (hj : j ∈ d.late) : i = j :=
  card_le_one.mp d.late_card.le _ hi _ hj

theorem early {i : Role} (hi : i ∉ d.late) : i = d.first ∨ i = d.second := by
  by_cases he : i = d.first
  · exact Or.inl he
  · right;simpa [late,he] using hi

theorem time_nat (i : Role) : NatTime (d.st i) := by
  unfold st;split;exact NatTime.zero;exact d.nat

theorem fits (i : Role) (hi : i ∉ d.late) :
    b.start i ≤ d.st i ∧ d.st i + b.amount i ≤ b.dur := by
  rcases d.early hi with rfl|rfl
  · rw [st,ite_eq_left rfl,d.at_zero,zero_add]
    exact ⟨le_rfl,d.before.trans ((le_add_of_nonneg_right (b.pos d.second).le).trans d.done)⟩
  · rw [st,ite_eq_right d.sep.symm]; exact ⟨d.can,d.done⟩

theorem separate {i j : Role} (hi : i ∉ d.late) (hj : j ∉ d.late) (hne : i ≠ j) :
    d.st i + b.amount i ≤ d.st j ∨ d.st j + b.amount j ≤ d.st i := by
  rcases d.early hi with rfl|rfl <;> rcases d.early hj with rfl|rfl
  · contradiction
  · left;simpa [st,d.sep.symm] using d.before
  · right;simpa [st,d.sep.symm] using d.before
  · contradiction

end Duo
end OFT.Pair
