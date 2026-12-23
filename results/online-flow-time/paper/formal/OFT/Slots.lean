module

public import OFT.Grid

/-! The finite sum over integer slots agrees with the stated cost.
No fractional hit can occur strictly inside a unit slot. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
variable {ι : Type} [Fintype ι] {r p : ι → ℝ} {A : Run ι}

theorem Feasible.finish_nat (a : Feasible r p A) (s : A.Slots) (i : ι) :
    NatTime (A.C i) := by
  let k := ⌊A.C i⌋₊
  have h0 := (a.release i).trans (a.finish_gt i).le
  have hl : (k:ℝ) ≤ A.C i := Nat.floor_le h0
  have hu : A.C i < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨k,?_⟩
  by_contra hne
  have hs : A.y i k < p i := (lt_of_le_of_ne (a.upper i k) (fun e => hne (((a.hits i k).mp e).antisymm hl)))
  have he := (a.hits i (A.C i)).mpr le_rfl
  have hh : (k:ℝ) ≤ k+1 := by simp
  rcases s k with h|⟨j,h,h'⟩
  · exact hs.ne ((h i _ hl hu.le).symm.trans he)
  by_cases hji : i = j
  · subst j
    linarith [h _ hl hu.le,h _ hh le_rfl,a.upper i (k+1)]
  · exact hs.ne ((h' i hji _ hl hu.le).symm.trans he)

theorem count_slots {a b : ℕ} (hab : a ≤ b) :
    (∑ t ∈ range b, if t < a then (1:ℝ) else 0) = a := by
  have he : (range b).filter (fun t => t < a) = range a := by
    ext t;simp only [mem_filter,mem_range];exact ⟨And.right,fun h => ⟨h.trans_le hab,h⟩⟩
  rw [←sum_filter,he];simp

theorem slot_interval {a b N : ℕ} (h : a ≤ b) (hu : b ≤ N) :
    (∑ t ∈ range N, if (a:ℝ) ≤ (t:ℝ) ∧ (t:ℝ) < b then (1:ℝ) else 0) = (b:ℝ)-a := by
  have he (t : ℕ) : (if (a:ℝ) ≤ (t:ℝ) ∧ (t:ℝ) < b then (1:ℝ) else 0) =
      (if t < b then (1:ℝ) else 0) - (if t < a then 1 else 0) := by
    simp only [Nat.cast_le,Nat.cast_lt]
    split_ifs <;> first | norm_num;done | omega
  simp only [he,sum_sub_distrib,count_slots hu,count_slots (h.trans hu)]

theorem slot_sum (a : Feasible r p A) (s : A.Slots) (hr : ∀ i, NatTime (r i))
    {N : ℕ} (h : ∀ i, A.C i ≤ N) :
    A.flow r = ∑ t ∈ range N, A.queue r t := by
  simp only [Run.flow,Run.queue_count]
  rw [sum_comm (s:=range N)]
  apply sum_congr rfl
  intro i _
  obtain ⟨k,hk⟩ := hr i
  obtain ⟨j,hj⟩ := a.finish_nat s i
  have he := (a.finish_gt i).le
  have hu := h i
  rw [hj,hk] at he
  rw [hj] at hu
  rw [hj,hk]
  exact (slot_interval (by exact_mod_cast he) (by exact_mod_cast hu)).symm

end OFT
