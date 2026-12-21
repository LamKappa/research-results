import Word3.RankStep

/-!
Each candidate correction record has a level and a nonzero residual.
The maintained integer score is 2^ell times the paper's P. In particular,
one need not divide any value when screening a prospective row. Only the
tail prefix is tested on these correction records.
-/

namespace Word3.Rank
open Finset

structure Returns (E : Type) (p d ell : ℕ) where
  items : Finset E
  level : E → Fin (ell+1)
  w : E → Dig p d

namespace Returns

variable {E M : Type} {p d ell K : ℕ} [Fact p.Prime]

structure Valid (S : Returns E p d ell) : Prop where
  nonzero : ∀ i ∈ S.items, S.w i ≠ 0
  positive : ∀ i ∈ S.items, 0 < (S.level i).val

def trial (S : Returns E p d ell) (r : Row p d) : Returns E p d ell :=
  {S with items := retained S.items S.w r}

def count (S : Returns E p d ell) (j : Fin (ell+1)) := (fiber S.items S.level j).card
def total (S : Returns E p d ell) : ℕ := ∑ i ∈ S.items, 2^(ell-(S.level i).val)

variable {S : Returns E p d ell}

theorem Valid.step (h : S.Valid) (r : Row p d) : (S.trial r).Valid :=
  ⟨fun i hi => h.nonzero i (mem_filter.mp hi).1,
    fun i hi => h.positive i (mem_filter.mp hi).1⟩

theorem count_zero (h : S.Valid) (j : Fin (ell+1)) (hj : j.val = 0) : S.count j = 0 := by
  rw [count,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro i hi
  have he := (mem_filter.mp hi).2
  have hi' := h.positive i (mem_filter.mp hi).1
  rw [he,hj] at hi'
  exact Nat.lt_irrefl _ hi'

omit [Fact p.Prime] in
theorem total_by_level (S : Returns E p d ell) :
    S.total = ∑ j : Fin (ell+1), S.count j * 2^(ell-j.val) := by
  unfold total
  rw [← sum_fiberwise _ S.level]
  apply sum_congr rfl
  intro j _
  exact sum_const_nat fun i hi => by rw [(mem_filter.mp hi).2]

omit [Fact p.Prime] in
theorem total_initial {c : ℕ} (hi : ∀ j, S.count j ≤ c * 2^j.val) :
    S.total ≤ (ell+1) * c * 2^ell := by
  rw [total_by_level]
  calc
    _ ≤ ∑ _j : Fin (ell+1), c * 2^ell := by
      apply sum_le_sum
      intro j _
      apply le_trans (Nat.mul_le_mul_right _ (hi j))
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl),card_univ,Fintype.card_fin,mul_assoc]

omit [Fact p.Prime] in
theorem count_scaled (S : Returns E p d ell) (j : Fin (ell+1)) :
    S.count j * 2^ell ≤ S.total * 2^j.val := by
  have h : S.count j * 2^(ell-j.val) ≤ S.total := by
    rw [total_by_level]
    exact single_le_sum (f := fun i : Fin (ell+1) => S.count i * 2^(ell-i.val))
      (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hh := Nat.mul_le_mul_right (2^j.val) h
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)] at hh
  exact hh

theorem total_mean [Fintype M] {rows : M → Row p d} (hm : Balanced rows K)
    (hK : 1 ≤ K) (hs : S.Valid) :
    MeanBound p 1 S.total (fun m => (S.trial (rows m)).total) :=
  mean_retained hm hK S.items S.w (fun i => 2^(ell-(S.level i).val)) hs.nonzero

end Returns

def levels (ell Y Ystar : ℕ) : Finset ℕ :=
  insert 0 ((range (ell+1)).filter fun j => 2^j * Ystar ≤ Y * 2^ell)

theorem levels_nonempty (ell Y Ystar : ℕ) : (levels ell Y Ystar).Nonempty :=
  ⟨0,mem_insert_self _ _⟩

def chosenLevel (ell Y Ystar : ℕ) : Fin (ell+1) :=
  let u := (levels ell Y Ystar).max' (levels_nonempty _ _ _)
  have hu : u ∈ levels ell Y Ystar := max'_mem _ _
  ⟨u,by
    rcases mem_insert.mp hu with h|h
    · rw [h]; exact Nat.succ_pos _
    · exact mem_range.mp (mem_filter.mp h).1⟩

theorem chosen_feasible (ell Y Ystar : ℕ) :
    (chosenLevel ell Y Ystar).val = 0 ∨
      2^(chosenLevel ell Y Ystar).val * Ystar ≤ Y * 2^ell := by
  have h : (chosenLevel ell Y Ystar).val ∈ levels ell Y Ystar := max'_mem _ (levels_nonempty _ _ _)
  rcases mem_insert.mp h with he|he
  · exact Or.inl he
  · exact Or.inr (mem_filter.mp he).2

theorem chosen_scale (ell Y Ystar : ℕ) (h : Y ≤ Ystar) (hp : 0 < Ystar) :
    Y * 2^ell < 2^(chosenLevel ell Y Ystar).val * Ystar * 2 := by
  let j := chosenLevel ell Y Ystar
  change Y * 2^ell < 2^j.val * Ystar * 2
  by_cases hj : j.val = ell
  · rw [hj,mul_comm Y]
    have ha := Nat.mul_le_mul_left (2^ell) h
    have hb : 0 < 2^ell * Ystar := Nat.mul_pos (by positivity) hp
    omega
  by_contra! h'
  have hm : j.val+1 ∈ levels ell Y Ystar := by
    apply mem_insert_of_mem
    apply mem_filter.mpr
    have := j.isLt
    exact ⟨mem_range.mpr (by omega),by rw [pow_succ,mul_right_comm]; exact h'⟩
  exact Nat.not_succ_le_self _ (le_max' _ _ hm)

namespace Returns
variable {p d ell : ℕ} {E : Type}  [Fact p.Prime] {S : Returns E p d ell}

/-- A candidate passing the cheap screens has at most this many expansion
records. This bound remains applicable if it fails the final C test. -/
theorem work_after_screen (h : S.Valid) (Y Ystar budget : ℕ) (ht : S.total * Y ≤ budget) :
    S.count (chosenLevel ell Y Ystar) * Ystar ≤ budget := by
  let j := chosenLevel ell Y Ystar
  rcases chosen_feasible ell Y Ystar with h0|hj
  · rw [count_zero h _ h0, zero_mul]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^ell by positivity)
  calc
    _ = S.count j * 2^ell * Ystar := mul_right_comm _ _ _
    _ ≤ S.total * 2^j.val * Ystar := Nat.mul_le_mul_right _ (S.count_scaled j)
    _ ≤ S.total * (Y * 2^ell) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hj
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ht

end Returns
end Word3.Rank
