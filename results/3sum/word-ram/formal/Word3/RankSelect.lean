import Word3.RankMean

/-!
A deterministic scan using three tests. The row index list may have any
fixed order. The expensive third test is reached only when both screens pass.
All comparisons are on natural numbers with denominators cleared.
-/

namespace Word3.Rank
open Finset

structure Test (M : Type) where
  denominator : ℕ
  gain : ℕ
  before : ℕ
  value : M → ℕ

namespace Test

variable {M : Type}

def Pass (t : Test M) (i : M) : Prop :=
  t.value i * t.denominator ≤ 8 * t.gain * t.before

instance instDecidablePass (t : Test M) (i : M) : Decidable (t.Pass i) := by
  unfold Pass
  infer_instance

def rejects [Fintype M] (t : Test M) : Finset M :=
  univ.filter fun i => ¬t.Pass i

def Mean [Fintype M] (t : Test M) : Prop :=
  MeanBound t.denominator t.gain t.before t.value

theorem mean_sum [Fintype M] {t : Test M} (ht : t.Mean) :
    ∑ i, t.value i * t.denominator ≤ 2 * t.gain * t.before * Fintype.card M := by
  rw [← sum_mul, mul_right_comm (2 * t.gain) t.before]
  exact ht

theorem pass_of_zero [Fintype M] {t : Test M} (ht : t.Mean)
    (h : 2 * t.gain * t.before = 0) (i : M) : t.Pass i := by
  have hi : t.value i * t.denominator ≤ ∑ j, t.value j * t.denominator :=
    single_le_sum (f := fun j => t.value j * t.denominator) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hm := mean_sum ht
  rw [h,zero_mul] at hm
  exact hi.trans (hm.trans (Nat.zero_le _))

theorem quarter [Fintype M] {t : Test M} (ht : t.Mean) :
    4 * t.rejects.card ≤ Fintype.card M := by
  by_cases hz : 2 * t.gain * t.before = 0
  · have : t.rejects = ∅ := by
      ext i
      simp [rejects, pass_of_zero ht hz i]
    simp [this]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  calc
    _ = ∑ _i ∈ t.rejects, 8 * t.gain * t.before := by
      rw [sum_const_nat (fun _ _ => rfl)]
      ring
    _ ≤ ∑ i ∈ t.rejects, t.value i * t.denominator :=
      sum_le_sum fun _ hi => le_of_lt (lt_of_not_ge (mem_filter.mp hi).2)
    _ ≤ ∑ i, t.value i * t.denominator := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := mean_sum ht

def Accepted (a b c : Test M) (i : M) : Prop := a.Pass i ∧ b.Pass i ∧ c.Pass i

theorem jointly [Fintype M] [Nonempty M] {a b c : Test M}
    (ha : a.Mean) (hb : b.Mean) (hc : c.Mean) : ∃ i, Accepted a b c i := by
  classical
  have h₁ := quarter ha
  have h₂ := quarter hb
  have h₃ := quarter hc
  have hu := card_union_le a.rejects b.rejects
  have hv := card_union_le (a.rejects ∪ b.rejects) c.rejects
  have hm : 0 < Fintype.card M := Fintype.card_pos
  have h : (a.rejects ∪ b.rejects ∪ c.rejects).card < (univ : Finset M).card := by
    rw [card_univ]
    omega
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_union, rejects, mem_filter, mem_univ,true_and] at hi
  exact ⟨i,by unfold Accepted; tauto⟩

def check (a b c : Test M) (i : M) : Bool :=
  if a.Pass i then
    if b.Pass i then decide (c.Pass i) else false
  else false

@[simp] theorem check_true (a b c : Test M) (i : M) :
    check a b c i = true ↔ Accepted a b c i := by
  by_cases ha : a.Pass i <;> by_cases hb : b.Pass i <;>
    simp [check,ha,hb,Accepted]

def pick (a b c : Test M) (order : List M) : Option M :=
  order.find? (check a b c)

theorem pick_spec {a b c : Test M} {order : List M} {i : M} (h : pick a b c order = some i) :
    Accepted a b c i ∧ ∃ before after, order = before ++ i :: after ∧
      before.length + 1 ≤ order.length ∧
      ∀ j ∈ before, (¬a.Pass j) ∨ (a.Pass j ∧ ¬b.Pass j) ∨ (a.Pass j ∧ b.Pass j ∧ ¬c.Pass j) := by
  obtain ⟨hi,l,r,he,hl⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨(check_true _ _ _ _).mp hi,l,r,he,?_,?_⟩
  · rw [he, List.length_append, List.length_cons]
    omega
  intro j hj
  have hn : ¬Accepted a b c j := by
    intro hpass
    have bad := hl j hj
    rw [(check_true _ _ _ _).mpr hpass] at bad
    exact Bool.noConfusion bad
  unfold Accepted at hn
  tauto

theorem pick_complete [Fintype M] [Nonempty M] {a b c : Test M}
    (ha : a.Mean) (hb : b.Mean) (hc : c.Mean) (order : List M)
    (hall : ∀ i, i ∈ order) : ∃ i, pick a b c order = some i ∧ Accepted a b c i := by
  obtain ⟨j,hj⟩ := jointly ha hb hc
  cases he : pick a b c order with
  | none => exact False.elim ((List.find?_eq_none.mp he) j (hall j) ((check_true _ _ _ _).mpr hj))
  | some i => exact ⟨i,rfl,(pick_spec he).1⟩

end Test
end Word3.Rank
