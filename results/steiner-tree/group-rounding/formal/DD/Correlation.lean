import DD.Association
/-!
For §6.3 (17) an alternative to differentiating a family of clock laws.
The number of misses plus the all-marked indicator is monotone. Apply
positive association once to it and the next leaf's miss, then telescope.
-/
namespace DD.Clock
open Finset
variable {V I : Type} [DecidableEq V]
variable {J : Finset I} {G : I → Finset V} {x : I → ℝ} {t : ℝ}
    {A B : Finset V} {f g : Finset V → ℝ}
noncomputable section

theorem avg_sum {α : Type} (T : Finset α) (k : α → Finset V → ℝ) :
    avg J G x t A (fun S => ∑ i ∈ T, k i S) = ∑ i ∈ T, avg J G x t A (k i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [sum_empty,avg_zero]
  | insert a T h ih => simp only [sum_insert h,avg_add,ih]

def missed (i : V) (S : Finset V) : ℝ := if i ∈ S then 1 else 0
def clear (B S : Finset V) : ℝ := if Disjoint B S then 1 else 0
def excess (J : Finset I) (G : I → Finset V) (x : I → ℝ) (t : ℝ) (i j : V) : ℝ :=
  decay (mu J G x {i,j}) t - decay 1 t ^ 2

theorem missed_mono (i : V) : Monotone (missed i) := by
  intro A B sub
  by_cases h : i ∈ A
  · simp [missed,h,sub h]
  · rw [missed,ite_eq_right h]
    unfold missed; split <;> norm_num

theorem clear_anti (B : Finset V) : Antitone (clear B) := by
  intro A S sub
  by_cases h : Disjoint B S
  · simp [clear,h,h.mono_right sub]
  · rw [clear,ite_eq_right h]
    unfold clear; split <;> norm_num

theorem score_mono (B : Finset V) :
    Monotone (fun S => clear B S + ∑ j ∈ B, missed j S) := by
  intro A C sub
  dsimp only
  by_cases h : Disjoint B A
  · have he : (∑ j ∈ B, missed j A) = 0 :=
      sum_eq_zero fun j hj => ite_eq_right (disjoint_left.mp h hj)
    rw [he,clear,ite_eq_left h,add_zero]
    by_cases g : Disjoint B C
    · rw [clear,ite_eq_left g]
      exact le_add_of_nonneg_right (sum_nonneg fun j _ => by unfold missed;split <;> norm_num)
    · rw [clear,ite_eq_right g,zero_add]
      obtain ⟨i,hi,hc⟩ := not_disjoint_iff.mp g
      have e : missed i C = 1 := ite_eq_left hc
      rw [← e]
      exact single_le_sum (f:=fun j => missed j C)
        (fun j _ => by unfold missed;split <;> norm_num) hi
  · have e : ¬Disjoint B C := fun g => h (g.mono_right sub)
    simp only [clear,h,e,ite_false,zero_add]
    exact sum_le_sum (fun i _ => missed_mono i sub)

theorem mu_pair {i j : V} (h : Cover J G x A) (hi : i ∈ A) (hj : j ∈ A) :
    mu J G x {i,j} = 2 - sigma J G x {i,j} := by
  have eq : mu J G x {i,j} + sigma J G x {i,j} = mu J G x {i} + mu J G x {j} := by
    unfold mu sigma
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    by_cases a : i ∈ G r <;> by_cases b : j ∈ G r <;>
      simp [disjoint_insert_left,insert_subset_iff,a,b]
  rw [h.full _ hi, h.full _ hj] at eq
  linarith

theorem mean_miss {i : V} (h : Cover J G x A) (hi : i ∈ A) (t : ℝ) :
    avg J G x t A (missed i) = decay 1 t := by
  have e : missed i = unmarked {i} := by funext S; simp [missed,unmarked]
  rw [e,survival,ite_eq_left (singleton_subset_iff.mpr hi),h.full i hi]

theorem joint_miss {i j : V} (hi : i ∈ A) (hj : j ∈ A) :
    avg J G x t A (fun S => missed i S * missed j S) = decay (mu J G x {i,j}) t := by
  have e : (fun S => missed i S * missed j S) = unmarked {i,j} := by
    funext S
    by_cases a : i ∈ S <;> by_cases b : j ∈ S <;> simp [missed,unmarked,insert_subset_iff,a,b]
  rw [e,survival,ite_eq_left (by simp [insert_subset_iff,hi,hj])]

theorem excess_nn {i j : V} (h : Cover J G x A) (ht : 0 ≤ t)
    (hi : i ∈ A) (hj : j ∈ A) : 0 ≤ excess J G x t i j := by
  have z := associated (G:=G) (A:=A) h.nonneg ht (missed_mono i) (missed_mono j)
  rw [mean_miss h hi,mean_miss h hj,joint_miss hi hj] at z
  rw [excess,pow_two]; exact sub_nonneg.mpr z

theorem clear_step {i : V} (h : Cover J G x A) (ht : 0 ≤ t)
    (hi : i ∈ A) (sub : B ⊆ A) :
    avg J G x t A (clear (insert i B)) ≤
      (1-decay 1 t)*avg J G x t A (clear B) + ∑ j ∈ B, excess J G x t i j := by
  have u := associated (G:=G) (A:=A) h.nonneg ht (missed_mono i) (score_mono B)
  have e : clear (insert i B) = fun S => clear B S - missed i S * clear B S := by
    funext S
    by_cases a : i ∈ S <;> simp [clear,missed,disjoint_insert_left,a]
  simp only [avg_add,mean_miss h hi,mul_add,Finset.mul_sum,avg_sum] at u
  have ex : (∑ j ∈ B, excess J G x t i j) =
       (∑ j ∈ B, avg J G x t A (fun S => missed i S * missed j S)) -
       ∑ j ∈ B, decay 1 t * avg J G x t A (missed j) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [joint_miss hi (sub hj),mean_miss h (sub hj),excess,pow_two]
  rw [ex,e,avg_sub]
  linarith

def overlaps (J : Finset I) (G : I → Finset V) (x : I → ℝ) (t : ℝ) :
    List V → ℝ
  | [] => 0
  | i::l => (∑ j ∈ l.toFinset, excess J G x t i j) + overlaps J G x t l

theorem clear_bound (h : Cover J G x A) (ht : 0 ≤ t)
    (l : List V) (sub : l.toFinset ⊆ A) :
    avg J G x t A (clear l.toFinset) ≤
      (1 - decay 1 t)^l.length + overlaps J G x t l ∧ 0 ≤ overlaps J G x t l := by
  induction l with
  | nil =>
    have e : clear (∅ : Finset V) = fun _ => 1 := by funext; simp [clear]
    simp [overlaps,e,avg_const]
  | cons i l ih =>
    rw [List.toFinset_cons,insert_subset_iff] at sub
    obtain ⟨prev,nn⟩ := ih sub.2
    have k := clear_step h ht sub.1 sub.2
    have w := mul_le_mul_of_nonneg_left prev (sub_nonneg.mpr (decay_le zero_le_one ht))
    rw [List.toFinset_cons,List.length_cons,pow_succ,overlaps]
    exact ⟨by linarith [mul_nonneg (decay_pos 1 t).le nn],
      add_nonneg (sum_nonneg fun _ hj => excess_nn h ht sub.1 (sub.2 hj)) nn⟩
end
end DD.Clock
