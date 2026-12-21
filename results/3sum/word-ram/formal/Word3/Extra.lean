import Word3.Offers

/-! The intended component and a disjoint sum of all other providers.
The identity holds over signed values and includes empty components. -/
noncomputable section
namespace Word3.Offers
open Contraction Outer
open scoped Classical

variable {A B C H X S D Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype D]
  [Fintype Y] [DecidableEq Y] [AddCommGroup S] [AddCommGroup D] [AddCommGroup Y]
  [DecidableEq D]

def slot (x y : D → Y → ℤ) (d : D) (w : Y) : ℤ :=
  ∑ i, ∑ j, if i+j = d then tailSum (x i) (y j) w else 0

def extras [DecidableEq X] (P : Relation H C A B S D) (x : Lhs H A D Y) (y : Rhs B X D Y)
    (p : X → S) (h : H) (o : C) (s : S) (w : Y) (i : X) : ℤ :=
  ∑ j ∈ Finset.univ.erase i, component P x y p h o (s+p i) w j

omit [DecidableEq D] in
theorem separate [DecidableEq X] (P : Relation H C A B S D) (x : Lhs H A D Y)
    (y : Rhs B X D Y) (p : X → S) (h : H) (o : C) (s : S) (w : Y) (i : X) :
    batch P x y p h o (s+p i) w - extras P x y p h o s w i =
      line (P h o s) (x h) (fun b => y b i) w := by
  unfold batch extras
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right]
  simp only [component,add_sub_cancel_right]

theorem only (P : A → B → D → Prop) (x : A → D → Y → ℤ) (y : B → D → Y → ℤ)
    (w : Y) (a : A) (b : B) (d : D) (h : ∀ i j u, P i j u ↔ (a,b,d) = (i,j,u)) :
    line P x y w = slot (x a) (y b) d w := by
  unfold line
  rw [Fintype.sum_eq_single a]
  · rw [Fintype.sum_eq_single b]
    · simp only [h,Prod.mk.injEq,true_and,slot,eq_comm]
    · intro b' hb'
      simp [h,Ne.symm hb']
  · intro a' ha'
    simp [h,Ne.symm ha']

theorem slot_neg (x y : D → Y → ℤ) (d : D) (w : Y) :
    slot x y d w = ∑ i, ∑ u, x i u * y (d-i) (w-u) := by
  unfold slot
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single (d-i)]
  · rw [add_sub_cancel,ite_eq_left rfl]
    unfold tailSum
    apply Finset.sum_congr rfl
    intro u _
    rw [Fintype.sum_eq_single (w-u)]
    · simp
    · intro v hv
      exact ite_eq_right (fun h => hv (eq_sub_iff_add_eq'.mpr h))
  · intro j hj
    exact ite_eq_right (fun h => hj (eq_sub_iff_add_eq'.mpr h))

theorem shifted (x y : D → Y → ℤ) (d r : D) (w : Y) :
    slot (fun i => x (i+r)) y d w = slot x y (d+r) w := by
  rw [slot_neg,slot_neg]
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun i => ?_
  simp

end Word3.Offers
