import DD.Port

/-! §2.1. The early open price, optional closing remainder and the
two-positive-stems shortcut, for a fixed status. All compared costs use the
same Port table, so no selected supports have to be disjoint. -/
namespace DD.Early
noncomputable section

structure Bound (p : Port) (M : Prop) (x H u F Y : ℝ) : Prop where
  open_le : p.o ≤ F
  close_le : M → p.c ≤ F+Y
  serve_le : M → p.s ≤ F+x
  short : M → 0 < Y → p.s ≤ F+H
  range : 0 ≤ Y ∧ Y ≤ u

def cap (x u v H K : ℝ) := min x (min (u+v) (max (max u v) (min H K)))
def signal (M : Prop) [Decidable M] (x u v H K A B : ℝ) :=
  if M then min (cap x u v H K) (A+B) else x
def remain (x w : ℝ) := max 0 (x-w)
def spend (M : Prop) [Decidable M] (w z : ℝ) := if M then min w z else w

variable {p q : Port} {m n : Prop} [Decidable m] [Decidable n]
    {x y u v H K F G A B w : ℝ}

omit [Decidable m] [Decidable n] in
theorem both (a : Bound p m x H u F A) (b : Bound q n y K v G B)
    (hm : m) (hn : n) :
    (p.join q).c ≤ F+G+min (cap x u v H K) (A+B) := by
  have s : (p.join q).s ≤ F+G+x := by
    apply (min_le_left ..).trans
    linarith [a.serve_le hm,b.open_le]
  have t : (p.join q).c ≤ (p.join q).s := min_le_right ..
  have c : (p.join q).c ≤ F+G+(A+B) := by
    apply (min_le_left ..).trans
    linarith [a.close_le hm,b.close_le hn]
  have rate : (p.join q).c ≤ F+G+(u+v) := by linarith [a.range.2,b.range.2]
  have shortcut : (p.join q).c ≤ F+G+max (max u v) (min H K) := by
    by_cases ha : 0 < A
    · by_cases hb : 0 < B
      · apply le_trans t
        have s1 : (p.join q).s ≤ F+G+H := by
          apply (min_le_left ..).trans
          linarith [a.short hm ha,b.open_le]
        have s2 : (p.join q).s ≤ F+G+K := by
          apply (min_le_right ..).trans
          linarith [b.short hn hb,a.open_le]
        have h : (p.join q).s - (F+G) ≤ min H K := le_min (by linarith) (by linarith)
        linarith [h.trans (le_max_right (max u v) (min H K))]
      · have r : u ≤ max (max u v) (min H K) :=
          (le_max_left u v).trans (le_max_left ..)
        linarith [a.range.2]
    · have r : v ≤ max (max u v) (min H K) :=
        (le_max_right u v).trans (le_max_left ..)
      linarith [b.range.2]
  rw [← sub_le_iff_le_add']
  exact le_min (le_min (by linarith) (le_min (by linarith) (by linarith))) (by linarith)

theorem signal_ceiling (n : Prop) [Decidable n] (x u v H K A B : ℝ) :
    signal n x u v H K A B ≤ x := by
  unfold signal cap
  split
  · exact (min_le_left ..).trans (min_le_left ..)
  · exact le_rfl

theorem merge (a : Bound p m x H u F A) (b : Bound q n y K v G B)
    (hw : 0 ≤ w) (hx : 0 ≤ x) :
    let z := signal n x u v H K A B
    Bound ((p.join q).edge w) m (w+x) x (remain x w)
      (F+G+spend m w z) (remain z w) := by
  let z := signal n x u v H K A B
  have service (hm : m) : (p.join q).s ≤ F+G+x := by
    apply (min_le_left ..).trans
    linarith [a.serve_le hm,b.open_le]
  have close (hm : m) : (p.join q).c ≤ F+G+z := by
    unfold z signal
    by_cases hn : n
    · rw [ite_eq_left hn]
      exact both a b hm hn
    · rw [ite_eq_right hn]
      exact (min_le_right ..).trans (service hm)
  have lower : 0 ≤ z → 0 ≤ spend m w z := by
    intro hz
    unfold spend
    split
    · exact le_min hw hz
    · exact hw
  have r : z ≤ x := signal_ceiling .. 
  refine ⟨?_,?_,?_,?_,le_max_left ..,max_le_max le_rfl (sub_le_sub_right r w)⟩
  · change min (p.join q).c ((p.o+q.o)+w) ≤ F+G+spend m w z
    have aa := a.open_le
    have bb := b.open_le
    by_cases hm : m
    · rw [spend,ite_eq_left hm]
      rcases le_total w z with he|he
      · rw [min_eq_left he]
        exact (min_le_right ..).trans (by linarith)
      · rw [min_eq_right he]; exact (min_le_left ..).trans (close hm)
    · rw [spend,ite_eq_right hm]
      exact (min_le_right ..).trans (by linarith)
  · intro hm
    change (p.join q).c ≤ F+G+spend m w z+remain z w
    rw [spend,ite_eq_left hm,remain]
    rcases le_total w z with he|he
    · rw [min_eq_left he,max_eq_right (sub_nonneg.mpr he)]
      linarith [close hm]
    · rw [min_eq_right he,max_eq_left (sub_nonpos.mpr he),add_zero]
      exact close hm
  · intro hm
    change (p.join q).s + w ≤ F+G+spend m w z+(w+x)
    have hz : 0 ≤ z := by
      have e := a.range.1
      have f := b.range.1
      have u0 := e.trans a.range.2
      have v0 := f.trans b.range.2
      unfold z signal cap
      split
      · exact le_min (le_min hx (le_min (add_nonneg u0 v0)
          (le_max_of_le_left (le_max_of_le_left u0)))) (add_nonneg e f)
      · exact hx
    linarith [service hm,lower hz]
  · intro hm hz
    change 0 < max 0 (z-w) at hz
    have le : w ≤ z := by
      by_contra! gt
      rw [max_eq_left (sub_nonpos.mpr gt.le)] at hz
      exact (lt_irrefl _ hz)
    change (p.join q).s + w ≤ F+G+spend m w z+x
    rw [spend,ite_eq_left hm,min_eq_left le]
    linarith [service hm]
end
end DD.Early
