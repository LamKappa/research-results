import DD.Late.Exchange
namespace DD.Late
open Clock Finset KSum Price Twig Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {i j : BTree V} {a b R : ℝ} {v : V}
  {A : World V ι}

/-- Reverse orientation, without reusing sortedness on reversed children. -/
theorem yc_support (m : A.Region (.fork v i a j b)) (cj : cherry j) (ci : Inner i)
    (sz : (.fork v i a j b : BTree V).cost ≤ R) :
    let X := BTree.fork v i a j b
    (A.slice X*(54/100*e)+(1-A.slice X)*(2*e))*across j b i a ≤
      A.bank (gain R i a j b) reserve + 2/3*(A.extra j*Early.slack j b) := by
  intro X
  have hi := m.left.legal
  have hj := m.right.legal
  have ha := m.legal.2.1
  have hb := m.legal.2.2.2
  have cond : Δ (A.rate X) ≤ A.extra j :=
    Δ_mono m.right.positive (A.upper_right v i j a b)
  have nn := (Δ_pos _).trans cond
  have h : max 0 (cyr (A.rate X) (A.extra j))*across j b i a ≤
        A.bank (gain R i a j b) reserve := by
    rcases max_choice 0 (cyr (A.rate X) (A.extra j)) with z|z
    · rw [z,zero_mul];exact ((saving m R).available reserve_pos).1
    rw [z]
    have x : i.cost+a+j.cost+b ≤ R := sz
    have si : i.cost ≤ R := by linarith [cost_nonneg hj]
    have sj : j.cost ≤ R := by linarith [cost_nonneg hi]
    have cover (S) (l : ¬Disjoint (labels j) S) (r : ¬Disjoint (reach i (distance i)) S)
        (wet : ¬labels (.fork v i a j b) ⊆ S) : across j b i a ≤ gain R i a j b S := by
      rw [swapped]
      rw [labels_fork,union_comm,←labels_fork v j i b a] at wet
      exact one_cherry hj hb hi ha sj si cj ci l r wet
    exact joint_bank (saving m R) (across_nn ..) reserve_pos m.sub (World.survives _)
      cover (sub_le_sub_right (event_mixed m.right m.left cj) _) (raw_bound m.positive nn).2
  have q := mul_le_mul_of_nonneg_right (cy_fees cond) (across_nn j b i a)
  change (θ (A.rate X)*_+(1-θ (A.rate X))*_)*_ ≤ _
  linarith only [q,h,mul_le_mul_of_nonneg_left (across_le j b hi ha).1 nn]

end
end DD.Late
