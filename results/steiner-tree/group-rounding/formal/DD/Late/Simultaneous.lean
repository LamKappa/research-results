import DD.Late.Arm
/-! Actual (untruncated) lengths of both sibling exchanges. -/
namespace DD.Late
open KSum Twig Finset Budget
noncomputable section

variable {V : Type}
def joint (i : BTree V) (a : ℝ) (j : BTree V) (b : ℝ) :=
  min (min (Early.slack i a) (Early.slack j b))
    (max 0 (max (Early.slack j b-a) (Early.slack i a-b)))
def across (i : BTree V) (a : ℝ) (j : BTree V) (b : ℝ) :=
  max 0 (min j.near (Early.slack i a - b) - distance j)

variable {i j : BTree V} {a b : ℝ}

theorem slack_bound (hi : i.Nonneg) (ha : 0 ≤ a) :
    Early.slack i a ≤ i.near := max_le (i.near_nonneg hi) (sub_le_self _ ha)

theorem joint_nn (i : BTree V) (a : ℝ) (j : BTree V) (b : ℝ) :
    0 ≤ joint i a j b :=
  le_min (le_min (le_max_left ..) (le_max_left ..)) (le_max_left ..)

theorem joint_le (i : BTree V) (a : ℝ) (j : BTree V) (b : ℝ) :
    joint i a j b ≤ Early.slack i a ∧ joint i a j b ≤ Early.slack j b :=
  ⟨(min_le_left ..).trans (min_le_left ..),(min_le_left ..).trans (min_le_right ..)⟩

theorem across_nn (i : BTree V) (a : ℝ) (j : BTree V) (b : ℝ) :
    0 ≤ across i a j b := le_max_left ..

theorem across_le (i : BTree V) (a : ℝ) (h : j.Nonneg) (hb : 0 ≤ b) :
    across i a j b ≤ Early.slack i a ∧ across i a j b ≤ j.near := by
  have x := distance_nn h
  refine ⟨max_le (le_max_left ..) ?_,max_le (j.near_nonneg h) ?_⟩
  · linarith [min_le_right j.near (Early.slack i a-b)]
  · linarith [min_le_left j.near (Early.slack i a-b)]

variable [DecidableEq V] {S : Finset V} {R : ℝ} {v : V}

theorem both_cherries (hi : i.Nonneg) (ha : 0 ≤ a) (hj : j.Nonneg) (hb : 0 ≤ b)
    (xi : i.cost ≤ R) (xj : j.cost ≤ R) (ci : cherry i) (cj : cherry j)
    (mi : ¬Disjoint (labels i) S) (mj : ¬Disjoint (labels j) S)
    (wet' : ¬labels (.fork v i a j b) ⊆ S) :
    joint i a j b ≤ gain R i a j b S := by
  have ne : S ≠ ∅ := by intro e;rw [e] at mi;simp at mi
  have il := (joint_le i a j b).1.trans (slack_bound hi ha)
  have jl := (joint_le i a j b).2.trans (slack_bound hj hb)
  rw [gain,ite_eq_right ne,route]
  apply le_min (le_max_of_le_left (il.trans (le_add_of_nonneg_left ha)))
  have w : wet S i ∨ wet S j := (wet_join ..).mp wet'
  by_cases m : wet S i
  · have p := cherry_serve ci hi xi mi m a
    rw [ite_eq_left m];split
    · rename_i n
      have q := cherry_serve cj hj xj mj n b
      have h := cherry_send ci hi xi mi m a
      have k := cherry_send cj hj xj mj n b
      refine (min_le_right ..).trans (max_le_max le_rfl ?_)
      rw [max_comm]
      exact max_le_max (sub_le_sub h q) (sub_le_sub k p)
    · exact le_max_of_le_right (by unfold near;linarith)
  · have n := w.resolve_left m
    rw [ite_eq_right m,ite_eq_left n]
    have q := cherry_serve cj hj xj mj n b
    exact le_max_of_le_right (by unfold near;linarith)

theorem one_cherry (hi : i.Nonneg) (ha : 0 ≤ a) (hj : j.Nonneg) (hb : 0 ≤ b)
    (xi : i.cost ≤ R) (xj : j.cost ≤ R) (ci : cherry i) (cj : Inner j)
    (mi : ¬Disjoint (labels i) S) (mj : ¬Disjoint (reach j (distance j)) S)
    (wet' : ¬labels (.fork v i a j b) ⊆ S) :
    across i a j b ≤ gain R i a j b S := by
  have n : S ≠ ∅ := by intro e;rw [e] at mi;simp at mi
  have il := (across_le i a hj hb).1.trans (slack_bound hi ha)
  rw [gain,ite_eq_right n,route]
  apply le_min (le_max_of_le_left (il.trans (le_add_of_nonneg_left ha)))
  have w : wet S i ∨ wet S j := (wet_join ..).mp wet'
  by_cases m : wet S i
  · rw [ite_eq_left m];split
    · rename_i k
      have q : (pair R S j b).wait ≤ distance j + b := by
        rw [pair,Port.edge_wait]
        exact add_le_add (station hj cj xj k mj) le_rfl
      have p := cherry_send ci hi xi mi m a
      apply max_le_max le_rfl
      exact le_max_of_le_left (by linarith [min_le_right j.near (Early.slack i a-b)])
    · have p := cherry_serve ci hi xi mi m a
      exact le_max_of_le_right (by unfold near;linarith)
  · have k := w.resolve_left m
    rw [ite_eq_right m,ite_eq_left k]
    have q := station hj cj xj k mj
    apply max_le_max le_rfl
    rw [pair,Port.edge_wait,near]
    linarith [min_le_left j.near (Early.slack i a-b)]

end
end DD.Late
