import DD.Block.Chain

/-! Ten consecutive regular forks. All swings use just one fixed
pattern at a time, so no compatibility assumption on adjacent
candidate swings enters the summation. -/
namespace DD.Block
open KSum Finset Budget Clock Twig
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
   {X0 : Branch V} {R c0 : ℝ} {f : Finset V → ℝ}

set_option maxHeartbeats 1200000 in
theorem ten (d0 : Chain A R f 10 X0 c0) : Success A R f X0 c0 X0.w := by
  obtain ⟨X1,c1,h0,d1,p0⟩ := d0.pop
  obtain ⟨X2,c2,h1,d2,p1⟩ := d1.pop
  obtain ⟨X3,c3,h2,d3,p2⟩ := d2.pop
  obtain ⟨X4,c4,h3,d4,p3⟩ := d3.pop
  obtain ⟨X5,c5,h4,d5,p4⟩ := d4.pop
  obtain ⟨X6,c6,h5,d6,p5⟩ := d5.pop
  obtain ⟨X7,c7,h6,d7,p6⟩ := d6.pop
  obtain ⟨X8,c8,h7,d8,p7⟩ := d7.pop
  obtain ⟨X9,c9,h8,d9,p8⟩ := d8.pop
  obtain ⟨X10,c10,h9,d10,p9⟩ := d9.pop
  obtain ⟨raw,paid⟩ := d0.output
  by_cases close : X0.w/1000000 ≤ c0
  · exact ⟨f,raw,by linarith only [close]⟩
  have u := h0.w0
  have t0 := selfTrack X0.w
  have t1 := t0.next h0.next
  have e1 : Band X0.w X1 := t1.restrict (by decide) u
  have t2 := t1.next h1.next
  have e2 : Band X0.w X2 := t2.restrict (by decide) u
  have t3 := t2.next h2.next
  have e3 : Band X0.w X3 := t3.restrict (by decide) u
  have t4 := t3.next h3.next
  have e4 : Band X0.w X4 := t4.restrict (by decide) u
  have t5 := t4.next h4.next
  have e5 : Band X0.w X5 := t5.restrict (by decide) u
  have t6 := t5.next h5.next
  have e6 : Band X0.w X6 := t6.restrict (by decide) u
  have t7 := t6.next h6.next
  have e7 : Band X0.w X7 := t7.restrict (by decide) u
  have t8 := t7.next h7.next
  have e8 : Band X0.w X8 := t8.restrict (by decide) u
  have n1 : c1 < X0.w/1000000 := by linarith only [p0,h0.reward_nonneg,lt_of_not_ge close]
  rw [p1] at n1
  obtain ⟨q1,n2⟩ := clear_step h1 h2 e1 e2 n1 d2.output.2
  rw [p2] at n2
  obtain ⟨q2,n3⟩ := clear_step h2 h3 e2 e3 n2 d3.output.2
  rw [p3] at n3
  obtain ⟨q3,n4⟩ := clear_step h3 h4 e3 e4 n3 d4.output.2
  rw [p4] at n4
  obtain ⟨q4,n5⟩ := clear_step h4 h5 e4 e5 n4 d5.output.2
  rw [p5] at n5
  obtain ⟨q5,n6⟩ := clear_step h5 h6 e5 e6 n5 d6.output.2
  rw [p6] at n6
  obtain ⟨q6,n7⟩ := clear_step h6 h7 e6 e7 n6 d7.output.2
  rw [p7] at n7
  obtain ⟨q7,_⟩ := clear_step h7 h8 e7 e8 n7 d8.output.2
  have cases4 := choose h1.first h2.first h3.first h4.first h5.first h6.first h7.first h8.first h9.first
    q1 q2 q3 q4 q5 q6 q7
  rcases cases4 with ch|ch|ch|ch
  · refine count raw paid u ch ?_
    intro S seen left mid last
    simp only [insert_subset_iff,singleton_subset_iff] at seen
    have done := win5 h4 h5 h6 h7 h8 e5 e6 e7 e8
      left mid seen.1 last seen.2 (d9.output.1 S)
    exact h0.saved (h1.saved (h2.saved (h3.saved (done).soft).soft).soft).soft
  · refine count raw paid u ch ?_
    intro S seen left mid last
    simp only [insert_subset_iff,singleton_subset_iff] at seen
    have done := win6 h3 h4 h5 h6 h7 h8 e4 e5 e6 e7 e8
      left mid seen.1 last seen.2 (d9.output.1 S)
    exact h0.saved (h1.saved (h2.saved (done).soft).soft).soft
  · refine count raw paid u ch ?_
    intro S seen left mid last
    simp only [insert_subset_iff,singleton_subset_iff] at seen
    have done := win7 h2 h3 h4 h5 h6 h7 h8 e3 e4 e5 e7 e8
      left mid seen.1 seen.2.1 last seen.2.2 (d9.output.1 S)
    exact h0.saved (h1.saved (done).soft).soft
  · refine count raw paid u ch ?_
    intro S seen left mid last
    simp only [insert_subset_iff,singleton_subset_iff] at seen
    have done := win6 h0 h1 h2 h3 h4 h5 e1 e2 e3 e4 e5
      left mid seen.1 last seen.2 (d6.output.1 S)
    exact done
end
end DD.Block
