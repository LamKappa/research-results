import DD.Late.Product
import DD.Late.TwoFees
import DD.Late.Simultaneous

namespace DD.Late
open Clock Finset KSum Price Twig Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {i j : BTree V} {a b R : ℝ} {v : V}
  {A : World V ι}

theorem event_cherries (m : A.Region i) (n : A.Region j) (ci : cherry i) (cj : cherry j) :
    full4 - 2*s*(A.extra i+A.extra j) ≤ A.last (together (labels i) (labels j)) := by
  obtain ⟨v,u,w,r,t,rfl⟩ := cherry_eq ci
  obtain ⟨v',u',w',r',t',rfl⟩ := cherry_eq cj
  have h := cherries (A:=A) (a:=u) (b:=w) (c:=u') (d:=w')
    m.left.rep m.right.rep n.left.rep n.right.rep
  simpa only [World.extra,World.rate,labels_fork,labels_tip,singleton_union] using h

theorem event_mixed (m : A.Region i) (n : A.Region j) (ci : cherry i) :
    (2*δ-δ₃) - s*A.extra i ≤ A.last (together (labels i) (reach j (distance j))) := by
  obtain ⟨v,u,w,r,t,rfl⟩ := cherry_eq ci
  obtain ⟨c,hc⟩ := (reach_iff j (distance j)).mpr le_rfl
  have z := n.sub (reach_sub _ _ hc)
  have ev := mixed_cherry (A:=A) (a:=u) (b:=w) m.left.rep m.right.rep z
  simp only [World.extra,World.rate,labels_fork,labels_tip,singleton_union]
  refine ev.trans (A.night_le (ev_zero ..) (ev_zero ..) ?_)
  intro S _
  apply mul_le_mul_of_nonneg_left _ (live_nn ..).1
  rw [live_comm,live_comm (reach ..)]
  exact live_mono _ (singleton_subset_iff.mpr hc)

theorem cc_support (m : A.Region (.fork v i a j b)) (ci : cherry i) (cj : cherry j)
    (sz : (.fork v i a j b : BTree V).cost ≤ R) :
    let X := BTree.fork v i a j b
    (A.slice X*(29/1000)+(1-A.slice X)*(50/1000))*joint i a j b ≤
      rebate A R i a j b (A.rate X) + 2/3*(A.extra i*Early.slack i a + A.extra j*Early.slack j b) := by
  intro X
  have hi := m.left.legal
  have hj := m.right.legal
  have ha := m.legal.2.1
  have hb := m.legal.2.2.2
  have zero : quota (A.rate X) i j = reserve := by
    rw [quota,send,(inner_iff i).mpr (cherry_inner ci),(inner_iff j).mpr (cherry_inner cj)]
    rfl
  have l0 : 0 ≤ A.extra i := Δ_pos _
  have r0 : 0 ≤ A.extra j := Δ_pos _
  have rate : 2*Δ (A.rate X) ≤ A.extra i+A.extra j := by
    have l := Δ_mono m.left.positive (A.upper_left v i j a b)
    have r := Δ_mono m.right.positive (A.upper_right v i j a b)
    change 2*Δ (A.rate (.fork v i a j b)) ≤ Δ (A.rate i)+Δ (A.rate j)
    linarith
  have h :
      max 0 (ccr (A.rate X) (A.extra i+A.extra j))*joint i a j b ≤
        rebate A R i a j b (A.rate X) := by
    rw [rebate,zero]
    rcases max_choice 0 (ccr (A.rate X) (A.extra i+A.extra j)) with z|z
    · rw [z,zero_mul];exact ((saving m R).available reserve_pos).1
    rw [z]
    have x : i.cost+a+j.cost+b ≤ R := sz
    have si : i.cost ≤ R := by linarith [cost_nonneg hj]
    have sj : j.cost ≤ R := by linarith [cost_nonneg hi]
    exact joint_bank (saving m R) (joint_nn ..) reserve_pos m.sub (World.survives _)
      (fun _ l r t => both_cherries hi ha hj hb si sj ci cj l r t)
      (sub_le_sub_right (event_cherries m.left m.right ci cj) _)
      (raw_bound m.positive (add_nonneg l0 r0)).1
  have e := mul_le_mul_of_nonneg_right (cc_fees rate) (joint_nn i a j b)
  change (θ (A.rate X)*_+(1-θ (A.rate X))*_)*_ ≤ _
  linarith only [e,h,mul_le_mul_of_nonneg_left (joint_le i a j b).1 l0,
    mul_le_mul_of_nonneg_left (joint_le i a j b).2 r0]

theorem cy_support (m : A.Region (.fork v i a j b)) (ci : cherry i) (cj : Inner j)
    (sz : (.fork v i a j b : BTree V).cost ≤ R) :
    let X := BTree.fork v i a j b
    (A.slice X*(54/100*e)+(1-A.slice X)*(2*e))*across i a j b ≤
      A.bank (gain R i a j b) reserve + 2/3*(A.extra i*Early.slack i a) := by
  intro X
  have hi := m.left.legal
  have hj := m.right.legal
  have ha := m.legal.2.1
  have hb := m.legal.2.2.2
  have cond : Δ (A.rate X) ≤ A.extra i :=
    Δ_mono m.left.positive (A.upper_left v i j a b)
  have nn := (Δ_pos _).trans cond
  have h : max 0 (cyr (A.rate X) (A.extra i))*across i a j b ≤
        A.bank (gain R i a j b) reserve := by
    rcases max_choice 0 (cyr (A.rate X) (A.extra i)) with z|z
    · rw [z,zero_mul];exact ((saving m R).available reserve_pos).1
    rw [z]
    have x : i.cost+a+j.cost+b ≤ R := sz
    have si : i.cost ≤ R := by linarith [cost_nonneg hj]
    have sj : j.cost ≤ R := by linarith [cost_nonneg hi]
    exact joint_bank (saving m R) (across_nn ..) reserve_pos m.sub (World.survives _)
      (fun _ l r t => one_cherry hi ha hj hb si sj ci cj l r t)
      (sub_le_sub_right (event_mixed m.left m.right ci) _) (raw_bound m.positive nn).2
  have q := mul_le_mul_of_nonneg_right (cy_fees cond) (across_nn i a j b)
  change (θ (A.rate X)*_+(1-θ (A.rate X))*_)*_ ≤ _
  linarith only [q,h,mul_le_mul_of_nonneg_left (across_le i a hj hb).1 nn]

end
end DD.Late
