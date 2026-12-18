import RP.SF85.AucRound
namespace Rates.Desk
open Finset
variable {I X : Type} [DecidableEq I]
    {m : Desk I} {g : Rule I X} {w v : I → ℚ} {B : ℚ} {allowed : Trade I X → Prop}
    {st : Track I X} {r : Trade I X}

omit [DecidableEq I] in
theorem elapsed (m : Desk I) :
    (1+2/ε)*m.Y ≤ 3*m.step*(m.rounds:ℚ)*ε*m.Y := by
  apply mul_le_mul_of_nonneg_right _ m.volume.le
  have hd := m.duration
  norm_num [ε] at hd ⊢
  linarith only [hd]

theorem capFinal (hs : m.Safe w B allowed st) (he : st.seen=m.rounds) :
    p*totalCost st.bought ≤ (m.rounds:ℚ)*J*m.Y := by
  have h₀ := mul_nonneg Jpos.le (sum_nonneg (s:=m.keys) fun i hi =>
    mul_nonneg (hs.valid i hi).1 (m.positive i hi).le)
  have h := hs.cap
  rw [he] at h
  apply le_of_mul_le_mul_left _ m.step_pos
  linarith only [h₀,h]

theorem finalBound (hs : m.Safe w B allowed st) (he : st.seen=m.rounds) :
    p*totalCost st.bought-J*totalRefund w st.bought ≤
      (m.rounds:ℚ)*(B+5*ε*m.Y) := by
  have ht := m.nonneg hs.valid w
  have hb := capFinal hs he
  have h₂ : p*totalCost st.bought ≤ (m.rounds:ℚ)*m.Y := by
    apply hb.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left m.volume.le Jone) m.rounds_Q.le
  have hk := mul_le_mul_of_nonneg_left h₂ (mul_nonneg m.step_pos.le eps_pos.le)
  have h₃ := hs.surplus
  rw [he] at h₃
  have h₄ := mul_nonneg (mul_nonneg m.step_pos.le m.rounds_Q.le)
    (mul_nonneg eps_pos.le m.volume.le)
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℚ)<2) m.step_pos)
  linarith only [h₃,hk,ht,m.elapsed,h₄]

/-- Simultaneous opportunities: the actual trade list does not receive w or B. -/
theorem auction (hc : m.Correct g w B allowed) :
    (∀ r ∈ m.sales g, allowed r) ∧
    (m.sales g).length ≤ m.rounds*m.size ∧
    (∀ i ∈ m.keys, asked i (m.sales g) ≤ m.rounds) ∧
    p*totalCost (m.sales g) ≤ m.rounds*J*m.Y ∧
    p*totalCost (m.sales g)-J*totalRefund w (m.sales g) ≤
       m.rounds*(B+5*ε*m.Y) := by
  obtain ⟨hs,ht⟩ := finish_run hc
  refine ⟨hs.authorized,count_bound hc,?_,capFinal hs ht,finalBound hs ht⟩
  intro i hi
  have hb := hs.met i hi
  rw [ht] at hb
  apply le_of_mul_le_mul_left _ m.step_pos
  exact (le_add_of_nonneg_left (hs.valid _ hi).1).trans hb

theorem normalized (hc : m.Correct g w B allowed) :
    p*(totalCost (m.sales g)/m.rounds) ≤ J*m.Y ∧
    p*(totalCost (m.sales g)/m.rounds)-J*(totalRefund w (m.sales g)/m.rounds)
           ≤ B+5*ε*m.Y := by
  obtain ⟨_,_,_,h1,h2⟩ := auction hc
  rw [← mul_div_assoc,← mul_div_assoc,← sub_div]
  exact ⟨(div_le_iff₀ m.rounds_Q).mpr (by linarith only [h1]),
    (div_le_iff₀ m.rounds_Q).mpr (by linarith only [h2])⟩

end Rates.Desk
