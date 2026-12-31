import RP.SF165.Rate.Graph.Ceiling
import RP.SF165.Rate.Graph.Extras

/-! The two complementary real purchases are bounded by the same price.
Their arithmetic mean funds the declared down payment on each edge. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {V E D : Type} [DecidableEq D] [Fintype D] [DecidableEq E]
  {F A P : Finset E} {s : E → Mask D} {R : Finset D}
  {h : ↥A} {g : Net V E D} {B I : Finset (Mask D)}
  {fee : Mask D → ℚ} {w : E → ℚ} {L : ℚ}
  {q : Bool → Bid E D} {T : Finset ↥A} {W : Submodule Bit (Mask D)}

def idleRate (q : Bool → Bid E D) (e : E) :=
  (unspent (q false).buy e+unspent (q true).buy e)/2

omit [DecidableEq D] [Fintype D] in
theorem idle_full {e : E} (he : ∀ b,e ∉ (q b).buy) : idleRate q e=1 := by
  norm_num [idleRate,unspent,he]

theorem Duplex.unused (d : Duplex g P F s R A h W B T q)
    (e : E) (he : e ∈ F) :
    down (labels R s A) h W (clip R (s e)) ≤ idleRate q e := by
  unfold down
  split
  next hx =>
    refine le_of_eq (idle_full ?_).symm
    rcases hx with h₀|⟨i,hi,hb⟩
    · exact fun b hm => (in_pool.mp ((d.pay b).support hm)).2 h₀
    exact (d.cases e he i hi.symm).2.2.1 hb
  split
  next hx =>
    obtain ⟨i,hi,hf⟩ := hx
    have hs := (d.cases e he i hi.symm).2.1 hf
    by_cases h : e ∈ (q true).buy <;> norm_num [idleRate,unspent,hs,h]
  exact div_nonneg (add_nonneg (unspent_range _ _).1 (unspent_range _ _).1) (by norm_num)

theorem Duplex.spare (d : Duplex g P F s R A h W B T q)
    (e : E) (he : e ∈ F) (i : ↥A) (hi : clip R (s e)=labels R s A i) (ht : i ∈ T) :
    idleRate q e=1 := idle_full ((d.cases e he i hi).2.2.2 ht)

theorem Duplex.income (d : Duplex g P F s R A h W B T q)
    (hw : ∀ e ∈ F,0 ≤ w e) (hc : Ceiling F s R I fee w L) (hs : B ⊆ I) :
    (∑ i ∈ B,fee i)+(∑ e ∈ F,w e*down (labels R s A) h W (clip R (s e))) ≤ L := by
  have he : (∑ e ∈ F,w e*down (labels R s A) h W (clip R (s e)))*2 ≤
      (∑ e ∈ F,w e*unspent (q false).buy e)+(∑ e ∈ F,w e*unspent (q true).buy e) := by
    rw [sum_mul,←sum_add_distrib]
    apply sum_le_sum
    intro e he
    rw [mul_assoc,←mul_add]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num : (0:ℚ)<2)).mp
      (d.unused e he)) (hw e he)
  linarith only [he,(d.pay false).price hc hs,(d.pay true).price hc hs]

end
end R65.Rate.Graph
