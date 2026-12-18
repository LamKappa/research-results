import RP.SF85.AucReplyGrid
namespace Rates
open Finset

/-- Information returned by the public search. A miss is accompanied by one
direction computed on that same public price vector. -/
structure Server (I X : Type) where
  test : (I → ℚ) → Option (Trade I X)
  level : (I → ℚ) → I → ℚ

namespace Desk
variable {I X : Type} [DecidableEq I] (m : Desk I) (b : Server I X)

def publicAt (s : I → ℚ) (i : I) := if i ∈ m.keys then s i else 0
def request (s : I → ℚ) : Action I X :=
  match b.test s with
  | some r => .decrease r
  | none => .increase (m.setRate (b.level s))
def update (s : I → ℚ) := m.request b (m.publicAt s)
def result := m.sales (m.update b)

theorem public_eq {s : I → ℚ} {i : I} (h : i ∈ m.keys) : m.publicAt s i=s i := ite_eq_left h
theorem public_prices {s : I → ℚ} (hs : pricesOK m s) : pricesOK m (m.publicAt s) :=
  fun i hi => by rw [public_eq _ hi];exact hs _ hi

structure Works (w : I → ℚ) (B : ℚ) (allowed : Trade I X → Prop) : Prop where
  far : ∀ i,m.far i=false
  cap : m.tight w
  sells : ∀ s,pricesOK m s → ∀ z,b.test s=some z → m.Used s z ∧ allowed z
  misses : ∀ s,pricesOK m s → b.test s=none →
    m.Weights (b.level s) ∧ (∑ i ∈ m.keys,(s i*m.y i-J*w i)*b.level s i) ≤ B

variable {m b} {w : I → ℚ} {B : ℚ} {allowed : Trade I X → Prop}
theorem response (h : Works m b w B allowed) :
    m.Correct (m.update b) w B allowed := by
  refine ⟨?_,h.cap,?_⟩
  · intro s hs t ht
    unfold update request at ht
    cases hz : b.test (m.publicAt s) with
    | none => rw [hz] at ht; cases ht
    | some z =>
      rw [hz] at ht
      cases ht
      obtain ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,h₆⟩ := h.sells _ (m.public_prices hs) _ hz
      refine ⟨⟨h₁,h₂,h₃,?_,?_⟩,?_,h₆⟩
      · intro i hi
        rw [← public_eq m (s:=s) (h₁ hi)]
        exact h₄ i hi
      · exact h₅.trans_eq (sum_congr rfl fun i hi =>
          by rw [public_eq m (h₁ hi)])
      simp only [Remote,farVolume,h.far,Bool.false_eq_true,ite_false,sum_const_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) ppos.le) h₃
  intro s hs v hv
  unfold update request at hv
  cases hz : b.test (m.publicAt s) with
  | some z => rw [hz] at hv; cases hv
  | none =>
    rw [hz] at hv
    cases hv
    obtain ⟨h₁,h₂⟩ := h.misses _ (m.public_prices hs) hz
    have ha : m.Admitted s (b.level (m.publicAt s)) w B := by
      unfold Admitted
      simp only [fee,h.far,Bool.false_eq_true,ite_false,sum_const_zero,add_zero]
      refine le_trans (le_of_eq ?_) h₂
      apply sum_congr rfl
      intro i hi
      rw [public_eq m hi,ideal,ite_eq_right (show ¬m.far i=true by rw [h.far];decide)]
    exact m.round_reply hs h.cap h₁ (fun i _ he => by rw [h.far] at he; contradiction) ha

theorem accumulated (h : Works m b w B allowed) :
    let xs := m.result b
    let R := m.rounds
    (∀ z ∈ xs, allowed z) ∧ xs.length ≤ R*m.size ∧
    (∀ i ∈ m.keys, asked i xs ≤ R) ∧
    p*(totalCost xs/R) ≤ J*m.Y ∧
    p*(totalCost xs/R)-J*(totalRefund w xs/R) ≤ B+5*ε*m.Y :=
  ⟨(auction (response h)).1,(auction (response h)).2.1,(auction (response h)).2.2.1,
    normalized (response h)⟩

end Desk
end Rates
