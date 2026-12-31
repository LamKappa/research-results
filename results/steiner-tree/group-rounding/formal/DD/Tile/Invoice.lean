import DD.Tile.Pair
import DD.Tile.Finite

namespace DD.Tile.Signal
open Kind Term Page
noncomputable section
variable {s : ℕ → ℝ} {b : Geo} {a : Job} {f : Bool}

namespace State
variable (h : State a b f s)
include h
theorem debt :
    eval s (pathPrice a) = a.pathDebit b := by
  have rate : eval s (lack a) = a.transitLoss b := by
    have e : (ce:ℝ) = Price.e := change_units.2.2.2.2.2.2.2.2.2.2.1
    have e' : (ce3:ℝ) = Price.e₃ := change_units.2.2.2.2.2.2.2.2.2.2.2.1
    rw [lack,Job.transitLoss]
    split
    · rw [ev_scale,h.toRead.eg,Rat.cast_mul,Rat.cast_add,e]
      split
      · rw [Rat.cast_zero]
      · rw [e']
    · rfl
  simp only [pathPrice,Job.pathDebit,eval_ite,ev_scale,ev_add,h.toRead.ew,h.toRead.eW,rate]
  push_cast;rw [one_div,inv_mul_eq_div]

theorem lowerCharge (u : ¬a.unary) :
    eval s (lowMoney a) = if a.ty == Z then
      (if a.i == Z then Price.δ₃*min b.g (b.u/2) else 0) -
        Price.δ₃*max 0 (a.lowCharge b) else 0 := by
  have d3 : (cd3:ℝ) = Price.δ₃ := change_units.2.2.2.2.2.2.2.2.2.1
  simp only [lowMoney,eval_ite,ev_sub,ev_scale,h.d23 u,h.d25 u,d3,ev_zero]

theorem cherryCharge (u : ¬a.unary) :
    eval s (cherryMoney a) = a.chargeC b := by
  simp only [cherryMoney,Job.chargeC,eval_ite,ev_add,ev_zero,ev_scale,
    h.d29 u,h.d30 u,h.d31 u,h.d34 u,h.oE]
  have q : (((if a.ty == N then 29/1000 else 50/1000):ℚ):ℝ) =
      if a.ty == N then 29/1000 else 50/1000 := by split <;> push_cast <;> rfl
  rw [q];push_cast;rfl

theorem claim_eval (m : Twin a b) :
    eval s (claim a) = a.across b := by
  have q : (((if a.ty == Z then 2*ce else 54/100*ce):ℚ):ℝ) =
      (if a.ty == Z then 2*Price.e else 54/100*Price.e) := by
    have e : (ce:ℝ) = Price.e := change_units.2.2.2.2.2.2.2.2.2.2.1
    split <;> push_cast <;> rw [e]
  have e : (ce:ℝ) = Price.e := change_units.2.2.2.2.2.2.2.2.2.2.1
  simp only [claim,Job.across,eval_ite,ev_zero,ev_add,ev_scale,
    h.d36 m.dual,h.d38 m.dual,h.d42 m.dual,h.toRead.eG,h.toRead.eH,(h.targets m).1]
  rw [q];push_cast;rw [e]

theorem twin_bill (m : Twin a b) : eval s (doubleCost a) =
    a.dualValue b - Price.margin*b.y := by
  unfold doubleCost Job.dualValue
  have eq : (cF:ℝ) = Price.margin := change_units.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [ev_sub,ev_scale,h.yE,eq]
  simp only [ev_add,ev_sub,h.basic_value m.toMeasured (fun u => (m.dual u).elim),
    h.lowerCharge m.dual,h.cherryCharge m.dual,h.debt,h.claim_eval m,
    h.arm_eval m.dual,eval_ite,h.leftFee,ev_zero]
end State

theorem twin_bound (ok : Fan.Fact a) (m : Twin a b) :
    Price.margin*b.y ≤ a.dualValue b := by
  obtain ⟨s,h⟩ := state m.toMeasured false
  have e := ok s h.cone
  rw [page,bill,ite_eq_right m.dual,ite_eq_right m.dual,h.twin_bill m] at e
  exact sub_nonneg.mp (e (h.all_live m))

end
end DD.Tile.Signal
