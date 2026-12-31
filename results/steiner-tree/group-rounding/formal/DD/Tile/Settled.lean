import DD.Tile.Arrears
import DD.Tile.MonoGate
import DD.Tile.Finite
/-! End-to-end real transfer for the unary nominal rows. -/
namespace DD.Tile.Signal
open Kind Term Page
noncomputable section

variable {s : ℕ → ℝ} {b : Geo} {a : Job} {f : Bool}
namespace State
variable (h : State a b f s) (m : Solo a b f)
include h m

theorem unary_live : (unary a).Live s := by
  rw [unary,join_live,join_live,join_live,join_live,join_live]
  exact ⟨⟨⟨⟨⟨h.common_live m.toMeasured,h.orientation m⟩,h.go_live m⟩,
    h.spread_live m.mono m.toMeasured.toLegal⟩,h.income m⟩,h.sub_live m⟩

theorem repay :
    eval s (((ce+(if a.j == C then ce3 else 0))*a.share) • stop a) =
      (Price.e + (if a.j == C then Price.e₃ else 0))*a.share*a.second b := by
  have eq : (ce:ℝ) = Price.e := change_units.2.2.2.2.2.2.2.2.2.2.1
  have eq' : (ce3:ℝ) = Price.e₃ := change_units.2.2.2.2.2.2.2.2.2.2.2.1
  rw [ev_scale,h.stop_value m,Rat.cast_mul,Rat.cast_add,eq]
  split
  · rw [eq']
  · rw [Rat.cast_zero]

theorem unary_bill :
    eval s (singleCost a) = a.unaryValue b f - Price.margin*a.shapeError b := by
  obtain ⟨_,_,_,_,_,_,_,_,hc,hd,he,_,_,hm,_,hf⟩ := change_units
  have scale : (((if a.lo then 45/1000 else 40/1000):ℚ):ℝ) =
      (if a.lo then Price.turn' else Price.turn) := by
    split <;> norm_num [Price.turn,Price.turn']
  unfold singleCost Job.unaryValue
  rw [ev_sub,ev_scale,h.spread_out m.mono,hf]
  simp only [ev_add,ev_scale,h.basic_value m.toMeasured (fun _ => m.leaf),
    h.sub_value m,h.xE,hm,scale,h.m27 m.mono]
  rw [eval_ite,eval_ite (p:=a.third),eval_ite (p:=a.hi),eval_ite (p:=a.relay),
    eval_ite (p:=moneyFlag a)]
  rw [h.m43 m.mono,h.repay m,h.income_value m.mono]
  simp only [ev_scale,h.m25 m.mono,he,ev_zero,ev_sub,ev_add,h.toRead.eH,Rat.cast_add,hc,
    hd,h.m28 m.mono,eval_ite,h.v11,h.vE]
  by_cases c : a.j == C <;> norm_num [c,he]

end State

theorem unary_bound (ok : Fan.Fact a) (m : Solo a b f) :
    Price.margin*a.shapeError b ≤ a.unaryValue b f := by
  obtain ⟨s,h⟩ := state m.toMeasured f
  have e := ok s h.cone
  rw [page,bill,ite_eq_left m.mono,ite_eq_left m.mono,h.unary_bill m] at e
  exact sub_nonneg.mp (e (h.unary_live m))
end
end DD.Tile.Signal
