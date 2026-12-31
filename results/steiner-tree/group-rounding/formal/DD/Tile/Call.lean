import DD.Tile.Activation
namespace DD.Tile.Signal
open Kind Term Page
noncomputable section

def mheight (b : Geo) (rgt : Bool) := if rgt then b.y else b.x
def length (b : Geo) (rgt : Bool) := if rgt then b.v else b.u
def reach (b : Geo) (rgt : Bool) := b.d - (if rgt then b.u else b.v)

theorem pulse {s : ℕ → ℝ} {T R D : ℝ} {l : Job.Label} {rgt : Bool}
    (k : l.Legal) (h : (side rgt).Stamped s T R 0)
    (h0 : 0 ≤ R) (bound : max 0 D ≤ R) (dm : max 0 D ≤ d.eval s)
    (ht : (foot rgt).eval s = T) (hr : (rem rgt).eval s = R)
    (hd : (dist rgt).eval s = D) (hp : (atom (channel rgt)).eval s = max 0 D)
    (paidOut : (act rgt).eval s = l.net T R D) :
    (request l rgt).Live s := by
  have a : (side rgt).Stamped s ((foot rgt).eval s) ((rem rgt).eval s) (eval s 0) := by
    rwa [ht,hr,ev_zero]
  have hfact := a.live
  have pp := Job.Label.data_floor (d:=D) k h0 h
  simp only [request,join_live,pos,cap_live,ev_zero,hp,hd]
  refine ⟨⟨⟨hfact,True.intro,dm⟩,?_⟩,?_⟩
  · simp only [facts_live,List.forall_mem_cons,List.not_mem_nil,false_implies,
      ev_sub,hr,floor,floor2,Pane.eval_mult,ev_scale,hp,paidOut]
    exact ⟨sub_nonneg.mpr bound,sub_nonneg.mpr pp.1,sub_nonneg.mpr pp.2,fun _ => True.intro⟩
  · rw [two_live]
    simp only [sign,alt,paid,ev_sub,ev_neg,ev_scale,hr,hd,hp,paidOut,
      Pane.Stamped.pay h,l.fee_mul,Rat.cast_natCast]
    unfold Job.Label.net
    split
    · rename_i h₁;right
      exact ⟨by linarith,sub_nonneg.mpr le_rfl⟩
    · rename_i h₁;left
      exact ⟨by linarith,sub_nonneg.mpr le_rfl⟩

namespace Read
variable {s : ℕ → ℝ} {b : Geo} (h : Read s b)
include h
theorem leg (addr : Bool) : (foot addr).eval s = mheight b addr ∧
    (rem addr).eval s = length b addr ∧ (dist addr).eval s = reach b addr := by
  cases addr <;> simp [dist,rem,foot,mheight,length,reach,h.xE,h.yE,h.uE,h.vE,h.dE]
theorem pressure_bound (m : b.Legal) (addr : Bool) :
    0 ≤ length b addr ∧ max 0 (reach b addr) ≤ length b addr ∧
    max 0 (reach b addr) ≤ d.eval s := by
  have z := (Geo.Legal.dk b).trans (Geo.Legal.kuv b)
  cases addr <;> simp only [reach,length,h.dE,Bool.false_eq_true,ite_false,ite_true] <;>
    refine ⟨by linarith [m.u0,m.v0],max_le (by linarith [m.u0,m.v0]) (by linarith),
      max_le m.d0 (by linarith [m.u0,m.v0])⟩
end Read

end
end DD.Tile.Signal
