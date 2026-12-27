import Candidate.Offline2087.RealRoute
import Candidate.Offline2087.Rounds
namespace Offline2087.Blocks.Region
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {b : Region C V} {g : Routes C V} {q : Post C V} {u : List Nat}
    {i j : C} {x y : V} {e : Edge V} {B K M N : Nat}

theorem allowance {P D m F : Rat} (pm : P≤2*precision*F) (dm : D≤2*P)
    (pn : 0≤P) (dn : 0≤D) (_fn₀ : 0≤F) (top : m≤bucket) :
    Tail.main*F + Tail.allowance m D P ≤ targetGamma*F := by
  have t := Rat.mul_le_mul_of_nonneg_right top (Rat.add_nonneg dn pn)
  unfold Tail.allowance Tail.main precision targetGamma bucket at *
  grind

theorem unscale {A L F P D m z : Rat} (pos : 0<z) (one : F*z=1)
    (a : L*z + A*z ≤ Tail.main + Tail.allowance m (D*z) (P*z)-2*m*(P*z))
    (b : Tail.main*F+Tail.allowance m D P≤targetGamma*F) :
    A + m*(2*P)≤targetGamma*F-L := by
  have bill := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt pos)
  have k : Tail.main*F*z=Tail.main := by rw [Rat.mul_assoc,one,Rat.mul_one]
  apply Rat.le_of_mul_le_mul_right _ pos
  unfold Tail.allowance at *
  grind

namespace Given
variable (h : b.Given g N M B)
include h

theorem direct {w : Paint C V} (small : b.P≤2*precision*Blocks.total b.f g)
    (top : (M:Rat)≤bucket) (paid : 0<Blocks.total b.f g)
    (z : (b.town (b.vector g)).Complete w (b.town (b.vector g)).quota) :
    let t := b.finish (target b.f g) (mapRide b.project w)
    Fits b.f b.area b.p g t ∧ Attains b.f g t targetGamma := by
  let u := b.vector g
  let k := b.scale u
  have cost : b.volume u=Blocks.total b.f g := h.whole
  have inv : 0<k := Rat.inv_pos.mpr (by rw [cost];exact paid)
  have eq : Blocks.total b.f g*k=1 := by
    unfold k scale;rw [cost];exact Rat.mul_inv_cancel _ (Rat.ne_of_gt paid)
  have nn : 0≤b.D := by
    have t := b.f.d.pos b.center b.far;unfold D;grind
  have cap := allowance small h.setup.span b.posP nn (Rat.le_of_lt paid)
    (Rat.le_trans (Rat.natCast_le_natCast.mpr h.grid.bands) top)
  apply h.simulate (direct_more z)
  intro i
  have f := z.bill i
  rw [h.clock,actual_bill,Town.quota] at f
  have t : (b.town u).price=b.P*k := h.setup.tree_price (b.scale_ok u)
  change spentBefore b.f g i*k + b.raw (mapRide b.project w) i*k ≤
    Tail.main+Tail.allowance (b.f.labels.length:Rat) (b.D*k) (b.town u).price-
      2*(b.f.labels.length:Rat)*(b.town u).price at f
  rw [t] at f
  exact unscale inv eq f cap

end Given
end Offline2087.Blocks.Region
