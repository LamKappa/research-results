import DD.Block.Inherit
import DD.Block.Interval
namespace DD.Block
open KSum Finset Twig Early Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
    {X Y Z : Branch V} {u R d f : ℝ} {S : Finset V}
namespace Rung
variable (h : Rung A X Y)
include h

theorem low (r : Band u X) : 87/100*u ≤ X.r := by
  rw [h.carry_eq];exact (arithmetic h.leaf r.1 r.2).1

theorem price (r : Band u X) : X.x ≤ 223/100*u := (arithmetic h.leaf r.1 r.2).2.1

theorem top (r : Band u X) : X.length ≤ 4*u := by
  rw [Branch.length];linarith only [h.price r,r.1,r.2]

theorem under (r : Band u X) : Y.r ≤ 113/100*u := by
  linarith only [r.1,r.2,(abs_le.mp h.length).2]

theorem next_offer (e : X.v ∉ S) (m : Y.v ∈ S) :
    X.charge S = Y.charge S + X.w ∧ X.carry S = X.r := by
  rw [h.eqF,h.eqY,Branch.point,ite_eq_right e,spend,ite_eq_left e,Branch.cross,
    ite_eq_right (not_not.mpr m),zero_add,min_eq_left h.short]
  exact ⟨rfl,rfl⟩

theorem free (m : X.v ∈ S) :
    X.charge S = X.point S + Y.charge S + X.w := by
  rw [h.eqF,spend,ite_eq_right (not_not.mpr m)]

theorem paid_up (r : Band u X) (m : Y.v ∉ S) (z : 87/100*u ≤ Y.carry S) :
    X.point S + Y.charge S + 87/100*u ≤ X.charge S := by
  have w : 87/100*u ≤ X.w := by linarith only [r.1,r.2]
  rw [h.eqF]
  apply add_le_add le_rfl
  rw [spend,Branch.cross,ite_eq_left m]
  split
  · exact le_min w (le_min (w.trans h.short) z)
  · exact w

theorem advance (R : ℝ) (S : Finset V) : (X.port R S).s ≤
    X.point S + (Y.port R S).s + X.w := by
  rw [h.port_eq]
  exact add_le_add ((min_le_right ..).trans (add_le_add (can_open (X:=X) R S) le_rfl)) le_rfl

theorem retreat (m : X.v ∉ S) (R : ℝ) : (X.port R S).c ≤ (Y.port R S).c := by
  rw [h.port_eq]
  have k : ((Twig.table R S (.tip X.v)).edge X.x).c = 0 := by
    simp [Twig.table,m,Port.edge]
  apply (min_le_left ..).trans
  rw [k,zero_add]

theorem draw (r : Band u X) (m : X.v ∉ S) (k : Y.v ∈ S)
    (p : Y.Solid R S d) : (X.port R S).s ≤ X.charge S-d + 223/100*u := by
  rw [h.port_eq,(h.next_offer m k).1]
  have s : ((Twig.table R S (.tip X.v)).edge X.x).s = X.x := by
    simp [Twig.table,m,Port.edge]
  refine (add_le_add (min_le_left ..) le_rfl).trans ?_
  rw [s]
  linarith only [p.open_le,h.price r]

theorem float (r : Band u X) (m : Y.v ∉ S) (z : 87/100*u ≤ Y.carry S)
    (a : (Y.port R S).s ≤ Y.charge S-d + 223/100*u) :
    (X.port R S).s ≤ X.charge S-d + 246/100*u := by
  linarith only [a,h.advance R S,h.paid_up r m z,r.2]

theorem roll (m : X.v ∈ S) (a : (Y.port R S).s ≤ Y.charge S-d + f) :
    (X.port R S).s ≤ X.charge S-d + f := by
  linarith only [a,h.advance R S,h.free m]

theorem extract (m : X.v ∈ S) (a : (Y.port R S).s ≤ Y.charge S-d + f) :
    (X.port R S).c ≤ X.charge S-d + f-X.w := by
  have claim : (X.port R S).c ≤ X.point S+(Y.port R S).s := by
    rw [h.port_eq]
    exact (min_le_right ..).trans
      ((min_le_right ..).trans (add_le_add (can_open (X:=X) R S) le_rfl))
  linarith only [claim,a,h.free m]

end Rung
end
end DD.Block
