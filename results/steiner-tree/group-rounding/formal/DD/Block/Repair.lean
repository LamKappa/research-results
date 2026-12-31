import DD.Block.Move
import DD.Block.Event
/-! Three windows realized in the actual port table. The top two marked
leaves need no upward connection. At their predecessor a single-leaf
join restores both service bounds, even when the old carry was positive. -/
namespace DD.Block
open KSum Finset Twig Early Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {P B C F G H I J : Branch V} {u R d : ℝ} {S : Finset V}

theorem shield (a : Rung A P B) (b : Rung A B C) (c : Rung A C F)
    (f : Rung A F G) (eu : Band u B) (ev : Band u C) (ef : Band u F)
    (m1 : B.v ∉ S) (m2 : C.v ∉ S) (m3 : F.v ∈ S)
    (down : (G.port R S).s ≤ G.charge S-d + 246/100*u) :
    P.Solid R S (d + u/100) := by
  obtain ⟨p,r⟩ := c.next_offer m2 m3
  have t := b.paid_up eu m2 ((c.low ev).trans_eq r.symm)
  rw [Branch.point,ite_eq_right m1,zero_add] at t
  have z := ((b.retreat m1 R).trans (c.retreat m2 R)).trans (f.extract m3 down)
  have cost : (B.port R S).c ≤ B.charge S-(d+u/100) := by
    linarith only [z,t,p,ef.1,ev.1,ev.2]
  have lower : (B.port R S).o ≤ (B.port R S).c := min_le_left ..
  have g := (Branch.solid_range b.good b.w0 S).1
  exact a.saved ⟨lower.trans cost,fun _ => cost.trans (le_add_of_nonneg_right g)⟩

theorem win5 (a : Rung A P B) (b : Rung A B C) (c : Rung A C F)
    (f : Rung A F G) (g : Rung A G H)
    (eu : Band u B) (ev : Band u C) (ef : Band u F) (eg : Band u G)
    (m1 : B.v ∉ S) (m2 : C.v ∉ S) (m3 : F.v ∈ S)
    (m4 : G.v ∉ S) (m5 : H.v ∈ S) (endp : H.Solid R S d) :
    P.Solid R S (d + u/100) := by
  apply shield a b c f eu ev ef m1 m2 m3
  linarith only [g.draw eg m4 m5 endp,eg.1,eg.2]

theorem win6 (a : Rung A P B) (b : Rung A B C) (c : Rung A C F)
    (f : Rung A F G) (g : Rung A G H) (h : Rung A H I)
    (eu : Band u B) (ev : Band u C) (ef : Band u F) (eg : Band u G) (eh : Band u H)
    (m1 : B.v ∉ S) (m2 : C.v ∉ S) (m3 : F.v ∈ S)
    (m5 : H.v ∉ S) (m6 : I.v ∈ S) (endp : I.Solid R S d) :
    P.Solid R S (d + u/100) := by
  apply shield a b c f eu ev ef m1 m2 m3
  have g0 := (h.low eh).trans_eq (h.next_offer m5 m6).2.symm
  exact g.float eg m5 g0 (h.draw eh m5 m6 endp)

theorem win7 (a : Rung A P B) (b : Rung A B C) (c : Rung A C F)
    (f : Rung A F G) (g : Rung A G H) (h : Rung A H I) (i : Rung A I J)
    (eu : Band u B) (ev : Band u C) (ef : Band u F) (eh : Band u H) (ei : Band u I)
    (m1 : B.v ∉ S) (m2 : C.v ∉ S) (m3 : F.v ∈ S) (m4 : G.v ∈ S)
    (m6 : I.v ∉ S) (m7 : J.v ∈ S) (endp : J.Solid R S d) :
    P.Solid R S (d + u/100) := by
  apply shield a b c f eu ev ef m1 m2 m3
  have g0 := (i.low ei).trans_eq (i.next_offer m6 m7).2.symm
  exact g.roll m4 (h.float eh m6 g0 (i.draw ei m6 m7 endp))

end
end DD.Block
