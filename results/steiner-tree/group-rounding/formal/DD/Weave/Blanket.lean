import DD.Weave.ReachPlus
import DD.Weave.Duo
import DD.Weave.Adjacent
import DD.Weave.Dual

namespace DD.Weave
open KSum Price Early Budget Twig Tile Tile.Kind
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
    {a : Job} {b : Geo} {c : Site V} {p L : ℝ} {n : Note}

theorem Setting.no_area (s : Setting A c a b) (m : a.split) (t : a.newTurn)
    (o : ¬0 < c.o) : balance A a b c := by
  refine s.split_sum m (one_wing s.twins.l false m s.config)
    (one_wing s.twins.r true m s.config) ?_
  have l := ((Order.route a false).scale_le c.i).2
  have r := ((Order.route a true).scale_le c.j).2
  have lw := mul_le_of_le_one_left (show 0 ≤ west c from le_max_left ..) (l.1.trans l.2)
  have rw := mul_le_of_le_one_left (show 0 ≤ east c from le_max_left ..) (r.1.trans r.2)
  have z : b.o = 0 := s.o.trans (le_antisymm (le_of_not_gt o) s.twins.head.overlap_range.1)
  have u : newWidth a b ≤ 0 := by
    rw [newWidth,ite_eq_left t,z,mul_zero];exact min_le_right ..
  linarith only [lw,rw,u,rights_plain s.twins.head]

namespace Twins
variable (h : Twins A c)
include h

theorem funded (p0 : InBand p) (u : Legal A p c.tree c.w L n) :
    balance A (splitJob A p c n) (projected c n) c := by
  let a := splitJob A p c n
  have s := here h p0 u
  by_cases i : Late.cherry c.i
  · by_cases j : Late.cherry c.j
    · exact s.duo i j
    · exact s.near_left i j
  by_cases j : Late.cherry c.j
  · exact s.near_right j i
  by_cases m : a.split
  · by_cases y : a.newTurn
    · rcases lt_or_ge 0 c.o with k|k
      · have k0 : tag A p c.tree = Z := (Slot.lower (renew y).2.1).1
        exact s.second_turn m y k (rights_half h.head p0 k0)
      · exact s.no_area m y k.not_gt
    · exact s.divide m y
  · exact s.simple i j m

theorem proved (M : Nominal) (p0 : InBand p) (u : Legal A p c.tree c.w L n) :
    let a := splitJob A p c n
    let l := outbound a false c
    let r := outbound a true c
    Legal A p c.i c.a c.right l ∧ Legal A p c.j c.b c.left r ∧
      margin*c.right + 9/10000*over c.left c.w ≤ unroll A p c L n l r :=
  ⟨(h.labels u).1,(h.labels u).2.1,h.two_step M p0 u (h.funded p0 u)⟩
end Twins
end
end DD.Weave
