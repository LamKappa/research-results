import DD.Weave.Length
import DD.Weave.Entry
import DD.Weave.Level
/-! A single reduction to a local cash-flow statement. Its only numerical
hypothesis is the real nominal row. The last term is shared by the turn
and the two-level contact. -/
namespace DD.Weave
open Tile Tile.Kind KSum Price Twig Early Budget
noncomputable section

variable {V ι : Type} [DecidableEq V] (A : World V ι) (p : ℝ)
def taken (c : Site V) (r : Role) (n : Note) :=
  if sendMore r then present c.tree c.w (n.angle*Late.near c.tree c.w) else 0
def cutFee (c : Site V) (n : Note) :=
  discount A p c.tree * (c.rho/2+3*shortAngle c n/4)
def outsideLoss (c : Site V) (L : ℝ) (n : Note) :=
  bulkLoss (tag A p c.tree) n c.tree c.w L

def actual (c : Site V) (L : ℝ) (n : Note) (a : Job) (b : Geo) :=
  ((c.nominal 0).bare - b.bare) + (if a.unary then 0 else Price.turn*b.g) +
  (drift A p c - fixed a b + cutFee A p c n) +
  ((2*Price.turn'+e₃)*over c.left c.w) +
  (Late.slope (A.rate c.tree)*Late.cap c.tree c.w L + outsideLoss A p c L n) +
  phase A c.tree p (table A c).high (table A c).low +
  held A a.toRole c.tree c.w + taken c a.toRole n -
  retained A c.tree c.w - a.rate*Late.distance c.tree

def payday (c : Site V) (l r : Note) :=
  transfer A p c.i c.a c.right l + transfer A p c.j c.b c.left r

variable {A p} {c : Site V} {L : ℝ} {n : Note} {a : Job} {b : Geo}

theorem ordered (h : c.OK A) (p0 : InBand p) (ok : Legal A p c.tree c.w L n)
    (valid : Layout a) (ty : a.ty = tag A p c.tree) (slot : a.slot = n.state)
    (time : b.t = c.left+c.z) (g : b.q = shortAngle c n) (entry : Entry a b c)
    (l r : Note) :
    a.common b + thirdTerm a b (immediate c.tree) + actual A p c L n a b +
      payday A p c l r + (9/10000)*over c.left c.w ≤ unroll A p c L n l r := by
  have pc := long_root h ok a valid ty slot b time entry.r g
  have money := unit_gain h p0
  have overN := over0 c.left c.w
  have move := mul_nonneg (bracket h.part p).1 (drops h ok).1
  have meter : transfer A p c.tree c.w L n =
      facePrice (tag A p c.tree) n c.tree c.w + excess c.tree.near c.w /10 +
      a.rate*Late.distance c.tree -
      discount A p c.tree * (c.rho/2+3*(n.angle*Late.near c.tree c.w)/4) +
      retained A c.tree c.w - held A a.toRole c.tree c.w - pulse a.toRole c.tree c.w -
      entered a.toRole c.tree c.w - taken c a.toRole n - outsideLoss A p c L n := by
    rw [transfer,ite_eq_left (show Late.inner c.tree from rfl),passage]
    rw [lower_chip,h.r_eq]
    have hh : a.toRole = Role.mk a.i a.j (tag A p c.tree) n.state := by
      rw [←ty,←slot]
    rw [hh]
    rfl
  rw [in_hand h p L 0,entry.total h,actual,cutFee,payday,meter,(extra_slice h).2]
  linarith only [pc,money,overN,move]
end
end DD.Weave
