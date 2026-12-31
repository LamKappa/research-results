import DD.Weave.Signed
/-! Terms charged from above. Both orientations of a one-leaf fork
use the same two coefficients as a two-internal fork. -/
namespace DD.Weave
open Early Tile Tile.Kind KSum Twig Price Budget
noncomputable section

def fixed (a : Job) (b : Geo) :=
  ((a.j.level+a.ty.level-a.i.upper:ℚ):ℝ)*b.g +
  a.i.level*b.u + a.j.level*b.v - a.ty.level*b.z

def patches (a : Job) (b : Geo) (v : ℝ) :=
  (if a.i == C then max 0 (min v (max 0 (b.u-b.z)) - max 0 (b.v-b.z)) else 0) +
  (if a.j == C then max 0 (min v (max 0 (min b.x b.v-b.z)) - max 0 (b.u-b.z)) else 0)

def billed (a : Job) (b : Geo) :=
  if a.hi then (9/100)*max 0 (a.low b - b.uStar) + Price.E * max 0 (b.vStar-a.high b) +
    (1/10)*patches a b (a.low b) else 0

def thirdTerm (a : Job) (b : Geo) (d : Bool) := if a.third then a.thirdFee b d else 0

theorem separate (a : Job) (b : Geo) :
    a.common b = b.bare - (if a.unary then 0 else Price.turn*b.g) + fixed a b +
      a.factor*b.pressure - a.rootPrice b + billed a b := by
  unfold Job.common fixed billed patches
  rw [mul_add (1/10:ℝ)]
  have t (k : Bool) (x : ℝ) : (1/10:ℝ)*(if k then x else 0) =
      (if k then (1/10:ℝ)*x else 0) := by split <;> simp
  rw [t,t]
  split_ifs <;> ring

variable {V : Type}
structure Entry (a : Job) (b : Geo) (c : Site V) : Prop where
  r : b.r = c.rho
  u : b.uStar = c.U
  v : b.vStar = c.V'
  patch : ∀ f, patches a b f = c.patch f

theorem uses_cherry {ι : Type} [DecidableEq V] (A : World V ι) (p : ℝ) (t : BTree V) :
    ((tag A p t == C) = true) ↔ Late.cherry t := by
  refine ⟨?_,fun h => beq_iff_eq.mpr (is_cherry h A p)⟩
  by_cases h : Late.cherry t
  · exact fun _ => h
  simp [tag,h];split_ifs <;> simp

namespace Entry
variable {a : Job} {b : Geo} {c : Site V} (h : Entry a b c)
include h
theorem meter : b.pressure = spot c.tree c.w := by
  rw [Geo.pressure,h.u,h.v]
  cases c;rfl

theorem prepaid (q : slack c.tree c.w = c.rho) : billed a b = entered a.toRole c.tree c.w := by
  have pay (l s : ℝ) : receipt c.tree c.w l s = c.highPay l s := by cases c;rfl
  rw [billed,entered]
  split
  · rw [pay,Site.highPay,h.patch,h.u,h.v,Job.low,Job.high,h.r,q]
    ring
  · rfl

theorem changeDue (q : slack c.tree c.w = c.rho) :
    a.factor*b.pressure + thirdTerm a b (immediate c.tree) =
      pulse a.toRole c.tree c.w := by
  have f : freeFall c.tree c.w = c.U := by cases c;rfl
  rw [thirdTerm,pulse]
  simp only [Job.thirdFee,Job.imp,h.u,h.r,f,q,h.meter]
  split_ifs <;> ring

theorem total {ι : Type} [DecidableEq V] {A : World V ι} (m : c.OK A) :
    a.common b + thirdTerm a b (immediate c.tree) =
      b.bare - (if a.unary then 0 else Price.turn*b.g) + fixed a b - a.rootPrice b +
        pulse a.toRole c.tree c.w + entered a.toRole c.tree c.w := by
  rw [separate,h.prepaid m.r_eq]
  linarith only [h.changeDue m.r_eq]
end Entry

theorem card {ι : Type} [DecidableEq V] {a : Job} (A : World V ι) (c : Site V) (p : ℝ)
    (i : a.i = tag A p c.i) (j : a.j = tag A p c.j) (q : ℝ) :
    Entry a (c.nominal q) c := by
  have k := Site.OK.k_eq (c:=c) q
  refine ⟨rfl,by rw [Geo.uStar,←k];rfl,by rw [Geo.vStar,←k];rfl,?_⟩
  intro f
  simp only [patches,i,j,uses_cherry,Site.patch,Site.patchL,Site.patchR,Site.upperL,
    Site.upperR,Site.lowL,Site.lowR,Site.nominal]

end
end DD.Weave
