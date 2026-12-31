import DD.Weave.Yield
import DD.Weave.Advance
import DD.Weave.Plus
import DD.Weave.Tilt
import DD.Weave.Arrears
import DD.Weave.Orient
import DD.Weave.Swerve

namespace DD.Weave
open Price KSum Early Budget Tile Tile.Kind Twig
noncomputable section

theorem allowances (x : ℝ) (h : 0 ≤ x) :
    D*x + (e+e₃)*x + (e+2*e₃)*x ≤ x/10 := by
  linarith only [mul_le_mul_of_nonneg_right Price.stacked.2.le h]

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c : Site V} {z : V} {t : BTree V} {p w L : ℝ} {n : Note}

namespace Wire
variable (r : Wire A c z t w)
include r

theorem due (p : ℝ) (n : Note) :
    let a := unaryCase A p c t w n
    let b := ray c t w n
    allotted a b + owed a c t w ≤ held A a.toRole c.tree c.w + debt A c z t w +
      ratioFee a.toRole * Late.distance t + retained A t w + (e+e₃)*excess t.near w := by
  intro a b
  have g := r.settle (p:=p) (a:=a) rfl
  have x : w ≤ b.W + excess t.near w := (arm_eq t w).1.le
  have u := stale (x:=c.left) (v:=slack t w) (s:=c.rho) a.toRole (Late.cherry t)
    (excess0 t.near w) x (fun m => (Slot.high m.1).2.2.2.1 m.2)
  rw [recalibrate a b _ (r.flag_eq p n),owed]
  change dues a.toRole c.left b.W (slack t w) c.rho (Late.cherry t) + _ ≤ _
  linarith only [g,u]

theorem cash_flow (p : ℝ) (n : Note) :
    let a := unaryCase A p c t w n
    let b := ray c t w n
    let k := descend a t w (mate c)
    supplement a b + allotted a b + a.innerPrice b + noiseFee A p c t w +
      bulkLoss (tag A p t) k t w (mate c) * (-1) + retained A c.tree c.w ≤
        deposits A p c z t w + diffOne b (discount A p c.tree) (discount A p t) +
        held A a.toRole c.tree c.w + transfer A p t w (mate c) k + fed A p c t w -
        (e+2*e₃)*excess t.near w := by
  intro a b k
  have f := r.due p n
  have u := r.income p n
  have g := r.child_credit p n
  change a.innerPrice b + excess t.near w/10 + retained A t w +
    runner a.toRole * Late.distance t ≤ depart A p c t w a k at g
  change supplement a b + noiseFee A p c t w + succession A c t w a + utility A c z t w ≤
    deposits A p c z t w + diffOne b (discount A p c.tree) (discount A p t) +
    (if a.ty == Z then δ else 0)*Late.distance t + D*excess t.near w at u
  rw [depart,runner] at g
  rw [solo_fee r]
  rw [←full_budget] at u
  linarith only [u,g,f,allowances _ (excess0 t.near w)]

theorem full_income (p0 : InBand p) (u : Legal A p c.tree c.w L n) :
    let a := unaryCase A p c t w n
    let b := ray c t w n
    let k := descend a t w (mate c)
    a.unaryValue b (immediate c.tree) + (mate c-c.left)/20 + noiseFee A p c t w ≤
      a.common b + thirdTerm a b (immediate c.tree) + actual A p c L n a b +
        payday A p c (innerNote c.i k) (innerNote c.j k) := by
  intro a b k
  have h := r.cash_flow p n
  rw [fed,deposits] at h
  have inc := r.tilted p0 n
  have o := r.spending p n
  have receipt := r.reclaim u
  have turnFee := r.swerve p0 u
  have e : a.unary := rfl
  have child := (r.twoNotes p k (r.child_note p n)).2.2
  rw [actual,ite_eq_left e,r.active_pay,r.at_zero,mul_zero,child]
  have paid : a.unaryValue b (immediate c.tree) =
      a.common b + thirdTerm a b (immediate c.tree) + Price.m*b.x +
      supplement a b + allotted a b + arrear a b + a.innerPrice b +
      (if a.lo then Price.turn' else Price.turn)*min b.x (max 0 (b.g-2*b.z+b.q)) := by
    unfold Job.unaryValue thirdTerm supplement allotted arrear
    ring
  rw [paid]
  linarith only [h,inc,o,receipt,turnFee]

theorem one_step (M : Nominal) (p0 : InBand p) (u : Legal A p c.tree c.w L n) :
    let a := unaryCase A p c t w n
    let b := ray c t w n
    let k := descend a t w (mate c)
    margin*a.shapeError b + (mate c-c.left)/20 + noiseFee A p c t w +
      (9/10000)*over c.left c.w ≤ unroll A p c L n (innerNote c.i k) (innerNote c.j k) := by
  intro a b k
  have lay := r.legal u
  have read := M.1 a b (immediate c.tree) lay (r.test u)
  have eq := ordered r.head p0 u lay rfl rfl rfl rfl (r.expose p n).1
    (innerNote c.i k) (innerNote c.j k)
  have val := r.full_income p0 u
  exact le_trans (add_le_add (le_trans (add_le_add (add_le_add read le_rfl) le_rfl) val) le_rfl) eq
end Wire
end
end DD.Weave
