import DD.Weave.Clearing
import DD.Weave.Prong

namespace DD.Weave
open KSum Price Twig Early Tile Tile.Kind Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c : Site V} {a : Job} {p L : ℝ} {n : Note}
namespace Twins
variable (m : Twins A c)
include m

omit m in
theorem double_entry (p : ℝ) (n : Note) :
    Entry (splitJob A p c n) (projected c n) c := by
  exact card A c p rfl rfl _

theorem fees (p : ℝ) (n : Note) :
    let a := splitJob A p c n
    let b := projected c n
    a.dualValue b =
      a.common b + thirdTerm a b (immediate c.tree) + exactCharge a b +
      a.chargeC b - a.pathDebit b + a.across b + a.armValue b false + a.armValue b true := by
  intro a b
  have t : thirdTerm a b (immediate c.tree) =
      (if a.third then -(23/4000)*b.r+a.imp b else 0) := by
    rw [thirdTerm,Job.thirdFee,ite_eq_right m.nonearly]
  rw [Job.dualValue,t,exactCharge]
  ring

theorem sum (u : Legal A p c.tree c.w L n) :
    let a := splitJob A p c n
    let b := projected c n
    (Price.turn*b.g + (drift A p c - fixed a b + cutFee A p c n)) +
    chest A a c + held A a.toRole c.tree c.w - a.rate*Late.distance c.tree ≤
      actual A p c L n a b := by
  intro a b
  have q : ¬a.unary := (m.twins_job u).dual
  have money : phase A c.tree p (table A c).high (table A c).low = chest A a c := by
    rw [phase_value (show Inner c.tree from trivial) m.not_cherry,m.rolls];rfl
  have no : taken c a.toRole n = 0 := by
    rw [taken,present,m.noinfo];split <;> rfl
  have e : (c.nominal 0).bare = b.bare := rfl
  have t0 : 0 ≤ (2*Price.turn'+e₃)*over c.left c.w :=
    mul_nonneg (add_nonneg (by norm_num [Price.turn']) e₃_pos.le) (over0 ..)
  have t1 : 0 ≤ Late.slope (A.rate c.tree) * Late.cap c.tree c.w L :=
    mul_nonneg (le_trans (by norm_num [Price.turn]) (Late.slope_floor _).1)
      (Late.cap_nn m.head.part.legal ..)
  have t2 : 0 ≤ outsideLoss A p c L n := (cash_high c.tree n c.w L).1
  rw [actual,money,no,m.none,ite_eq_right q,e]
  linarith only [t0,t1,t2]

theorem complete (p0 : InBand p) (u : Legal A p c.tree c.w L n)
    (funded : balance A (splitJob A p c n) (projected c n) c) :
    let a := splitJob A p c n
    let b := projected c n
    let l := outbound a false c
    let r := outbound a true c
    a.dualValue b ≤ a.common b + thirdTerm a b (immediate c.tree) +
        actual A p c L n a b + payday A p c l r := by
  intro a b l r
  rw [m.fees p n]
  rw [balance] at funded
  have lo := m.twins_low p0 u
  change exactCharge a b ≤ drift A p c - fixed a b + cutFee A p c n -
    discount A p c.i * (c.u/2) - discount A p c.j * (c.v'/2) at lo
  linarith only [funded,lo,(m.labels u).2.2,m.sum u]

theorem two_step (M : Nominal) (p0 : InBand p) (u : Legal A p c.tree c.w L n)
    (funded : balance A (splitJob A p c n) (projected c n) c) :
    let a := splitJob A p c n
    let l := outbound a false c
    let r := outbound a true c
    margin*c.right + 9/10000*over c.left c.w ≤ unroll A p c L n l r := by
  intro a l r
  have row := m.apply_row M u
  have pay := m.complete p0 u funded
  have res := ordered m.head p0 u (m.legal u) rfl rfl rfl rfl (double_entry p n) l r
  exact le_trans (add_le_add (row.trans pay) le_rfl) res
end Twins
end
end DD.Weave
