import DD.Weave.Guide
import DD.Weave.Leaves

namespace DD.Weave
open KSum Twig Price Budget Tile Tile.Kind Early
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {c : Site V}
   {z : V} {p w L : ℝ} {n k : Note} {a : Job} {t : BTree V}

def owed (a : Job) (c : Site V) (t : BTree V) (w : ℝ) :=
  if fullRoute a then present t w (innerGap c t w) else 0

def fed (A : World V ι) (p : ℝ) (c : Site V) (t : BTree V) (w : ℝ) :=
  discount A p t * (slack t w/2+3*innerGap c t w/4)

def depart (A : World V ι) (p : ℝ) (c : Site V) (t : BTree V) (w : ℝ)
    (a : Job) (k : Note) :=
  transfer A p t w (mate c) k + succession A c t w a + owed a c t w +
    fed A p c t w + bulkLoss (tag A p t) k t w (mate c)

namespace Direction
variable (d : Direction A c t w a k)
include d

theorem true_price (j : a.j ≠ C) (i : a.j ≠ T) (n : Note) :
    facePrice a.j k t w = a.innerPrice (ray c t w n) := by
  have ke : (token a.j k).key = a.child := d.cost
  simp only [facePrice,Job.innerPrice,ite_eq_right (mt beq_iff_eq.mp i),
    ite_eq_right (mt beq_iff_eq.mp j),priceAt,ke,d.panel,d.angle]
  rfl

theorem onward :
    (if sendMore (token a.j k) then present t w (k.angle*Late.near t w) else 0) =
      owed a c t w := by
  rw [d.remits,owed]
  split
  · rename_i z
    rw [d.angle,ite_eq_left ((Bool.and_eq_true ..).mp z).1]
  · rfl

theorem match_fee (tagged : a.j = tag A p t) :
    (if a.j == Z then massLow (A.rate t)*(slack t w/2+3*(k.angle*Late.near t w)/4)
      else 0) = fed A p c t w := by
  rw [d.angle,fed,discount,←tagged]
  simp only [beq_iff_eq];split <;> simp

theorem logbook (m : A.Region t) (i : Inner t) (n : Note)
    (tagged : a.j = tag A p t) (nc : ¬Late.cherry t) :
    a.innerPrice (ray c t w n) + excess t.near w/10 + retained A t w +
      runner a.toRole * Late.distance t ≤ depart A p c t w a k := by
  have j : a.j ≠ C := fun g => nc ((uses_cherry A p t).mp
    (beq_iff_eq.mpr (tagged.symm.trans g)))
  have u : a.j ≠ T := tagged ▸ tag_inner _ _ i
  have v := mul_le_mul_of_nonneg_right d.scale (Late.distance_nn m.legal)
  rw [depart,transfer,ite_eq_left ((Late.inner_iff _).mpr i),←tagged,passage,
    d.true_price j u n,d.no_pulse,d.onward,d.match_fee tagged]
  linarith only [v,d.funds]
end Direction

namespace Wire
variable (r : Wire A c z t w)
include r

theorem child_credit (p : ℝ) (n : Note) :
    let a := unaryCase A p c t w n
    let b := ray c t w n
    let k := descend a t w (mate c)
    a.innerPrice b + excess t.near w/10 + retained A t w +
      runner a.toRole * Late.distance t ≤ depart A p c t w a k := by
  intro a b k
  by_cases ch : Late.cherry t
  · have j : a.j = C := is_cherry ch A p
    have k0 : k = zero := ite_eq_left (beq_iff_eq.mpr j)
    have rt : tag A p t = C := j
    have value := pair_ret ch A w
    rw [depart,k0,value_pair ch,Late.zero_first ch,succession,ite_eq_left ch,
      Job.innerPrice,ite_eq_left (beq_iff_eq.mpr j),value]
    simp only [fed,owed,fullRoute,discount,rt,j,show (C == Z) = false by rfl,Bool.false_and,reduceCtorEq,
      ite_false,mul_zero,zero_mul,add_zero]
    exact (le_add_of_nonneg_right (cash_high t zero w (mate c) (k:=C)).1)
  exact (r.gets ch p n).logbook r.child r.inner n rfl ch
end Wire
end
end DD.Weave
