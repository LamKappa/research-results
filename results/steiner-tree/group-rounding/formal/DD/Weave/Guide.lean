import DD.Weave.Slot
import DD.Weave.Next
import DD.Weave.Level
import DD.Weave.Entry
namespace DD.Weave
open KSum Tile Tile.Kind Early Price Twig Budget
noncomputable section

def ratioFee (r : Role) : ℝ :=
  if r.hi then e else if r.relay then e*r.share else 0
def runner (r : Role) : ℝ := (if r.ty == Z then δ else 0)+ratioFee r
def fullRoute (a : Job) := a.j == Z && a.age == 2

theorem runner_high (r : Role) (m : r.ty = N) : runner r ≤ e := by
  rw [runner,ite_eq_right (by simp [m]),zero_add,ratioFee]
  split
  · exact le_rfl
  split
  · exact mul_le_of_le_one_right e_pos.le (Slot.cap_rate _).2
  · exact e_pos.le

theorem runner_low (r : Role) (l : r.ty = Z) :
    runner r = δ + e*(if r.relay then (r.share:ℝ) else 0) := by
  have q : ¬r.hi := by simp [Role.hi,l]
  rw [runner,ratioFee,ite_eq_left (beq_iff_eq.mpr l),ite_eq_right q]
  split <;> simp

theorem runner_max (r : Role) (l : r.ty = Z) : runner r ≤ Price.D := by
  rw [runner_low r l,Price.D]
  apply add_le_add le_rfl
  exact mul_le_of_le_one_right e_pos.le (by split;exact (Slot.cap_rate _).2;norm_num)

variable {V ι : Type} [DecidableEq V] {A : World V ι} {t : BTree V}
  {c : Site V} {w p : ℝ} {z : V} {n : Note}

def succession (A : World V ι) (c : Site V) (t : BTree V) (w : ℝ) (a : Job) :=
  if Late.cherry t then 0
  else if a.ty == Z then Late.bulk A t (Late.next t)
    else receipt t w (lo c t w) (hi c t w)+Late.request A t w

theorem three_budget (h : A.Region t) : Late.bulk A t 3 ≤ Late.bulk A t (Late.next t) := by
  have u := Late.eligible_next t
  unfold Late.shape at u
  refine (Late.safe_three h).compare (Late.safe_extra h (by omega : 1≤Late.next t)
    (by omega)) ?_
  exact fun l _ => Late.more_mono (by omega) (by omega) (Finset.Subset.refl _) (Late.spots h l)

structure Direction (A : World V ι) (c : Site V) (t : BTree V) (w : ℝ)
    (a : Job) (k : Note) : Prop where
  cost : (a.j.code k.state) = a.child
  panel : (token a.j k).panel = a.subpanel
  angle : k.angle*Late.near t w = if a.j == Z then innerGap c t w else 0
  scale : runner a.toRole ≤ ((token a.j k).rate:ℝ)
  no_pulse : pulse (token a.j k) t w = 0
  funds : held A (token a.j k) t w + entered (token a.j k) t w ≤ succession A c t w a
  remits : sendMore (token a.j k) = fullRoute a

namespace Wire
variable (u : Wire A c z t w)
include u

theorem guide_z (a : Job) (j : a.j = Z) (root : a.ty = Z)
    (way : a.way = pick (innerGap c t w) (Late.near t w)) (ch : ¬Late.cherry t) :
    Direction A c t w a (descend a t w (mate c)) := by
  let k := descend a t w (mate c)
  let y := token a.j k
  obtain ⟨ga,gl,lb,ub⟩ := u.pin
  rw [←way] at gl lb ub
  have d : k = ⟨14+6*a.age+a.way,Weave.aperture (Late.near t w) (mate c)⟩ := by
    simp [k,descend,Role.next,j]
  obtain ⟨lo,dg,q,_⟩ := low_slot (old a.toRole) gl lb ub
  have ll : y.lo := by rw [show y = _ from congrArg₂ token j d];exact lo
  have gg : y.digit = a.way := by rw [show y = _ from congrArg₂ token j d];exact dg
  have qq : y.quota = a.age := by rw [show y = _ from congrArg₂ token j d];exact q
  have cash := Slot.low_balance A t w ll
  change Direction A c t w a k
  refine ⟨?_,?_,?_,?_,Slot.inactive_meter t w (Slot.lower ll).2.2.1,?_,?_⟩
  · simp [d,Job.child,Role.next,j]
  · change y.panel = a.subpanel
    rw [Role.panel,ite_eq_left ll,gg,Job.subpanel,ite_eq_left (beq_iff_eq.mpr j)]
  · rw [d,ite_eq_left (beq_iff_eq.mpr j)];exact ga
  · exact le_of_eq ((runner_low a.toRole root).trans (Slot.rate_pull ll a.toRole qq).symm)
  · change held A y t w + entered y t w ≤ _
    rw [cash.1,cash.2,succession,ite_eq_right ch,ite_eq_left (beq_iff_eq.mpr root),add_zero]
  · change sendMore y = fullRoute a
    simp [sendMore,fullRoute,ll,qq,j]

theorem guide_n (a : Job) (j : a.j = N) (root : a.ty = N)
    (way : a.way = segment c t w) (ch : ¬Late.cherry t) :
    Direction A c t w a (descend a t w (mate c)) := by
  let k := descend a t w (mate c)
  let y := token a.j k
  have d : k = Note.mk (14+a.way) 0 := by simp [k,descend,Role.next,j,root]
  have lt : a.way < 4 := by rw [way];exact (below _ _ u.head.z0 (le_max_left ..)).1
  obtain ⟨a0,b,_⟩ := high_slot lt
  have hh : y.hi := by rw [show y = _ from congrArg₂ token j d];exact a0
  have dd : y.digit = segment c t w := by
    rw [show y = _ from congrArg₂ token j d,←way];exact b
  obtain ⟨_,q,band,_,e1⟩ := Slot.high hh
  change Direction A c t w a k
  refine ⟨?_,?_,?_,?_,Slot.inactive_meter t w band,?_,?_⟩
  · simp [d,Job.child,Role.next,j,root]
  · change y.panel = a.subpanel
    simp [Role.panel,q,Job.subpanel,j]
  · simp [d,j]
  · change _ ≤ (y.rate:ℝ)
    rw [e1,show (ce:ℝ) = Price.e from change_units.2.2.2.2.2.2.2.2.2.2.1]
    exact runner_high _ root
  · change held A y t w + entered y t w ≤ _
    rw [succession,ite_eq_right ch,ite_eq_right (by simp [root]),held,ite_eq_left hh,
      entered,ite_eq_left hh,dd,add_comm]
    exact le_rfl
  · change sendMore y = fullRoute a
    simp [sendMore,fullRoute,q,j]

theorem guide_4 (a : Job) (j : a.j = N) (root : a.ty = Z)
    (ch : ¬Late.cherry t) :
    Direction A c t w a (descend a t w (mate c)) := by
  let k := descend a t w (mate c)
  have d : k = Note.mk 4 0 := by simp [k,descend,Role.next,j,root]
  change Direction A c t w a k
  refine ⟨?_,?_,?_,(runner_max _ root).trans ?_,?_,?_,?_⟩
  · simp [d,Job.child,Role.next,j,root]
  · rw [d,Job.subpanel,j];rfl
  · simp [d,j]
  · rw [d,j]
    change Price.D ≤ ((cD*1:ℚ):ℝ)
    rw [mul_one]
    exact le_of_eq change_units.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  · rw [d,j,pulse]
    change ((0:ℚ):ℝ)*_+(0:ℝ) = 0
    simp
  · rw [d,j,succession,ite_eq_right ch,ite_eq_left (beq_iff_eq.mpr root)]
    change ((1:ℚ):ℝ)*Late.bulk A t 3 + 0 ≤ _
    simpa using three_budget u.child
  · rw [d,fullRoute,j];rfl

theorem gets (h : ¬Late.cherry t) (p : ℝ) (n : Note) :
    let a := unaryCase A p c t w n
    Direction A c t w a (descend a t w (mate c)) := by
  intro a
  have i : a.ty = N ∨ a.ty = Z := by
    change tag A p c.tree = N ∨ tag A p c.tree = Z
    rw [major_tag _ _ (show Inner c.tree from trivial) u.nonpair]
    split <;> simp
  have j : a.j = N ∨ a.j = Z := by
    change tag A p t = N ∨ tag A p t = Z
    rw [major_tag _ _ u.inner h]
    split <;> simp
  rcases j with y|y
  · rcases i with x|x
    · have i1 : tag A p c.tree = N := x
      have j1 : tag A p t = N := y
      exact u.guide_n a y x (by simp [a,unaryCase,i1,j1]) h
    · exact u.guide_4 a y x h
  · have low := i.resolve_left (fun z => u.highChild (p:=p) z y)
    have j1 : tag A p t = Z := y
    exact u.guide_z a y low (by simp [a,unaryCase,j1]) h

end Wire
end
end DD.Weave
