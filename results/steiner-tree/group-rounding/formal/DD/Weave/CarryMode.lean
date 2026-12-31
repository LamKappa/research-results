import DD.Weave.Route
import DD.Weave.Signed

namespace DD.Weave
open KSum Early Price Budget Tile Tile.Kind Twig
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {c : Site V}
  {a : Job} {p L : ℝ} {n : Note}

def channel (r : Role) : ℝ := if r.relay then r.share else 0

theorem channel_range (r : Role) : 0 ≤ channel r ∧ channel r ≤ 1 := by
  rw [channel];split
  · exact Slot.cap_rate _
  · norm_num

theorem low_unit {r : Role} (u : r.lo) : channel r = 1 := by
  have p := Slot.lower u
  rw [channel,ite_eq_left p.2.2.2.1,p.2.2.2.2.1];simp

def tax (a : Job) (x g : ℝ) (hit : Bool) :=
  (a.rate:ℝ)*x + (if a.relay then (e + if hit then 0 else e₃)*a.share*g else 0)

def oncherry (a : Job) (b : Geo) :=
  (if a.relay then Price.e*a.share*(if a.way == 0 then b.G else b.H) else 0) +
  (if a.hi then Price.e*a.crop b else 0)

def onOther (a : Job) (b : Geo) :=
    if a.adjacent then (if a.ty == Z then 2*e else 54/100*e)*a.moveC b else 0
def sibling (a : Job) (b : Geo) := if a.special then 23/4000 * a.tgt b else 0
def newWidth (a : Job) (b : Geo) :=
  if a.newTurn then min (13/2000*a.area b) (3/5*E*b.o) else 0
def privateFee (a : Job) (b : Geo) :=
  if a.nearC a.way then onOther a b + oncherry a b else 0

theorem long_account (a : Job) (b : Geo) :
    a.across b = privateFee a b + sibling a b + newWidth a b := by
  unfold Job.across privateFee onOther oncherry sibling newWidth
  rw [←add_assoc (if a.adjacent then _ else 0)]

theorem no_share {r : Role} (h : r.relay) (q : r.half) :
    (r.rate:ℝ) ≤ D * r.share := by
  have d : ¬r.hi := fun u => (Slot.high u).2.2.2.1 h
  have z : ¬r.lo := fun u => (Slot.guard (Slot.lower u).2.2.1).2.1 q
  have nn := Slot.cap_rate r
  rw [Role.rate]
  split
  · rw [Rat.cast_zero];exact mul_nonneg (add_nonneg δ_pos.le e_pos.le) nn.1
  rw [Rat.cast_mul,show (cD:ℝ) = D from
    change_units.2.2.2.2.2.2.2.2.2.2.2.2.1]

theorem share_limit (r : Role) (h : r.relay) :
    (r.rate:ℝ) ≤ D*r.share := by
  by_cases hh : r.half
  · exact no_share h hh
  · rw [Slot.unit_rate _ hh,mul_one];exact (Slot.rate_max r).2

namespace Both
variable (h : Both a)
include h
theorem full_cover (w : a.relay) (n : ¬a.lo) (t : KSum.BTree V)
    (A : World V ι) (d : ℝ) :
    held A a.toRole t d = a.share*Late.bulk A t 3 := by
  have m : ¬a.hi := fun y => (Slot.high y).2.2.2.1 w
  have s : ¬(a.wide || a.mid) := fun z => h.freeSlot ((Bool.or_eq_true ..).mpr (Or.inl z))
  rw [held,ite_eq_right m,ite_eq_left w,ite_eq_right n,ite_eq_right s]

omit h in
theorem uses_c (u : a.nearC a.way) : ¬a.split ∧ ¬a.typed ∧ ¬a.newTurn := by
  have ss : ¬a.split := by
    intro s
    simp [Role.nearC,beq_iff_eq.mp s] at u
  exact ⟨ss,by simp [Job.typed,ss],by simp [Job.newTurn,Job.typed,ss]⟩

theorem empty (x : ¬a.nearC a.way) (d : ¬a.split) (b : Geo) : a.across b = 0 := by
  have g : ¬a.special := fun z => x (h.permitted z).2.2
  simp [Job.across,x,g,Job.newTurn,Job.typed,d]

end Both

theorem full_nn (m : A.Region c.tree) (r : Role) :
    0 ≤ held A r c.tree c.w := by
  rw [held];split
  · exact Late.crop_nn m (by decide : 1≤2) (by decide) _
  split
  case isFalse => exact le_rfl
  apply mul_nonneg (Slot.cap_rate r).1
  split
  · have k := Late.eligible_next c.tree;unfold Late.shape at k
    exact (Late.safe_extra m (by omega : 1≤Late.next c.tree) (by omega)).nn
  · split
    · exact Late.crop_nn m (by decide : 1≤3) (by decide) _
    · exact (Late.safe_three m).nn

theorem twinJob (r : Twins A c) (h : Legal A p c.tree c.w L n) :
    Both (splitJob A p c n) := ⟨r.legal h,tag_inner _ _ r.i⟩

end
end DD.Weave
