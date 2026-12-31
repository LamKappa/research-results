import DD.Weave.BasicSide

namespace DD.Weave
open Price KSum Early Tile Tile.Kind Budget Twig
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c : Site V} {a : Job} {b : Geo} {t : BTree V} {w g d x y : ℝ}

def limitedLine (A : World V ι) (t : BTree V) (g : ℝ) (a : Job) (c : Site V) (r : Bool)
    (bonus : ℝ) :=
  (Order.route a r).stack A t - (e+e₃)*g + bonus ≤ held A a.toRole c.tree c.w

theorem split_wing (q : Both a) (m : a.split) (r : Bool) :
    let j := Order.route a r
    j = (if a.lo then Order.send (queueAt a r) else Order.half) := by
  have k : ¬a.special := by
    intro s
    exact (Both.uses_c (q.permitted s).2.2).1 m
  simp [Order.route,Job.typed,k,m,Order.pass,(q.split m).1,queueAt]

theorem split_price (q : Both a) (m : a.split) (r : Bool)
    (A : World V ι) (t : BTree V) (w d : ℝ) (nc : ¬Late.cherry t) :
    let j := Order.route a r
    j.bill A t w d =
      (D*Late.distance t - j.stack A t)/2 - j.scale t*rights t w d := by
  intro j
  have spec : j.interest = 1/2 ∧ j.portion = 1/2 ∧ j.restored t w = 0 := by
    unfold j
    rw [split_wing q m]
    unfold Order.send
    split_ifs <;> exact ⟨rfl,rfl,rfl⟩
  rw [Order.bill,ite_eq_right nc,spec.2.2,add_zero,Order.credit,spec.1,spec.2.1]
  push_cast;ring

theorem split_receiver (k : a.split) (q : Both a) (t : Twins A c) :
    held A a.toRole c.tree c.w =
      Late.bulk A c.tree (if a.lo then 4 else 3) := by
  rw [q.funds_trans t (q.split k).1,Slot.unit_rate _ (q.split k).2.1,one_mul]

theorem one_wing (s : Prong A c t w g) (r : Bool) (m : a.split) (q : Both a) :
    limitedLine A t g a c r 0 := by
  rw [limitedLine,add_zero,split_receiver m q s.root]
  have h := s.travel (show 3 ≤ (if a.lo then 4 else 3) by split <;> decide)
    (by split <;> decide)
  refine le_trans (sub_le_sub_right ?_ _) h
  rw [Order.stack]
  split
  · exact Late.crop_le s.child (by decide) (by decide) _
  · exact le_rfl

theorem renew (m : a.newTurn) :
    a.typed ∧ a.lo ∧ a.left < 3 ∧ a.right < 3 := by
  simp only [Job.newTurn,Bool.and_eq_true,decide_eq_true_eq] at m
  exact ⟨m.1.1,((Bool.and_eq_true ..).mp m.1.1).2,m.1.2,m.2⟩

namespace Setting
variable (s : Setting A c a b)
include s

theorem bright (m : a.split) : ¬Late.cherry c.i ∧ ¬Late.cherry c.j := by
  obtain ⟨_,_,l,r⟩ := s.config.split m
  constructor
  · intro h;rw [s.i.mpr h] at l;cases l
  · intro h;rw [s.j.mpr h] at r;cases r

theorem equal_debit (m : a.split) :
    a.pathDebit b = (a.rate*face c.left c.u + a.rate*face c.right c.v' +
      (e+e₃)*c.g)/2 ∧ a.across b = newWidth a b := by
  obtain ⟨r,h,_⟩ := s.config.split m
  have n : ¬a.nearC a.way := fun u => (Both.uses_c u).1 m
  have w : ¬a.special := fun v => n (s.config.permitted v).2.2
  refine ⟨?_,?_⟩
  · rw [Job.pathDebit,ite_eq_left m,Job.transitLoss,ite_eq_left r,Slot.unit_rate _ h,
      s.c_j,ite_eq_right (s.bright m).2,s.w,s.W,s.g,mul_one]
  rw [long_account,privateFee,ite_eq_right n,sibling,ite_eq_right w,zero_add,zero_add]

theorem forked (m : a.split)
    (l : limitedLine A c.i 0 a c false x) (r : limitedLine A c.j c.g a c true y) :
    a.rate*Late.distance c.tree + (x+y)/2 ≤
      a.pathDebit b + held A a.toRole c.tree c.w + leftExtra c + rightExtra c +
        (D*Late.distance c.i-(Order.route a false).stack A c.i)/2 +
        (D*Late.distance c.j-(Order.route a true).stack A c.j)/2 := by
  have h := s.twins.l.closest_fee a.toRole
  have g := s.twins.r.closest_fee a.toRole
  have e0 : D ≤ 1/10 := by norm_num [D,δ,e,δ₃,Price.s]
  have e1 := excess0 c.i.near c.a
  have e2 := excess0 c.j.near c.b
  rw [show Late.near c.i c.a = c.left from rfl,show slack c.i c.a = c.u from rfl] at h
  rw [show Late.near c.j c.b = c.right from rfl,show slack c.j c.b = c.v' from rfl] at g
  have f1 := mul_le_mul_of_nonneg_right (Slot.rate_max a.toRole).2
    (Late.distance_nn s.twins.head.part.left.legal)
  have f2 := mul_le_mul_of_nonneg_right (Slot.rate_max a.toRole).2
    (Late.distance_nn s.twins.head.part.right.legal)
  rw [(s.equal_debit m).1,leftExtra,rightExtra]
  rw [limitedLine] at l r
  linarith only [h,g,l,r,e1,e2,mul_le_mul_of_nonneg_right e0 e1,
    mul_le_mul_of_nonneg_right e0 e2,f1,f2]

theorem split_sum (m : a.split)
    (l : limitedLine A c.i 0 a c false x) (r : limitedLine A c.j c.g a c true y)
    (p : (Order.route a false).scale c.i*west c + (Order.route a true).scale c.j*east c +
      newWidth a b ≤ plain A c + (x+y)/2) : balance A a b c := by
  obtain ⟨g,h⟩ := s.bright m
  obtain ⟨u,v⟩ := s.neutral g h
  rw [balance,v,u,costL,costR,(s.equal_debit m).2,split_price s.config m _ A _ _ _ g,
    split_price s.config m _ A _ _ _ h]
  unfold west east at p
  linarith only [s.forked m l r,p]

theorem divide (m : a.split) (e : ¬a.newTurn) : balance A a b c := by
  refine s.split_sum m (one_wing s.twins.l false m s.config)
    (one_wing s.twins.r true m s.config) ?_
  have l := ((Order.route a false).scale_le c.i).2
  have r := ((Order.route a true).scale_le c.j).2
  have lw := mul_le_of_le_one_left (show 0 ≤ west c from le_max_left ..) (l.1.trans l.2)
  have rw := mul_le_of_le_one_left (show 0 ≤ east c from le_max_left ..) (r.1.trans r.2)
  rw [newWidth,ite_eq_right e]
  linarith only [lw,rw,rights_plain s.twins.head]
end Setting
end
end DD.Weave
