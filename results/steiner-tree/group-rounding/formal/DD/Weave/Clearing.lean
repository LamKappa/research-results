import DD.Weave.Statement
import DD.Weave.Tilt

namespace DD.Weave
open KSum Price Twig Early Tile Tile.Kind Budget
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c : Site V} {a : Job} {p L : ℝ} {n : Note}

def outbound (a : Job) (s : Bool) (c : Site V) :=
  let t := if s then c.j else c.i
  let w := if s then c.b else c.a
  let d := if s then c.d-c.u else c.d-c.v'
  (Order.route a s).sendNote (headAt a s) t w d

def costL (A : World V ι) (a : Job) (c : Site V) :=
  (Order.route a false).bill A c.i c.a (c.d-c.v')
def costR (A : World V ι) (a : Job) (c : Site V) :=
  (Order.route a true).bill A c.j c.b (c.d-c.u)

def leftExtra (c : Site V) := excess c.i.near c.a/10
def rightExtra (c : Site V) := excess c.j.near c.b/10

def chest (A : World V ι) (a : Job) (c : Site V) :=
  if a.ty == Z then (doubles A c).low else (doubles A c).high

def balance (A : World V ι) (a : Job) (b : Geo) (c : Site V) : Prop :=
  a.rate*Late.distance c.tree + a.chargeC b + a.across b ≤ chest A a c +
    held A a.toRole c.tree c.w + a.pathDebit b + costL A a c + costR A a c +
      leftExtra c + rightExtra c

def exactCharge (a : Job) (b : Geo) :=
  if a.ty == Z then (if a.i == Z then δ₃*min b.g (b.u/2) else 0) -
      δ₃*max 0 (a.lowCharge b) else 0

omit [DecidableEq V] in
theorem issue_cost {s : Bool} (h : Both a)
    (t : BTree V) (w d : ℝ) (b : Geo) (xt : (if s then b.y else b.x) = Late.near t w)
    (xr : (if s then b.v else b.u) = slack t w)
    (xd : (if s then b.d-b.u else b.d-b.v) = d) :
    a.armValue b s = (Order.route a s).labelPrice (headAt a s) t w d := by
  rw [Job.armValue,Order.labelPrice,xt,xr,xd]
  by_cases c : headAt a s = C
  · change (if headAt a s == C then _ else _) = _
    rw [c];rfl
  · rw [h.stamp_card s c]
    rfl

namespace Twins
variable (m : Twins A c)
include m

theorem twins_job (u : Legal A p c.tree c.w L n) : Both (splitJob A p c n) :=
  ⟨m.legal u,tag_inner _ _ m.i⟩

theorem rolls : table A c = doubles A c := by
  have i := m.i
  have j := m.j
  rw [table]
  split
  · rename_i _ _ l _
    rw [l] at i;exact False.elim i
  · rename_i _ _ _ _ _ _ l _
    rw [l] at i;exact False.elim i
  · rename_i _ _ _ _ _ _ _ r
    rw [r] at j;exact False.elim j
  · rfl

theorem labels (u : Legal A p c.tree c.w L n) :
    let a := splitJob A p c n
    let b := projected c n
    let l := outbound a false c
    let r := outbound a true c
    Legal A p c.i c.a c.right l ∧ Legal A p c.j c.b c.left r ∧
    a.armValue b false + leftExtra c + costL A a c +
      (a.armValue b true + rightExtra c + costR A a c) ≤
      payday A p c l r + discount A p c.i*(c.u/2) + discount A p c.j*(c.v'/2) +
        Price.turn*b.g := by
  intro a b l r
  have h : Both a := m.twins_job u
  have q1 (f : a.typed) : queueAt a false = backlogOf c.i := ite_eq_left f
  have q2 (f : a.typed) : queueAt a true = backlogOf c.j := ite_eq_left f
  obtain ⟨ml,ul⟩ := Order.by_label h false m.head.part.left m.i p c.right c.a (c.d-c.v') q1 rfl
  obtain ⟨mr,ur⟩ := Order.by_label h true m.head.part.right m.j p c.left c.b (c.d-c.u) q2 rfl
  have d : b.d = c.d := congrArg (fun t => min t c.z) (Site.OK.k_eq (c:=c) _).symm
  refine ⟨ml,mr,?_⟩
  rw [issue_cost (s:=false) h c.i c.a (c.d-c.v') b rfl rfl
      (by rw [d];rfl),
    issue_cost (s:=true) h c.j c.b (c.d-c.u) b rfl rfl
      (by rw [d];rfl)]
  have y : Late.near c.i c.a = c.left := rfl
  have x : Late.near c.j c.b = c.right := rfl
  have s : b.g = c.right-c.left := rfl
  apply le_trans (add_le_add ul ur)
  change Order.adjusted A p c.i c.a c.right l + Order.adjusted A p c.j c.b c.left r ≤ _
  rw [Order.adjusted,Order.adjusted,payday,y,x,max_eq_right (sub_nonneg.mpr m.head.xy),
    max_eq_left (sub_nonpos.mpr m.head.xy),s,Site.u,Site.v']
  exact le_of_eq (by ring)

end Twins
end
end DD.Weave
