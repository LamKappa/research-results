import DD.Weave.Gear
import DD.Weave.Slot
import DD.Weave.Delay

/-! The discrete part of each order sent by an internal pair. We make
the mapping back to the slots of the signed certificate explicit. -/
namespace DD.Weave
open Early Tile Tile.Kind Price KSum Budget Twig
noncomputable section

inductive Order where
  | idle | first | full | half | side
  | waitA | waitB | reserve | final
deriving DecidableEq, Repr

namespace Order

def start (k : Kind) : Order → ℕ
  | idle => 0
  | first => 1
  | full => 4
  | half => 6
  | side => 10
  | waitA => 8
  | waitB => 12
  | reserve => k.last
  | final => k.last + 2

def finish (k : Kind) (q : Order) : ℕ :=
  q.start k + if q == idle || q == first then 2 else 1

def test : Order → ℕ
  | idle | first | side => 2
  | _ => 10

def claim : Order → ℚ
  | waitA | waitB | reserve => 2/5
  | _ => 1
def interest : Order → ℚ
  | idle => 0
  | first | full | side => 1
  | _ => 1/2

def portion : Order → ℚ
  | idle | first | side => 0
  | full => 1
  | _ => 1/2

def limited : Order → Bool
  | waitA | waitB => true
  | _ => false

def queueId : Order → ℕ
  | waitA => 0
  | waitB => 1
  | reserve => 2
  | final => 3
  | _ => 4

def slot (k : Kind) (u : Bool) (q : Order) := if u then q.finish k else q.start k
def note (k : Kind) (u : Bool) (q : Order) : Note := ⟨q.slot k u,0⟩

def badge (k : Kind) (q : Order) : Job.Label :=
  ⟨k.code (q.start k),k.code (q.finish k),q.test,q.claim⟩

def ready (q : Order) (c : ℕ) := q.queueId < 4 → q.queueId = c

def send (x : ℕ) : Order :=
  if x == 0 then waitA else if x == 1 then waitB else if x == 2 then reserve else final

def pass (chosen relay half need extra : Bool) :=
  if chosen && relay then if half then Order.half else full
  else if (chosen && need) || extra then first else idle

def route (a : Job) (right : Bool) : Order :=
  if a.typed then send (if right then a.right else a.left)
  else if a.special then side
  else pass (a.split || a.way == (if right then 1 else 0)) a.relay (a.split || a.half)
    a.need (a.nearC a.way)

theorem onTag (k : Kind) (c r h n f : Bool) :
    let tag : ℕ := if c && r then if h then 6 else 4 else if (c && n) || f then 1 else 0
    (pass c r h n f).badge k =
      ⟨k.code tag,k.code (if tag ≥ 4 then tag+1 else tag+2),if tag ≥ 4 then 10 else 2,1⟩ := by
  unfold pass
  split_ifs <;> rfl

theorem delay_tag (k : Kind) (x : ℕ) (u : x < 4) :
    let num := if x == 0 then 8 else if x == 1 then 12 else if x == 2 then k.last else k.last+2
    (send x).badge k =
      ⟨k.code num,k.code (num+1),10,if x == 3 then 1 else 2/5⟩ := by
  have a : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
  rcases a with rfl|rfl|rfl|rfl <;> rfl

theorem conditions (q : Order) (k : Kind) (b : Bool) (m : k.plain) :
    let r := token k (q.note k b)
    r.slot < k.last+4 ∧ ¬r.banded ∧
    (r.wide → q.queueId = 0) ∧ (r.mid → q.queueId = 1) ∧
    (r.spare → q.queueId = 2) ∧ (r.shut → q.queueId = 3) ∧
    r.third = (q == side) ∧ r.pays = ((q == side) && b) ∧
    r.factor = (if b && !(q == side) then q.claim else 0) ∧
    r.rate = cD*q.interest ∧
    (if r.relay then r.share else 0) = q.portion ∧
    (r.wide || r.mid) = q.limited := by
  cases k <;> try exact False.elim (Bool.false_ne_true m)
  all_goals cases q <;> cases b <;> decide +kernel

theorem stamp {V : Type} {t : BTree V} {k : Kind} {w L : ℝ} {q : Order}
    (m : k.plain) (r : q.ready (backlogOf t)) (b : Bool) :
    proper k (q.note k b) t w L := by
  obtain ⟨h,d,i,j,x,y,_⟩ := q.conditions k b m
  have low : ¬(token k (q.note k b)).lo := fun z => d ((Bool.and_eq_true ..).mp z).2
  have p : (token k (q.note k b)).panel = 6 := ite_eq_right low
  refine ⟨⟨h,fun a => (Bool.false_ne_true (a.symm.trans m)).elim,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [p];norm_num [Tile.low,note]
  · rw [p];norm_num [roof,note]
  · rw [note];simp
  · intro z;have := i z;exact (r (by omega)).symm.trans this
  · intro z;have := j z;exact (r (by omega)).symm.trans this
  · intro z;have := x z;exact (r (by omega)).symm.trans this
  · intro z;have := y z;exact (r (by omega)).symm.trans this

end Order
end
end DD.Weave
