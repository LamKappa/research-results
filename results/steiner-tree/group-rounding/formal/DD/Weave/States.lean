import DD.Weave.Plan
import DD.Weave.Rights
import DD.Weave.Level
import DD.Weave.Entry

namespace DD.Weave
open Price KSum Tile Tile.Kind Early Budget Twig
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {k : Kind} {j : Order} {t : BTree V} {w d : ℝ}

def quarter (t : BTree V) (w : ℝ) :=
  if immediate t then 23/2000*min (slack t w/2) (freeFall t w) else 23/4000*slack t w

namespace Order
def scale (j : Order) (t : BTree V) : ℝ :=
  if j == side && immediate t then 1/3 else j.claim

def restored (j : Order) (t : BTree V) (w : ℝ) :=
  if j == side then quarter t w else 0

def stack (A : World V ι) (j : Order) (t : BTree V) :=
  if j.limited then Late.part A t 3 (doorstep t) else Late.bulk A t 3
def credit (A : World V ι) (j : Order) (t : BTree V) :=
  D*j.interest*Late.distance t - j.portion*stack A j t

def on (j : Order) (t : BTree V) (w d : ℝ) : Bool :=
  decide ((j.test:ℝ)*d ≤ slack t w)
def sendNote (j : Order) (k : Kind) (t : BTree V) (w d : ℝ) :=
  if k == C then zero else j.note k (j.on t w d)

omit [DecidableEq V] in
theorem scale_le (j : Order) (t : BTree V) :
    0 ≤ j.scale t ∧ j.scale t ≤ (j.claim:ℝ) ∧ (j.claim:ℝ) ≤ 1 := by
  cases j <;> cases v : immediate t <;> norm_num [scale,claim,v]

omit [DecidableEq V] in
theorem charged (h : k.plain) (j : Order) (b : Bool) (t : BTree V) (w : ℝ) :
    pulse (token k (j.note k b)) t w =
      (if b then j.scale t*spot t w else 0) - j.restored t w := by
  obtain ⟨_,_,_,_,_,_,x,y,q,_⟩ := j.conditions k b h
  rw [pulse,x,y,q]
  by_cases n : j = side
  · subst j;cases b <;> cases i : immediate t <;>
      simp [scale,restored,quarter,i,claim]
    ring
  · simp [scale,restored,n];split <;> simp

theorem ratio (h : k.plain) (j : Order) (b : Bool) :
    ((token k (j.note k b)).rate:ℝ) = D*j.interest := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q,_⟩ := j.conditions k b h
  rw [q,Rat.cast_mul,show (cD:ℝ) = D from change_units.2.2.2.2.2.2.2.2.2.2.2.2.1]

theorem unused (h : k.plain) (j : Order) (b : Bool) :
    let r := token k (j.note k b)
    ¬r.hi ∧ ¬r.lo ∧ ¬sendMore r ∧ r.panel = 6 := by
  let r := token k (j.note k b)
  have a : ¬r.banded := (j.conditions k b h).2.1
  have x : ¬r.hi := fun c => a ((Bool.and_eq_true ..).mp c).2
  have y : ¬r.lo := fun c => a ((Bool.and_eq_true ..).mp c).2
  exact ⟨x,y,fun z => y ((Bool.and_eq_true ..).mp z).1,ite_eq_right y⟩

theorem reserved (A : World V ι) (h : k.plain) (j : Order) (b : Bool)
    (t : BTree V) (w : ℝ) :
    held A (token k (j.note k b)) t w = j.portion * stack A j t := by
  have u := unused h j b
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m,v⟩ := j.conditions k b h
  rw [held,ite_eq_right u.1,ite_eq_right u.2.1,stack,←m,v]
  split <;> simp

def actualPrice (j : Order) (k : Kind) (t : BTree V) (w d : ℝ) :=
  (j.badge k).net (Late.near t w) (slack t w) d

omit [DecidableEq V] in
theorem priced (j : Order) (h : k.plain) (t : BTree V) (w d : ℝ) :
    let n := j.note k (j.on t w d)
    j.actualPrice k t w d =
      facePrice k n t w -
      (if j.on t w d then (E₂*j.claim)*max 0 d else 0) := by
  have x : k ≠ T ∧ k ≠ C := by cases k <;> simp [Kind.plain] at h ⊢
  intro n
  have s : (token k n).panel = 6 := (unused h j (j.on t w d)).2.2.2
  rw [actualPrice,Job.Label.net,facePrice,ite_eq_right (mt beq_iff_eq.mp x.1),
      ite_eq_right (mt beq_iff_eq.mp x.2),priceAt,s,ite_eq_right (by decide : ¬6<6),add_zero]
  by_cases u : (j.test:ℝ)*d ≤ slack t w
  · simp [badge,u,n,note,token,Role.key,Order.on,slot]
  · simp [badge,u,n,note,token,Role.key,Order.on,slot]

omit [DecidableEq V] in
theorem charge_max (j : Order) (b : Bool) (t : BTree V) (w d : ℝ) :
    (if b then j.scale t*spot t w else 0) - (if b then (E₂*j.claim)*max 0 d else 0) ≤
      j.scale t*rights t w d := by
  have h := j.scale_le t
  cases b
  · simp;exact mul_nonneg h.1 (le_max_left ..)
  · have low := mul_le_mul_of_nonneg_left
      (show spot t w - E₂*max 0 d ≤ rights t w d from le_max_right ..) h.1
    have e2 := Price.early.1.trans Price.early.2.1
    have top := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2.1 e2.le)
      (le_max_left 0 d)
    simp only [ite_true];linarith only [low,top]
end Order
end
end DD.Weave
