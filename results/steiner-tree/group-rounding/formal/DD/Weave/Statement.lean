import DD.Weave.States
import DD.Weave.Leaves
import DD.Weave.Route

namespace DD.Weave
open KSum Early Tile Tile.Kind Price Budget Twig
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {t : BTree V} {w d L p : ℝ} {j : Order}

namespace Order
def bill (A : World V ι) (j : Order) (t : BTree V) (w d : ℝ) :=
  if Late.cherry t then carryFee A t
  else j.credit A t + j.restored t w - j.scale t*rights t w d

def adjusted (A : World V ι) (p : ℝ) (t : BTree V) (w L : ℝ) (n : Note) :=
  transfer A p t w L n + discount A p t*(slack t w/2) +
    Price.turn*max 0 (L-Late.near t w)

def labelPrice (j : Order) (k : Kind) (t : BTree V) (w d : ℝ) :=
  if k == C then m*(Late.near t w+slack t w)+Price.cherry*(Late.near t w-slack t w)
  else j.actualPrice k t w d

theorem price_pass (j : Order) (m : A.Region t) (inn : Inner t)
    (plain : (tag A p t).plain) (w d L : ℝ) :
    let k := tag A p t
    let n := j.note k (j.on t w d)
    j.actualPrice k t w d + excess t.near w/10 +
      (j.credit A t + j.restored t w - j.scale t*rights t w d) ≤
      adjusted A p t w L n := by
  intro k n
  let u := j.on t w d
  obtain ⟨i,v,g,_⟩ := unused plain j u
  have law := charged plain j u t w
  have due := reserved A plain j u t w
  have rate := ratio plain j u
  have e := j.charge_max u t w d
  have zero : n.angle = 0 := rfl
  have cost : bulkLoss k n t w L = Price.turn*max 0 (L-Late.near t w) := by
    rw [bulkLoss,ite_eq_left plain,chargeAt,ite_eq_right v]
  have late : entered (token k n) t w = 0 := ite_eq_right i
  rw [j.priced plain,adjusted,transfer,ite_eq_left ((Late.inner_iff _).mpr inn),passage,
    lower_chip,late,ite_eq_right g,cost]
  change facePrice k n t w - (if u then (E₂*j.claim)*max 0 d else 0) + _ +
      (j.credit A t + _ - _) ≤ _
  have z : discount A p t * (slack t w / 2 + 3*(n.angle * Late.near t w) / 4) =
      discount A p t * (slack t w / 2) := by rw [zero];ring
  rw [z,due,law,rate,credit]
  linarith only [e,retained_nonneg m w]

theorem by_label {a : Job} (b : Both a) (s : Bool)
    (m : A.Region t) (inn : Inner t) (p L w d : ℝ)
    (q : a.typed → queueAt a s = backlogOf t)
    (ty : headAt a s = tag A p t) :
    let j := route a s
    let n := j.sendNote (tag A p t) t w d
    Legal A p t w L n ∧
    j.labelPrice (tag A p t) t w d + excess t.near w/10 + j.bill A t w d ≤
      adjusted A p t w L n := by
  intro j n
  by_cases ch : Late.cherry t
  · have u := is_cherry ch A p
    have eq : n = zero := ite_eq_left (beq_iff_eq.mpr u)
    rw [eq]
    refine ⟨zero_ok ..,?_⟩
    rw [labelPrice,ite_eq_left (beq_iff_eq.mpr u),bill,ite_eq_left ch,adjusted,value_pair ch,
      discount,ite_eq_right (by rw [u];simp),zero_mul,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num [Price.turn]) (le_max_left ..))
  have notC : tag A p t ≠ C := fun x => ch ((uses_cherry A p t).mp (beq_iff_eq.mpr x))
  have pl : (tag A p t).plain := ty ▸ b.typeAt s (fun g => notC (ty.symm.trans g))
  have sel : n = j.note (tag A p t) (j.on t w d) := ite_eq_right (mt beq_iff_eq.mp notC)
  rw [sel,labelPrice,ite_eq_right (mt beq_iff_eq.mp notC),bill,ite_eq_right ch]
  exact ⟨stamp pl (b.ready s q) _,j.price_pass m inn pl w d L⟩

end Order
end
end DD.Weave
