import Candidate.BlanketStep
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}


def order (f : Book) (R b H r W : Rat) :=
  Enclose.select f (b/R) (H/R) (r/R) (splitPrice W r)

structure Chosen (R b H r W : Rat) (c : Code) : Prop where
  live : Current R b H r W
  bounds : syntaxOK c=true
  ok : c.OK (b/R) (r/R)
  usable : c.tag≠0
  pay : target R b H r ≤ R*c.value (b/R) (H/R) (r/R) (splitPrice W r)

theorem picked {f : Book} (fin : ClosedBook f) (cur : Current R b H r W) :
    Chosen R b H r W (order f R b H r W) := by
  have v := decided fin cur.context.situation
  exact ⟨cur,v.syntaxOk,v.admissible,v.executable,
    Rat.mul_le_mul_of_nonneg_left v.pays (Rat.le_of_lt cur.context.pos)⟩

theorem Chosen.wait_legal (a : Chosen R b H r W c) (tag : c.tag=1) :
    pivot<b/R ∧ c.j≤6 := by simpa [Code.OK,tag] using a.ok

theorem Chosen.wait_pay (a : Chosen R b H r W c) (tag : c.tag=1) (step : n<holdLimit) :
    openBill false n R b H r ≤
      openBill (locked c.j) n R (pivot*R) (nextCredit b H R) r := by
  obtain ⟨e,y⟩ := a.wait_legal tag
  have s := a.live
  have ⟨l,m,x,k,_⟩ := wait_time s e
  have u : target R b H r ≤ R*askWait c.j (b/R) (H/R) (r/R) c.sign := by
    simpa [Code.value,tag] using a.pay
  have v := Rat.le_trans u (wait_commit s y c.sign)
  have h0 : Current R (pivot*R) (nextCredit b H R) r W :=
    ⟨s.valid,s.active,l,x,k,s.bills⟩
  have t : promise c.j R (pivot*R) (nextCredit b H R) r ≤
      amount (locked c.j) n R (pivot*R) (nextCredit b H R) r := by
    rw [amount,ite_eq_right (Rat.ne_of_gt s.context.pos),promise]
    by_cases j : c.j=6
    · rw [ite_eq_left j,j,ite_eq_left (by decide),←tail_entry h0];grind
    · rw [ite_eq_right j,locked,ite_eq_right (by simp;omega),ite_eq_left step]
      exact Rat.le_refl
  rw [current_charge s step,openBill];unfold risk;grind

theorem Chosen.into_flat (a : Chosen R b H r W c) (tag : c.tag=2 ∨ c.tag=3)
    (step : n<holdLimit) : openBill false n R b H r ≤ openBill true n R b H r := by
  have m := a.live
  rw [current_charge m step,openBill,amount,ite_eq_right (Rat.ne_of_gt m.context.pos),
    ite_eq_left rfl,←tail_entry m]
  have b0 := a.pay
  rcases tag with f|f
  · have q : target R b H r ≤ R*(H/R) := by simpa [Code.value,f] using b0
    have t := m.context.prev;grind
  · have q : target R b H r ≤ commitment 6 R b H r := by
      simpa [Code.value,f,commitment] using b0
    grind

def part (c : Code) (R b r : Rat) := c.q (b/R) (r/R)

theorem Chosen.funded (a : Chosen R b H r W c) (tag : 4 ≤ c.tag) :
    0 ≤ part c R b r ∧ part c R b r ≤ 1 ∧
    part c R b r*(r/R) ≤ b/R ∧ part c R b r*r ≤ b := by
  have v := a.ok
  simp only [Code.OK,ite_eq_right (by omega : c.tag≠0),ite_eq_right (by omega : c.tag≠1),
    ite_eq_right (by omega : ¬(c.tag=2∨c.tag=3))] at v
  exact ⟨v.1.1,v.1.2.1,v.1.2.2,a.live.context.take v.1.2.2⟩

theorem Chosen.stay (a : Chosen R b H r W c) (tag : c.tag=4) :
    1/10000 ≤ part c R b r ∧
    afterLoss (b/R) (r/R) (part c R b r*(r/R)) ≤
      initialLoss (b/R) (r/R) (part c R b r*(r/R)) := by
  have v := a.ok
  simp only [Code.OK,ite_eq_right (by omega : c.tag≠0),ite_eq_right (by omega : c.tag≠1),
    ite_eq_right (by omega : ¬(c.tag=2∨c.tag=3)),ite_eq_left tag] at v
  exact v.2

theorem Chosen.sold (a : Chosen R b H r W c) (tag : 4<c.tag) :
    Permitted c.j (c.tail (b/R) (r/R)) (b/R-part c R b r*(r/R)) (1-r/R) ∧
    Refill.OfferOK r (part c R b r) c.a (c.M (b/R) (r/R)) c.omega := by
  have v := a.ok
  simp only [Code.OK,ite_eq_right (by omega : c.tag≠0),ite_eq_right (by omega : c.tag≠1),
    ite_eq_right (by omega : ¬(c.tag=2∨c.tag=3)),ite_eq_right (by omega : c.tag≠4)] at v
  obtain ⟨⟨l,h,_⟩,e,r0,k,n0,bound⟩ := v
  exact ⟨e,a.live.valid,l,h,r0,k,(permitted_rate e).2,n0,bound⟩

end OnlineRTSP.Listing

