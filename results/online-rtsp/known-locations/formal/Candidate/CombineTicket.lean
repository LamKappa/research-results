import Candidate.FourLabels
import Candidate.ActiveTrial
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

def billAt (z : Record16) (cash : Cash) (k : Index) (b : Rule) : Lot :=
  let fee := if b.2.2.1 then cash.live k else cash.old k
  let l := z.remain k
  (l,b.1,premium l (z.masses k) fee (cash.reserve k) b,b.2.2.2)

def Uniform (act : Action) (m : Dock V) (f : Index→Rule) :=
  ∀ k, (∀ x∈m.idsOf k,m.trialRule x k act=f k) ∧ ((f k).2.2.1=true → k.val∈m.order)

theorem price_sum {A : Type} (l : List A) (v w z u : A→Rat) (b : Rule) :
    sumOn l (fun x => premium (v x) (w x) (z x) (u x) b) =
      premium (sumOn l v) (sumOn l w) (sumOn l z) (sumOn l u) b := by
  unfold premium
  split
  · have half : sumOn l (fun x => w x/2)=sumOn l w/2 := by
      simp only [Rat.div_def,sum_scale]
    rw [sumOn_add,sum_left,sum_left,sumOn_add,half,sumOn_add,sum_subtract,sum_left]
  · exact sum_left .. 

theorem Certified.sums_known (h : Certified m r C) (k : Index) :
    sumOn (m.idsOf k) m.groups.residual=m.status.remain k ∧
    sumOn (m.idsOf k) m.groups.mu=m.status.masses k ∧
    sumOn (m.idsOf k) m.tariff.old=m.offer.old k ∧
    sumOn (m.idsOf k) m.tariff.reserve=m.offer.reserve k := by
  rw [status,HeadRule.status,record_exact]
  simp only [h.balance,h.mass]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Licensed.sums_visible (h : Licensed m r C) (a : k.val∈m.order) :
    sumOn (m.idsOf k) (m.realized r) = m.live r k := by
  rw [h.singleton ((m.is_heard k).mp a).1,live,ite_eq_left a];exact Rat.add_zero _

theorem Licensed.totals_at (h : Licensed m r C)
    (active : b.2.2.1=true → k.val∈m.order) :
    let l := m.idsOf k
    let f := fun x => m.lineCharge r b x
    let q := billAt m.status (m.cashAt r) k b
    sumOn l (fun x => (f x).bid)=q.bid ∧ sumOn l (fun x => (f x).loss)=q.loss ∧
      sumOn l (fun x => (f x).initial)=q.initial := by
  obtain ⟨cost,amount,prev,extra⟩ := h.sums_known k
  intro l f q
  have price : sumOn l (fun x => if b.2.2.1 then m.realized r x else m.tariff.old x)=
      if b.2.2.1 then (m.cashAt r).live k else (m.cashAt r).old k := by
    cases e : b.2.2.1
    · simpa only [e,Bool.false_eq_true,ite_false] using
        (show sumOn l m.tariff.old=(m.cashAt r).old k from prev)
    · simp only [ite_true];exact h.sums_visible (active e)
  have bid : sumOn l (fun x => (f x).bid)=q.bid := by
    change sumOn (m.idsOf k) (fun x => b.1*m.groups.residual x)=b.1*m.status.remain k
    rw [sum_left,cost]
  have fee : sumOn l (fun x => (f x).loss)=q.loss := by
    dsimp only [l,f,lineCharge,Lot.loss,q,billAt]
    rw [price_sum,cost,amount,price,extra]
    rfl
  refine ⟨bid,fee,?_⟩
  by_cases inList : b.2.2.2=true
  · have eq (x) : (f x).initial=m.groups.residual x-(f x).bid+(f x).loss := by
      rw [Lot.initial,ite_eq_left (show (f x).listed=true from inList),Lot.nominal];rfl
    rw [sumOn_congr l (fun x _ => eq x),sumOn_add,sum_subtract,bid,fee,
      Lot.initial,ite_eq_left (show q.listed=true from inList),Lot.nominal,cost]
    rfl
  · simp only [Lot.initial,f,q,Lot.listed,lineCharge,billAt,inList,Bool.false_eq_true,ite_false,sum_empty]

end OnlineRTSP.Advance.Dock

