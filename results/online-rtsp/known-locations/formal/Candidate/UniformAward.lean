import Candidate.CombineTicket
import Candidate.AdjustTotal
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

def Balanced (z : Record16) (cash : Cash) (f : Index→Rule) (t : Test) : Prop :=
  total (fun i => (billAt z cash i (f i)).bid)=t.useTime ∧
  total (fun i => (billAt z cash i (f i)).loss)=t.loss ∧
  total (fun i => (billAt z cash i (f i)).initial)=t.N

variable {choice : Test} {f : Index→Rule}

theorem Licensed.redeem (h : Licensed m r C) (q : Uniform act m f)
    (out : Balanced m.status (m.cashAt r) f choice) : Totalled m r act choice := by
  have transfer (k : Index) (price : Lot→Rat) :
      sumOn (m.idsOf k) (fun x => price (m.amounts r act x)) =
      sumOn (m.idsOf k) (fun x => price (m.lineCharge r (f k) x)) := by
    apply sumOn_congr;intro x mem
    rw [amounts,h.inscribed mem,(q k).1 x mem]
  have eq (price : Lot→Rat) (all : ∀ k,
      sumOn (m.idsOf k) (fun x => price (m.lineCharge r (f k) x))=
       price (billAt m.status (m.cashAt r) k (f k))) :
      sumOn m.groups.clients (fun x => price (m.amounts r act x))=
        total (fun k => price (billAt m.status (m.cashAt r) k (f k))) := by
    rw [←group_total m.groups h.book]
    apply congrArg total
    funext k
    exact (transfer k price).trans (all k)
  exact ⟨(eq Lot.bid (fun k => (h.totals_at (q k).2).1)).trans out.1,
    (eq Lot.loss (fun k => (h.totals_at (q k).2).2.1)).trans out.2.1,
    (eq Lot.initial (fun k => (h.totals_at (q k).2).2.2)).trans out.2.2⟩

theorem Certified.sum_ready (h : Certified m r C) : total m.status.remain=m.status.R := by
  rw [status,HeadRule.status,record_exact]
  exact h.cash.2.2.2.2.2.2.2.1

end OnlineRTSP.Advance.Dock

