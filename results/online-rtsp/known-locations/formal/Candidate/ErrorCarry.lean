import Candidate.FirstAccount
namespace OnlineRTSP.Advance
open Network Deterministic Listing
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}
variable {se : List (Geo.Ball V)} {s t : Geo.Stage V}
    {line taken X : List V} {parts rem pairs paid : V→List V}
    {lots : V→Lot} {over : V→Rat} {entry : Test} {z : Record16} {head : Bool} {C : Rat}

def budget (lots : V→Lot) (over : V→Rat) (X : List V) (z : Record16) (entry : Test) :=
  z.F-entry.useTime+addTime entry.entry-debit lots over X

def jobs (lots : V→Lot) (over : V→Rat) (done : List V) (rem : V→List V)
    (line : List V) :=
  Geo.serviceLine done rem (charge lots over) line

theorem Settlement.receipt (q : Settlement d parts lots over rem X taken line)
    (h : Issued lots X z entry head) (first : FirstBill lots X line entry)
    (lower : 1≤staticAllowance*C) (radius : sumOn X (ringGap d parts)≤D) (done : List V) :
    let stops := jobs lots over done rem line
    let B := budget lots over X z entry
    HeadRule.Debits z entry head (sizeOfList stops) (lead stops) B
      (error lots over X+leakage d parts stops+risk (HeadRule.quota (sizeOfList stops) B))
      (smallError C D) := by
  intro stops B
  obtain ⟨price,m,a⟩ := q.first first done
  have t := q.columns
  refine ⟨h.priced,h.valid,h.test,price,m,trim lots X,debit lots over X,t.1,t.2.1,?_⟩
  have eq : sizeOfList stops=sumOn line (charge lots over) :=
    by rw [show stops=Geo.serviceLine done rem (charge lots over) line from rfl,sizeOfList,
      Geo.serviceLine,sum_map]
  rw [eq]
  exact ⟨(q.sums h).1,rfl,a,q.total h lower radius done B⟩

variable {served : List V}

theorem Settlement.stops (q : Settlement d (Geo.partsAt d pool se t) lots over rem
    (Geo.activePoints d pool se t o done) taken line)
    (history : Geo.Assignment d se t (Geo.activePoints d pool se t o done) done served pairs
      paid rem taken line)
    (h : Geo.Geometry d pool o se s t K) (old : Geo.Outstanding d pool se t o done pairs)
    (full : ∀ v,v∈pool) :
    Geo.LocatedList d pool se t o (Geo.partsAt d pool se t) (jobs lots over served rem line) :=
  history.located h old full
    (fun x h => q.columns.2.2.2.1 x (history.all.subset (List.mem_append_right _ h)))

theorem Settlement.global (q : Settlement d (Geo.partsAt d pool se t) lots over rem
    (Geo.activePoints d pool se t o done) taken line)
    (h : Geo.Geometry d pool o se s t K) (input : Issued lots (Geo.activePoints d pool se t o done) z entry head)
    (first : FirstBill lots (Geo.activePoints d pool se t o done) line entry)
    (lower : 1≤staticAllowance*C) :
    let X := Geo.activePoints d pool se t o done
    let stops := jobs lots over served rem line
    let B := budget lots over X z entry
    HeadRule.Debits z entry head (sizeOfList stops) (lead stops) B
      (error lots over X+leakage d (Geo.partsAt d pool se t) stops+
        risk (HeadRule.quota (sizeOfList stops) B))
      (smallError C (Geo.diamSum d pool se t)) :=
  q.receipt input first lower (ring_cap h (h.todos done).1 (Geo.active_subset ..)) served

end OnlineRTSP.Advance

