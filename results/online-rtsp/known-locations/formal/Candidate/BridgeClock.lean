import Candidate.BridgeLength
namespace OnlineRTSP.Advance
open Network Deterministic Listing
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}
variable {se : List (Geo.Ball V)} {s t : Geo.Stage V}
    {line taken X : List V} {parts rem pairs paid : V→List V}
    {lots : V→Lot} {over : V→Rat} {entry : Test} {z : Record16} {head : Bool} {C : Rat}
variable {served selected pre own P Q post pure delayed : List V} {tag : V→Bool}
    {trial : V→List V × List V} {mark : V→Rat} {stamp : V→Rat} {i j : V} {J : Nat}
variable {need : V→List V}
variable {route : Type} {init : Launch} {offer : Proposal route} {delay : Rat}
    {W0 : Route.Series V} {pivot : V} {tasks : V→Task V} {routeIn : List V}

theorem entry_time {W E : Rat}
    (n : Geo.trigger init+offer.first+offer.second+z.F=1+init.x+delay)
    (start : time=Geo.trigger init+L+entry.useTime+W+E)
    (cash : B=z.F-entry.useTime+addTime entry.entry-W)
    (path : L+D≤offer.first+offer.second) (nn : 0≤E)
    (leg : entry.entry=.back → L=offer.first) :
    HeadRule.leftBudget init offer delay L entry.entry≤time+B ∧
    time+D+B≤1+init.x+delay+addTime entry.entry+E := by
  cases e : entry.entry <;> simp only [HeadRule.leftBudget,addTime,e] at * <;> grind

theorem Bridge.budget_clock (a : Bridge d o offer entry.entry X pre taken line j L)
    (input : Issued lots X (HeadRule.status init offer delay) entry head)
    (funded : Settlement d parts lots over rem X taken line)
    (start : time=Geo.trigger init) (tasks : V→Task V)
    (dt : ∀ v∈X,(tasks v).2=elapsed lots over v)
    (served : List V) :
    let B := budget lots over X (HeadRule.status init offer delay) entry
    let H := handover time L X tasks
    HeadRule.leftBudget init offer delay L entry.entry≤H+B ∧
    H+driveLength d j o (jobs lots over served rem line)+B≤
      1+init.x+delay+addTime entry.entry+error lots over X := by
  have k : workOf tasks X=entry.useTime+debit lots over X+error lots over X :=
    (sumOn_congr X dt).trans (input.rest over)
  have e := (Geo.service_terms d served line rem (charge lots over) j o).2
  have p : handover time L X tasks=
      Geo.trigger init+L+entry.useTime+debit lots over X+error lots over X := by
    rw [handover,start,k];grind
  unfold jobs
  rw [e]
  exact entry_time (balance_eq init offer delay) p rfl a.total funded.columns.2.2.1 a.distance

end OnlineRTSP.Advance

