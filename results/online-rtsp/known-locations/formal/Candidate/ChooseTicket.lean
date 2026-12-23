import Candidate.PermittedDeck
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

def cashAt (m : Dock V) (r : V→Rat) := actualPrices m.offer (m.live r)
def halvesAt (m : Dock V) := halves m.groups m.tariff
def trialMenu (m : Dock V) (r : V→Rat) :=
  stationPlan m.requests m.order m.status (m.cashAt r) m.halvesAt

def pick (m : Dock V) (r : V→Rat) := (m.trialMenu r).getD .direct
def firstCheck (m : Dock V) (r : V→Rat) (act : Action) :=
  act.quote m.status (m.cashAt r) m.halvesAt (readStop m.order (m.cashAt r) act.stop)

theorem Licensed.scoped (h : Licensed m r C) :
    Slim m.requests ∧ m.requests∈allRequests := by
  have ord : Ordered m.launch.masses := by
    rw [h.mass];exact pack_ordered h.book.mu_nonneg h.book.normalized
  obtain ⟨c,p⟩ := h.picked
  obtain ⟨_,_,u,v⟩ := routed_menu ord h.launchNN h.small p (canPromote m.groups)
    (Deterministic.spare m.launch m.offer) m.launch.excess
  have e : active m.launch.masses=activeCount m.groups := by rw [h.mass];rfl
  rw [e] at u v
  exact ⟨u,v⟩

theorem Licensed.limits (h : Licensed m r C) :
    m.requests.menu.ask≤m.requests.heads ∧ m.requests.heads≤3 := by
  have y : (activeCount m.groups).val≤3 := by have := (activeCount m.groups).isLt;omega
  exact chosenMenu_spec y (modeAt_sound h.legal.2.2.2.2.2.2
    (Deterministic.spare m.launch m.offer) m.launch.excess).2 (canPromote m.groups)

theorem Licensed.chosen (h : Licensed m r C) (closed : entireD=true) :
    let a := m.pick r
    let t := m.firstCheck r a
    m.trialMenu r=some a ∧ Lawful m.requests m.order a ∧ passes m.status t=true ∧
    Deterministic.Covers t.table (actionHead a) ∧ t.table∈priceTables := by
  obtain ⟨k,b,_,_,e,p,mem,hit,_⟩ := h.plan closed
  have eq : m.trialMenu r=some b := p
  have legal := from_deck h.scoped.1 h.limits.2 h.toStarts.attend h.scoped.2 e mem
  have q : m.pick r=b := by rw [pick,eq];rfl
  rw [q]
  exact ⟨eq,legal,hit,legal.rates ..⟩

theorem Licensed.depot_fails (h : Licensed m r C) (closed : entireD=true)
    (observation : (m.pick r).stop ≠ none) : 0<free m.launch m.offer m.delay :=
  onroad_funded h.cash h.early.pick.legal h.pay h.legal.2.2.1 (h.plan closed)
    (h.chosen closed).1 observation

end OnlineRTSP.Advance.Dock

