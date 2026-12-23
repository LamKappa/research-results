import Candidate.ReferenceTravel
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

theorem Starts.here (h : Starts m r C) (v : x∈m.X) :
    Refill.Standing m.pool (m.parts x) (m.rings x) x :=
  (h.old.station (charge:=fun _ => 0) h.metric h.all (Geo.active_subset m.d m.pool m.seeds m.late m.o m.done v)).1

theorem Starts.inspection (h : Starts m r C) (v : x∈m.X) {i : Geo.Ball V}
    (a : Geo.house m.d m.seeds m.late x=some i) :
    Refill.quote m.d m.pool x (m.rings x) r m.time=(m.menu r x).unseen := by
  have k := Geo.active_subset m.d m.pool m.seeds m.late m.o m.done v
  have ok := h.metric.assembly.coarse.ok.label a
  have eq := (Geo.paired_back h.metric.assembly k ok).mp a
  have u : Refill.inspect m.pool x (m.rings x) r m.time=
      Geo.notReady m.pool r m.time x (Geo.cell m.d m.pool m.seeds m.late i) := by
    apply List.filter_congr
    intro y my
    have key := h.old.status i ok y
    rw [eq] at key
    have paid : y∈m.done → r y≤m.time := h.released y
    have e : m.rings x=m.left x := by simp [rings,Geo.collectLeft,a]
    rw [e]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    grind
  change Refill.quote m.d m.pool x (m.rings x) r m.time= Geo.waitAt m.d m.pool m.seeds m.late m.o r m.time x
  rw [Refill.quote,u,Geo.waitAt,a,Option.map_some,Option.getD_some,Geo.localWait,eq]

theorem Certified.floor (h : Certified m r C) (v : x∈m.X) :
    min (Refill.quote m.d m.pool x (m.rings x) r m.time) (2*m.groups.residual x/3)≤m.tariff.old x := by
  cases e : Geo.house m.d m.seeds m.late x with
  | none =>
    have t := (h.toStarts.here v).measured m.d r m.time
    have k : m.rings x=[] := by simp [rings,Geo.collectLeft,e]
    have pos : 0≤m.tariff.old x := h.early.pick.caps.old_nonneg _
    rw [k,via_nil,m.d.diag] at t
    rw [k];grind
  | some a =>
    obtain ⟨p,q⟩ := tariff_length m r v
    rw [h.toStarts.inspection v e,p,←q];exact (h.bid v).1.floor

theorem Certified.cost_cap (h : Certified m r C) (x : V) :
    m.tariff.old x≤m.groups.mu x := by
  have k : m.tariff.old x≤2*m.groups.residual x/3 := h.early.pick.caps.cap _
  have y := h.book.shortened x;grind

end OnlineRTSP.Advance.Dock

