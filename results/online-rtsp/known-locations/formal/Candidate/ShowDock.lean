import Candidate.ConfirmCheck
import Candidate.PaidReturn
namespace OnlineRTSP.Controller
open Network Geo Deterministic
variable {n J : Nat} {d : Data n} {r : Calendar n} {u k w : Rat}

variable {m : MapData n}

def quay (m : MapData n) (J : Nat) (r : Calendar n) : Advance.Dock (Site n) :=
  let y := m.post J r
  ⟨geometry m.data,sites n,m.balls,m.start,m.stop,none,J,(m.outward J r).1,
    Drive.done (m.outward J r).2.1,m.leftovers J r,m.launch J r,y.1,y.2.2.1,y.2.2.2⟩

theorem quay_same (v : UnitInput m J) (sm : m.routeCost≤45/100)
    {r' : Calendar n} (same : SameUntil r r' u)
    (back : (m.outward J r).1≤u) (no : m.ready J r=false) :
    quay m J r=quay m J r' := by
  obtain ⟨a,b,_,c⟩ := MapData.same_post v sm same back no
  simp only [quay,MapData.launch,a,b,c]

theorem transfer_gap {C x z : Rat} (h : z≤Geo.delta C x+100*Geo.errorLimit C) :
    z≤baseGap x C+100*slackCost C := by
  unfold Geo.delta Geo.errorLimit at h;unfold baseGap slackCost;grind

theorem return_start (v : UnitInput m J) (sm : m.routeCost≤45/100)
    (no : m.ready J r=false) :
    Advance.Dock.Starts (quay m J r) (reveal r) (OPT m.data r) := by
  let a := m.first v sm
  have g := a.next_ready r no
  have h := Bit.Arrival.sound _ g
  have c := a.actual r
  have p := v.proper.geom
  obtain ⟨_,k,_,_,_,near,len,_,_,q⟩ := h
  obtain ⟨svc,_,z,_⟩ := q
  have lb := p.base all_sites (dated_opt m.data r) v.proper.near v.unit
  rw [show 1+6*Geo.tau=staticAllowance by decide +kernel] at lb
  refine ⟨p,all_sites,v.strict,c.returned.stock,g.2.2.2.1,c.actual.distinct,?_,
    g.2.1,k.1,lb,(c.returned.good p all_sites).2.1,?_,near,len.symm,svc.1.pick.route,svc.2.1⟩
  · exact from_tick .. 
  · exact transfer_gap z

def second (g : Enclose.Book) (J : Nat)
    (dec : ∀ {n}, Advance.Dock (Site n) → (Site n→Rat) → Advance.Decision (Site n))
    (pay : ∀ {n}, Advance.Dock (Site n) → Advance.Decision (Site n) → (Site n→Rat) → Site n→Bool) :
    Controller.Plan 0 := fun m _ r =>
  let x := quay m J r
  let a := dec x (reveal r)
  x.execute g a (pay x a (reveal r)) (reveal r)

end OnlineRTSP.Controller

