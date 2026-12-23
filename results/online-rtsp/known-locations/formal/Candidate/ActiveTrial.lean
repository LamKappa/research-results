import Candidate.Honored
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

variable {b : Rule} {act : Action} {q : Rat}

theorem paid_wait (m : Dock V) (r : V→Rat) (v : x∈m.X)
    (stop : b.1*m.groups.residual x≤(m.lineCharge r b x).loss) :
    m.outing r b x=([],m.rings x) := by
  rw [(tariff_length m r v).1] at stop
  simp only [outing,advertised,ite_eq_left stop]

theorem Certified.complete_offer (h : Certified m r C) (v : x∈m.X) (spec : Well b) :
    Bound m.d (m.parts x) x (m.rings x) r (m.sampleTime r b x) b.1 (m.lineCharge r b x).loss
      (m.outing r b x) := by
  have k := h.agreement v spec
  have t : Terms (m.groups.residual x) b.1 (m.lineCharge r b x).loss := k
  by_cases skip : b.1*m.groups.residual x≤(m.lineCharge r b x).loss
  · rw [paid_wait m r v skip]
    rw [(tariff_length m r v).1] at skip t
    exact Advance.wait t skip _ _ _
  · have pos : 0<b.1 := by
      have a := t.cost;have u := t.share
      by_cases z : b.1=0
      · rw [z,Rat.zero_mul] at skip;contradiction
      · grind
    have z : (Geo.house m.d m.seeds m.late x).isSome=true := by
      by_cases p : (Geo.house m.d m.seeds m.late x).isSome=true
      · exact p
      · have e : m.groups.residual x=0 := by
          rw [(tariff_length m r v).1,rings,Geo.collectLeft,ite_eq_right p,via_nil,m.d.diag]
        have u := t.cost;rw [e,Rat.mul_zero] at skip;contradiction
    exact (h.accept_work v spec z pos).spend (h.toStarts.here v)

theorem Certified.pays_local (h : Certified m r C) (v : x∈m.X) (g : Lawful m.requests m.order act) :
    (m.amounts r act x).Valid ∧
    Excursion.Duties (m.rings x)
        (Geo.laterThan r (m.sampleTime r (m.instruction act x) x)) (m.prepay r act x) ∧
    Excursion.outlay m.d x (m.amounts r act x).bid (m.prepay r act x)≤
      (m.amounts r act x).capped+4*ringGap m.d m.parts x := by
  have a := h.complete_offer v (applicable g x)
  refine ⟨h.agreement v (applicable g x),a.cases,?_⟩
  unfold prepay amounts Lot.bid Lot.capped Lot.before
  change Excursion.outlay m.d x ((m.instruction act x).1*m.groups.residual x) _≤
    kept (m.groups.residual x) _ _+_
  rw [(tariff_length m r v).1];exact a.price

end OnlineRTSP.Advance.Dock

