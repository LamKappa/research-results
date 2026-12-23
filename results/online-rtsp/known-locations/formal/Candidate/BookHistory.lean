import Candidate.CashFixed
import Candidate.Unreached
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem changes_live (h : Lawful m.requests m.order act)
    (hit : (m.trialRule x k act).2.2.1=true) :
    act.stop=some k ∧ k.val∈m.order := by
  cases act <;> simp [trialRule] at hit
  · subst k;exact ⟨rfl,h.1⟩
  · obtain ⟨e,_⟩ := hit;subst k;exact ⟨rfl,h.1⟩

theorem Licensed.measured_at (h : Licensed m r C) (law : Lawful m.requests m.order act)
    (seen : (m.instruction act x).2.2.1=true) :
    m.reading x=m.due act.stop := by
  unfold instruction at seen
  cases e : m.indexed x with
  | none => rw [e] at seen;contradiction
  | some i =>
    rw [e] at seen
    obtain ⟨a,p⟩ := changes_live law (x:=x) (k:=i) seen
    unfold indexed at e
    have ok := List.find?_some e
    have v : x∈m.idsOf i := of_decide_eq_true ok
    rw [h.singleton ((m.is_heard i).mp p).1] at v
    rw [a,List.mem_singleton.mp v];rfl

theorem sale_same (same : Drive.See r r' now) (early : m.time≤now) :
    m.paidArc r=m.paidArc r' := by
  have e : Geo.laterThan r m.time=Geo.laterThan r' m.time := by
    funext i;apply Bool.eq_iff_iff.mpr;unfold Geo.laterThan
    have := same i _ early;grind
  funext x k
  simp only [paidArc,Geo.offerHere,Geo.purchase,Geo.action,e]

theorem use_same (seen : Drive.See r r' now) (base : m.time≤now)
    (known : b.2.2.1=true → m.reading x≤now) :
    m.lineCharge r b x=m.lineCharge r' b x ∧
    m.sampleTime r b x=m.sampleTime r' b x ∧ m.sampleTime r b x≤now := by
  by_cases t : b.2.2.1=true
  · have u := known t
    have e := live_same seen u
    have q := Refill.quoted_same (seen.earlier u) m.d m.pool x (m.rings x)
    have v := Refill.quoted_same (seen.earlier base) m.d m.pool x (m.rings x)
    simp only [lineCharge,sampleTime,t,ite_true,e,sample,q,v];split <;> grind
  · simp [lineCharge,sampleTime,t,base]

theorem align_trial (seen : Drive.See r r' now) (base : m.time≤now)
    (known : b.2.2.1=true → m.reading x≤now) :
    m.outing r b x=m.outing r' b x := by
  obtain ⟨p,s,k⟩ := use_same seen base known
  have book : m.booking r b x=m.booking r' b x := by rw [booking,booking,sale_same seen base]
  rw [outing,outing,←s,←p,←book]
  exact known_choice (seen.earlier k) .. 

end OnlineRTSP.Advance.Dock

