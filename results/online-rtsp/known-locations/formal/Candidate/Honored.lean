import Candidate.ProjectedPrice
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

variable {b : Rule} {q : Rat} {act : Action} {k : Nat}

theorem Certified.agreement (h : Certified m r C) (v : x∈m.X) (k : Well b) :
    (m.lineCharge r b x).Valid := by
  obtain ⟨p,t⟩ := k.1.bounds
  exact ⟨h.book.residual_nonneg x,p,t,h.price_nonnegative x k v⟩

theorem Certified.forested (h : Certified m r C) (v : x∈m.X)
    (t : (Geo.house m.d m.seeds m.late x).isSome=true) (i : k∈Route.shares) :
    let ticket := m.paidArc r x k
    Geo.Paid m.d x (m.rings x) (Geo.laterThan r m.time) (Route.fraction k) ticket ∧
      ticket.1 ≤ Route.fraction k*(m.groups.mu x/2+m.tariff.old x) +
        (1-Route.fraction k)*(3/2*m.groups.mu x-m.groups.residual x+m.tariff.reserve x) := by
  obtain ⟨done,eq⟩ := h.forest x v t k i
  have upper := (h.bid v).1.afford k i
  rw [Route.Tariff.financed,eq,Route.Tariff.slack] at upper
  have st : (m.menu r x).weight=m.groups.mu x := rfl
  obtain ⟨l,tr⟩ := tariff_length m r v
  rw [st,tr,←l] at upper
  refine ⟨done,?_⟩
  rw [show 3/2*m.groups.mu x=3*m.groups.mu x/2 by grind]
  exact upper

theorem Certified.accept_work (h : Certified m r C) (v : x∈m.X) (spec : Well b)
    (sale : (Geo.house m.d m.seeds m.late x).isSome=true)
    (pos : 0<b.1) :
    Accepted m.d m.pool (m.parts x) x (m.rings x) r
      (m.sampleTime r b x) b.1 (m.lineCharge r b x).loss (m.booking r b x) := by
  have p := h.agreement v spec
  have length := (tariff_length m r v).1
  have valid : Terms (via m.d x x (m.rings x)) b.1 (m.lineCharge r b x).loss := by
    rw [←length];exact p
  have used := h.floor v
  rw [length] at used
  by_cases a : b.2.1=true
  · have y := spec.2 a
    have cost : (m.lineCharge r b x).loss=b.1*(m.groups.mu x/2+m.tariff.old x) +
        (1-b.1)*(3/2*m.groups.mu x-m.groups.residual x+m.tariff.reserve x) := by
      simp [lineCharge,Lot.loss,premium,a,y]
    have at0 : m.sampleTime r b x=m.time := by simp [sampleTime,y]
    rw [at0,booking]
    by_cases l : b.1<1
    · obtain ⟨k,eq⟩ := legal_code spec.1 pos l
      have z := h.forested v sale k
      rw [ite_eq_left (by simp [a,pos,l])]
      refine from_sale (sale:=m.paidArc r x (codeOf b.1)) valid ?_ ?_
      · have active := z.1;rw [←eq] at active;exact active
      · have paid := z.2;rw [←eq] at paid;rw [cost];exact paid
    · have q : b.1=1 := by have := spec.1.bounds.2;grind
      rw [ite_eq_right (by simp [l])]
      apply old valid used
      rw [cost,q,show Refill.rate 1=3/2 by decide +kernel]
      have := h.cost_cap x;grind
  · rw [booking,ite_eq_right (by simp [a])]
    cases f : b.2.2.1
    · rw [sampleTime,ite_eq_right (by simp [f])]
      apply old valid used; simp [lineCharge,Lot.loss,premium,a,f]
    · rw [sampleTime,ite_eq_left f]
      apply sample_paid valid used
      simp [lineCharge,Lot.loss,premium,a,f,realized]

end OnlineRTSP.Advance.Dock

