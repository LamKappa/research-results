import Candidate.RouteMachine
namespace OnlineRTSP.Route
open Network
variable {V : Type} [DecidableEq V] {o j : V} {X : List V} {P : Rules V}
    {spec : Accuracy} {z : Plan V} {x : PairInput}

theorem offer_iff :
    (j,z) ∈ offers P X o spec ↔ j ∈ X ∧ z ∈ pairBook P X o j spec := by
  simp [offers,List.mem_flatMap,List.mem_map,Prod.mk.injEq]

theorem live_all (nd : X.Nodup) (m : (j,z) ∈ offers P X o spec) :
    j ∈ X ∧ Matches P X o j z ∧ ∀ v ∈ z.1, simple X v :=
  ⟨(offer_iff.mp m).1,pair_live nd (offer_iff.mp m).2⟩

structure Admissible (spec : Accuracy) (u : PairInput) : Prop where
  order : u.X.Nodup
  home : none ∈ u.X
  light : Geo.Light (geometry u.data) u.X spec.K
  bound : ∀ x ∈ u.X, ∀ y ∈ u.X, (geometry u.data).d x y ≤ 9/40
  rewards : ∀ x ∈ u.X, 0 ≤ u.profit x

def RewardClause (spec : Accuracy) (u : PairInput) :=
  ∀ j ∈ u.X, ∀ (w : Series (Site u.n)) (C : Rat), Routing u.X u.required none j w →
    work (geometry u.data) w ≤ 2*C → 1 ≤ (1+6*Geo.tau)*C →
    ∃ z, (j,z) ∈ (u.delivery spec).1 ∧
      (∀ c, toll (geometry u.data) c z.1 ≤ toll (geometry u.data) c w+trackSlack*C) ∧
      collected u.profit u.X w ≤ collected u.profit u.X z.1

def PriceClause (spec : Accuracy) (u : PairInput) :=
  ∀ j ∈ u.X, ∀ (w : Series (Site u.n)) (C : Rat) (f g : Site u.n → Rat),
    Routing u.X u.required none j w → localLaw u.rack w f g u.X →
    work (geometry u.data) w ≤ 2*C → 1 ≤ (1+6*Geo.tau)*C →
    ∃ z, (j,z) ∈ (u.delivery spec).2 ∧
      (∀ c, toll (geometry u.data) c z.1 ≤ toll (geometry u.data) c w+trackSlack*C) ∧
      sumOn z.2 value1 ≤ sumOn u.X f+trackSlack*C ∧ sumOn z.2 value2 ≤ sumOn u.X g+trackSlack*C

structure Guarantees (spec : Accuracy) (u : PairInput) : Prop where
  front : ∀ j z, (j,z) ∈ (u.delivery spec).1 →
    j ∈ u.X ∧ Routing u.X u.required none j z.1 ∧ ∀ v ∈ z.1, simple u.X v
  ledger : ∀ j z, (j,z) ∈ (u.delivery spec).2 →
    j ∈ u.X ∧ Routing u.X u.required none j z.1 ∧ (z.2.map Prod.fst).Perm u.X ∧
      realized u.rack z.1 z.2 ∧ ∀ v ∈ z.1, simple u.X v
  earns : RewardClause spec u
  pays : PriceClause spec u

theorem both (h : Admissible spec x) (t : spec.eps=pairTolerance) : Guarantees spec x := by
  have sound : ∀ i ∈ x.X, (x.rack i).Trusted := fun i _ => x.sound i
  constructor
  · intro j z m
    obtain ⟨a,b,c⟩ := live_all (spec:=spec)
      (P:=bounty (geometry x.data) x.X x.required x.profit) (o:=none) h.order m
    exact ⟨a,b.route,c⟩
  · intro j z m
    obtain ⟨a,b,c⟩ := live_all (spec:=spec)
      (P:=prices (geometry x.data) x.X x.required x.rack) (o:=none) h.order m
    exact ⟨a,b.route,b.usable.choices.assigns,(decode_bids sound b.usable.choices).1,c⟩
  · intro j m w C law lim cond
    obtain ⟨z,a,_,cost,prize⟩ := reward_offer h.light h.order t h.bound h.rewards law lim cond
    exact ⟨z,offer_iff.mpr ⟨m,a⟩,cost,prize⟩
  · intro j m w C f g law fees lim cond
    obtain ⟨z,a,_,cost,_,_,p,q⟩ := price_offer h.light h.order t h.bound sound law fees lim cond
    exact ⟨z,offer_iff.mpr ⟨m,a⟩,cost,p,q⟩

end OnlineRTSP.Route
namespace OnlineRTSP.Bit
open Stack Route

def jointGoal (spec : Accuracy) (vm : Machine) (p : Poly) : Prop :=
  ∀ u : PairInput, Admissible spec u →
    (∃ k, vm.Sends (pack (encode u.readings)) k (pack (encode (u.delivery spec))) ∧
      k ≤ p.atN (pack (encode u.readings)).length) ∧ Guarantees spec u

theorem joint_machine (K : Rat) (nn : 0 ≤ K) :
    ∃ (vm : Machine) (p : Poly),
      jointGoal (Route.fixed K pairTolerance nn (by decide +kernel)) vm p := by
  let a := Route.fixed K pairTolerance nn (by decide +kernel)
  obtain ⟨vm,p,h⟩ := pair_machine a
  exact ⟨vm,p,fun u d => ⟨h u,both d rfl⟩⟩

end OnlineRTSP.Bit
