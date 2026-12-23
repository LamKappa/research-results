import Candidate.Market
import Candidate.TwoPaths
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {j : V} {w : Route.Series V} {rack : V → Route.Tariff}

variable {l : Route.Bundle V} {req : V → Bool} {k : Route.Plan V}

variable {line : List V} {nn : 0 ≤ K}

variable {u : GroupData V} {A : Launch} {v : V × Route.Plan V}


def submit (d : Space V) (u : GroupData V) (v : V × Route.Plan V) :=
  asProposal u (register v.2.2) v (Route.toll d true v.2.1) (Route.toll d false v.2.1)

def delayValue (A : Launch) (l c m z : Rat) :=
  let D := l+c-A.x
  let sigma := l+c-(c+min l (min c (A.length/2)))
  max 0 (max (D+z) (max (m-A.B+D+A.excess-sigma-(A.x-A.y)/2)
    (A.c+(1-A.a)*D-(A.L-A.excess)-A.k*A.excess)))

def delayCost (d : Space V) (A : Launch) (groups : List V) (v : V × Route.Plan V) :=
  delayValue A (Route.toll d true v.2.1) (Route.toll d false v.2.1)
    (sumOn groups (quote1 v.2.2)) (sumOn groups (quote2 v.2.2))

omit [DecidableEq V] in
theorem delay_formula {U : Type} (A : Launch) (z : Proposal U) :
    defer A z=delayValue A z.first z.second (total z.old) (total z.reserve) := by
  unfold defer delayValue spare Deterministic.extra tail;grind

theorem delay_exact (h : Bounds u) (d : Space V) (A : Launch) (v : V × Route.Plan V) :
    defer A (submit d u v) = delayCost d A u.clients v := by
  rw [delay_formula]
  unfold submit asProposal delayCost
  dsimp only
  rw [group_total u h,group_total u h]
  rfl

structure ValidPick (d : Space V) (u : GroupData V) (X : List V) (o : V)
    (req : V → Bool) (rack : V → Route.Tariff) (v : V × Route.Plan V) : Prop where
  cut : v.1 ∈ X
  route : Route.Routing X req o v.1 v.2.1
  orders : (v.2.2.map Prod.fst).Perm X
  law : Route.realized rack v.2.1 v.2.2
  caps : PriceCaps u (register v.2.2)
  legal : (submit d u v).Legal

theorem valid_submitted (nd : X.Nodup) (posted : Posted d pool se t o X r time rack)
    (b : Bounds (market d pool se t o X rack))
    (hit : v ∈ dualBook d X o req rack K nn) :
    ValidPick d (market d pool se t o X rack) X o req rack v := by
  rcases v with ⟨j,k⟩
  obtain ⟨m,terms,_⟩ := Route.live_all nd hit
  have law := (Route.decode_bids posted.trust terms.usable.choices).1
  have caps := register_valid d pool se t o nd terms.usable.choices.assigns posted.trust law
  exact ⟨m,terms.route,terms.usable.choices.assigns,law,caps,prices_legal _ _ b caps ..⟩

theorem submit_comparison (h : Geometry d pool o se s t K) (sub : X ⊆ backbone d pool se t o)
    (nd : X.Nodup) (b : Bounds (market d pool se t o X rack))
    (valid : ValidPick d (market d pool se t o X rack) X o req rack v)
    (timeEq : time=1-A.B+A.excess) {f : Rat}
    (q : Quick C A.x time f (Route.toll d true v.2.1) (Route.toll d false v.2.1)
      (sumOn v.2.2 Route.value1) (sumOn v.2.2 Route.value2)) :
    Comparison A (submit d (market d pool se t o X rack) v) (delta C A.x)
      (errorLimit C) (overrun f A.x) := by
  obtain ⟨a,m⟩ := register_total h sub nd valid.orders b valid.caps
  unfold Comparison Deterministic.extra submit asProposal register
  dsimp only
  rw [a]
  obtain ⟨e,j,k⟩ := q
  exact ⟨e,by grind,Rat.le_trans m k⟩

end OnlineRTSP.Geo
