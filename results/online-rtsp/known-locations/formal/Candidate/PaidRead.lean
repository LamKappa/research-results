import Candidate.ReadInvoice
namespace OnlineRTSP.Geo
open Network Listing
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {pairs : V → List V} {done : List V} {charge : V → Rat} {J : Nat}
    {g0 : Enclose.Book}

variable {stamp val : V→Rat}
    {visits : List (Listing.Station V)} {tr : Listing.Trip V} {mode : Bool} {parts : V→List V}
    {now H pay : Rat} {choice : Alternates V}

theorem Samples.earliest (b : Samples d pool se t o r A done pairs X stamp val)
    (h : Geometry d pool o se s t (2*sparseFactor J)) (full : ∀ v,v∈pool)
    (m : Outstanding d pool se t o done pairs) (q : Geo.Dated d r pool o C p)
    (log : Listing.PaidTrip d pool parts r o visits u time mode B H tr pay)
    (loc : LocatedList d pool se t o parts visits) (early : A+d.d o u≤time)
    (nn : 0≤A) (tally : 0<sumOn X val) (choice : Alternates V) :
    sumOn X val+via d o o (lastPrice d pool o visits tr J choice)≤C-A+8*tau*C := by
  have dest := loc.last (tr:=tr) (opt:=choice) h full
    (by rw [d.diag];exact Rat.le_refl : d.d o o≤0)
  have actual := far_luggage log loc early
  apply b.invoice h full m q dest nn tally
  intro y k
  exact (wanted_iff.mp k).2.imp_right (actual y)

variable {Route0 : Type} {init : Deterministic.Launch} {plan : Deterministic.Proposal Route0}
    {delay measure : Rat}

theorem spare_from_prices (timeEq : A=trigger init) (nn : 0≤C)
    (bill : measure+S≤C-A+8*tau*C) :
    measure≤Deterministic.free init plan delay+
      (Deterministic.totalGap init.x C-delay)+init.x+Deterministic.extra init plan-S := by
  have e := Rat.mul_le_mul_of_nonneg_right (show 8*tau≤101/100000000000 by decide +kernel) nn
  rw [timeEq] at bill
  unfold trigger at bill
  unfold Deterministic.free Deterministic.buffer Deterministic.totalGap Deterministic.baseGap
    Deterministic.slackCost
  grind

theorem safe_extension (cap : Deterministic.shortcutOK init plan S)
    (s1 : init.length≤init.x-init.y) (timeEq : A=trigger init) (nn : 0≤C)
    (earliest : delay ≤ Deterministic.baseGap init.x C+100*Deterministic.slackCost C)
    (bill : 0<measure → measure+S≤C-A+8*tau*C)
    (funded : 0<Deterministic.free init plan delay) :
    let d := Deterministic.usedDelay (HeadRule.status init plan delay) measure
    0≤d ∧ d≤Deterministic.totalGap init.x C-delay+init.x+Deterministic.extra init plan-S := by
  have slack : delay≤Deterministic.totalGap init.x C := by
    unfold Deterministic.totalGap
    unfold Deterministic.slackCost at *;grind
  rw [HeadRule.status,Deterministic.second_exact]
  exact Deterministic.second_bound cap s1 slack
    (fun pos => spare_from_prices timeEq nn (bill pos)) funded

end OnlineRTSP.Geo

