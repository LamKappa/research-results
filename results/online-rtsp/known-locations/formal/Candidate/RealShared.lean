import Candidate.PassingCharges
namespace OnlineRTSP.Geo
open Network Listing
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {a0 : Listing.Station V} {out : Listing.Output V} {parts : V → List V}
    {stops : List (Listing.Station V)} {tr : Listing.Trip V} {flat : Bool}
    {vs : List V} {R H W T U : Rat} {P : V → Prop} {rem : List V} {ask : Rat → Rat} {total : Rat}

theorem Geometry.shared (h : Geometry d pool o se s t K) (full : ∀ v,v∈pool)
    (clock : Geo.Dated d r pool o C p) (dest : HomeLine d pool o u targets path L)
    (data : LocatedList d pool se t o parts stops)
    (trip : PaidTrip d pool parts r o stops x time flat B H tr total)
    (route : InRoute d se t o u x front targets (spare tr.2.2) A time B) (nn : 0≤time)
    (z : 0≤Z) (limit : C-A+8*tau*C≤backCost L (via d o o path)+Z) :
    Common Z (journal tr.2.2) := by
  induction trip generalizing front with
  | nil => exact True.intro
  | @step a l x now m b k out next _ _ _ visit walked _ ih =>
    change InRoute d se t o u x front targets (out.1.2.2++spare next.2.2) A now b at route
    change Common Z (audit out :: journal next.2.2)
    have nonneg : 0≤out.1.1 := by
      have := d.pos x a.1;have := visit.run.1.later;grind
    rw [Common]
    refine ⟨?_,ih data.later (route.extend visit (data.labelled _ (.head _))) nonneg⟩
    intro F choice y paid
    obtain ⟨P,res⟩ := h.survey data.later walked nonneg choice
    obtain ⟨Q,v⟩ := data.at_read h visit res nn paid
      (show now+(b-y.1)≤now+(b-y.1) from Rat.le_refl)
    have fund : 0≤y.1+Z := by have := visit.roomread y paid;grind
    exact h.voucher_due clock full route dest v limit fund

def excessLimit (d : Space V) (o : V) (path : List V) (L C A : Rat) :=
  max 0 (C-A+8*tau*C-backCost L (via d o o path))

theorem Geometry.ledger (h : Geometry d pool o se s t K) (full : ∀ v,v∈pool)
    (clock : Geo.Dated d r pool o C p) (dest : HomeLine d pool o u targets path L)
    (data : LocatedList d pool se t o parts stops)
    (trip : Executes d pool parts r o stops x time false B 0 tr)
    (route : InRoute d se t o u x front targets (spare tr.2.2) A time B) (nn : 0≤time)
    (fund : 0≤B) :
    let Z := excessLimit d o path L C A
    let price := Listing.target (sizeOfList stops) B 0 (lead stops)
    price-Z-risk B ≤ rewards tr.2.2 ∧
    tr.1-(time+driveLength d x o stops+B)+rings d stops tr.2.2 ≤
      sizeOfList stops-price+Z+risk B+leakage d parts stops := by
  have nz : 0≤excessLimit d o path L C A := by unfold excessLimit;grind
  have cap : C-A+8*tau*C≤backCost L (via d o o path)+excessLimit d o path L C A := by
    unfold excessLimit;grind
  have charged := trip.paid (h.shared full clock dest data trip route nn nz cap) nz fund
  refine ⟨charged,?_⟩
  have := trip.tally;grind

end OnlineRTSP.Geo

