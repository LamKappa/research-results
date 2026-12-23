import Candidate.Booked
namespace OnlineRTSP.Advance
open Network Deterministic Listing
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}
variable {se : List (Geo.Ball V)} {s t : Geo.Stage V}
    {line taken X : List V} {parts rem pairs paid : V→List V}
    {lots : V→Lot} {over : V→Rat} {entry : Test} {z : Record16} {head : Bool} {C : Rat}

theorem ring_cap (h : Geo.Geometry d pool o se s t K) (nd : X.Nodup)
    (sub : X⊆Geo.backbone d pool se t o) :
    sumOn X (ringGap d (Geo.partsAt d pool se t))≤Geo.diamSum d pool se t := by
  apply Geo.collect_by_group h.assembly nd sub
  · intro x _ e
    unfold ringGap Geo.partsAt
    rw [e]
    exact Rat.le_antisymm (Geo.diameter_le d Rat.le_refl (by
      intro y a z b
      obtain rfl := List.mem_singleton.mp a
      obtain rfl := List.mem_singleton.mp b
      rw [d.diag];exact Rat.le_refl)) (Geo.diameter_nonneg ..)
  · intro a m _
    unfold ringGap Geo.partsAt
    rw [Geo.first_centered h m];exact Rat.le_refl
  · exact fun _ _ => Geo.diameter_nonneg ..

def leakAt (d : Space V) (parts rem : V→List V) (q : V→Rat) (done : List V)
    (x : V) := Listing.leak d (parts x) (x,rem x,q x,decide (x∉done))

theorem leak_total (d : Space V) (parts rem : V→List V) (q : V→Rat) (line done : List V) :
    leakage d parts (Geo.serviceLine done rem q line)=sumOn line (leakAt d parts rem q done) := by
  rw [leakage,Geo.serviceLine,sum_map];rfl

def residualLine (d : Space V) (parts : V→List V) (lots : V→Lot)
    (over : V→Rat) (v : V) :=
  (lots v).full-(lots v).saving-(lots v).used (over v)+1000000000000000000*ringGap d parts v

theorem Settlement.pay (h : Settlement d parts lots over rem X taken line)
    (done : List V) :
    sumOn line (charge lots over)+error lots over X+
      leakage d parts (Geo.serviceLine done rem (charge lots over) line)
      ≤sumOn X (residualLine d parts lots over) := by
  let fixed := fun x => charge lots over x+(lots x).errorTime (over x)
  let c := residualLine d parts lots over
  let t := leakAt d parts rem (charge lots over) done
  have u : sumOn taken fixed≤sumOn taken c := by
    apply sumOn_mono
    intro x k
    have m : x∈X := h.order.subset (List.mem_append_left _ k)
    exact Lot.error_zero (h.terms x m) (h.used x m) (Route.via_pos ..)
      (Geo.diameter_nonneg ..) (h.accounts x m)
  have v : sumOn line (fun x => fixed x+t x)≤sumOn line c := by
    apply sumOn_mono
    intro x k
    have m : x∈X := h.order.subset (List.mem_append_right _ k)
    have l := Lot.stops (h.terms x m) (h.used x m) (Route.via_pos ..) (Geo.diameter_nonneg ..)
      (h.accounts x m)
    exact Rat.le_trans (Rat.add_le_add_left.mpr
      (local_leak (parts x) d x (rem x) (charge lots over x) (decide (x∉done)))) l
  rw [sumOn_add] at v
  have eq := sum_perm h.order fixed
  have ep := sum_perm h.order c
  rw [sum_append] at eq ep
  have fe : sumOn X fixed=sumOn X (charge lots over)+error lots over X := sumOn_add .. 
  rw [leak_total,h.left_total]
  change _+sumOn line t≤sumOn X c
  grind

theorem rate_reserve (lb : 1≤staticAllowance*C) (size : N≤3/2) (B : Rat) :
    risk (HeadRule.quota N B)≤C/100000000 := by
  unfold staticAllowance at lb;unfold risk HeadRule.quota;grind

theorem Settlement.total (h : Settlement d parts lots over rem X taken line)
    (input : Issued lots X z entry head)
    (lb : 1≤staticAllowance*C) (radius : sumOn X (ringGap d parts)≤D)
    (done : List V) (b : Rat) :
    let n := sumOn line (charge lots over)
    n+(error lots over X+leakage d parts (Geo.serviceLine done rem (charge lots over) line)+
      risk (HeadRule.quota n b))≤z.R-entry.useTime+entry.loss-trim lots X-debit lots over X+
        smallError C D := by
  have fit := rate_reserve lb (h.sums input).2 b
  have cap := h.pay done
  have slope := Rat.mul_le_mul_of_nonneg_left radius
    (show (0:Rat)≤1000000000000000000 by decide +kernel)
  unfold residualLine at cap
  rw [sumOn_add,sum_left,sum_subtract,sum_subtract,input.balance] at cap
  unfold trim debit smallError
  grind

end OnlineRTSP.Advance

