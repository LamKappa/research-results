import Candidate.ObservedLedger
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

structure InRoute (d : Space V) (se : List (Ball V)) (t : Stage V) (o u x : V)
    (front targets rem : List V) (A time B : Rat) : Prop where
  here : endpoint u front=x
  spent : A+length d u front≤time+B
  pending : ∀ y∈targets, y=o ∨ y∈u::front ∨ ∃ z∈rem, project d se t o z=y

theorem InRoute.since (h : InRoute d se t o u x front targets rem A time B)
    (v : Voucher d pool se s t o x r (time+(B-S)) line rem F P) :
    Stamped d se t o u targets r (A-S) P := by
  refine ⟨v.positive,?_⟩
  intro z m
  obtain ⟨march,e,w⟩ := v.reach z m
  refine ⟨front++march,by rw [endpoint_join,h.here,e],?_,?_⟩
  · rw [length_join,h.here]
    have := h.spent;grind
  · intro y k
    rcases h.pending y k with b|p|⟨j,t0,u⟩
    · exact .inl b
    · exact .inr (.inl (show y∈(u::front)++march from List.mem_append_left march p))
    · obtain ⟨j0,g,c⟩ := v.includeRest _ t0
      exact .inr (.inr ⟨_,g,c.trans u⟩)

theorem InRoute.extend (h : InRoute d se t o u x front targets (out.1.2.2++rem) A time B)
    (visit : StopWith d pool vs r a0 flat (time+d.d x a0.1) R B H out ask)
    (lab : IndexedStation d pool se t o a0) :
    InRoute d se t o u a0.1 (front++[a0.1]) targets rem A out.1.1 out.2.2.1 := by
  refine ⟨Route.via_endpoint ..,?_,?_⟩
  · rw [length_join,h.here,next_length,empty_length]
    have := visit.waited;have := h.spent;grind
  · intro y m
    rcases h.pending y m with a|z|⟨p,w,e⟩
    · exact .inl a
    · exact .inr (.inl (show y∈(u::front)++[a0.1] from List.mem_append_left _ z))
    · rcases List.mem_append.mp w with w|w
      · have paid := lab.all_at (visit.run.2.subset (List.mem_append_right _ w))
        rw [←e,paid]
        exact .inr (.inl (.tail _ (List.mem_append_right _ (.head _))))
      · exact .inr (.inr ⟨_,w,e⟩)

theorem Voucher.paid (v : Voucher d pool se s t o x r A line rem F P) :
    PricesFrom d pool se s t o P F := by
  intro y l q a
  exact Rat.le_trans (v.bill _ _ q a)
    (credit_total (label:=center d se t o) (upper_nonneg d pool se s t o y l) _)

theorem Geometry.voucher_due (h : Geometry d pool o se s t K)
    (clock : Geo.Dated d r pool o C p) (snd : ∀ y,y∈pool)
    (route : InRoute d se t o u x front targets rem A time B)
    (dest : HomeLine d pool o u targets path L)
    (v : Voucher d pool se s t o x r (time+(B-S)) line rem F P)
    (limit : C-A+8*tau*C≤backCost L (via d o o path)+Z) (funded : 0≤S+Z) :
    F≤S+Z := by
  by_cases a : 0<F
  · have c := h.first_instant snd clock dest (route.since v) (v.marked a) v.paid
    grind
  · grind

end OnlineRTSP.Geo

