import Candidate.RouteVoucher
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

structure LocatedList (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (parts : V → List V) (l : List (Listing.Station V)) : Prop where
  ok : Admissible pool parts l
  labelled : ∀ a∈l, IndexedStation d pool se t o a
  unique : (l.map Prod.fst).Nodup

theorem LocatedList.later (a : LocatedList d pool se t o parts (a0::stops)) :
    LocatedList d pool se t o parts stops :=
  ⟨a.ok.tail,fun y m => a.labelled y (.tail _ m),(List.nodup_cons.mp a.unique).2⟩

theorem LocatedList.attach (a : LocatedList d pool se t o parts (a0::stops))
    (h : Geometry d pool o se s t K)
    (run : StopWith d pool (parts a0.1) r a0 flat (time+d.d u a0.1) R B H out ask)
    (old : Voucher d pool se s t o a0.1 r out.1.1 (stops.map Prod.fst) rem F P)
    (nn : 0≤time) (early : A+d.d u a0.1≤T) (actual : time+d.d u a0.1≤T)
    (late : T≤out.1.1) (charge : W=0 ∨ W=Refill.quote d pool a0.1 a0.2.1 r T) :
    ∃ Q, Voucher d pool se s t o u r A ((a0::stops).map Prod.fst) (out.1.2.2++rem) (W+F) Q :=
  ⟨_,old.add h (a.ok _ (.head _)).1 (a.labelled _ (.head _)) (List.nodup_cons.mp a.unique).1
    run (by have := d.pos u a0.1;grind) early late charge⟩

theorem LocatedList.at_read (a : LocatedList d pool se t o parts (a0::stops))
    (h : Geometry d pool o se s t K)
    (run : StopWith d pool (parts a0.1) r a0 flat (time+d.d u a0.1) R B H out ask)
    (old : Voucher d pool se s t o a0.1 r out.1.1 (stops.map Prod.fst) rem F P)
    (nn : 0≤time) {e : Refill.Check} (at0 : e∈audit out)
    (start : A≤time+(B-e.1)) :
    ∃ Q, Voucher d pool se s t o u r A ((a0::stops).map Prod.fst) (out.1.2.2++rem)
       (e.2.2+F) Q := by
  obtain ⟨v,x,w,k⟩ := run.real e at0
  exact a.attach h run old nn (by grind) (by grind) w (.inr k)

theorem Geometry.survey (h : Geometry d pool o se s t K)
    (a : LocatedList d pool se t o parts stops)
    (e : PaidTrip d pool parts r o stops u time flat B H tr total)
    (nn : 0≤time) (q : Reads (journal tr.2.2) F) :
    ∃ P, Voucher d pool se s t o u r time (stops.map Prod.fst) (spare tr.2.2) F P := by
  induction e generalizing F with
  | nil x w m k =>
    cases q
    exact ⟨_,empty_voucher ..⟩
  | @step b l x z m U V p v _ _ _ run _ _ ih =>
    have pos := d.pos x b.1
    have begin := run.run.1.later
    change Reads (audit p::journal v.2.2) F at q
    cases q with
    | skip q =>
      obtain ⟨P,pay⟩ := ih a.later (by grind) q
      have k := a.attach (A:=z) (T:=p.1.1) (W:=0) h run pay nn begin begin Rat.le_refl (.inl rfl)
      rw [Rat.zero_add] at k
      exact k
    | use m0 q =>
      obtain ⟨P,pay⟩ := ih a.later (by grind) q
      have j := (run.real _ m0).1
      exact a.at_read h run pay nn m0 (by grind)

end OnlineRTSP.Geo

