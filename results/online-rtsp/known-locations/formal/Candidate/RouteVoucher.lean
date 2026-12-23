import Candidate.StationLabels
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

/-- A single witness set serves the positive fees and every projected return. -/
structure Voucher (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V) (o u : V)
    (r : V → Rat) (A : Rat) (positions rem : List V) (F : Rat) (P : V → Prop) : Prop where
  marked : 0 < F → ∃ z, P z
  positive : ∀ z,P z → 0<r z
  reach : ∀ z,P z → ∃ march, endpoint u march=project d se t o z ∧ A+length d u march≤r z
  includeRest : ∀ y∈rem, ∃ z, P z ∧ project d se t o z=project d se t o y
  bill : ∀ x l, endpoint x l=o → (∀ z, P z → z∈x::l) →
    F≤available d pool se s t o x l positions

theorem empty_voucher (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V) (o u : V)
    (r : V → Rat) (A : Rat) : Voucher d pool se s t o u r A [] [] 0 (fun _ => False) :=
  ⟨fun h => False.elim (by grind),fun _ h => False.elim h,fun _ h => False.elim h,
   fun _ h => False.elim (by contradiction),fun _ _ _ _ => available_zero ..⟩

theorem Station_still (entry : IndexedStation d pool se t o a0)
    (run : StopWith d pool vs r a0 flat time R B H out ask)
    (late : T≤out.1.1) (m : y∈out.1.2.2) :
    ∃ z, localMark r a0 T z ∧ project d se t o z=project d se t o y := by
  have ⟨z,v,e⟩ := run.durable (List.ne_nil_of_mem m)
  have keep (x) (m : x∈out.1.2.2) : x∈requirements a0 :=
    run.run.2.subset (List.mem_append_right _ m)
  exact ⟨z,⟨keep z v,by grind⟩,(entry.all_at (keep z v)).trans (entry.all_at (keep _ m)).symm⟩

theorem Voucher.add (old : Voucher d pool se s t o a0.1 r out.1.1 front rem F P)
    (h : Geometry d pool o se s t K) (st : Refill.Standing pool vs a0.2.1 a0.1)
    (entry : IndexedStation d pool se t o a0) (fresh : a0.1∉front)
    (run : StopWith d pool vs r a0 flat time R B H out ask)
    (nn : 0≤T) (early : A+d.d u a0.1≤T) (late : T≤out.1.1)
    (charge : W=0 ∨ W=Refill.quote d pool a0.1 a0.2.1 r T) :
    Voucher d pool se s t o u r A (a0.1::front) (out.1.2.2++rem) (W+F)
      (fun z => localMark r a0 T z ∨ P z) := by
  constructor
  · intro y
    by_cases pay : 0<W
    · have v := charge.resolve_left (by grind)
      obtain ⟨z,m,k⟩ := positive_quote st (show 0<Refill.quote d pool a0.1 a0.2.1 r T by grind)
      exact ⟨z,.inl ⟨active_customer m,k⟩⟩
    · obtain ⟨z,a⟩ := old.marked (by grind)
      exact ⟨z,.inr a⟩
  · rintro z (⟨_,l⟩|l)
    · grind
    · exact old.positive _ l
  · rintro z (⟨m,y⟩|y)
    · refine ⟨[a0.1],(entry.all_at m).symm,?_⟩
      rw [next_length,empty_length];grind
    · obtain ⟨q,e,p⟩ := old.reach _ y
      refine ⟨a0.1::q,e,?_⟩
      rw [next_length];grind
  · intro y m
    rcases List.mem_append.mp m with k|k
    · obtain ⟨z,l,g⟩ := Station_still entry run late k;exact ⟨z,.inl l,g⟩
    · obtain ⟨z,l,g⟩ := old.includeRest _ k;exact ⟨z,.inr l,g⟩
  · intro x l e v
    have a := old.bill x l e (fun z p => v z (.inr p))
    have p := entry.charge h st charge e (fun z p => v z (.inl p)) fresh
    exact Rat.le_trans (Rat.add_le_add_left.mpr a) p

end OnlineRTSP.Geo

