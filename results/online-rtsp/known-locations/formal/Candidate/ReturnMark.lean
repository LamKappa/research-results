import Candidate.TransferSpine
import Candidate.PrepareStops
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {pairs : V → List V} {done : List V} {charge : V → Rat} {J : Nat}
    {g0 : Enclose.Book}
variable {P Q Xsub targets1 taken todo rear : List V} {j z h : V}
    {A0 : Deterministic.Launch} {u0 : Deterministic.GroupData V}
    {ticket : V×Route.Plan V} {W : Route.Series V} {req : V→Bool} {rack : V→Route.Tariff}
    {alt : Alternates V}

variable {ε : Rat} {visits : List (Listing.Station V)} {tr : Listing.Trip V}
    {parts : V→List V} {mode : Bool} {now pay H : Rat}

theorem late_mark (duty : Listing.PaidTrip d pool parts r o visits u time mode B H tr pay)
    (loc : LocatedList d pool se t o parts visits) (early : now≤time) :
    ∀ v ∈ (Listing.luggage visits tr.2.2).map Prod.fst,
      ∃ i, now<r i ∧ project d se t o i=v := by
  induction duty with
  | nil => simp [Listing.goHome,Listing.luggage]
  | @step a l x start flat b k charge late ask bill next run tail _ ih =>
    have le := run.run.1.later
    have begin : now≤charge.1.1 := by have := d.pos x a.1;grind
    have rest := ih loc.later begin
    change ∀ v∈(Listing.luggage (a::l) (charge::late.2.2)).map Prod.fst, _
    rw [Listing.bag_cons];split
    · exact rest
    · rename_i debt
      intro v m
      rw [List.map_cons] at m
      rcases List.mem_cons.mp m with e|k
      · obtain ⟨i,hold,time⟩ := run.durable debt
        have p : i ∈ Listing.requirements a := run.run.2.subset (List.mem_append_right _ hold)
        exact ⟨i,by grind,((loc.labelled a (.head _)).all_at p).trans e.symm⟩
      · exact rest v k

theorem return_supported (duty : Listing.PaidTrip d pool parts r o visits u time mode B H tr pay)
    (loc : LocatedList d pool se t o parts visits) (early : now≤time)
    (h : Geometry d pool o se s t K) (full : ∀ v,v∈pool)
    (near : Near d (activePoints d pool se t o done) o line)
    (before : ∀ v∈done,r v≤now)
    (routed : Route.Routing (activePoints d pool se t o done) req o j W)
    (given : Explicit W pool (project d se t o) done r now) :
    FullOptions o (wanted pool o (Listing.luggage visits tr.2.2)) (heldRoutes line j W) := by
  have match0 := appointments d (h.todos done).1 routed
  obtain ⟨P,Q,eq,_,_,_,_⟩ := routed.extract
  have toRear (x : V) (a : (false,x)∈Route.placements W) :
      x∈j::incoming W := by rw [eq] at a ⊢;exact (Route.joined_tail ..).mp a
  have a1 : o∈j::incoming W := by
    have end1 := last_used j (incoming W)
    rw [match0.second] at end1;exact end1
  have allLate := late_mark duty loc early
  refine ⟨match0.first,match0.second,?_,?_⟩
  · intro x inSet
    rcases (wanted_iff.mp inSet).2 with e|b
    · exact List.mem_cons.mpr (.inl e)
    · obtain ⟨i,actual,place⟩ := allLate x b
      have notYet : i∉done := fun m => Rat.not_lt.mpr (before _ m) actual
      rw [←place]
      exact near.1.symm.subset ((h.todos done).2.2 i (full i) notYet)
  · intro x inSet
    rcases (wanted_iff.mp inSet).2 with e|b
    · subst x;exact a1
    · obtain ⟨i,actual,place⟩ := allLate x b
      rw [←place]
      exact toRear _ (given.2 _ (full i) actual)

end OnlineRTSP.Geo

