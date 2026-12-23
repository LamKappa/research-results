import Candidate.StartingGroups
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

omit [DecidableEq V] in
theorem no_excess {h : Listing.Station V} (d : Space V) (vs : List V)
    (_nn : 0≤h.2.2.1) (v : via d h.1 h.1 h.2.1≤h.2.2.1) :
    leak d vs h≤1000000000000000000*diameter d vs := by
  have low := diameter_nonneg d vs
  rw [leak];split
  · have e : Listing.extra d h=0 := by unfold Listing.extra Refill.gap;grind
    have j : 12*((holdLimit-0:Nat):Rat)+132≤1000000000000000000 := by decide +kernel
    have cap := Rat.mul_le_mul_of_nonneg_right j low
    rw [e,floatBudget];grind
  · grind

theorem Geometry.long_leak (h : Geometry d pool o se s t K) (full : ∀ x,x∈pool)
    (near : Near d (backbone d pool se t o) o line) :
    leakage d (partsAt d pool se t) (longJobs d pool se t o line)≤
      1000000000000000000*diamSum d pool se t := by
  have sub := near.1.subset
  have nd := near.1.symm.nodup (h.nd.filter _)
  rw [longJobs,leakage,inventoryList,sum_map,diamSum,←sum_left]
  apply collect_by_group h.assembly nd sub
  · intro x _ e
    simp only [stationAt,leak,allBases,e,show ¬(0:Rat)<0 by decide,ite_false,collectLeft,
      Option.isSome_none,Bool.false_eq_true,via_nil,d.diag]
  · intro a m hit
    have mem := sub hit
    have k := (h.bases full _).resolve_right (fun z => z mem)
    have kg : partsAt d pool se t (center d se t o a)=cell d pool se t a := by
      rw [partsAt,first_centered h m]
    dsimp only [stationAt]
    rw [kg]
    exact no_excess d _ k.1 k.2
  · intro a _
    exact Rat.mul_nonneg (by decide +kernel) (diameter_nonneg ..)

theorem long_length (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (line : List V) :
    driveLength d o o (longJobs d pool se t o line)=via d o o line := by
  rw [driveLength,longJobs,station_order,via_step,d.diag,Rat.zero_add]

def longOptions (o : V) (line : List V) : Alternates V := (line,o,[],line++[o])

theorem whole_options (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (line : List V) (trace : List (Listing.Output V)) :
    FullOptions o (wanted pool o (luggage (longJobs d pool se t o line) trace)) (longOptions o line) := by
  have sub : wanted pool o (luggage (longJobs d pool se t o line) trace)⊆o::line := by
    intro x m
    rcases (wanted_iff.mp m).2 with rfl|p
    · exact .head _
    obtain ⟨⟨y,w⟩,mem,rfl⟩ := List.mem_map.mp p
    have z := (baggage mem).1
    rw [longJobs,station_order] at z
    exact z
  exact ⟨rfl,Route.via_endpoint ..,sub,
    fun _ m => List.mem_append_left [o] (show _ ∈ o::line from sub m)⟩

theorem Geometry.short_last (h : Geometry d pool o se s t (2*sparseFactor J))
    (full : ∀ x,x∈pool) (near : Near d (backbone d pool se t o) o line) (trip : Listing.Trip V) :
    via d o o (lastPrice d pool o (longJobs d pool se t o line) trip J (longOptions o line))≤
      via d o o line := by
  have m := (h.long_support full near).1
  have u := m.tight (tr:=trip) h full (whole_options d pool se t o line trip.2.2)
  exact Rat.le_trans u (by dsimp only [lengthCap,longOptions];grind)

end OnlineRTSP.Geo

