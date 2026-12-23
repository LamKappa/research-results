import Candidate.VisibleLabels
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

theorem empty_end (f : Enclose.ClosedBook g) (h : Starts m r C) (q : Funded m r a)
    (tag : V→Bool) (time : now<m.slow a tag) :
    Drive.throughTime now (m.ending g a tag r).2=[] :=
  (HeadRule.client_flow f h.strict (q.stations h tag).ok r m.o a.pivot
    (m.slow a tag) (m.cash a) a.head m.J m.alternatives).future time

theorem fixed_ride (f : Enclose.ClosedBook g) {D : Rat}
    (h : Starts m r C) (q : Funded m r a)
    (h' : Starts m r' D) (q' : Funded m r' a)
    (p : Positioned m a (m.flags a r) r) (p' : Positioned m a (m.flags a r') r')
    (same : Drive.See r r' now) :
    Drive.throughTime now (m.execute g a (m.flags a r) r).2=
    Drive.throughTime now (m.execute g a (m.flags a r') r').2 := by
  dsimp only [execute]
  by_cases v : m.slow a (m.flags a r)≤now
  · have e := flags_known p same v
    rw [←e]
    exact Drive.through_attach _ (HeadRule.final_release f h.strict
      (q.stations h (m.flags a r)).ok m.o a.pivot (m.slow a (m.flags a r))
      (m.cash a) a.head m.J m.alternatives r r' now same)
  · have x : now<m.slow a (m.flags a r) := by grind
    have y : now<m.slow a (m.flags a r') := x
    rw [Drive.through_ignore _ _ (empty_end f h q _ x),
      Drive.through_ignore _ _ (empty_end f h' q' _ y)]
    exact pre_shown p p' same

end OnlineRTSP.Advance.Dock

