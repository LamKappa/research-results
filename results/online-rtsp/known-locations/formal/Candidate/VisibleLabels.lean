import Candidate.FillProtocol
import Candidate.VisibleColumn
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

theorem flag_same (same : Drive.See r r' now) (p : m.visitedAt a x≤now) :
    m.flags a r x=m.flags a r' x := by
  have e := same x _ p
  rw [Bool.eq_iff_iff,charged_flag,charged_flag,e]

theorem tag_free (m : Dock V) (a : Decision V) (x : V) (r : V→Rat) (v : x∉a.pre) :
    m.flags a r x=false := by simp [flags,v]

theorem DockClock (m : Dock V) (a : Decision V) (tag tag' : V→Bool) :
    m.slow a tag=m.slow a tag' := rfl

theorem pre_shown (h : Positioned m a (m.flags a r) r)
    (h' : Positioned m a (m.flags a r') r') (same : Drive.See r r' now) :
    Drive.throughTime now (m.preRun a (m.flags a r)).2=
    Drive.throughTime now (m.preRun a (m.flags a r')).2 := by
  apply compare_column (Phase.ready h) (Phase.ready h') a.pivot
  intro pre x post e k
  have reached : m.visitedAt a x≤now := by
    rw [seen_equal m a (m.flags a r) (Phase.unique h) e];exact k
  rw [before,before,beforeWork,beforeWork,finishable,finishable,flag_same same reached]

theorem flags_known (h : Positioned m a (m.flags a r) r) (same : Drive.See r r' now)
    (done : m.slow a (m.flags a r)≤now) :
    m.flags a r=m.flags a r' := by
  funext x
  by_cases v : x∈a.pre
  · obtain ⟨l,k,p⟩ := List.append_of_mem v
    have b := (Phase.ready h)
    rw [p] at b
    have w := b.arrival (pre:=l) (y:=x) (l:=k) a.pivot
    have cap : (column m.d (m.before a (m.flags a r)) a.pivot m.o m.time (l++x::k)).1≤
        m.slow a (m.flags a r) := by
      rw [column_cost,←p,slow,handover]
      have reserved := Phase.reserved h
      have full : workOf (m.before a (m.flags a r)) a.pre≤
          workOf (m.before a (m.flags a r)) m.X :=
        order_sum (Phase.once h) (Phase.localSites h) (Phase.unique h) (Phase.budget h)
      grind
    apply flag_same same
    rw [seen_equal m a (m.flags a r) (Phase.unique h) p]
    exact Rat.le_trans w (Rat.le_trans cap done)
  · rw [tag_free m a x r v,tag_free m a x r' v]

end OnlineRTSP.Advance.Dock

