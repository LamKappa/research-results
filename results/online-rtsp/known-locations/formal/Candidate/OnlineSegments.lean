import Candidate.WholeSchedule
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {r : V → Rat} {time : Rat} {plan : List V × List V} {W F D : Rat}

variable {δ e0 target a mu base0 totalTime elapsed : Rat} {r' : V → Rat}
variable {T : Episode V}

variable {m : Nat} {offset now : Rat}

def Consistent (now : Rat) (v v' : Tour V) :=
  Drive.throughTime now v.1.2.1=Drive.throughTime now v'.1.2.1 ∧
    (v.1.1 ≤ now → v=v')

omit [DecidableEq V] in
theorem out_of_time {v v' : Tour V}
    (a : Closed d o left r time v.1) (b : Closed d o left r' time v'.1) (miss : ¬time ≤ now) :
    Consistent now v v' := by
  have k : now<time := by grind
  exact ⟨(a.1.future k).trans (b.1.future k).symm,fun m => False.elim (miss (Rat.le_trans a.1.later m))⟩

omit [DecidableEq V] in
theorem extend_same {v v' : Tour V} (part : Consistent now v v')
    (script : Drive.Script V) (reads : List Check) :
    Consistent now ((v.1.1,script++v.1.2.1,v.1.2.2),reads++v.2)
      ((v'.1.1,script++v'.1.2.1,v'.1.2.2),reads++v'.2) := by
  exact ⟨Drive.through_attach _ part.1,fun u => by rw [part.2 u]⟩

theorem round_same (seen : Drive.See r r' time)
    (d : Space V) (pool : List V) (o : V) (left : List V) (q B : Rat) :
    round d pool o left q B r time=round d pool o left q B r' time := by
  rw [round,round,plan_same seen]

theorem sequence_known (h : Standing pool vs left o) (d : Space V)
    (nn : 0 ≤ q) (lim : q ≤ 1) (b : 0 ≤ B)
    (seen : Drive.See r r' now) (time offset : Rat) (m : Nat) :
    Consistent now (sequence d pool o q r m left time B offset)
      (sequence d pool o q r' m left time B offset) := by
  induction m generalizing left B time offset with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ m ih =>
    by_cases arrived : time ≤ now
    · have e := seen.earlier arrived
      have road := (h.block d nn lim b r time).1
      have g := ih (road.next h) (Rat.mul_nonneg (show 0 ≤ 1-q by grind) b) (round d pool o left q B r time).1 (offset+q*B)
      rw [sequence,sequence,←round_same e,←quoted_same e]
      exact extend_same g (round d pool o left q B r time).2.1 [(offset,time,quote d pool o left r time)]
    · exact out_of_time (cascading h d nn lim b r time offset _).runs
        (cascading h d nn lim b r' time offset _).runs arrived

theorem staged_known (h : Standing pool vs left o) (d : Space V) (p : 0 < B)
    (init : 0 ≤ e0) (small : e0 < 1) (start : 1-(1-e0)^m ≤ q) (lim : q ≤ 1)
    (seen : Drive.See r r' now) (time : Rat) :
    Consistent now (staged d pool o q e0 m B left r time)
      (staged d pool o q e0 m B left r' time) := by
  by_cases arrived : time ≤ now
  · let W := quote d pool o left r time
    let z := ratioStart ((1-e0)^m) q (min W B/B)
    have e := seen.earlier arrived
    have pair := pow_ratio init small m
    obtain ⟨a,b,t,_⟩ := restore_identity p (h.measured d r time).1 pair.1 pair.2 start lim
    have road := (h.block d a (Rat.le_trans b lim) (Rat.le_of_lt p) r time).1
    have g := sequence_known (road.next h) d init (Rat.le_of_lt small) t seen
      (round d pool o left z B r time).1 (z*B) m
    unfold staged;rw [←quoted_same e]
    dsimp only;rw [←round_same e]
    exact extend_same g (round d pool o left z B r time).2.1 []
  · exact out_of_time (schedule_ok h d p init small start lim r time).legal
      (schedule_ok h d p init small start lim r' time).legal arrived
end OnlineRTSP.Refill
