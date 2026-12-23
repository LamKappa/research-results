import Candidate.ActHead
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}

omit [DecidableEq Y0] in
theorem step_matched (m : Matches now out alt) (e : Refill.Episode Y0) (h : Rat) :
    Matches now (addVisit e h out) (addVisit e h alt) :=
  ⟨Drive.through_attach _ m.1,fun b => congrArg (addVisit e h) (m.2 b)⟩

theorem head_known (h : Phase R p X G k) (s : Refill.Standing pool vs left o)
    (permitted : 193≤k+fuel) (d0 : Space Y0) (time : Rat) (same : Drive.See π σ now) :
    Matches now (decision d0 pool o π R p X fuel k G left time)
      (decision d0 pool o σ R p X fuel k G left time) := by
  induction fuel generalizing k G left time with
  | zero => exact matches_self ..
  | succ fuel ih =>
    by_cases t : time≤now
    · have v := same.earlier t
      rw [decision,decision];split
      · exact matches_self ..
      rename_i need
      dsimp only;rw [←Refill.quoted_same v]
      split
      · exact matches_self ..
      · rename_i e
        have n := (h.observe (s.measured d0 π time).1).1
        have ⟨u,b⟩ := h.seen n (by grind) e
        have act := perform_valid h s u b
        rw [←segment_known v]
        exact step_matched (ih (h.further u b) (act.played.next s) (by omega) _) _ _
    · have a := (decided_leader h s permitted d0 π time).visit.1
      have b := (decided_leader h s permitted d0 σ time).visit.1
      have later : now<time := by grind
      exact ⟨(a.future later).trans (b.future later).symm,fun m =>
        False.elim (t (Rat.le_trans a.later m))⟩

theorem active (u : Region p X) (pos : 0<R) :
    Phase R p X 0 0 := Phase.initial u pos (Certificate.verified u)

end OnlineRTSP.HeadRule

