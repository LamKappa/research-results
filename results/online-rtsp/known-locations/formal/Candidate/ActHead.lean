import Candidate.LeaderExit
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}

def decision (d : Space Y0) (pool : List Y0) (o : Y0) (π : Y0 → Rat) (R p X : Rat) :
    Nat → Nat → Rat → List Y0 → Rat → Listing.Output Y0
  | 0,k,_G,left,t => waitHere left t R p X k
  | i+1,k,G,left,t =>
    if goal p X≤G then waitHere left t R p X k else
    let W := Refill.quote d pool o left π t
    let w := price R X G W
    match choose p X k G w with
    | some j => leaveHere left t R p X G W k j
    | none =>
      let e := segment d pool o π left t R p X G
      addVisit e (stepFee R p X G W)
        (decision d pool o π R p X i (k+1) (next p X G w) e.2.2 e.1)

theorem decided_leader (h : Phase R p X G k) (s : Refill.Standing pool vs left o)
    (permitted : 193≤k+fuel) (d0 : Space Y0) (π : Y0 → Rat) (time : Rat) :
    Leader d0 pool vs o left π time R p X G k (decision d0 pool o π R p X fuel k G left time) := by
  induction fuel generalizing k G left time with
  | zero => have := h.position;omega
  | succ fuel ih =>
    rw [decision]
    split
    · rename_i z;exact h.enough z ..
    rename_i z
    dsimp only
    split
    · rename_i j e;exact h.leaving s rfl e
    · rename_i e
      have n := (h.observe (s.measured d0 π time).1).1
      have ⟨v,u⟩ := h.seen n (by grind) e
      have step := perform_valid h s v u
      exact advance_head h v u step (ih (h.further v u) (step.played.next s) (by omega) _)

end OnlineRTSP.HeadRule

