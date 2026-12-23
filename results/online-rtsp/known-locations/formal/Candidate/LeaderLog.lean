import Candidate.StageAction
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}

def laterMass (R X : Rat) := (1-X)*R
def edgeCost (k : Nat) (D : Rat) := 4*((192-k:Nat):Rat)*D

def waitHere (left : List Y0) (time R p X : Rat) (k : Nat) : Listing.Output Y0 :=
  ((time+freeTime R p X k,[],left),true,0,0,0,[])

def leaveHere (left : List Y0) (time R p X G W : Rat) (k j : Nat) : Listing.Output Y0 :=
  let B := freeTime R p X k
  let Y := laterMass R X
  let C := delayed B Y
  let K := balance (min W (unpaidMass R X G)) B Y
  ((time+(B-C),[],left),locked j,C,K,0,[(B,time,W)])

def addVisit (e : Refill.Episode Y0) (h : Rat) (z : Listing.Output Y0) : Listing.Output Y0 :=
  ((z.1.1,e.2.1++z.1.2.1,z.1.2.2),z.2.1,z.2.2.1,z.2.2.2.1,h+earned z,audit z)

structure Leader {V : Type} [DecidableEq V] (d : Space V) (pool vs : List V) (o : V)
    (left : List V) (π : V → Rat) (time R p X G : Rat) (k : Nat) (z : Listing.Output V) : Prop where
  visit : Refill.Closed d o left π time z.1
  funds : 0≤z.2.2.1 ∧ z.2.2.1≤freeTime R p X k ∧ z.2.2.1≤laterMass R X/2 ∧ 0≤z.2.2.2.1
  actual : time+(freeTime R p X k-z.2.2.1)≤z.1.1
  dated : Listing.Dated d pool o left π time (freeTime R p X k) z.1.1 (audit z)
  nonnegative : solvent (audit z)
  credit : Transfers (freeTime R p X k) 0 z.2.2.1 z.2.2.2.1 (audit z)
  promises : ∀ v, R*goal p X-risk (p*R)≤R*G+earned z+toGo z (laterMass R X) v
  payment : z.1.1-(time+(freeTime R p X k-z.2.2.1))+via d o o z.1.2.2≤
    unpaidMass R X G-earned z+edgeCost k (Geo.diameter d vs)+Refill.gap (via d o o left) (unpaidMass R X G)

theorem Phase.initial (r : Region p X) (base : 0<R) (e : ¬Failure p X 0 0) :
    Phase R p X 0 0 :=
  ⟨base,r,by decide,Rat.le_refl,by unfold spent;rw [show ((0:Nat):Rat)=0 by decide +kernel,Rat.zero_mul];exact Rat.le_refl,e⟩

theorem Phase.mass (h : Phase R p X G k) : 0<laterMass R X :=
  Rat.mul_pos h.window.steps.2.2.2 h.base

omit [DecidableEq Y0] in
theorem fixed_visit (d : Space Y0) (o : Y0) (left : List Y0) (π : Y0 → Rat) (time B : Rat)
    (v : 0≤B) : Refill.Closed d o left π time (time+B,[],left) :=
  ⟨(Drive.noOp d π o time).finishes (by grind),List.Perm.refl _⟩

omit [DecidableEq Y0] in
theorem edge_nonneg (k : Nat) (d : Space Y0) (vs : List Y0) : 0≤edgeCost k (Geo.diameter d vs) :=
  Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg) (Geo.diameter_nonneg ..)

theorem edge_prev (k0 : k<192) (D : Rat) : edgeCost k D=4*D+edgeCost (k+1) D := by
  unfold edgeCost
  rw [show 192-k=192-(k+1)+1 by omega,Rat.natCast_add,Rat.natCast_ofNat];grind

omit [DecidableEq Y0] in
theorem stationary_cost (d : Space Y0) (o : Y0) (vs left : List Y0) (time B C K : Rat) (k : Nat) :
    time+(B-C)-(time+(B-C))+via d o o left≤ K-0+edgeCost k (Geo.diameter d vs)+
      Refill.gap (via d o o left) K := by
  have := edge_nonneg k d vs;unfold Refill.gap;grind

theorem Phase.enough (h : Phase R p X G k) (s : goal p X≤G)
    (d : Space Y0) (pool vs left : List Y0) (o : Y0) (π : Y0 → Rat) (time : Rat) :
    Leader d pool vs o left π time R p X G k (waitHere left time R p X k) := by
  have m := h.mass
  have pos := h.bounds.2.2.1
  have clock := Rat.mul_nonneg h.window.time (Rat.le_of_lt h.base)
  refine ⟨fixed_visit d o left π time _ pos,
    ⟨Rat.le_refl,pos,by change 0≤laterMass R X/2;grind,Rat.le_refl⟩,?_,
    by intro _ e;contradiction,by intro _ e;contradiction,pass_empty ..,?_,?_⟩
  · dsimp only [waitHere];grind
  · intro v
    change _ ≤ R*G+0+nextBill true (laterMass R X) 0 0 v
    rw [Rat.add_zero];exact done_now s h.base clock _ _
  · have z := stationary_cost d o vs left time (freeTime R p X k) 0 (unpaidMass R X G) k
    dsimp only [waitHere,earned];grind

end OnlineRTSP.HeadRule

