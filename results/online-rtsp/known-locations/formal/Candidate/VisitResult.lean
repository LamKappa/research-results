import Candidate.DispatchCharge
import Candidate.DatedChecks
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}


abbrev Output (V : Type) := Refill.Episode V × Bool × Rat × Rat × Rat × Journal

/-- The return fields are the closed script, terminal mode, nominal balance,
credit, actual gain and the list of readings used in the suffix argument. -/
def finish {V : Type} (z : Refill.Payment V) (delay : Rat) (m : Bool)
    (budget credit : Rat) (l : Journal) : Output V :=
  ((z.1.1.1+delay,z.1.1.2),m,budget,credit,z.2.1,l)

def prepend {V : Type} (z : Refill.Payment V) (p : Output V) : Output V :=
  ((p.1.1,z.1.1.2.1++p.1.2.1,p.1.2.2),p.2.1,p.2.2.1,p.2.2.2.1,
   z.2.1+p.2.2.2.2.1,p.2.2.2.2.2)

def floatBudget (n : Nat) (D : Rat) := (12*((holdLimit-n:Nat):Rat)+132)*D

def toGo {V : Type} (p : Output V) (T v : Rat) :=
  nextBill p.2.1 T p.2.2.1 p.2.2.2.1 v

def earned {V : Type} (p : Output V) := p.2.2.2.2.1
def audit {V : Type} (p : Output V) := p.2.2.2.2.2

structure Served {V : Type} (d : Network.Space V) [DecidableEq V] (pool vs : List V) (o : V)
    (left : List V) (π : V → Rat) (time : Rat) (flat : Bool) (n : Nat)
    (R b H r : Rat) (p : Output V) : Prop where
  visit : Refill.Closed d o left π time p.1
  timeLeft : 0≤p.2.2.1
  used : p.2.2.1≤b
  space : p.2.2.1≤(R-r)/2
  nextH : 0≤p.2.2.2.1
  waited : time+(b-p.2.2.1)≤p.1.1
  readings : Dated d pool o left π time b p.1.1 (audit p)
  credit : Transfers b H p.2.2.1 p.2.2.2.1 (audit p)
  pending : p.1.2.2≠[] → ∃ x ∈ left, time<π x ∧ ∀ e ∈ audit p, e.2.1<π x
  value : ∀ v, openBill flat n R b H r ≤ earned p + toGo p (R-r) v
  cost : p.1.1-(time+(b-p.2.2.1))+Network.via d o o p.1.2.2 ≤
    r-earned p+floatBudget n (Geo.diameter d vs)+3*Refill.gap (Network.via d o o left) r

variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

theorem float_low (n : Nat) (nn : 0≤D) : 132*D≤floatBudget n D := by
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a:=holdLimit-n)) nn
  unfold floatBudget;grind

theorem float_drop (step : n<holdLimit) (D : Rat) :
    floatBudget (n+1) D+12*D=floatBudget n D := by
  rw [floatBudget,floatBudget,show holdLimit-n=holdLimit-(n+1)+1 by omega,
    Rat.natCast_add,Rat.natCast_ofNat]
  grind

theorem on_exit (bill : Refill.Recorded d pool vs o left π time r H q a U T false z)
    (step : 0≤q*r)
    (legal : 0≤B ∧ B≤b-q*r ∧ B≤(R-r)/2 ∧ 0≤K)
    (pass : Transfers b H B K l)
    (view : Dated d pool o left π time b z.1.1.1 l)
    (stamp : z.1.1.2.2≠[] → ∃ x ∈ left, time<π x ∧ ∀ e ∈ l, e.2.1<π x)
    (paid : ∀ v, openBill flat n R b H r ≤ z.2.1+nextBill m (R-r) B K v) :
    Served d pool vs o left π time flat n R b H r
      (finish z (b-q*r-B) m B K l) := by
  obtain ⟨p,h,i,v⟩ := legal
  have j : z.1.1.1 ≤ z.1.1.1+(b-q*r-B) := by grind
  have t := bill.spent
  have l0 := bill.leftCost rfl
  have lo := float_low n (Geo.diameter_nonneg d vs)
  refine ⟨⟨bill.real.1.finishes j,bill.real.2⟩,p,?_,i,v,?_,view.finish j,pass,stamp,paid,?_⟩
  all_goals dsimp only [finish,earned];grind

theorem exit_pending (bill : Refill.Recorded d pool vs o left π time r H q a U T false z)
    (b W : Rat) (nonempty : z.1.1.2.2≠[]) :
    ∃ x ∈ left, time<π x ∧ ∀ e ∈ bookExit b time W z.1.2, e.2.1<π x := by
  obtain ⟨x,s,p,f⟩ := bill.future rfl nonempty
  refine ⟨x,s,p,?_⟩
  intro e m
  rcases List.mem_cons.mp m with rfl|m
  · exact p
  · obtain ⟨y,v,rfl⟩ := List.mem_map.mp m;exact f y v

end OnlineRTSP.Listing

