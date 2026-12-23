import Candidate.SignedCert
import Candidate.AutoInvoice
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

variable {a b h0 : Record16} {x0 y0 : Rat} {G0 : Area} {Q : Rat} {s t : Sheet}

def inexpensive (s r : Sheet) (u : Nat) :=
  slim_test s r (ample s.size u) && decide (repeatDigit tolerance s.size≤u) && payable s.size u

def each_cost (s t : Sheet) (a : List Sheet) (x y : Nat) :=
  a.all fun b => inexpensive s b x && slim_test t b y

theorem inexpensive_ok {r : Sheet} (a : Sealed l F s) (b : Sealed w G r)
    (cost : inexpensive s r x=true) : coveredPair s r x=true := by
  simp only [inexpensive,Bool.and_eq_true] at cost
  rw [coveredPair,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨quick_ok a b cost.1.1,cost.1.2⟩,cost.2⟩

variable {r : Request} {o : List Nat} {e : Invoice} {panels : List Sheet}

theorem tight_price (pair : Separated G0 Q s t) (word : Printed (e.lines r o) panels e.slots)
    (fit : each_cost s t panels e.vertices e.rays=true) : Supports G0 Q r o e := by
  have k := List.all_eq_true.mp fit
  constructor
  · intro v j m
    apply enough word.alive
    intro a h
    obtain ⟨b,g,L,seal0,inside⟩ := word.has a h
    have tests := inexpensive_ok pair.body seal0 (Bool.and_eq_true_iff.mp (k b g)).1
    exact close_enough pair seal0 tests m _ inside
  · intro v j m
    apply enough word.alive
    intro a h
    obtain ⟨b,g,L,seal0,inside⟩ := word.has a h
    exact pair.ray.pay seal0 (quick_ok pair.ray seal0 (Bool.and_eq_true_iff.mp (k b g)).2) m _ inside
  · intro x j m
    apply enough word.alive
    intro y v
    rw [Probe.upper]
    exact word.prices y v (x,read e.slots j) (read_visible m e.slots)

end OnlineRTSP.Deterministic.Columns

