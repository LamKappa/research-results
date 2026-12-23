import Candidate.FirstRebuild
import Candidate.TravelClosing
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {raw path k : List V} {J : Nat} {rate : Rat}

variable {rule : Ball V → List V × List V} {B : Rat}

variable {j : Drive.Journal V} {c : Cell}

variable {r' : V → Rat} {w : Nat}

theorem residual_same (h : Geometry d pool o se s t K)
    (all : ∀ v, v ∈ pool) (unit : totalPrice d pool se t=1) (nn : 0 ≤ q)
    (nd : H.Nodup) (sub : H ⊆ backbone d pool se t o) (book : via d o o H+3/2*q+B ≤ 1)
    (seen : Drive.See r r' time) (eq : j=startTrip d pool se s t o H q B r)
    (back : j.1 ≤ time) :
    j=startTrip d pool se s t o H q B r' ∧
    ringOrder d pool se s t o H q r j=ringOrder d pool se s t o H q r' j := by
  have live := stop_safe h all sub nn
  let v := departure d pool se t o H q B
  have pos : 0 ≤ v := depart_nonnegative h all unit nn book
  subst j
  let j := startTrip d pool se s t o H q B r
  have u := Drive.reads_fit nd d o (stopAt d pool se s t o q) r o v
  have info (x : V) (m : x ∈ H) : Drive.See r r' (Drive.reads j x) :=
    seen.earlier (Rat.le_trans (live.view o o pos u _ m).2 back)
  have full : obligations d pool se s t o H q r j=obligations d pool se s t o H q r' j := by
    funext a;dsimp only [obligations,groupMoves];split
    · rename_i m;exact fixed_play (info _ m) .. 
    · rfl
  exact ⟨(live.sync o o pos seen).2 back,congrArg (keptOrders d se t) full⟩

def returnedRings (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (c : Cell) (line : List V) (J : Nat) (r : V → Rat) :=
  let j := firstRun d pool se s t o c line J r
  ringOrder d pool se s t o (firstList d pool se t o c line J) (proportion c.target) r j

theorem first_same (h : Geometry d pool o se s t (2*sparseFactor J))
    (all : ∀ v, v ∈ pool) (unit : totalPrice d pool se t=1)
    (clock : Dated d r pool o C p)
    (near : Near d (backbone d pool se t o) o line) (small : via d o o line ≤ 45/100)
    (law : AllowedTarget w (via d o o line) c.target)
    (seen : Drive.See r r' time) (bound : (firstRun d pool se s t o c line J r).1 ≤ time) :
    firstRun d pool se s t o c line J r=firstRun d pool se s t o c line J r' ∧
    returnedRings d pool se s t o c line J r=returnedRings d pool se s t o c line J r' := by
  have m := start_plan h all clock unit near small law
  have k := (h.ran_first all unit clock near small law).1.actual
  obtain ⟨a,b⟩ := residual_same h all unit law.1 k.fresh k.sub
    (m.timely h all unit law) seen (j:=firstRun d pool se s t o c line J r) rfl bound
  have eq : firstRun d pool se s t o c line J r=firstRun d pool se s t o c line J r' := a
  refine ⟨eq,?_⟩
  unfold returnedRings;rw [←eq];exact b

end OnlineRTSP.Geo
