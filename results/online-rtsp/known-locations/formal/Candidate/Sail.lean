import Candidate.StopPrice
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {raw path k : List V} {J : Nat} {rate : Rat}

variable {rule : Ball V → List V × List V} {B : Rat}


def departure (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (H : List V) (q B : Rat) :=
  1-B-via d o o H-3/2*q*(1-notVisited d pool se t o H)

def startTrip (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (H : List V) (q B : Rat) (r : V → Rat) :=
  Drive.travel d o (stopAt d pool se s t o q) r o (departure d pool se t o H q B) H

def obligations (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (H : List V) (q : Rat) (r : V → Rat) (j : Drive.Journal V) :=
  groupMoves d pool se s t o H (Drive.reads j) r q

def ringOrder (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (H : List V) (q : Rat) (r : V → Rat) (j : Drive.Journal V) :=
  keptOrders d se t (obligations d pool se s t o H q r j)

structure Sailed (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (H : List V) (q B : Rat) (r : V → Rat) (j : Drive.Journal V) : Prop where
  fresh : H.Nodup
  sub : H ⊆ backbone d pool se t o
  valid : Drive.Runs d r o 0 j.2.1 o j.1
  distinct : (Drive.done j.2.1).Nodup
  real : Drive.done j.2.1=processed H (stopAt d pool se s t o q) r (Drive.reads j)
  seen : VisitsSince d o H (departure d pool se t o H q B) (Drive.reads j)
  back : j.1=1-B+surcharge d pool se t o q (obligations d pool se s t o H q r j)

theorem depart_nonnegative (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (unit : totalPrice d pool se t=1) (nn : 0 ≤ q)
    (book : via d o o H+3/2*q+B ≤ 1) :
    0 ≤ departure d pool se t o H q B := by
  have := Rat.mul_nonneg nn (miss_bounds h all unit H).1
  unfold departure;grind

theorem start_online (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (unit : totalPrice d pool se t=1) (nn : 0 ≤ q)
    (sub : H ⊆ backbone d pool se t o) (book : via d o o H+3/2*q+B ≤ 1) :
    Drive.Online (fun r => (startTrip d pool se s t o H q B r).2.1) :=
  (stop_safe h all sub nn).online o o (depart_nonnegative h all unit nn book)

theorem sailed (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (unit : totalPrice d pool se t=1) (nn : 0 ≤ q)
    (nd : H.Nodup) (sub : H ⊆ backbone d pool se t o) (book : via d o o H+3/2*q+B ≤ 1)
    (r : V → Rat) :
    Sailed d pool se s t o H q B r (startTrip d pool se s t o H q B r) := by
  let F := stopAt d pool se s t o q
  let w := departure d pool se t o H q B
  let trip := startTrip d pool se s t o H q B r
  have pos := depart_nonnegative h all unit nn book
  have stamps := Drive.reads_fit nd d o F r o w
  have stops := stop_safe h all sub nn
  have view := stops.view o o pos stamps
  obtain ⟨u,v⟩ := Drive.receipt d o o stamps
  refine ⟨nd,sub,(stops.works r o o pos).starts pos,?_,v,⟨pos,fun _ m => (view _ m).1⟩,?_⟩
  · unfold startTrip
    rw [v]
    exact process_unique h all nn sub nd _ _
  · change trip.1=_
    change trip.1=w+via d o o H+stopSum d pool se s t o q H (Drive.reads trip) r at u
    rw [stop_costs h all nn nd sub unit] at u
    change trip.1=1-B+surcharge d pool se t o q (groupMoves d pool se s t o H (Drive.reads trip) r q)
    unfold w departure at u;grind

end OnlineRTSP.Geo
