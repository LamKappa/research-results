import Candidate.RestoreOrder
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}


def forward (d : Space V) (o : V) (left : List V) (q z : Rat) :=
  Circle.window (Circle.turn d o left) z (via d o o left*q)

def backward (d : Space V) (o : V) (left : List V) (q z : Rat) :=
  let R := via d o o left
  Circle.window (Circle.turn d o left) (z+R*q) (R-R*q)

def sample (d : Space V) (kind : Bool) (o : V) (pool live left : List V) (q z : Rat) :=
  let a := forward d o left q z
  let b := backward d o left q z
  (aboard live a,retain d kind o pool live left a b)

def options (d : Space V) (o : V) (left : List V) (q : Rat) :=
  Circle.offsets d o left (via d o o left*q)

def pick (d : Space V) (kind : Bool) (o : V) (pool live left : List V) (q : Rat) :=
  Geo.least (fun z => via d o o (sample d kind o pool live left q z).2)
    (via d o o left) (options d o left q)

def choose (d : Space V) (kind : Bool) (o : V) (pool live left : List V) (q : Rat) :=
  sample d kind o pool live left q (pick d kind o pool live left q)

def factor (kind : Bool) (q : Rat) := if kind then q+1/2 else 2*q

omit [DecidableEq V] in
theorem cutAt (pos : 0 < via d o o left) (nn : 0 ≤ q) (lim : q ≤ 1)
    {z : Rat} (m : z ∈ options d o left q) :
    (forward d o left q z++backward d o left q z).Perm left := by
  have c := Rat.mul_le_mul_of_nonneg_left lim (Rat.le_of_lt pos);rw [Rat.mul_one] at c
  obtain ⟨v,w⟩ := Circle.point_range pos m
  exact Circle.complement v w (Rat.mul_nonneg (Rat.le_of_lt pos) nn) c

theorem saved_share (u : Rest o pool live left) (z : Outwards live [o] g)
    (pos : 0 < via d o o left) (nn : 0 ≤ q) (lim : q ≤ 1) :
    let R := via d o o left
    Circle.Mean (Circle.stops d o left (R*q)) R
      (fun i => saved d g (forward d o left q i)) (q*sumOn g (fare d)) := by
  dsimp only
  rw [←sum_left]
  unfold saved parents
  simp only [Join.sum_mask,Join.bill]
  apply Circle.mean_sum g (v:=fun e i => Join.chooseOn (fun y =>
    decide (y.2 ∈ forward d o left q i)) (fare d) e)
  intro e m
  have job := (List.mem_cons.mp (u.jobs (z.localEdges _ m).2)).resolve_left
    (fun k => z.toward e m (List.mem_singleton.mpr k))
  have h := (Circle.marginal u.simple job pos nn lim).1
  apply (Circle.multiply_same h (fare d e)).congr
  intro y _ _;simp only [Join.chooseOn,Circle.inclusion,forward];split <;> grind

theorem at_cost (u : Rest o pool live left) (z : Outwards live [o] g)
    (pos : 0 < via d o o left) (nn : 0 ≤ q) (lim : q ≤ 1) (kind : Bool) :
    let R := via d o o left
    let W := Price.mu pool live d
    Circle.Mean (Circle.stops d o left (R*q)) R
      (fun i => adjustment kind (saved d g (forward d o left q i)) W)
      (adjustment kind (q*sumOn g (fare d)) W) := by
  have e := saved_share u z pos nn lim
  cases kind
  · exact e.scale 2
  · exact e.add (Circle.const_mean _ _ (Price.mu pool live d/2))

end OnlineRTSP.Refill
