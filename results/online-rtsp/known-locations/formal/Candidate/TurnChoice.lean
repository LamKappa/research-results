import Candidate.DatedFamilies
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}

variable {vs : List V} {pending : V → Bool} {B q : Rat}


def turnMarks (d : Space V) (x : V) (need : List V) (q z : Rat) :=
  Circle.window (Circle.turn d x need) z (via d x x need*q)

def stepOut (d : Space V) (pool vs need fixed : List V) (x : V) (pending : V → Bool) (q z : Rat) :=
  Excursion.sortie d pool vs need fixed (turnMarks d x need q z) x pending

def takeOff (d : Space V) (pool vs need fixed : List V) (x : V) (pending : V → Bool) (q B : Rat) :=
  let R := via d x x need
  let work := stepOut d pool vs need fixed x pending q
  least (fun z => Excursion.outlay d x B (work z)) R (Circle.offsets d x need (R*q))

def turnChoice (d : Space V) (pool vs need fixed : List V) (x : V) (pending : V → Bool) (q B : Rat) :=
  stepOut d pool vs need fixed x pending q (takeOff d pool vs need fixed x pending q B)

structure Eligible (vs need fixed : List V) (x : V) : Prop where
  vertices : vs.Nodup
  jobs : need.Nodup
  centers : fixed.Nodup
  center : x ∈ fixed
  separate : x ∉ need
  contacts : fixed ⊆ vs
  active : need ⊆ vs

omit [DecidableEq V] in
theorem Eligible.prepared (h : Eligible vs need fixed x) (d : Space V) (q z : Rat) :
    Excursion.Prepared vs need fixed (turnMarks d x need q z) x :=
  ⟨h.vertices,h.jobs,h.centers,h.center,h.separate,h.contacts,h.active,Circle.window_sub ..⟩

omit [DecidableEq V] in
theorem Eligible.cycle (h : Eligible vs need fixed x) (nn : 0 ≤ q)
    (pay : via d x x need*q ≤ B) (z : Rat) :
    via d x x (turnMarks d x need q z) ≤ B+2*diameter d vs :=
  Rat.le_trans (Circle.bound (h.contacts h.center) h.active z
    (Rat.mul_nonneg (Route.via_pos ..) nn)) (Rat.add_le_add_right.mpr pay)

theorem best_actual (ready : Eligible vs need fixed x) (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (nn : 0 ≤ q) (pay : via d x x need*q ≤ B) (pending : V → Bool) :
    Excursion.Duties need pending (turnChoice d pool vs need fixed x pending q B) := by
  let z := takeOff d pool vs need fixed x pending q B
  exact (Excursion.actual_sortie d pending all nd (ready.prepared d q z)
    (ready.cycle nn pay z) (by have := diameter_nonneg d vs;grind)).1.1

theorem pointwise_trial (ready : Eligible vs need fixed x) (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (nn : 0 ≤ q) (pay : via d x x need*q ≤ B) (compare : Divided fixed need pending F G)
    (z : Rat) (m : z ∈ Circle.offsets d x need (via d x x need*q)) :
    Excursion.outlay d x B (turnChoice d pool vs need fixed x pending q B) ≤
      net d (turnMarks d x need q z) F+
        (familyCost d G+Price.mu pool vs d/2+2*treeCost d fixed x+2*diameter d vs) := by
  have p := ready.prepared d q z
  obtain ⟨K,ref,s⟩ := compare.test d p
  have k := (Excursion.actual_sortie d pending all nd p (ready.cycle nn pay z)
    (by have := diameter_nonneg d vs;grind)).2 K ref
  change Excursion.outlay d x B (stepOut d pool vs need fixed x pending q z) ≤
    familyCost d K+_+_+_ at k
  rw [s] at k
  have u := least_le (fun t => Excursion.outlay d x B (stepOut d pool vs need fixed x pending q t))
    (via d x x need) m
  refine Rat.le_trans u ?_;grind

theorem mean_trial (ready : Eligible vs need fixed x) (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (nn : 0 ≤ q) (hi : q ≤ 1) (live : 0 < via d x x need)
    (pay : via d x x need*q ≤ B) (compare : Divided fixed need pending F G) :
    Excursion.outlay d x B (turnChoice d pool vs need fixed x pending q B) ≤
      (1-q)*familyCost d F+
        (familyCost d G+Price.mu pool vs d/2+2*treeCost d fixed x+2*diameter d vs) := by
  have mean := net_mean compare.early ready.jobs live nn hi
  have k := mean.add (Circle.const_mean _ _
    (familyCost d G+Price.mu pool vs d/2+2*treeCost d fixed x+2*diameter d vs))
  exact k.lower live (pointwise_trial ready all nd nn pay compare)

end OnlineRTSP.Geo
