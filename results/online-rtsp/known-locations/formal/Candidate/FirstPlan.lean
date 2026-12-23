import Candidate.SecondPrice
import Candidate.PriceOfSkipping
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

variable {w : Nat}

def opening (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (c : Cell) (line : List V) (J : Nat) :=
  selected d (backbone d pool se t o) o (face d pool se t) (proportion c.target)
    (penalty c.target)
    (Route.fixed (2*sparseFactor J) Route.pairTolerance (scale_nonnegative J) (by decide +kernel))
    line

def Planned (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (c : Cell) (line path : List V) (C : Rat) :=
  SweepRoute d (backbone d pool se t o) o (face d pool se t)
    (proportion c.target) (penalty c.target) C line path

theorem allowed_zero (m : AllowedTarget w B c.target) :
    proportion c.target=0 → penalty c.target=0 := by
  have := m.2.2.2.2.2.1;grind

theorem nonneg_penalty (m : AllowedTarget w B c.target) :
    0 ≤ penalty c.target := by have := m.2.2.2.2.2.1;grind

theorem start_plan (h : Geometry d pool o se s t (2*sparseFactor J)) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (unit : totalPrice d pool se t=1)
    (near : Near d (backbone d pool se t o) o line) (small : via d o o line ≤ 45/100)
    (law : AllowedTarget w (via d o o line) c.target) :
    Planned d pool se t o c line (opening d pool se t o c line J) C := by
  have u := h.base all clock near unit
  have base : 1 ≤ (1+6*tau)*C := by have := Route.via_pos d o o line;grind
  unfold Planned opening
  exact selected_spec h.sparse (h.nd.filter _) rfl near.1 small
    (fun x _ => face_nonneg all h.nd d se t x) (nonneg_penalty law) base (allowed_zero law)

theorem Planned.timely (m : Planned d pool se t o c line path C)
    (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (unit : totalPrice d pool se t=1) (law : AllowedTarget w (via d o o line) c.target) :
    via d o o (firstSites o (proportion c.target) path)+3/2*proportion c.target+basis c.target ≤ 1 := by
  have p := miss_price h m (allowed_zero law)
  have := Rat.mul_nonneg (nonneg_penalty law)
    (miss_bounds h all unit (firstSites o (proportion c.target) path)).1
  have := law.2.2.2.2.1;grind

theorem Planned.sails (m : Planned d pool se t o c line path C)
    (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (unit : totalPrice d pool se t=1) (law : AllowedTarget w (via d o o line) c.target)
    (r : V → Rat) :
    let H := firstSites o (proportion c.target) path
    Sailed d pool se s t o H (proportion c.target) (basis c.target) r
      (startTrip d pool se s t o H (proportion c.target) (basis c.target) r) :=
  sailed h all unit law.1 (SweepRoute.listed m).1 (SweepRoute.listed m).2.1 (m.timely h all unit law) r

theorem positive_price (high : c.target.price≠0) (m : AllowedTarget w B c.target) :
    0 < proportion c.target ∧ 3/2 < penalty c.target := by
  rcases m.2.2.2.2.2.1 with eq|good
  · have w := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero high)
    unfold penalty at eq;grind
  · exact ⟨good.1,good.2.1⟩

end OnlineRTSP.Geo
