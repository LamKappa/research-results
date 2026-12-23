import Candidate.RealReturn
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}

variable {vs : List V} {pending : V → Bool} {B q : Rat}

variable {left : V → List V} {done : List V} {id0 : Nat}


def balanceBook (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (X : List V) (left : V → List V) : GroupData V :=
  market d pool se t o X (notice d pool se t o X (fun _ => 0) 0 left (fun _ _ => 0))

theorem fixed_remaining (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (X : List V) (r : V → Rat) (time : Rat) (left : V → List V)
    (prices : V → Nat → Rat) :
    balance X (notice d pool se t o X r time left prices)=residueAt d se t X left := by
  funext x
  simp only [balance,notice]
  by_cases m : x ∈ X
  · rw [ite_eq_left m]
  · simp [residueAt,m]

theorem balance_actual (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (X : List V) (r : V → Rat) (time : Rat) (left : V → List V)
    (prices : V → Nat → Rat) :
    market d pool se t o X (notice d pool se t o X r time left prices)=
      balanceBook d pool se t o X left := by
  simp only [balanceBook,market,fixed_remaining]

theorem balance_sound (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (unit : totalPrice d pool se t=1) (sub : X ⊆ backbone d pool se t o)
    (short : Shortened d pool se t X left) :
    Bounds (balanceBook d pool se t o X left) :=
  market_valid h all sub (on_board h all unit short (fun _ => 0) 0 (fun _ _ => 0)) unit


end OnlineRTSP.Geo
