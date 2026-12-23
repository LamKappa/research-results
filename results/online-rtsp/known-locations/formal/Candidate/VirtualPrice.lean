import Candidate.ShadowPair
namespace OnlineRTSP.Route.Tariff

variable {a : Tariff} {L Y E : Rat}

/-- The comparison inequality applies only to charges earned by an actual choice. -/
def Savings (a : Tariff) (L Y E : Rat) := ∀ k ∈ shares,
  a.bill k+(1-fraction k)*a.trip ≤
    (1-fraction k)*L+fraction k*Y+a.weight/2+E

theorem compare (law : a.Trusted) (trusted : a.weight ≤ L+E)
    (pending : a.unseen ≤ Y+E) (c : Savings a L Y E) :
    Bid a (min a.top (Y+E)) (L+E-a.weight) := by
  rw [Rat.min_def];split
  · exact law.direct (by grind)
  · refine ⟨Rat.le_trans (show a.minimum ≤ a.unseen by unfold minimum;grind) pending,by grind,
      by grind,?_⟩
    intro k m
    have h := c k m
    unfold financed slack;grind

theorem exist_price (law : a.Trusted) (trusted : a.weight ≤ L+E)
    (pending : a.unseen ≤ Y+E) (c : Savings a L Y E) (early : Prop) (no : ¬early → L=Y) :
    ∃ u z, a.PriceOK early u z ∧ u ≤ Y+E ∧ z ≤ L+E-a.weight := by
  by_cases q : early
  · exact ⟨_,_,⟨compare law trusted pending c,fun h => False.elim (h q)⟩,by grind,Rat.le_refl⟩
  · have := no q;have := law.upper.2.2.1
    exact ⟨_,_,law.fixed_ok early,by grind,by grind⟩

end OnlineRTSP.Route.Tariff

namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}


def premium (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (p : List (V × Rat)) (a : Ball V) :=
  allowance d pool se s t o (moves o (roadList o p)) a+
    2*linkPrice d pool se s t o a+3*diameter d (cell d pool se t a)

theorem minimum_premium (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (p : List (V × Rat)) (a : Ball V) :
    allowance d pool se s t o (moves o (roadList o p)) a+2*diameter d (cell d pool se t a) ≤
      premium d pool se s t o p a := by
  have := link_positive d pool se s t o a
  have := diameter_nonneg (d:=d) (cell d pool se t a)
  unfold premium;grind

theorem premium_cap (h : Geometry d pool o se s t K) (clock : Dated d r pool o C p) :
    sumOn (labelList se t) (premium d pool se s t o p) ≤ 6*tau*C := by
  have diam := h.diameter _ _ clock.trip.1 clock.trip.2.1
  have dd := Rat.mul_le_mul_of_nonneg_left clock.length (Rat.le_of_lt tiny_pos)
  have li := limit_link h clock
  have co := limit_cross h clock (List.Sublist.refl _)
  have cap := Rat.mul_le_mul_of_nonneg_right (show 2*theta+4*tau+3*tiny ≤ 6*tau by
    decide +kernel) clock.nonneg
  unfold premium
  rw [sumOn_add,sumOn_add,sum_left,sum_left,sum_cap h.assembly]
  unfold diamSum at diam
  unfold linkSum at *
  grind

theorem premium_floor (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (hit : a ∈ labelList se t) :
    muAt d pool se t a ≤ original d se t o p a+premium d pool se s t o p a := by
  have q := h.cell_price all clock.trip.1 clock.trip.2.2 a hit
  have z := minimum_premium d pool se s t o p a
  have := diameter_nonneg (d:=d) (cell d pool se t a)
  unfold original;grind

variable {j : V} {w : Route.Series V}
theorem Shadow.absent (e : Shadow d pool se t o X r time C p j w)
    (active : center d se t o a ∈ X) (missing : ¬firstHas w (center d se t o a)) :
    original d se t o p a=younger d se t o p time a := by
  apply no_visit
  intro z m eq
  have v := e.head z m
  rw [project_eq eq] at v
  exact missing (v active)

end OnlineRTSP.Geo
