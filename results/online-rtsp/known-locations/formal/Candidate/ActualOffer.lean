import Candidate.BackboneExtent
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {j : V} {w : Route.Series V} {rack : V → Route.Tariff}

variable {line : List V}

def dualBook (d : Space V) (X : List V) (o : V) (req : V → Bool)
    (rack : V → Route.Tariff) (K : Rat) (nn : 0 ≤ K) :=
  Route.offers (Route.prices d X req rack) X o
    (Route.fixed K Route.pairTolerance nn (by decide +kernel))

def Quick (C x time outside l b m z : Rat) : Prop :=
  l+b-x ≤ overrun outside x+errorLimit C ∧
  m+b ≤ 1+x+delta C x-time+errorLimit C ∧
  z ≤ delta C x-overrun outside x+errorLimit C

theorem quick_arithmetic {x y l b m z : Rat} (pos : 0 ≤ C) (co : x ≤ y+4*tau*C)
    (fare : l+b ≤ y+(6*tau+2*Route.trackSlack)*C)
    (late : m+b ≤ C-time+(12*tau+2*Route.trackSlack)*C)
    (reserve : z+1+y ≤ C+(6*tau+Route.trackSlack)*C) :
    Quick C x time y l b m z := by
  have := Rat.mul_nonneg (Rat.le_of_lt tau_pos) pos
  have := Rat.mul_nonneg (show 0 ≤ Route.trackSlack by decide +kernel) pos
  have := margins pos
  unfold Quick overrun delta;grind

theorem Geometry.table (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time) (unseen : ∃ v ∈ pool, time < r v)
    (sub : X ⊆ backbone d pool se t o) (nd : X.Nodup) (prices : Posted d pool se t o X r time rack)
    (history : Benchmark d pool se s t o X p time rack)
    (home : o ∈ X) (near : Near d (backbone d pool se t o) o line)
    (unit : totalPrice d pool se t=1) (small : via d o o line ≤ 45/100)
    (nn : 0 ≤ K) :
    ∃ j z, (j,z) ∈ dualBook d X o (mustStay pool (project d se t o) r time) rack K nn ∧
      Quick C (via d o o line) time (outward d se t o p)
        (Route.toll d true z.1) (Route.toll d false z.1)
        (sumOn z.2 Route.value1) (sumOn z.2 Route.value2) := by
  have v := h.base all clock near unit
  have base0 : 1 ≤ (1+6*tau)*C := by have := Route.via_pos d o o line;grind
  obtain ⟨j,w,e⟩ := h.shadow all clock pos unseen sub home
  obtain ⟨f,g,options,old,fresh⟩ := h.quotes all clock pos unseen sub nd prices history e
  let m := Route.fixed K Route.pairTolerance nn (by decide +kernel)
  have sparse : Light d X m.K := Route.inherited h.sparse sub
  obtain ⟨z,ok,_,travel,_,_,pay,put⟩ := Route.price_offer sparse nd rfl
    (via_bound near.1 sub small) prices.trust e.route options (e.enough clock) base0
  refine ⟨j,z,Route.offer_iff.mpr ⟨e.point,ok⟩,
    quick_arithmetic clock.nonneg (h.closing clock near) ?_ ?_ ?_⟩
  · have q := e.joint
    rw [Route.split_fare] at q
    have := travel true;have := travel false;grind
  · have := travel false;grind
  · rw [unit] at fresh;grind

end OnlineRTSP.Geo
