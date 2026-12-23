import Candidate.ActualCenters
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {j : V} {w : Route.Series V} {rack : V → Route.Tariff}

variable {l : Route.Bundle V} {req : V → Bool} {k : Route.Plan V}

variable {line : List V} {nn : 0 ≤ K}

variable {u : GroupData V} {A : Launch} {v : V × Route.Plan V}

variable {done : List V}

def ServesPoints (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (r : V → Rat) (time : Rat) (done : List V) (A : Launch)
    (rack : V → Route.Tariff) (C : Rat) (v : V × Route.Plan V) :=
  let X := survivors pool o (project d se t o) done
  let u := market d pool se t o X rack
  Early d u X o (remotes d pool se t o r time) rack A C v ∧
  Explicit v.2.1 pool (project d se t o) done r time ∧
  (∀ x ∈ X, house d se t x=none → quote1 v.2.2 x=0 ∧ quote2 v.2.2 x=0) ∧
  (∃ a b, v.2.1=Route.joined o v.1 a b ∧ endpoint o a=v.1 ∧ endpoint v.1 b=o ∧
    a ⊆ X ∧ b ⊆ X)

theorem Geometry.schedule (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time) (unseen : ∃ v ∈ pool, time < r v)
    (finished : ∀ z ∈ done, r z ≤ time)
    (prices : Posted d pool se t o (survivors pool o (project d se t o) done) r time rack)
    (history : Benchmark d pool se s t o (survivors pool o (project d se t o) done) p time rack)
    (near : Near d (backbone d pool se t o) o line) (unit : totalPrice d pool se t=1)
    (small : via d o o line ≤ 45/100) (nn : 0 ≤ K) (legal : A.Legal)
    (x0 : A.x=via d o o line) (when0 : time=trigger A) (lo : 0 ≤ A.a) (hi : A.a ≤ 1/5)
    (remain : A.length ≤ A.x-A.y)
    (first : FirstTour A (delta C A.x) (errorLimit C) (overrun (outward d se t o p) A.x)) :
    ServesPoints d pool se t o r time done A rack C
      (remainingOffer d pool se t o done A r time rack K nn) := by
  obtain ⟨nd,root,_⟩ := h.todos done
  have v := h.earliest all clock pos unseen (active_subset ..) nd prices history root near unit
    small nn legal x0 when0 lo hi remain first
  exact ⟨v,h.delivery finished v.pick.route,fun x m e => v.clear x m (prices.outside x m e),
    v.pick.route.extract⟩

end OnlineRTSP.Geo
