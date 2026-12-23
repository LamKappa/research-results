import Candidate.ClearOffers
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {j : V} {w : Route.Series V} {rack : V → Route.Tariff}

variable {l : Route.Bundle V} {req : V → Bool} {k : Route.Plan V}

variable {line : List V} {nn : 0 ≤ K}

variable {u : GroupData V} {A : Launch} {v : V × Route.Plan V}


def trigger (A : Launch) := 1-A.B+A.excess

def remotes (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (r : V → Rat) (time : Rat) := mustStay pool (project d se t o) r time

theorem public_award {r' : V → Rat} (same : ∀ z, time<r z ↔ time<r' z)
    (d : Space V) (A : Launch) (pool groups X : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (rack : V → Route.Tariff) (K : Rat) (nn : 0 ≤ K) :
    awarded d A groups X o (remotes d pool se t o r time) rack K nn =
      awarded d A groups X o (remotes d pool se t o r' time) rack K nn := by
  unfold remotes;rw [same_must same]

structure Early (d : Space V) (u : GroupData V) (X : List V) (o : V)
    (req : V → Bool) (rack : V → Route.Tariff) (A : Launch) (C : Rat)
    (v : V × Route.Plan V) : Prop where
  pick : ValidPick d u X o req rack v
  clear : Clear X rack v.2.2
  funded : Payable A (submit d u v) (delayCost d A u.clients v)
  span : 0 ≤ delayCost d A u.clients v ∧ delayCost d A u.clients v ≤
    delta C A.x+100*errorLimit C

theorem Geometry.earliest (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time) (unseen : ∃ v ∈ pool, time < r v)
    (sub : X ⊆ backbone d pool se t o) (nd : X.Nodup) (prices : Posted d pool se t o X r time rack)
    (history : Benchmark d pool se s t o X p time rack)
    (home : o ∈ X) (near : Near d (backbone d pool se t o) o line)
    (unit : totalPrice d pool se t=1) (small : via d o o line ≤ 45/100)
    (nn : 0 ≤ K) (legal : A.Legal) (x0 : A.x=via d o o line)
    (when0 : time=trigger A) (lo : 0 ≤ A.a) (hi : A.a ≤ 1/5)
    (remain : A.length ≤ A.x-A.y)
    (first : FirstTour A (delta C A.x) (errorLimit C) (overrun (outward d se t o p) A.x)) :
    let u := market d pool se t o X rack
    let req := remotes d pool se t o r time
    Early d u X o req rack A C (awarded d A u.clients X o req rack K nn) := by
  let u := market d pool se t o X rack
  let required := remotes d pool se t o r time
  let chosen := awarded d A u.clients X o required rack K nn
  have b : Bounds u := market_valid h all sub prices unit
  obtain ⟨j,z,hit,ac⟩ := h.table all clock pos unseen sub nd prices history home near unit small nn
  rw [←x0] at ac
  have valid := valid_submitted nd prices b hit
  obtain ⟨_,_,_,f,g⟩ := reconcile nd valid.orders prices.trust valid.law
  let cmp := reconciled rack (j,z)
  have used : cmp ∈ issued d X o required rack K nn := List.mem_map.mpr ⟨(j,z),hit,rfl⟩
  have law := (valid_issued nd prices b used).1
  have better : Quick C A.x time (outward d se t o p)
      (Route.toll d true cmp.2.1) (Route.toll d false cmp.2.1)
      (sumOn cmp.2.2 Route.value1) (sumOn cmp.2.2 Route.value2) :=
    ⟨ac.1,Rat.le_trans (Rat.add_le_add_right.mpr f) ac.2.1,Rat.le_trans g ac.2.2⟩
  have test := submit_comparison h sub nd b law (A:=A) when0 better
  have avail := prices_pay legal (error_nn clock.nonneg) (delta_nn ..) lo hi remain first test
  have cap := (deferral_iff _ _ legal.2.2.2.2.2.1 _).mp avail
  have le : delayCost d A u.clients chosen ≤ delayCost d A u.clients cmp :=
    least_le _ _ used
  have inc : chosen ∈ issued d X o required rack K nn := by
    apply least_mem
    cases f : issued d X o required rack K nn with
    | nil => rw [f] at used;contradiction
    | cons => rfl
  have always := payable A (submit d u chosen) legal.2.2.2.2.2.1
  rw [delay_exact b] at always cap
  obtain ⟨v,c⟩ := valid_issued nd prices b inc
  exact ⟨v,c,always,always.1,Rat.le_trans le cap⟩

end OnlineRTSP.Geo
