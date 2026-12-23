import Candidate.EarlyChoice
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

def survivors (pool : List V) (o : V) (f : V → V) (done : List V) :=
  pool.filter fun x => decide (f x=x) &&
    (decide (x=o) || pool.any (fun z => decide (z ∉ done) && decide (f z=x)))

theorem survivor_iff {f : V → V} : x ∈ survivors pool o f done ↔
    x ∈ pool ∧ f x=x ∧ (x=o ∨ ∃ z ∈ pool, z ∉ done ∧ f z=x) := by
  simp [survivors,List.any_eq_true]

theorem active_subset (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (done : List V) :
    survivors pool o (project d se t o) done ⊆ backbone d pool se t o := by
  intro x m
  obtain ⟨p,q,_⟩ := survivor_iff.mp m
  exact back_iff.mpr ⟨p,q⟩

theorem Geometry.todos (h : Geometry d pool o se s t K) (done : List V) :
    let X := survivors pool o (project d se t o) done
    X.Nodup ∧ o ∈ X ∧ ∀ z ∈ pool, z ∉ done → project d se t o z ∈ X := by
  refine ⟨h.nd.filter _,survivor_iff.mpr ⟨h.assembly.root,atRoot ..,.inl rfl⟩,?_⟩
  intro z hit pending
  obtain ⟨g,_,a⟩ := h.assembly.coarse.projects h.assembly.data h.assembly.root hit
  exact survivor_iff.mpr ⟨g,a,.inr ⟨z,hit,pending,rfl⟩⟩

def CoversAt (w : Route.Series V) (pool : List V) (f : V → V) (done : List V)
    (r : V → Rat) (time : Rat) :=
  ∀ z ∈ pool, z ∉ done → (∃ c, (c,f z) ∈ Route.placements w) ∧
    (time<r z → (false,f z) ∈ Route.placements w)

theorem Geometry.carries (h : Geometry d pool o se s t K)
    (valid : Route.Routing (survivors pool o (project d se t o) done)
      (remotes d pool se t o r time) o j w) :
    CoversAt w pool (project d se t o) done r time := by
  intro z m open0
  have x := (h.todos done).2.2 z m open0
  exact ⟨valid.covers _ x,fun later => valid.back _ x (must_iff.mpr ⟨z,m,rfl,later⟩)⟩

def Explicit (w : Route.Series V) (pool : List V) (f : V → V) (done : List V)
    (r : V → Rat) (time : Rat) :=
  CoversAt w pool f done r time ∧ ∀ z ∈ pool, time<r z → (false,f z) ∈ Route.placements w

theorem Geometry.delivery (h : Geometry d pool o se s t K)
    (finished : ∀ z ∈ done, r z ≤ time)
    (valid : Route.Routing (survivors pool o (project d se t o) done)
      (remotes d pool se t o r time) o j w) :
    Explicit w pool (project d se t o) done r time := by
  have q := h.carries valid
  refine ⟨q,?_⟩
  intro z m late
  exact (q z m (fun m => by have := finished z m;grind)).2 late

def remainingOffer (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (o : V)
    (done : List V) (A : Launch) (r : V → Rat) (time : Rat) (rack : V → Route.Tariff)
    (K : Rat) (nn : 0 ≤ K) :=
  let points := survivors pool o (project d se t o) done
  let groups := (market d pool se t o points rack).clients
  awarded d A groups points o (remotes d pool se t o r time) rack K nn

theorem remaining_public {r' : V → Rat} (same : ∀ z, time<r z ↔ time<r' z) :
    remainingOffer d pool se t o done A r time rack K nn =
      remainingOffer d pool se t o done A r' time rack K nn :=
  public_award same .. 

end OnlineRTSP.Geo
