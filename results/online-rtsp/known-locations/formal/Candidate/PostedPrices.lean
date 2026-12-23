import Candidate.CollectPrice
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {j : V} {w : Route.Series V} {rack : V → Route.Tariff}

def notReady (pool : List V) (r : V → Rat) (time : Rat) (point : V) (region : List V) :=
  pool.filter fun z => decide (z=point) || (decide (z ∈ region) && decide (time<r z))

theorem same_ready {r' : V → Rat} (same : ∀ z, time<r z ↔ time<r' z) (pool : List V)
    (x : V) (region : List V) :
    notReady pool r time x region=notReady pool r' time x region := by
  unfold notReady
  congr 1;funext z;simp only [same]

def localWait (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (o : V)
    (r : V → Rat) (time : Rat) (a : Ball V) :=
  Price.mu pool (notReady pool r time (center d se t o a) (cell d pool se t a)) d

structure Posted (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (X : List V) (r : V → Rat) (time : Rat) (rack : V → Route.Tariff) : Prop where
  trust : ∀ x ∈ X, (rack x).Trusted
  outside : ∀ x ∈ X, house d se t x=none → (rack x).trip=0
  mass : ∀ a ∈ labelList se t, center d se t o a ∈ X →
    (rack (center d se t o a)).weight=muAt d pool se t a
  reads : ∀ a ∈ labelList se t, center d se t o a ∈ X →
    (rack (center d se t o a)).unseen=localWait d pool se t o r time a

def Benchmark (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (X : List V) (p : List (V × Rat)) (time : Rat) (rack : V → Route.Tariff) :=
  ∀ a ∈ labelList se t, center d se t o a ∈ X →
    (rack (center d se t o a)).Savings (original d se t o p a)
      (younger d se t o p time a) (premium d pool se s t o p a)

theorem Geometry.pending (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time) (unseen : ∃ v ∈ pool, time < r v)
    (hit : a ∈ labelList se t) :
    localWait d pool se t o r time a ≤ younger d se t o p time a+premium d pool se s t o p a := by
  unfold localWait younger notReady
  refine Rat.le_trans (h.reads all clock pos hit unseen (h.nd.filter _) ?_ ?_)
    (Rat.add_le_add_left.mpr (minimum_premium ..))
  · simp [all]
  · intro v m
    simp only [List.mem_filter,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at m
    exact m.2

theorem Geometry.affordable (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time) (unseen : ∃ v ∈ pool, time < r v)
    (sub : X ⊆ backbone d pool se t o) (prices : Posted d pool se t o X r time rack)
    (history : Benchmark d pool se s t o X p time rack)
    (e : Shadow d pool se t o X r time C p j w) (x : V) :
    ∃ q : Rat × Rat, x ∈ X → (rack x).PriceOK (firstHas w x) q.1 q.2 ∧
      (house d se t x=none → q=(0,0)) ∧
      ∀ a, house d se t x=some a →
        q.1 ≤ younger d se t o p time a+premium d pool se s t o p a ∧
        q.2 ≤ original d se t o p a+premium d pool se s t o p a-muAt d pool se t a := by
  by_cases m : x ∈ X
  · have q := prices.trust x m
    cases eq : house d se t x with
    | none =>
      exact ⟨(0,0),fun _ => ⟨zero_price_ok _ q (prices.outside _ m eq) _,fun _ => rfl,
        by simp⟩⟩
    | some a =>
      have hit := h.assembly.coarse.ok.label eq
      have ex := (paired_back h.assembly (sub m) hit).mp eq
      have inc : center d se t o a ∈ X := ex.symm ▸ m
      have law := prices.trust _ inc
      have pay := premium_floor h all clock hit
      have bound := h.pending all clock pos unseen hit
      rw [←prices.mass a hit inc] at pay
      rw [←prices.reads a hit inc] at bound
      obtain ⟨u,z,v,i,b⟩ := Route.Tariff.exist_price law pay bound (history _ hit inc)
        _ (e.absent inc)
      rw [prices.mass a hit inc] at b
      rw [ex] at v
      exact ⟨(u,z),fun _ => ⟨v,by simp,by simpa using And.intro i b⟩⟩
  · exact ⟨(0,0),fun k => False.elim (m k)⟩

end OnlineRTSP.Geo
