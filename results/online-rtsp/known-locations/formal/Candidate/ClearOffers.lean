import Candidate.ProposalPrice
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {j : V} {w : Route.Series V} {rack : V → Route.Tariff}

variable {l : Route.Bundle V} {req : V → Bool} {k : Route.Plan V}

variable {line : List V} {nn : 0 ≤ K}

variable {u : GroupData V} {A : Launch} {v : V × Route.Plan V}


def settle (rack : V → Route.Tariff) (v : Route.Record V) : Route.Record V :=
  if (rack v.1).trip=0 then (v.1,Route.zeroTicket) else v

def reconciled (rack : V → Route.Tariff) (v : V × Route.Plan V) : V × Route.Plan V :=
  (v.1,v.2.1,v.2.2.map (settle rack))

def issued (d : Space V) (X : List V) (o : V) (req : V → Bool) (rack : V → Route.Tariff)
    (K : Rat) (nn : 0 ≤ K) := (dualBook d X o req rack K nn).map (reconciled rack)

def awarded (d : Space V) (A : Launch) (groups : List V) (X : List V) (o : V) (req : V → Bool)
    (rack : V → Route.Tariff) (K : Rat) (nn : 0 ≤ K) :=
  least (delayCost d A groups) (o,[],[]) (issued d X o req rack K nn)

def Clear (X : List V) (rack : V → Route.Tariff) (l : Route.Bundle V) :=
  ∀ x ∈ X, (rack x).trip=0 → quote1 l x=0 ∧ quote2 l x=0

theorem reconcile (nd : X.Nodup) (keys : (l.map Prod.fst).Perm X)
    (trusted : ∀ x ∈ X, (rack x).Trusted) (good : Route.realized rack w l) :
    let u := l.map (settle rack)
    (u.map Prod.fst).Perm X ∧ Route.realized rack w u ∧ Clear X rack u ∧
    sumOn u Route.value1 ≤ sumOn l Route.value1 ∧ sumOn u Route.value2 ≤ sumOn l Route.value2 := by
  have get (j : Route.Record V) (m : j ∈ l) := trusted j.1 (keys.subset (List.mem_map.mpr ⟨_,m,rfl⟩))
  have key (j : Route.Record V) : (settle rack j).1=j.1 := by rw [settle];split <;> rfl
  have left : ((l.map (settle rack)).map Prod.fst).Perm X := by
    rw [List.map_map,show Prod.fst ∘ settle rack=Prod.fst from funext key];exact keys
  dsimp only
  refine ⟨left,?_,?_,?_,?_⟩
  · intro x m
    obtain ⟨j,r,rfl⟩ := List.mem_map.mp m
    rw [settle];split
    · exact zero_price_ok _ (get j r) (by assumption) _
    · exact good _ r
  · intro x m z
    obtain ⟨j,r,rfl⟩ := List.mem_map.mp (keys.symm.subset m)
    have eq := entry_exact nd left (List.mem_map.mpr ⟨j,r,rfl⟩)
    rw [key] at eq
    unfold quote1 quote2
    rw [eq,settle,ite_eq_left z]
    exact ⟨rfl,rfl⟩
  · rw [sum_map];apply sumOn_mono
    intro j r;rw [settle];split
    · exact Rat.le_trans (get j r).upper.1 (good j r).1.floor
    · exact Rat.le_refl
  · rw [sum_map];apply sumOn_mono
    intro j r;rw [settle];split
    · exact (good j r).1.extra
    · exact Rat.le_refl

theorem valid_issued (nd : X.Nodup) (posted : Posted d pool se t o X r time rack)
    (b : Bounds (market d pool se t o X rack)) (hit : v ∈ issued d X o req rack K nn) :
    ValidPick d (market d pool se t o X rack) X o req rack v ∧ Clear X rack v.2.2 := by
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp hit
  have raw := valid_submitted nd posted b m
  obtain ⟨keys,paid,clear,_⟩ := reconcile nd raw.orders posted.trust raw.law
  have caps := register_valid d pool se t o nd keys posted.trust paid
  exact ⟨⟨raw.cut,raw.route,keys,paid,caps,prices_legal _ _ b caps ..⟩,clear⟩

end OnlineRTSP.Geo
