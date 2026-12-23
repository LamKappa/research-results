import Candidate.PublicTail
namespace OnlineRTSP.Geo
open Network Listing
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {pairs : V → List V} {done : List V} {charge : V → Rat} {J : Nat}
    {g0 : Enclose.Book}

def partsAt (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (x : V) :=
  match house d se t x with
  | some a => cell d pool se t a
  | none => [x]

def stationAt (d : Space V) (se : List (Ball V)) (t : Stage V)
    (done : List V) (l : V → List V) (price : V → Rat) (x : V) : Listing.Station V :=
  (x,collectLeft d se t l x,price x,decide (x∉done))

def inventoryList (d : Space V) (se : List (Ball V)) (t : Stage V)
    (done : List V) (l : V → List V) (price : V → Rat) (line : List V) :=
  line.map (stationAt d se t done l price)

theorem first_centered (h : Geometry d pool o se s t K) (m : a∈labelList se t) :
    house d se t (center d se t o a)=some a :=
  (cell_iff.mp (contact_iff.mp (h.assembly.center m)).1).2

theorem membership (h : Geometry d pool o se s t K) (m : a∈labelList se t) :
    center d se t o a∈backbone d pool se t o :=
  back_iff.mpr ⟨(cell_iff.mp (contact_iff.mp (h.assembly.center m)).1).1,
    project_eq (first_centered h m) _⟩

theorem Outstanding.station (z : Outstanding d pool se t o done pairs)
    (h : Geometry d pool o se s t K) (full : ∀ v, v∈pool)
    (site : x∈backbone d pool se t o) :
    Refill.Standing pool (partsAt d pool se t x) (collectLeft d se t pairs x) x ∧
      IndexedStation d pool se t o (stationAt d se t done pairs charge x) := by
  have w := (back_iff.mp site).2
  cases e : house d se t x with
  | none =>
    have l : collectLeft d se t pairs x=[] := by simp [collectLeft,e]
    have p : partsAt d pool se t x=[x] := by rw [partsAt,e]
    refine ⟨?_,w,?_⟩
    · rw [l,p];exact ⟨full,h.nd,List.nodup_nil,by simp,.head _,List.nil_subset _⟩
    · intro v;exact False.elim (v l)
  | some b =>
    have ok := h.assembly.coarse.ok.label e
    have c := (paired_back h.assembly site ok).mp e
    have l : collectLeft d se t pairs x=pairs x := by simp [collectLeft,e]
    have p : partsAt d pool se t x=cell d pool se t b := by rw [partsAt,e]
    have nd : (pairs x).Nodup := by rw [←c];exact z.unique _ ok
    have q : ∀ y∈pairs x, y∈cell d pool se t b ∧ y≠x := by
      intro y m
      rw [←c] at m ⊢
      have b0 := (z.status b ok y).mp m
      exact ⟨b0.1,b0.2.1⟩
    refine ⟨?_,w,fun _ => ⟨b,ok,c,?_⟩⟩
    · rw [l,p]
      exact ⟨full,h.nd,nd,fun m => (q x m).2 rfl,cell_iff.mpr ⟨full x,e⟩,fun _ m => (q _ m).1⟩
    · change collectLeft d se t pairs x ⊆ _
      rw [l];exact fun _ m => (q _ m).1

theorem Outstanding.locates (z : Outstanding d pool se t o done pairs)
    (h : Geometry d pool o se s t K) (full : ∀ v,v∈pool)
    (nd : line.Nodup) (sub : line⊆backbone d pool se t o)
    (nn : ∀ x∈line, 0≤charge x) :
    LocatedList d pool se t o (partsAt d pool se t) (inventoryList d se t done pairs charge line) := by
  constructor
  · intro v m
    obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
    exact ⟨(z.station (charge:=charge) h full (sub w)).1,nn x w⟩
  · intro v m
    obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
    exact (z.station h full (sub w)).2
  · rw [inventoryList,List.map_map];exact (show (line.map id).Nodup by simpa using nd)

theorem station_order (d : Space V) (se : List (Ball V)) (t : Stage V) (done : List V)
    (pairs : V→List V) (charge : V→Rat) (line : List V) :
    (inventoryList d se t done pairs charge line).map Prod.fst=line := by
  rw [inventoryList,List.map_map]
  exact List.map_id ..

theorem inventory_jobs (d : Space V) (se : List (Ball V)) (t : Stage V) (done : List V)
    (pairs : V→List V) (charge : V→Rat) (line : List V) :
    (inventoryList d se t done pairs charge line).flatMap requirements=restOrder d se t done pairs line := by
  induction line with
  | nil => rfl
  | cons x line ih =>
    change requirements (stationAt d se t done pairs charge x)++
      (inventoryList d se t done pairs charge line).flatMap requirements=
      jobsAt d se t done pairs x++restOrder d se t done pairs line
    rw [ih]
    by_cases m : x∈done <;> simp [stationAt,requirements,promises,centerList,jobsAt,m]

end OnlineRTSP.Geo

