import Candidate.Reconciled
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {pairs : V → List V} {done : List V} {charge : V → Rat} {J : Nat}
    {g0 : Enclose.Book}
variable {P Q Xsub targets1 taken todo rear : List V} {j z h : V}
    {A0 : Deterministic.Launch} {u0 : Deterministic.GroupData V}
    {ticket : V×Route.Plan V} {W : Route.Series V} {req : V→Bool} {rack : V→Route.Tariff}
    {alt : Alternates V}

variable {paid rem : V→List V}

variable {served : List V}

theorem Assignment.shape (a : Assignment d se t (activePoints d pool se t o done) done served pairs
    paid rem taken line) (h : Geometry d pool o se s t K) :
    line.Nodup ∧ line⊆backbone d pool se t o := by
  refine ⟨(List.nodup_append.mp (a.all.symm.nodup (h.todos done).1)).2.1,?_⟩
  exact fun _ m => active_subset d pool se t o done (a.all.subset (List.mem_append_right _ m))

theorem Assignment.tail_at (a : Assignment d se t (activePoints d pool se t o done) done served pairs
    paid rem taken line) (h : Geometry d pool o se s t K)
    (old : Outstanding d pool se t o done pairs)
    (full : ∀ v,v∈pool) (x : V) (m : x∈line) :
    Refill.Standing pool (partsAt d pool se t x) (rem x) x ∧
    IndexedStation d pool se t o (x,rem x,charge x,decide (x∉served)) := by
  have loc := (a.shape h).2 m
  obtain ⟨b,q⟩ := old.station (charge:=charge) h full loc
  have nd := (a.split x m).symm.nodup (old.simple h loc)
  have n := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1
  refine ⟨⟨full,h.nd,n,fun v => b.separate (a.left x m v),b.root,
    fun _ v => b.inside (a.left x m v)⟩,q.fixed,?_⟩
  intro ne
  have v : collectLeft d se t pairs x ≠ [] := by
    intro none
    have sub := a.left x m
    rw [none] at sub
    exact ne (List.eq_nil_of_subset_nil sub)
  obtain ⟨j,z,c,t⟩ := q.label v
  exact ⟨j,z,c,fun _ v => t (a.left x m v)⟩

theorem Assignment.located (a : Assignment d se t (activePoints d pool se t o done) done served pairs
    paid rem taken line) (h : Geometry d pool o se s t K)
    (old : Outstanding d pool se t o done pairs) (full : ∀ v,v∈pool)
    (nn : ∀ x∈line,0≤charge x) :
    LocatedList d pool se t o (partsAt d pool se t) (serviceLine served rem charge line) := by
  refine ⟨?_,?_,?_⟩
  · intro v m
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp m
    exact ⟨(a.tail_at (charge:=charge) h old full x v).1,nn x v⟩
  · intro v m
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp m
    exact (a.tail_at h old full x v).2
  · rw [serviceLine,List.map_map];exact (show (line.map id).Nodup by simpa using (a.shape h).1)

theorem service_terms (d : Space V) (done line : List V) (rem : V→List V)
    (charge : V→Rat) (x y : V) :
    Listing.sizeOfList (serviceLine done rem charge line)=sumOn line charge ∧
    Listing.driveLength d x y (serviceLine done rem charge line)=via d x y line := by
  rw [Listing.sizeOfList,Listing.driveLength,serviceLine,sum_map,List.map_map]
  exact ⟨rfl,congrArg (via d x y) (List.map_id _)⟩

end OnlineRTSP.Geo

