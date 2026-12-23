import Candidate.Shelves
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}

variable {N M : Nat}


structure Limited (P : Rules V) (X : List V) (M : Nat) : Prop where
  arc : ∀ a : Arc V, a.2.1 ∈ X → a.2.2 ∈ X → ∀ tag, ticks P tag a ≤ M
  ticket : ∀ u : Record V, u.1 ∈ X → u.2 ∈ P.menu u.1 → first u ≤ M ∧ second u ≤ M

theorem Limited.sub (h : Limited P X M) (s : Y ⊆ X) : Limited P Y M :=
  ⟨fun e a b => h.arc e (s a) (s b),fun u m => h.ticket u (s m)⟩

theorem terms_limit {T : Type} {t : List T} {f : T → Nat}
    (cap : ∀ p ∈ t, f p ≤ M) (len : t.length ≤ N) : totalBits f t ≤ N*M := by
  exact Nat.le_trans (totalBits_upper cap) (Nat.mul_le_mul_right _ len)

theorem Grants.fees (h : Grants P X w r) (bound : Limited P X M) :
    expense r ≤ X.length*M ∧ reserve r ≤ X.length*M := by
  have len := h.assigns.length_eq
  rw [List.length_map] at len
  have z (v) (mv : v ∈ r) := bound.ticket v
    (h.assigns.subset (List.mem_map.mpr ⟨v,mv,rfl⟩)) (h.choice v mv)
  exact ⟨terms_limit (fun v m => (z v m).1) (Nat.le_of_eq len),terms_limit (fun v m => (z v m).2) (Nat.le_of_eq len)⟩

theorem Visits.ports (h : Visits P X w) : signature w ⊆ coordinates X := by
  intro a m
  obtain ⟨p,t,rfl⟩ := List.mem_map.mp m
  exact coordinate.mpr ⟨h.stays _ (starts_at t),h.stays _ (ends_at t)⟩

theorem Visits.cap (h : Visits P X w) (bound : Limited P X M)
    (number : (placements w).length ≤ N) (color : Bool) : units P color w ≤ N*M := by
  apply terms_limit _ (Nat.le_trans (Nat.le.intro (count w).symm) number)
  intro e m
  exact bound.arc e (h.roads m).1 (h.roads m).2 color

def room (X : List V) (N M : Nat) := (N+X.length)*M

theorem key_fits (z : Legal P X p) (bound : Limited P X M)
    (number : (placements p.1).length ≤ N) (small : p.1.length ≤ k) :
    scoreKey P p ∈ keys X k N (room X N M) := by
  have u := z.choices.fees bound
  have h := z.route.cap bound number
  rw [scoreKey,key_spec,portSize,room,Nat.add_mul]
  exact ⟨z.route.ports,small,number,by have := h true;omega,by have := h false;omega,by omega,by omega⟩

variable [DecidableEq V] {l0 l1 : List (Plan V)}

def table (P : Rules V) (X : List V) (k N M : Nat) :=
  shelf (keys X k N (room X N M)) (scoreKey P) (fun v => -reward v.2)

theorem safe_table (h : Sound P X l0) : Sound P X (table P X k N M l0) :=
  fun _ p => h _ (shelf_entry p).1

theorem table_size (m : z ∈ table P X k N M l0) :
    z.1.length ≤ k ∧ (placements z.1).length ≤ N := by
  have a := (shelf_entry m).2
  rw [scoreKey,key_spec,portSize] at a
  exact ⟨a.2.1,a.2.2.1⟩

def Simulates (P : Rules V) (X : List V) (p : Plan V) (q : Rat) (l : List (Plan V)) :=
  ∃ z ∈ l, Better P X p z q

omit [DecidableEq V] in
theorem Simulates.change (h : Simulates P X p A l0) (e : A ≤ B) :
    Simulates P X p B l0 := by
  obtain ⟨z,m,u⟩ := h
  exact ⟨z,m,u.loosen e⟩

omit [DecidableEq V] in
theorem Simulates.add (h : Simulates P X p A l0) (s : l0 ⊆ l1) :
    Simulates P X p A l1 := by
  obtain ⟨z,m,u⟩ := h
  exact ⟨z,s m,u⟩

theorem Simulates.store (h : Simulates P X p A l0) (valid : Sound P X l0)
    (bound : Limited P X M) (number : slots X p ≤ N) (small : p.1.length ≤ k) :
    Simulates P X p A (table P X k N M l0) := by
  obtain ⟨z,m,v⟩ := h
  have hit := key_fits v.legal bound (Nat.le_trans v.positions number)
    (by rw [v.rank];exact small)
  obtain ⟨y,m',eq,pay⟩ := shelf_dominates (fun v => -reward v.2) m hit
  exact ⟨y,m',v.keep (safe_table valid y m') eq (by grind)⟩

omit [DecidableEq V] in
theorem simulate_combine (old : Division c w u v e)
    (left : Simulates P (X.filter c) (u,restrictLabels c r) A l0)
    (right : Simulates P (X.filter (fun x => !c x)) (v,restrictLabels (fun x => !c x) r) B l1)
    (budget : u.length+v.length ≤ k) :
    Simulates P X (w,r) (A+B) (combine k l0 l1) := by
  obtain ⟨z,m,f⟩ := left
  obtain ⟨y,j,g⟩ := right
  obtain ⟨a,h,cost⟩ := Better.combine old f g
  have both : z.1.length+y.1.length ≤ k := by rw [f.rank,g.rank];exact budget
  have hit : (a,z.2++y.2) ∈ merge k z y :=
    List.mem_map.mpr ⟨_,h.arise both,rfl⟩
  exact ⟨_,List.mem_flatMap.mpr ⟨_,m,List.mem_flatMap.mpr ⟨_,j,hit⟩⟩,cost⟩

end OnlineRTSP.Route
