import StaticCore.Balance
namespace OnlineRTSP.Flow
open Join Network

structure Frontier (V E : Type) where
  seen : Mask V
  path : V → Current E

variable {E V : Type} (p : Instance V E) (l : List E) (w : E → Nat)
    (f : Current E) (a : V)

/-- Every marked vertex holds a fully charged one-unit flow from the
    source to that vertex. Only edges internal to the seen set differ
    from the original flow. -/
structure Routes (r : Frontier V E) : Prop where
  origin : r.seen a=true
  bounded : ∀ v, r.seen v=true → capacity l w (r.path v)
  added : ∀ v, r.seen v=true → ∀ c, net p l (r.path v) c=net p l f c+drop c a v
  fresh : ∀ v, r.seen v=true → ∀ i ∈ l,
    (r.seen (p.ends i).1=false ∨ r.seen (p.ends i).2=false) → r.path v i=f i

def beginSearch [DecidableEq V] : Frontier V E := ⟨point a,fun _ => f⟩

def startOf (r : Frontier V E) (i : E) :=
  if r.seen (p.ends i).1 then (p.ends i).1 else (p.ends i).2
def nextAt (r : Frontier V E) (i : E) :=
  if r.seen (p.ends i).1 then (p.ends i).2 else (p.ends i).1
def bump (r : Frontier V E) (i : E) : Int := if r.seen (p.ends i).1 then 1 else -1

def change [DecidableEq E] (f : Current E) (i : E) (d : Int) : Current E :=
  fun j => if j=i then f i+d else f j

def grow [DecidableEq V] [DecidableEq E] (r : Frontier V E) (i : E) : Frontier V E :=
  ⟨fun x => r.seen x || decide (x=nextAt p r i),
   fun x => if x=nextAt p r i then change (r.path (startOf p r i)) i (bump p r i) else r.path x⟩

variable {p l w f a} {r : Frontier V E} {i : E}

theorem next_data (valid : capacity l w f) (m : i ∈ l)
    (openEdge : available p w f r.seen i=true) :
    r.seen (startOf p r i)=true ∧ r.seen (nextAt p r i)=false ∧
    (r.seen (p.ends i).1=false ∨ r.seen (p.ends i).2=false) ∧
    -(w i:Int) ≤ f i + bump p r i ∧ f i + bump p r i ≤ w i ∧
    ∀ c : Mask V, (bump p r i:Rat)*drop c (p.ends i).1 (p.ends i).2 =
      drop c (startOf p r i) (nextAt p r i) := by
  obtain ⟨u,v⟩ := valid i m
  rcases (possible ..).mp openEdge with ⟨x,y,z⟩|⟨x,y,z⟩
  · simp only [startOf,nextAt,bump,x,y,ite_true]
    refine ⟨trivial,trivial,.inr trivial,by omega,by omega,?_⟩
    intro c;grind
  · simp only [startOf,nextAt,bump,x,y,Bool.false_eq_true,ite_false]
    refine ⟨trivial,trivial,.inl trivial,by omega,by omega,?_⟩
    intro c;unfold drop;grind

theorem change_charge [DecidableEq E] (nd : l.Nodup) (m : i ∈ l)
    (c : Mask V) (u : Current E) (p : Instance V E) (d : Int) :
    net p l (change u i d) c = net p l u c + (d:Rat)*drop c (p.ends i).1 (p.ends i).2 := by
  have rest : net p (l.erase i) (change u i d) c = net p (l.erase i) u c := by
    apply sumOn_congr;intro j k
    simp only [change,gone nd m j k,ite_false]
  unfold net at *
  rw [pop_sum m,pop_sum m (fun j => (u j:Rat)*drop c (p.ends j).1 (p.ends j).2),rest]
  simp only [change,ite_true,Rat.intCast_add];grind

theorem began [DecidableEq V] (a : V) (p : Instance V E) (valid : capacity l w f) :
    Routes p l w f a (beginSearch f a) := by
  refine ⟨by simp [beginSearch,point],fun _ _ => valid,?_,fun _ _ _ _ _ => rfl⟩
  intro v x c
  have eq : v=a := of_decide_eq_true x
  subst v;unfold drop
  change net p l f c=_
  grind

variable [DecidableEq E] [DecidableEq V]

theorem grow_routes (old : Routes p l w f a r) (nd : l.Nodup) (valid : capacity l w f)
    (m : i ∈ l) (openEdge : available p w f r.seen i=true) :
    Routes p l w f a (grow p r i) := by
  have ⟨u,y,fresh,low,high,cost⟩ := next_data valid m openEdge
  have previous := old.fresh _ u i m fresh
  have edgeIn : (grow p r i).seen (p.ends i).1=true ∧ (grow p r i).seen (p.ends i).2=true := by
    rcases (possible ..).mp openEdge with ⟨x,z,_⟩|⟨x,z,_⟩ <;> simp [grow,nextAt,x,z]
  refine ⟨by simp [grow,old.origin],?_,?_,?_⟩
  · intro v t
    simp only [grow,Bool.or_eq_true,decide_eq_true_eq] at t
    by_cases hit : v=nextAt p r i
    · intro j mem
      simp only [grow,hit,ite_true,change]
      split
      · rw [previous];subst j;exact ⟨low,high⟩
      · exact old.bounded _ u j mem
    · simp only [grow,hit,ite_false]
      exact old.bounded v (t.resolve_right hit)
  · intro v t c
    simp only [grow,Bool.or_eq_true,decide_eq_true_eq] at t
    by_cases hit : v=nextAt p r i
    · simp only [grow,hit,ite_true]
      rw [change_charge nd m,old.added _ u,cost]
      unfold drop;grind
    · simp only [grow,hit,ite_false];exact old.added v (t.resolve_right hit) _
  · intro v t j mem new
    have ne : j≠i := by intro eq;subst j;grind
    have prev : r.seen (p.ends j).1=false ∨ r.seen (p.ends j).2=false := by
      simp only [grow] at new
      grind
    simp only [grow,Bool.or_eq_true,decide_eq_true_eq] at t
    simp only [grow]
    split
    · rw [change,ite_eq_right ne]
      exact old.fresh _ u j mem prev
    · exact old.fresh _ (t.resolve_right (by assumption)) j mem prev

end OnlineRTSP.Flow
