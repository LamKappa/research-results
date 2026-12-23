import StaticCore.FlowStep
namespace OnlineRTSP.Flow
open Network Join

variable {V E : Type} [DecidableEq E] [DecidableEq V]

def sweep (p : Instance V E) (l : List E) (w : E → Nat) (f : Current E) :
    Nat → Frontier V E → Frontier V E
  | 0,r => r
  | t+1,r =>
    match l.find? (available p w f r.seen) with
    | none => r
    | some i => sweep p l w f t (grow p r i)

def outstanding (vs : List V) (r : Frontier V E) :=
  (vs.filter fun i => !(r.seen i)).length

variable {p : Instance V E} {l : List E} {w : E → Nat} {f : Current E} {a b : V}
    {vs : List V} {r : Frontier V E} {k : Nat}

theorem decrease (all : ∀ v, v ∈ vs) (ok : capacity l w f) {i : E}
    (m : i ∈ l) (v : available p w f r.seen i=true) :
    outstanding vs (grow p r i) < outstanding vs r := by
  have e := (next_data ok m v).2.1
  unfold outstanding
  refine strict_progress _ _ ?_ (all (nextAt p r i)) ?_ ?_
  · intro i _ h
    simp only [grow] at h
    grind
  · simp [e]
  · simp [grow]

theorem closed_neighbors (all : ∀ v, v ∈ vs) (nd : l.Nodup) (ok : capacity l w f)
    (initial : Routes p l w f a r) {t : Nat} (enough : outstanding vs r ≤ t) :
    let u := sweep p l w f t r
    Routes p l w f a u ∧ ∀ e ∈ l, available p w f u.seen e≠true := by
  induction t generalizing r with
  | zero =>
    refine ⟨initial,?_⟩
    intro e m active
    have bad := decrease all ok m active
    rw [sweep] at bad;omega
  | succ n ih =>
    cases q : l.find? (available p w f r.seen) with
    | none =>
      rw [sweep,q]
      exact ⟨initial,List.find?_eq_none.mp q⟩
    | some i =>
      have m := List.mem_of_find?_eq_some q
      have e := List.find?_some q
      have d := decrease all ok m e
      rw [sweep,q]
      exact ih (grow_routes initial nd ok m e) (by omega)

inductive Action (V E : Type)
  | improve (flow : Current E)
  | finished (cut : Mask V)

/-- At most the number of vertices in the public pool extensions per
    search. Each augmentation is by one integer unit. -/
def augment (vs : List V) (p : Instance V E) (l : List E) (w : E → Nat)
    (a b : V) (f : Current E) : Action V E :=
  let endPoints := sweep p l w f vs.length (beginSearch f a)
  if endPoints.seen b then .improve (endPoints.path b) else .finished endPoints.seen

theorem augment_valid (all : ∀ v, v ∈ vs) (nd : l.Nodup)
    (ok : fits p l w a b f k) :
    match augment vs p l w a b f with
    | .improve h => fits p l w a b h (k+1)
    | .finished c => Maximum p l w a b f k c := by
  let r := sweep p l w f vs.length (beginSearch f a)
  have ⟨h,s⟩ := closed_neighbors all nd ok.1 (began a p ok.1)
    (t:=vs.length) (List.length_filter_le _ _)
  change Routes p l w f a r at h
  unfold augment
  by_cases e : r.seen b=true
  · rw [ite_eq_left e]
    refine ⟨h.bounded b e,?_⟩
    intro c
    change net p l (r.path b) c=_
    rw [h.added b e,ok.2,Rat.natCast_add];grind
  · rw [ite_eq_right e]
    have sep : separates a b r.seen := ⟨h.origin,Bool.eq_false_iff.mpr e⟩
    exact ⟨ok,sep,meets_capacity ok sep s⟩

structure FlowCut (V E : Type) where
  value : Nat
  flow : Current E
  cut : Mask V

def exhaust (vs : List V) (p : Instance V E) (l : List E) (w : E → Nat) (a b : V) :
    Nat → Current E → Nat → FlowCut V E
  | 0,f,k => ⟨k,f,point a⟩
  | n+1,f,k =>
    match augment vs p l w a b f with
    | .improve g => exhaust vs p l w a b n g (k+1)
    | .finished c => ⟨k,f,c⟩

def Solved (p : Instance V E) (l : List E) (w : E → Nat) (a b : V) (q : FlowCut V E) :=
  Maximum p l w a b q.flow q.value q.cut

theorem exhaust_correct (all : ∀ v, v ∈ vs) (nd : l.Nodup) {n : Nat}
    (ok : fits p l w a b f k) {s : Mask V} (cut : separates a b s)
    (limit : Cut.cost p l (cents w) s < (k:Rat)+n) :
    Solved p l w a b (exhaust vs p l w a b n f k) := by
  induction n generalizing f k with
  | zero => have z := underneath ok cut;grind
  | succ n ih =>
    have valid := augment_valid all nd ok
    rw [exhaust]
    cases h : augment vs p l w a b f with
    | improve g =>
      rw [h] at valid
      apply ih valid
      rw [Rat.natCast_add] at limit ⊢
      grind
    | finished c =>
      rw [h] at valid
      exact valid

end OnlineRTSP.Flow
