import Width
namespace UnknownLocations
/- Cache the planned trip at the instant a packet is read. The next input can
   replace that plan until and including its start time. No EOF event is used.
   In quiet periods the cached trip runs at its alarm even without another packet. -/
structure Engine where
  committed : State
  proposed : Option Trip
  sizes : List Nat

def Engine.zero : Engine := ⟨init,none,[]⟩

def Engine.emit (e : Engine) (f : Trip) :=
  State.mk (e.committed.log ++ [f]) f.start f.finish f.start []

def Engine.advance (e : Engine) (t : Rat) :=
  match e.proposed with
  | none => e.committed
  | some f => if f.start < t then e.emit f else e.committed

def Engine.receive (ρ : Rat) (P : Planner) (e : Engine) (x : Job) :=
  let s := add (e.advance x.time) x
  let path := P s.pending
  let price := walk depot path
  let f := Trip.mk (max s.last (max s.home (price/ρ))) path
  Engine.mk s (some f) (s.pending.length :: e.sizes)

def engine (ρ : Rat) (P : Planner) (A : List Job) :=
  A.foldl (Engine.receive ρ P) Engine.zero

def Engine.asOf (e : Engine) (t : Rat) :=
  match e.proposed with
  | none => e.committed.log
  | some f => if f.start ≤ t then e.committed.log ++ [f] else e.committed.log

def Engine.quiet (e : Engine) :=
  match e.proposed with
  | none => e.committed
  | some f => e.emit f

variable {ρ : Rat} {P : Planner} {A B : List Job} {e : Engine}

def Synced (ρ : Rat) (P : Planner) (e : Engine) :=
  e.proposed = if e.committed.pending = [] then none else some (next ρ P e.committed)

theorem zero_ok (ρ : Rat) (P : Planner) : Synced ρ P Engine.zero := by
  simp [Synced,Engine.zero,init]

theorem sync_input (ρ : Rat) (P : Planner) (e : Engine) (x : Job) :
    Synced ρ P (e.receive ρ P x) := by
  simp [Synced,Engine.receive,add,next,alarm]

theorem same_step (h : Synced ρ P e) (x : Job) :
    (e.receive ρ P x).committed = step ρ P e.committed x := by
  change add (e.advance x.time) x = _
  unfold Engine.advance step
  rw [h]
  by_cases n : e.committed.pending = []
  · simp [n]
  · by_cases b : alarm ρ P e.committed < x.time <;> simp [n, next, b, book, Engine.emit]

theorem same_fold (h : Synced ρ P e) (xs : List Job) :
    let endState := xs.foldl (Engine.receive ρ P) e
    Synced ρ P endState ∧ endState.committed = xs.foldl (step ρ P) e.committed := by
  induction xs generalizing e with
  | nil => exact ⟨h,rfl⟩
  | cons j js ih =>
    obtain ⟨s,eq⟩ := ih (sync_input ρ P e j)
    rw [same_step h] at eq
    exact ⟨s,eq⟩

theorem cached (ρ : Rat) (P : Planner) (A : List Job) :
    (engine ρ P A).quiet = run ρ P A := by
  obtain ⟨h,z⟩ := same_fold (zero_ok ρ P) A
  change Synced ρ P (engine ρ P A) at h
  change (engine ρ P A).committed = A.foldl (step ρ P) init at z
  unfold Engine.quiet run
  rw [h,← z]
  split <;> simp_all [settle,book,Engine.emit]

theorem observe_cache (ρ : Rat) (P : Planner) (A : List Job) (t : Rat) :
    visible t ((engine ρ P A).asOf t) = visible t (run ρ P A).log := by
  rw [← cached]
  generalize engine ρ P A = machine
  unfold Engine.asOf Engine.quiet
  cases machine.proposed with
  | none => rfl
  | some f =>
    by_cases h : f.start ≤ t <;> simp [h,Engine.emit,visible]

theorem prefix_only (ρ : Rat) (P : Planner) (A B : List Job) (t : Rat)
    (futureRows : ∀ x ∈ B, t < x.time) :
    visible t ((engine ρ P A).asOf t) = visible t (run ρ P (A ++ B)).log :=
  (observe_cache ρ P A t).trans (causal A B futureRows).symm

theorem call_count (ρ : Rat) (P : Planner) (e : Engine) (xs : List Job) :
    (xs.foldl (Engine.receive ρ P) e).sizes.length = e.sizes.length + xs.length := by
  induction xs generalizing e with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons,ih]
    simp only [Engine.receive,List.length_cons]
    omega

theorem input_size (h : Synced ρ P e) (xs : List Job)
    (sl : (e.committed.pending ++ xs).Sublist A) (b : ∀ n ∈ e.sizes, n ≤ A.length) :
    ∀ n ∈ (xs.foldl (Engine.receive ρ P) e).sizes, n ≤ A.length := by
  induction xs generalizing e with
  | nil => exact b
  | cons x l ih =>
    have hl : ((e.receive ρ P x).committed.pending ++ l).Sublist A := by
      rw [same_step h]
      unfold step
      split
      · simpa [add,book] using ((List.sublist_append_right _ _).trans sl)
      · simpa [add] using sl
    apply ih (sync_input _ _ _ _) hl
    intro n hn
    change n ∈ (e.receive ρ P x).committed.pending.length :: e.sizes at hn
    rcases List.mem_cons.mp hn with q|q
    · rw [q]; exact ((List.sublist_append_left _ _).trans hl).length_le
    · exact b n q

theorem batch_calls (ρ : Rat) (P : Planner) (A : List Job) :
    (engine ρ P A).sizes.length = A.length ∧
    ∀ n ∈ (engine ρ P A).sizes, n ≤ A.length := by
  refine ⟨?_,input_size (zero_ok ρ P) A (by simp [Engine.zero,init]) (by simp [Engine.zero])⟩
  simpa [Engine.zero,engine] using call_count ρ P Engine.zero A

def policy (ρ : Rat) (f : Solver) := engine ρ (guarded (liftSites f))

theorem online_transfer (p : 1 ≤ ρ) (ok : Plain ρ f) (M : Calendar A) :
    let s := policy ρ f A
    Executed s.quiet.log s.quiet.home ∧
    ((records s.quiet.log).map Visit.job).Perm A ∧
    s.quiet.log.length ≤ A.length ∧ s.quiet.home ≤ (1+ρ)*OPT A ∧
    s.sizes.length = A.length ∧ (∀ n ∈ s.sizes, n ≤ A.length) ∧
    (∀ v ∈ records s.quiet.log, Grid (denom A ρ) (3*dataBits A ρ+1) v.stamp) := by
  obtain ⟨a,b,c,d⟩ := from_static p ok M
  simp only [policy,cached]
  exact ⟨a,b,c,d,(batch_calls ..).1,(batch_calls ..).2,(static_width p ok M).2.2.2⟩

#print axioms cached
#print axioms prefix_only
#print axioms batch_calls
#print axioms online_transfer
end UnknownLocations
