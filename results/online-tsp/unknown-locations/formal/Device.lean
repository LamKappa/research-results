import Protocol

namespace UnknownLocations.Cost
open OnlineRTSP.Stack OnlineRTSP.Bit
open OnlineRTSP (Machine Poly)

variable {ρ : Rat} {f : Solver} {A B : List Job} {x : Job}
    {I : Type} {n : I → Nat} {s : I → Expr} {u : I → List Job}

def memory (ρ : Rat) (f : Solver) (a : List Job) :=
  a.foldl (step ρ (guarded (liftSites f))) init

def retainOld (ρ : Rat) (f : Solver) (a : List Job) (x : Job) :=
  let q := memory ρ f a
  (!q.pending.isEmpty) && decide (alarm ρ (guarded (liftSites f)) q < x.time)

def packet (ρ : Rat) (f : Solver) (a : List Job) (x : Job) :=
  let z := a++[x]
  (z,retainOld ρ f a x,post (next ρ (guarded (liftSites f)) (memory ρ f z)))

theorem memory_time (p : 1 ≤ ρ) (ok : Plain ρ f) (eff : Efficient f)
    (h : Ready n s u) (m : ∀ i, Calendar (u i)) :
    Ready n s (fun i => memory ρ f (u i)) ∧
    (∀ i, SiteMetric (splitSites (memory ρ f (u i)).pending).1) := by
  let P := guarded (liftSites f)
  have spec (i) : Static ρ P (u i) := guard_spec (m i) p (lift_circle (m i) p ok)
  have prev (j : AtStep u) : j.prev.Sublist (u j.i) := by
    rw [j.eq];exact List.sublist_append_left ..
  have small : SmallSteps n u (fun _ => init) (fun _ => step ρ P) := by
    apply ((state_bound ρ h).reindex AtStep.i).le
    intro j; exact state_size (budget (m _) (spec _) (prev j)) (prev j)
  have start := h.foldWith (h.const init) small
    (fun a b _ => step_time ρ eff b a (fun j =>
      split_metric (m _) (((budget (m _) (spec _) (prev j)).pending.trans (prev j)).subset)))
  exact ⟨start,fun i => split_metric (m i) (budget (m i) (spec i) (.refl _)).pending.subset⟩

theorem packet_machine (p : 1 ≤ ρ) (ok : Plain ρ f) (pt : StaticProgram f) :
    ∃ (vm : Machine) (q : Poly),
      ∀ (a : List Job) (x : Job), Calendar (a ++ [x]) →
      ∃ k, vm.Sends (bytes (a,x)) k (bytes (packet ρ f a x)) ∧
        k ≤ q.atN (width (a,x)) := by
  have inp : Ready (fun i : Input => width i.val) (fun i => encode i.val) Subtype.val :=
    Ready.id (Bounded.base _)
  have rows := inp.fst.append (inp.snd.cons (inp.nil Job))
  have eff : Efficient f := generic pt
  obtain ⟨prev,hprev⟩ := memory_time p ok eff inp.fst (fun i => calendar_prefix i.property)
  have cmp := (prep_time ρ eff prev hprev).1.ratLt (job inp.snd).snd.fst
  have keep := (dataReady prev).snd.snd.snd.snd.isEmpty.not.and cmp
  obtain ⟨now,hnow⟩ := memory_time p ok eff rows (fun i => i.property)
  have clock := (prep_time ρ eff now hnow).1
  have path := plan_time eff (dataReady now).snd.snd.snd.snd hnow
  have once : Ready (fun i : Input => width i.val) (fun i => encode i.val)
      (fun i => next ρ (guarded (liftSites f)) (memory ρ f (i.val.1++[i.val.2]))) :=
    clock.pair path
  have out := rows.pair (keep.pair (once.pair
    ((drive_time clock path).pair (clock.ratAdd (walk_time (inp.const depot) path)))))
  obtain ⟨vm,q,go⟩ := output out
  exact ⟨vm,q,fun a x c => go ⟨(a,x),c⟩⟩

-- The physical interface has a retained history of already started trips and
-- at most one timed prescription. Advancing to a notification at t commits
-- exactly the previous prescription with start strictly before t.
structure Queue where
  underway : List Panel
  waiting : Option Panel
deriving Repr
def emptyQ : Queue := ⟨[],none⟩
def roll (q : Queue) (keep : Bool) (p : Panel) : Queue :=
  ⟨if keep then q.underway ++ q.waiting.toList else q.underway, some p⟩
def fires (q : Queue) (t : Rat) : Bool :=
  match q.waiting with
  | none => false
  | some p => decide (p.1.start < t)
def quiet (q : Queue) := q.underway ++ q.waiting.toList

def stateQ (ρ : Rat) (f : Solver) (a : List Job) : Queue :=
  let z := memory ρ f a
  ⟨script z.log,if z.pending = [] then none else some (post (next ρ (guarded (liftSites f)) z))⟩

theorem correct_fire (ρ : Rat) (f : Solver) (a : List Job) (x : Job) :
    retainOld ρ f a x = fires (stateQ ρ f a) x.time := by
  unfold retainOld fires stateQ
  by_cases e : (memory ρ f a).pending = []
  · simp [e]
  · simp [e,post,next]

theorem new_alarm (ρ : Rat) (f : Solver) (a : List Job) (x : Job) :
    x.time ≤ (packet ρ f a x).2.2.1.start := by
  have localBound (s : State) (P : Planner) : x.time ≤ alarm ρ P (step ρ P s x) := by
    unfold step; split <;> simp only [add,alarm] <;> grind
  simp only [packet,next,memory,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact localBound _ _

theorem replace (ρ : Rat) (f : Solver) (a : List Job) (x : Job) :
    roll (stateQ ρ f a) (retainOld ρ f a x) (packet ρ f a x).2.2 =
      stateQ ρ f (a++[x]) := by
  simp only [packet,stateQ,roll,retainOld,memory,List.foldl_append,List.foldl_cons,List.foldl_nil]
  let q := a.foldl (step ρ (guarded (liftSites f))) init
  by_cases e : q.pending = []
  · simp [step,e,add,q] 
  · by_cases h : alarm ρ (guarded (liftSites f)) q < x.time
    · unfold q at h e; simp [step,h,e,add,book,script] 
    · unfold q at h e; simp [step,h,e,add]

theorem silent (ρ : Rat) (f : Solver) (a : List Job) :
    quiet (stateQ ρ f a) = script (policy ρ f a).quiet.log := by
  unfold policy
  rw [cached]
  simp only [quiet,stateQ,memory,run,settle]
  let q := a.foldl (step ρ (guarded (liftSites f))) init
  by_cases e : q.pending = [] <;> unfold q at e <;> simp [e,script,book]
end UnknownLocations.Cost
