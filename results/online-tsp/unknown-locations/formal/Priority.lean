import RealService
namespace UnknownLocations.Observed
open Cost

/-- A semantic observer. Leave A t records whether the server was away
from the depot at some instant strictly before t. It is never an input. -/
structure Behavior where
  visits : List Job → List Visit
  finish : List Job → Rat
  leave : List Job → Rat → Prop

def Behavior.log (z : Behavior) (a : List Job) := view (z.visits a) (z.finish a)

structure Priority (z : Behavior) (β : Rat) : Prop where
  motion : ∀ a, Calendar a → Journey (z.finish a) depot 0 (z.visits a)
  served : ∀ a, Calendar a → ((z.visits a).map Visit.job).Perm a
  cost : ∀ a, Calendar a → Two a → z.finish a ≤ β*OPT a
  history_ok : ∀ a b t, Calendar (a++b) → (∀ y ∈ b, t < y.time) →
    history t (z.visits (a++b)) = history t (z.visits a)
  away : ∀ a t, Calendar a → (∀ y ∈ a, 0 < dist depot y) →
    Seen (z.log a) t → z.leave a t
  same : ∀ a b t, Calendar (a++b) → (∀ x ∈ b, t ≤ x.time) →
    (z.leave a t ↔ z.leave (a++b) t)
  old : ∀ a b t, Calendar (a++b) → Simultaneous a → 0 < t →
    (∀ x ∈ b, x.time=t) → z.leave (a++b) t → Before (z.log (a++b)) a b

variable {z : Behavior} {β ρ : Rat} {f : Solver} {A B : List Job} {u : Rat}

theorem forget (h : Priority z β) : Necessary z.log β := by
  have agree (a b t) (m : Calendar (a++b)) (later : ∀ x ∈ b, t ≤ x.time) :
      ∀ u, u < t → history u (z.visits (a++b)) = history u (z.visits a) :=
    fun u hu => h.history_ok a b u m (fun j hj => by have := later j hj; grind)
  refine ⟨fun a m => observed (h.motion a m) (h.served a m) m,h.cost,?_,?_⟩
  · intro a b t m later seen
    exact first_of_prefix m (h.served _ m).subset (h.motion _ m) (agree a b t m later) seen
  · intro a b t m zero pos remote late seen
    have lower : ∀ x ∈ b, t ≤ x.time := fun j hj => by rw [late _ hj];exact Rat.le_refl
    have old := calendar_prefix m
    have eq := first_of_prefix old (h.served _ old).subset (h.motion _ old)
      (fun u hu => (agree a b t m lower u hu).symm) seen
    have ne : (z.log a).order ≠ [] := by
      intro blank
      have e : z.visits a = [] := List.map_eq_nil_iff.mp blank
      have c := (h.history_ok a b (z.log (a++b)).first m
        (fun j hj => by rw [late _ hj];exact seen.2))
      rw [e] at c
      have h1 := seen.1
      have q : z.visits (a++b) ≠ [] := fun e => h1 (by simp [Behavior.log,view,e])
      unfold Behavior.log view at c
      cases k : z.visits (a++b) with
      | nil => contradiction
      | cons x xs => simp [k,history,beginTime] at c
    have departed := h.away a t old remote ⟨ne,by rw [show (z.log a).first = _ from eq];exact seen.2⟩
    exact h.old a b t m zero pos late ((h.same a b t m lower).mp departed)

def departed (fs : List Trip) (t : Rat) :=
  ∃ w ∈ fs, w.start < t ∧ ∃ j ∈ w.order, 0 < dist depot j

def batches (ρ : Rat) (f : Solver) : Behavior where
  visits a := records (strategy ρ f a).log
  finish a := (strategy ρ f a).home
  leave a t := departed (strategy ρ f a).log t

theorem strict_depart {fs gs : List Trip} (v : ∀ u, u < t → visible u fs = visible u gs) :
    departed fs t ↔ departed gs t := by
  have imp (xs ys : List Trip) (w : ∀ u, u < t → visible u xs=visible u ys)
      (h : departed xs t) : departed ys t := by
    obtain ⟨j,m,b,rest⟩ := h
    have a : j ∈ visible j.start xs := List.mem_filter.mpr ⟨m,by simp⟩
    rw [w _ b] at a
    exact ⟨j,(List.mem_filter.mp a).1,b,rest⟩
  exact ⟨imp _ _ v,imp _ _ (fun u h => (v u h).symm)⟩

theorem seen_depart {fs : List Trip} (m : Calendar A) (cov : ((records fs).map Visit.job).Perm A)
    (remote : ∀ y ∈ A, 0 < dist depot y) (early : Seen (view (records fs) C) t) :
    departed fs t := by
  obtain ⟨v,vs,e⟩ := List.exists_cons_of_ne_nil
    (show records fs ≠ [] from fun h => early.1 (by simp [view,h]))
  have before : v.stamp < t := by
    have := early.2;simpa only [view,e,beginTime] using this
  obtain ⟨w,hw,mem⟩ := List.mem_flatMap.mp (show v ∈ records fs by rw [e];simp)
  rw [record_all] at cov
  have sub : w.order ⊆ A := fun j hj => cov.subset (List.mem_flatMap.mpr ⟨w,hw,hj⟩)
  have start := drive_after (x:=depot) (t:=w.start) m.valid sub (.head _) v mem
  have inj : v.job ∈ w.order := by
    have : v.job ∈ w.records.map Visit.job := List.mem_map.mpr ⟨v,mem,rfl⟩
    simpa only [Trip.records,record_order] using this
  exact ⟨w,hw,by grind,v.job,inj,remote v.job (sub inj)⟩

theorem survives {p : Rat} {P : Planner} {q : State} (l : List Job) :
    ∃ tail, (settle p P (l.foldl (step p P) q)).log = q.log ++ tail := by
  induction l generalizing q with
  | nil =>
    change ∃ _, (settle p P q).log = _
    by_cases e : q.pending = []
    · exact ⟨[],by simp [settle,e]⟩
    · exact ⟨[next p P q],by simp [settle,e,book]⟩
  | cons x l ih =>
    obtain ⟨tail,e⟩ := ih (q:=step p P q x)
    rw [List.foldl_cons,e]
    unfold step
    split
    · exact ⟨next p P q::tail, by simp [add,book]⟩
    · exact ⟨tail,rfl⟩

theorem old_kept (p : 1 ≤ ρ) (ok : Plain ρ f)
    (m : Calendar (A++B)) (zero : Simultaneous A)
    (h : ∀ j ∈ B, j.time=t)
    (moved : (batches ρ f).leave (A++B) t) :
    Before ((batches ρ f).log (A++B)) A B := by
  let P := guarded (liftSites f)
  have prev := calendar_prefix m
  have stat := guard_spec prev p (lift_circle prev p ok)
  have departure : departed (run ρ P A).log t :=
    (strict_depart (fs:=(run ρ P (A++B)).log) (gs:=(run ρ P A).log)
      (fun u lt => causal A B (fun x hx => by rw [h _ hx];exact lt))).mp moved
  have atzero : A.foldl (step ρ P) init = waiting A := read_zero ρ P zero []
  unfold run at departure
  rw [atzero] at departure
  have ne : A ≠ [] := by
    intro e;subst A;simp [departed,settle,waiting] at departure
  have pm : (P A).Perm A := stat.perm _ (fun _ e => e) prev.rows.ids.2
  have fire : alarm ρ P (waiting A) < t := by
    obtain ⟨w,hw,lt,_⟩ := departure
    have eq : w = next ρ P (waiting A) := by simpa [settle,waiting,book,ne] using hw
    subst w;exact lt
  have cov := (closed m p (guard_spec m p (lift_circle m p ok))).2.1
  rw [record_all] at cov
  change Before (view (records (run ρ P (A++B)).log) _) A B
  unfold Before view
  simp only [record_all]
  have tail : ∃ rest, (run ρ P (A++B)).log = next ρ P (waiting A)::rest := by
    rw [run,List.foldl_append,atzero]
    cases B with
    | nil => exact ⟨[],by simp [settle,waiting,ne,book]⟩
    | cons x xs =>
      have b : (waiting A).pending ≠ [] ∧ alarm ρ P (waiting A) < x.time :=
        ⟨ne, by rw [h x (.head _)];exact fire⟩
      rw [List.foldl_cons,step,ite_eq_left b]
      obtain ⟨l,e⟩ := survives (p:=ρ) (P:=P) (q:=add (book ρ P (waiting A)) x) xs
      exact ⟨l,e⟩
  obtain ⟨rest,e⟩ := tail
  change ((run ρ P (A++B)).log.flatMap Trip.order).Perm (A++B) at cov
  rw [e,List.flatMap_cons] at cov ⊢
  exact ⟨P A,rest.flatMap Trip.order,pm,
    (List.perm_append_left_iff A).mp ((pm.symm.append_right _).trans cov),rfl⟩

theorem batch_priority (p : 1 ≤ ρ) (ok : Plain ρ f) : Priority (batches ρ f) (1+ρ) := by
  have ready (a) (m : Calendar a) := from_static p ok m
  refine ⟨fun a m => execute (ready a m).1 m (ready a m).2.1.subset,
    fun a m => (ready a m).2.1, fun a m _ => (ready a m).2.2.2,?_,?_,?_,?_⟩
  · intro a b t m late
    exact from_static_causal p ok (calendar_prefix m) m late
  · intro a t m away early
    exact seen_depart m (ready a m).2.1 away early
  · intro a b t _ late
    exact strict_depart (fun u h => (causal a b (t:=u)
      (fun x hx => by have := late _ hx;grind)).symm)
  · intro a b t m z _ late moved
    exact old_kept p ok m z late moved

open OnlineRTSP.Bit (Ready)
theorem logTime {I : Type} {n : I → Nat} {s : I → OnlineRTSP.Stack.Expr}
    {u : I → State} (q : Ready n s u) :
    Ready n s (fun i => (records (u i).log).map Visit.job) := by
  simp only [record_all]
  have hist : Ready n s (fun i => (u i).log) := (dataReady q).fst
  apply hist.flatMap
  intro z j _
  have val : Ready _ z (fun b => tripData b.a) := j
  exact val.snd

theorem batch_replay (p : 1 ≤ ρ) (ok : Plain ρ f) (pt : Standalone f) :
    Replay (batches ρ f).log := by
  apply record_replay
  have data : OnlineRTSP.Bit.Ready (fun i : Index => OnlineRTSP.Bit.width i.val)
      (fun i => OnlineRTSP.Bit.encode i.val) Subtype.val :=
    OnlineRTSP.Bit.Ready.id (OnlineRTSP.Stack.Bounded.base _)
  have q := run_time p ok (generic (wrap ok pt)) data (fun i => i.property)
  exact logTime q

#print axioms batch_priority
#print axioms batch_replay
end UnknownLocations.Observed
