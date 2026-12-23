import Packets

namespace UnknownLocations.Checkpoint

-- A command gives the start time, starting point, timed service list and
-- final point/time. A prefix stops at its last service, an empty one at home.
abbrev Cmd := Rat × Job × List Visit × Job × Rat
def headCmd (a : Rat) (xs : List Job) : Cmd :=
  (a,depot,drive depot a xs,tip xs,a+spent xs)
def returnCmd (v : Job) (p : Rat) (xs : List Job) : Cmd :=
  (p,v,drive v p xs,depot,p+walk v xs)

def services (l : List Cmd) := l.flatMap (fun cmd => cmd.2.2.1)
def labels (l : List Cmd) := (services l).map Visit.job
def active (t : Rat) (l : List Cmd) := l.filter (fun c => decide (c.1 ≤ t))
def seen (t : Rat) (l : List Cmd) := (services l).filter (fun v => decide (v.stamp ≤ t))

inductive Runs (l : List Job) : List Cmd → Job → Rat → Prop where
  | idle : Runs l [] depot 0
  | initial {a : Rat} {xs} : 0 ≤ a → xs ⊆ l → (∀ j ∈ xs, j.time ≤ a) →
      Runs l [headCmd a xs] (tip xs) (a+spent xs)
  | close {q v t p xs} : Runs l q v t → t ≤ p → v ∈ depot::l →
      xs ⊆ l → (∀ j ∈ xs, j.time ≤ p) →
      Runs l (q++[returnCmd v p xs]) depot (p+walk v xs)

-- Exact open path semantics, with no implicit return at the checkpoint.
inductive Stops (v : Job) (b : Rat) : Job → Rat → List Visit → Prop where
  | stop : Stops v b v b []
  | service {x a u us} : a + dist x u.job = u.stamp → u.job.time ≤ u.stamp →
      Stops v b u.job u.stamp us → Stops v b x a (u :: us)

theorem Stops.snoc {v b x a l} (h : Stops v b x a l) (j : Job) (ready : j.time ≤ b+dist v j) :
    Stops j (b+dist v j) x a (l++[⟨j,b+dist v j⟩]) := by
  induction h with
  | stop => exact .service rfl ready .stop
  | service e d _ ih => exact .service e d ih

theorem drive_append (xs ys : List Job) (a : Rat) :
    drive depot a (xs++ys) = drive depot a xs ++ drive (tip xs) (a+spent xs) ys := by
  induction xs using fromTail generalizing ys with
  | nil =>
    have e : spent [] = 0 := by simp [spent,tip,walk];grind
    rw [e,Rat.add_zero];rfl
  | append_singleton l x ih =>
    rw [List.append_assoc,ih,ih,snoc,show tip (l++[x])=x by simp [tip],←Rat.add_assoc]
    simp only [drive,List.append_assoc,List.nil_append,List.cons_append]

theorem arrival {l xs : List Job} (m : Calendar l) (sub : xs ⊆ l)
    {a} (ok : ∀ j ∈ xs, j.time ≤ a) :
    Stops (tip xs) (a+spent xs) depot a (drive depot a xs) := by
  induction xs using fromTail with
  | nil =>
    have e : spent [] = 0 := by simp [spent,tip,walk];grind
    rw [e,Rat.add_zero];exact .stop
  | append_singleton xs j ih =>
    have s := (List.subset_append_left _ _).trans sub
    have prior := ih s (fun _ h => ok _ (List.mem_append_left _ h))
    have u := List.cons_subset_cons depot s (tip_mem xs)
    have start := back m s
    have := m.valid _ u depot (.head _)
    have := m.valid _ u j (.tail _ (sub (by simp)))
    have := ok j (by simp)
    rw [drive_append,snoc,show tip (xs++[j])=j by simp [tip],←Rat.add_assoc]
    exact prior.snoc j (by grind)

def Genuine (c : Cmd) :=
  Stops c.2.2.2.1 c.2.2.2.2 c.2.1 c.1 c.2.2.1 ∨
    (c.2.2.2.1 = depot ∧ Actual c.2.2.2.2 c.2.1 c.1 c.2.2.1)

theorem Runs.actual {l q v b} (m : Calendar l) (r : Runs l q v b) :
    ∀ c ∈ q, Genuine c := by
  induction r with
  | idle => simp
  | initial _ s h =>
    intro c hc;rw [List.mem_singleton.mp hc]
    exact .inl (arrival m s h)
  | close _ _ u s h ih =>
    intro c hc
    rcases List.mem_append.mp hc with e|e
    · exact ih _ e
    rw [List.mem_singleton.mp e]
    exact .inr ⟨rfl,drive_actual m.valid s u h⟩

theorem Runs.trim {l q v b} (m : Calendar l) (r : Runs l q v b) (t : Rat) :
    seen t q = seen t (active t q) := by
  have aux (q : List Cmd) (cmd : Cmd) (eq : seen t q = seen t (active t q))
      (start : ∀ z ∈ cmd.2.2.1, cmd.1 ≤ z.stamp) :
      seen t (q++[cmd]) = seen t (active t (q++[cmd])) := by
    simp only [seen,services,active,List.flatMap_append,List.filter_append,List.filter_cons,
      List.filter_nil,decide_eq_true_eq,List.flatMap_cons,List.flatMap_nil,List.append_nil] at *
    split
    · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,eq]
    · have empty : cmd.2.2.1.filter (fun z => decide (z.stamp ≤ t)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz;have := start z hz;simp;grind
      simp only [empty,List.flatMap_nil,List.filter_nil,List.append_nil,eq]
  induction r with
  | idle => rfl
  | initial _ s _ => exact aux [] _ rfl (drive_after m.valid s (.head _))
  | close _ _ u s _ ih => exact aux _ _ ih (drive_after m.valid s u)

namespace First
variable (f : First)
def firstCmd := headCmd (date f.A) f.front
def normal := [f.firstCmd,returnCmd f.v f.pause f.rest]

theorem first_ok {l : List Job} (s : f.A ⊆ l) :
    Runs l [f.firstCmd] f.v (date f.A + spent f.front) :=
  .initial f.positive (f.begin_sub.trans s)
    (fun j hj => by rw [f.one.same _ (f.begin_sub hj)];exact Rat.le_refl)

theorem usual {l : List Job} (s : f.A ⊆ l) : Runs l f.normal depot f.home :=
  .close (f.first_ok s) f.bounds.2.2.1 (List.cons_subset_cons depot s f.vertex)
    (f.end_sub.trans s) (fun j hj => by rw [f.one.same _ (f.end_sub hj)];exact f.bounds.2.1)

theorem served : (labels f.normal).Perm f.A := by
  simp only [labels,normal,services,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    firstCmd,headCmd,returnCmd,List.map_append,record_order]
  exact f.order

theorem silent : 4*f.home ≤ 9*OPT f.A := by
  have := (f.price f.cal (List.Subset.refl _)).2
  have := f.bounds.2.2.2
  have := f.positive
  grind

theorem empty (u : Rat) (before : u < date f.A) : active u f.normal = [] := by
  have := f.bounds.2.1
  simp [normal,firstCmd,headCmd,returnCmd,active];grind
end First

namespace Second
variable (g : Second)
def launch := max (date g.B) g.home
def fresh := [g.firstCmd,returnCmd g.v g.pause g.reroute]
def added := g.normal ++ [returnCmd depot g.launch (fallback g.B)]
def agenda := if date g.B ≤ g.pause then g.fresh else g.added
def finish := if date g.B ≤ g.pause then g.pause + walk g.v g.reroute
              else g.launch + walk depot (fallback g.B)

theorem executes : Runs (g.A++g.B) g.agenda depot g.finish ∧
    (labels g.agenda).Perm (g.A++g.B) := by
  unfold agenda finish
  split
  · next early =>
    have s := g.changed.1.subset.trans g.needed
    refine ⟨.close (g.first_ok (List.subset_append_left ..)) g.bounds.2.2.1 g.vertex s ?_,?_⟩
    · intro j hj
      rcases List.mem_append.mp (s hj) with c|c
      · rw [g.one.same _ c]; exact g.bounds.2.1
      · rw [g.two.same _ c]; exact early
    · simp only [labels,fresh,services,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        First.firstCmd,headCmd,returnCmd,List.map_append,record_order]
      exact (g.changed.1.append_left _).trans g.order
  · refine ⟨.close (g.usual (List.subset_append_left ..)) (by unfold launch;grind) (.head _)
      (g.later_trip.1.subset.trans (List.subset_append_right ..)) ?_,?_⟩
    · intro j hj;rw [g.two.same _ (g.later_trip.1.subset hj)]
      unfold launch;grind
    · simp only [labels,added,services,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,returnCmd,List.map_append,record_order]
      exact g.served.append g.later_trip.1

theorem causal {u : Rat} (before : u < date g.B) :
    active u g.agenda = active u g.normal ∧ seen u g.agenda = seen u g.normal := by
  have e : active u g.agenda = active u g.normal := by
    unfold agenda
    split
    · have no : ¬g.pause ≤ u := by grind
      simp only [active,fresh,First.normal,returnCmd,List.filter_cons,List.filter_nil,decide_eq_true_eq,no,↓reduceIte]
    · have no : ¬g.launch ≤ u := by unfold launch;grind
      simp [active,added,returnCmd,no]
  exact ⟨e,by rw [g.executes.1.trim g.all,e,
    ← (g.usual (List.Subset.refl _)).trim g.cal]⟩

theorem bound : 12*g.finish ≤ 29*OPT (g.A++g.B) := by
  have price := (g.price g.all (List.subset_append_left ..)).2
  have a := g.positive
  have e := g.later
  have c := g.bounds.1
  have d := g.bounds.2.2.2
  unfold finish launch
  split
  · have p := g.changed.2
    unfold First.pause
    grind
  · next late =>
    have p := g.later_trip.2
    unfold First.pause at late
    grind
end Second
end UnknownLocations.Checkpoint
