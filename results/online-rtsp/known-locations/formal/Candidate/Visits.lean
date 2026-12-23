import Candidate.Translate
namespace OnlineRTSP.Deterministic

def timetable (o : List Nat) : List (Option Index) := none :: o.map (fun i => some (ix i))

def scheduled (as : List Action) (s : Option Index) : List Action :=
  as.filter fun a => a.stop==s

def onSite (z : Record16) (old reserve : Point) (c : Halves)
    (as : List Action) (s : Option Index) (now running : Rat) : Option Action :=
  (scheduled as s).find? (Action.allowed z ⟨old,fun _ => now,reserve⟩ c running)

def localCash (p : Cash) : Option Index → Rat
  | none => 0
  | some i => p.live i

def trialHere (z : Record16) (p : Cash) (c : Halves) (as : List Action)
    (o : List Nat) (s : Option Index) :=
  onSite z p.old p.reserve c as s (localCash p s) (readStop o p s)

theorem at_stop {a : Action} {as : List Action} {s : Option Index} :
    a ∈ scheduled as s ↔ a ∈ as ∧ a.stop=s := by simp [scheduled]

theorem trial_correct (z : Record16) (p : Cash) (c : Halves) (as : List Action)
    (o : List Nat) (s : Option Index) {a : Action} (m : a ∈ scheduled as s) :
    a.allowed z ⟨p.old,fun _ => localCash p s,p.reserve⟩ c (readStop o p s) =
      willPass z p c o a := by
  obtain ⟨_,rfl⟩ := at_stop.mp m
  unfold Action.allowed willPass
  apply congrArg (passes z)
  apply Action.observable z ⟨p.old,fun _ => localCash p a.stop,p.reserve⟩ p c rfl rfl
  intro i e
  rw [e]
  exact ⟨rfl,rfl⟩

theorem trial_empty {z : Record16} {p : Cash} {c : Halves} {as : List Action}
    {o : List Nat} {s : Option Index} :
    trialHere z p c as o s = none ↔ ∀ a ∈ as, a.stop=s → willPass z p c o a ≠ true := by
  rw [trialHere,onSite,List.find?_eq_none]
  constructor
  · intro h a ma e
    have m := at_stop.mpr ⟨ma,e⟩
    have x := h a m
    rwa [trial_correct z p c as o s m] at x
  · intro h a m
    obtain ⟨ma,e⟩ := at_stop.mp m
    rw [trial_correct z p c as o s m]
    exact h a ma e

theorem trial_hit {z : Record16} {p : Cash} {c : Halves} {as : List Action}
    {o : List Nat} {s : Option Index} {a : Action}
    (h : trialHere z p c as o s = some a) :
    a ∈ as ∧ a.stop=s ∧ willPass z p c o a = true := by
  unfold trialHere onSite at h
  have m := List.mem_of_find?_eq_some h
  have ok := List.find?_some h
  rw [trial_correct z p c as o s m] at ok
  exact ⟨(at_stop.mp m).1,(at_stop.mp m).2,ok⟩

/-- Unrolling the sequence of public calls for analysis. onSite is the
    controller at an individual stop, for a single current reading. -/
def visit (z : Record16) (p : Cash) (c : Halves) (as : List Action)
    (o : List Nat) : List (Option Index) → Option Action
  | [] => none
  | s::ss =>
    match trialHere z p c as o s with
    | some a => some a
    | none => visit z p c as o ss

theorem visit_none {z : Record16} {p : Cash} {c : Halves} {as : List Action}
    {o : List Nat} {ss : List (Option Index)} (h : visit z p c as o ss = none)
    {a : Action} (m : a ∈ as) (e : a.stop ∈ ss) : willPass z p c o a ≠ true := by
  induction ss with
  | nil => contradiction
  | cons s ss ih =>
    rw [visit] at h
    cases k : trialHere z p c as o s with
    | some b => rw [k] at h;contradiction
    | none =>
      rw [k] at h
      rcases List.mem_cons.mp e with f|f
      · exact trial_empty.mp k a m f
      · exact ih h f

theorem visit_some {z : Record16} {p : Cash} {c : Halves} {as : List Action}
    {o : List Nat} {ss : List (Option Index)} {a : Action}
    (h : visit z p c as o ss = some a) :
    a ∈ as ∧ willPass z p c o a = true ∧
    ∃ prev afterwards, ss = prev ++ a.stop::afterwards ∧
      (∀ s ∈ prev, trialHere z p c as o s = none) ∧ trialHere z p c as o a.stop = some a := by
  induction ss with
  | nil => contradiction
  | cons s ss ih =>
    rw [visit] at h
    cases k : trialHere z p c as o s with
    | some b =>
      rw [k] at h
      obtain rfl := Option.some.inj h
      obtain ⟨m,e,f⟩ := trial_hit k
      exact ⟨m,f,[],ss,by rw [e];rfl,by simp,by rwa [e]⟩
    | none =>
      rw [k] at h
      obtain ⟨m,f,l,r,u,v,w⟩ := ih h
      refine ⟨m,f,s::l,r,by rw [u];rfl,?_,w⟩
      intro t mt
      rcases List.mem_cons.mp mt with rfl|mt
      · exact k
      · exact v t mt

theorem hit_station {r : Request} {o : List Nat} {t : Ticket} (d : available r o t)
    {a : Action} (m : a ∈ t.actions) : a.stop ∈ timetable o := by
  cases e : a.stop with
  | none => exact .head _
  | some i =>
    have h := action_at d m e
    exact .tail _ (List.mem_map.mpr ⟨i.val,h,by rw [show ix i.val=i from
      Fin.ext (ix_ok i.isLt)]⟩)

end OnlineRTSP.Deterministic
