import Candidate.Unreached
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

omit [DecidableEq V] in
theorem before_last (eq : route++[y]=pre++x::post) : pre⊆route := by
  induction pre generalizing route with
  | nil => exact List.nil_subset _
  | cons i l ih =>
    cases route with
    | nil => simp at eq
    | cons j t =>
      rw [List.cons_append,List.cons_append] at eq
      obtain ⟨e,k⟩ := List.cons.inj eq
      subst j
      exact List.cons_subset_cons _ (ih k)

theorem first_part {l : List V} (nd : l.Nodup) (e : l=pre++x::post) :
    l.takeWhile (fun y => decide (y≠x))=pre := by
  subst l
  have apart := (List.nodup_append.mp nd).2.2
  rw [List.takeWhile_append_of_pos (fun y m => decide_eq_true (apart y m x (.head _)))]
  simp

theorem front_sub {l : List V} (nd : l.Nodup) (hp : pre<+:l)
    (e : pre=route++x::post) :
    l.takeWhile (fun y => decide (y≠x))=route := by
  obtain ⟨t,rfl⟩ := hp
  apply first_part nd
  rw [e,List.append_assoc,List.cons_append]

theorem Licensed.advanced (h : Licensed m r C) (law : Lawful m.requests m.order act) :
    (m.hand act).1<+:m.P ∧ (m.hand act).2.1⊆Geo.exclusive m.P m.Q ∧
    ∀ pre x post,(m.hand act).1=pre++x::post → ∀ v∈pre,v∉m.Q → v∈(m.hand act).2.1 := by
  have u : ∀ x,m.pivotOf act=some x → x∈m.P := by
    cases act with
    | front t i j q f =>
      intro x m0
      obtain rfl := Option.some.inj m0
      exact (h.at_observer (valid_head law.1 law.2.1)).2.1
    | direct | child | bulk | keep | mix | measured => intro x m0;contradiction
  unfold hand
  cases c : m.pivotOf act with
  | none =>
    refine ⟨List.prefix_refl _,fun _ v => v,?_⟩
    intro pre x post eq v k off
    change m.P=pre++x::post at eq
    have z : v∈m.P := by rw [eq];exact List.mem_append_left _ k
    exact List.mem_filter.mpr ⟨z,decide_eq_true off⟩
  | some x =>
    have p := m.old_front (u x c)
    have q : m.former x⊆m.P := fun _ hit => by
      have e := List.mem_append_left (x::m.following x) hit
      rwa [←p] at e
    refine ⟨⟨m.following x,?_⟩,List.filter_subset _ q,?_⟩
    · dsimp only;rw [List.append_assoc];exact p.symm
    · intro pre v post eq z k off
      exact List.mem_filter.mpr ⟨before_last eq k,decide_eq_true off⟩

theorem Starts.only_pre (h : Starts m r C) (x0 : x∈m.P) (late : x∉m.Q) :
    ∀ v∈Geo.jobsAt m.d m.seeds m.late m.done m.left x,r v≤m.time := by
  intro v job
  have p := h.appointments.fit1 x0
  obtain ⟨mark,hit,_⟩ := (h.old.jobs h.metric (Geo.active_subset _ _ _ _ _ _ p)).mp job
  by_cases t : m.time<r v
  · have bad := h.given.2 v hit t
    rw [mark] at bad
    exact False.elim (late ((h.appointments.on2 _).mpr bad))
  · grind

end OnlineRTSP.Advance.Dock

