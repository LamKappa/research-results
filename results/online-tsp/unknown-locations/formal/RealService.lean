import ReverseTime
namespace UnknownLocations.Observed
variable {A B : List Job} {x y : Job} {t u C : Rat}
    {v : Visit} {l r : List Visit} {fs : List Trip}

/-- Actual formal service events, allowing waiting or detours between visits. -/
inductive Journey (C : Rat) : Job → Rat → List Visit → Prop where
  | home {x a} : a + dist x depot ≤ C → Journey C x a []
  | perform {x a v vs} : a + dist x v.job ≤ v.stamp → v.job.time ≤ v.stamp →
      Journey C v.job v.stamp vs → Journey C x a (v::vs)

theorem journey_to_timed (h : Journey C x t l) : Timed C x t (l.map Visit.job) := by
  induction h with
  | home e => exact .done e
  | perform d e _ ih => exact .serve d e ih

theorem relax (h : Actual C x t l) : Journey C x t l := by
  induction h with
  | home e => exact .home (by rw [e];exact Rat.le_refl)
  | service d e _ ih => exact .perform (by rw [d];exact Rat.le_refl) e ih

theorem chain (m : Calendar A) (hx : x ∈ depot::A)
    (sub : (l++r).map Visit.job ⊆ A)
    (left : Journey t x u l) (right : Journey C depot s r) (le : t ≤ s) :
    Journey C x u (l++r) := by
  induction left with
  | @home j a h =>
    rw [List.nil_append] at *
    cases right with
    | home e =>
      have := m.valid depot (.head _) depot (.head _)
      exact .home (by grind)
    | @perform _ _ b _ d z rem =>
      have := m.tri j hx depot (.head _) b.job (.tail _ (sub (.head _)))
      exact .perform (by grind) z rem
  | @perform j a b vs d z _ ih =>
    have cut := List.cons_subset.mp (show b.job::((vs++r).map Visit.job) ⊆ A from sub)
    exact .perform d z (ih (.tail _ cut.1) cut.2)

theorem execute (h : Executed fs C) (m : Calendar A) (sub : (records fs).map Visit.job ⊆ A) :
    Journey C depot 0 (records fs) := by
  induction h with
  | nil => exact .home (by simp [dist,Rat.zero_add])
  | @snoc xs a f _ le h ih =>
    have e : records (xs++[f]) = records xs ++ f.records := by simp [records]
    rw [e] at sub ⊢
    have prev := (List.append_subset.mp (by rw [←List.map_append]; exact sub :
       (records xs).map Visit.job ++ f.records.map Visit.job ⊆ A)).1
    exact chain m (.head _) sub (ih prev) (relax h) le

def beginTime : List Visit → Rat
  | [] => 0
  | v::_ => v.stamp

def view (vs : List Visit) (C : Rat) : Log := ⟨vs.map Visit.job,beginTime vs,C⟩

theorem observed (h : Journey C depot 0 l) (p : (l.map Visit.job).Perm A)
    (m : Calendar A) : Feasible A (view l C) := by
  cases h with
  | home e =>
    refine ⟨p,Rat.le_refl,?_⟩
    change 0 ≤ C;simpa [dist,Rat.zero_add] using e
  | @perform _ _ v vs d e rest =>
    have nn := m.origin _ (p.subset (List.mem_cons_self ..))
    exact ⟨p,show 0 ≤ v.stamp by grind,show dist depot v.job ≤ v.stamp by grind,
      e,journey_to_timed rest⟩

def history (t : Rat) (l : List Visit) := l.filter (fun v => decide (v.stamp ≤ t))

theorem after_first (m : Calendar A) (hx : x ∈ depot::A)
    (sub : l.map Visit.job ⊆ A) (h : Journey C x u l) : ∀ v ∈ l, u ≤ v.stamp := by
  induction h with
  | home => simp
  | @perform j a v vs d e _ ih =>
    obtain ⟨hv,hs⟩ := List.cons_subset.mp (show v.job::vs.map Visit.job ⊆ A from sub)
    have mem : v.job ∈ depot :: A := .tail _ hv
    have := m.valid j hx v.job mem
    intro x h
    rcases List.mem_cons.mp h with eq|eq
    · subst x;grind
    · have := ih mem hs x eq; grind

theorem first_of_prefix {a b : Rat} (m : Calendar A)
    (sub : r.map Visit.job ⊆ A) (real : Journey b depot 0 r)
    (causal : ∀ u, u<t → history u r = history u l)
    (early : Seen (view l a) t) :
    (view r b).first = (view l a).first := by
  cases l with
  | nil => exact False.elim (early.1 rfl)
  | cons j js =>
    have h : j.stamp < t := early.2
    have he := causal j.stamp h
    have eq : history j.stamp (j::js) = j::history j.stamp js := by simp [history]
    rw [eq] at he
    cases real with
    | home => contradiction
    | @perform _ _ x xs d e rest =>
      have le : x.stamp ≤ j.stamp := by
        have hj : j ∈ x::xs := (List.mem_filter.mp
          (show j ∈ history j.stamp (x::xs) by rw [he];simp)).1
        rcases List.mem_cons.mp hj with eq|eq
        · subst j;exact Rat.le_refl
        · have ss := List.cons_subset.mp (show x.job :: xs.map Visit.job ⊆ A from sub)
          exact after_first m (.tail _ ss.1) ss.2 rest _ eq
      simp only [history,List.filter_cons,decide_eq_true_eq,le,↓reduceIte] at he
      exact congrArg Visit.stamp (List.cons.inj he).1
end UnknownLocations.Observed
