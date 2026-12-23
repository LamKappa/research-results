import Candidate

namespace UnknownLocations

-- The next packet has exactly one distance to each earlier label and the depot.
inductive Rows : Nat → List Job → Prop where
  | nil {n} : Rows n []
  | push {n j rest} : j.id = n + 1 → j.row.length = j.id →
      Rows (n+1) rest → Rows n (j :: rest)

variable {A B l : List Job} {x y : Job} {n : Nat} {r C t : Rat} {F : Planner}

theorem Rows.item (h : Rows n A) (hx : x ∈ A) :
    n < x.id ∧ x.row.length = x.id := by
  induction h with
  | nil => simp at hx
  | @push m j rest a b _ ih =>
    rcases List.mem_cons.mp hx with e|e
    · subst x; exact ⟨by omega,b⟩
    · have := ih e
      exact ⟨by omega,this.2⟩

theorem Rows.ids (h : Rows n A) : (A.map Job.id).Nodup ∧ A.Nodup := by
  induction h with
  | nil => simp
  | @push m j rest a _ rs ih =>
    have notin : j.id ∉ rest.map Job.id := by
      intro z
      obtain ⟨b,hb,he⟩ := List.mem_map.mp z
      have := (rs.item hb).1
      omega
    have nj : j ∉ rest := fun hj => notin (List.mem_map.mpr ⟨_,hj,rfl⟩)
    exact ⟨List.nodup_cons.mpr ⟨notin,ih.1⟩,List.nodup_cons.mpr ⟨nj,ih.2⟩⟩

theorem read_row (h : Rows 0 A) (hy : y ∈ depot :: A) (lt : x.id < y.id) :
    ∃ w, y.row[x.id]? = some w ∧ dist x y = w ∧ dist y x = w := by
  have mem : y ∈ A := by
    rcases List.mem_cons.mp hy with e|e
    · subst y; simp [depot] at lt
    · exact e
  have len := (h.item mem).2
  have get := List.getElem?_eq_getElem (l:=y.row) (i:=x.id) (by omega)
  exact ⟨_,get,by simp [dist,get,lt, Nat.ne_of_lt lt],
    by simp [dist,get,Nat.ne_of_gt lt,Nat.not_lt_of_ge (Nat.le_of_lt lt)]⟩

structure Calendar (A : List Job) : Prop where
  rows : Rows 0 A
  ordered : Sorted A
  origin : ∀ x ∈ A, 0 ≤ x.time
  valid : Nonneg A
  tri : ∀ x ∈ depot :: A, ∀ y ∈ depot :: A, ∀ z ∈ depot :: A,
    dist x z ≤ dist x y + dist y z

structure Visit where
  job : Job
  stamp : Rat
deriving Repr, DecidableEq

def drive (z : Job) (a : Rat) : List Job → List Visit
  | [] => []
  | y :: ys => ⟨y,a + dist z y⟩ :: drive y (a + dist z y) ys

def Trip.records (f : Trip) := drive depot f.start f.order
def records (fs : List Trip) := fs.flatMap Trip.records

-- A certificate for the exact output, including the return to the depot.
inductive Actual (endTime : Rat) : Job → Rat → List Visit → Prop where
  | home {z a} : a + dist z depot = endTime → Actual endTime z a []
  | service {z a v vs} : a + dist z v.job = v.stamp → v.job.time ≤ v.stamp →
      Actual endTime v.job v.stamp vs → Actual endTime z a (v :: vs)

theorem drive_actual (d : Nonneg A) (sub : l ⊆ A)
    (hx : x ∈ depot :: A) (avail : ∀ j ∈ l, j.time ≤ t) :
    Actual (t + walk x l) x t (drive x t l) := by
  induction l generalizing x t with
  | nil => exact .home rfl
  | cons y ys ih =>
    have hy : y ∈ depot :: A := List.mem_cons.mpr (.inr (sub (by simp)))
    have hxy := d _ hx _ hy
    have htime := avail y (by simp)
    have hl : ys ⊆ A := fun _ h => sub (List.mem_cons.mpr (.inr h))
    have hl' : ∀ a ∈ ys, a.time ≤ t + dist x y := by
      intro a ha
      have := avail a (List.mem_cons.mpr (.inr ha))
      grind
    rw [walk, ← Rat.add_assoc, drive]
    exact .service rfl (by change y.time ≤ t + dist x y; grind) (ih hl hy hl')

theorem record_order (l : List Job) (x : Job) (t : Rat) :
    (drive x t l).map Visit.job = l := by
  induction l generalizing x t <;> simp_all [drive]

theorem record_all (fs : List Trip) :
    (records fs).map Visit.job = fs.flatMap Trip.order := by
  unfold records
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [List.flatMap_cons,List.map_append,ih,Trip.records,record_order]

inductive Executed : List Trip → Rat → Prop where
  | nil : Executed [] 0
  | snoc {fs a f} : Executed fs a → a ≤ f.start →
      Actual f.finish depot f.start f.records → Executed (fs ++ [f]) f.finish

theorem Trace.executed {fs : List Trip} (h : Trace r fs t)
    (d : Nonneg A) (sub : fs.flatMap Trip.order ⊆ A) : Executed fs t := by
  induction h with
  | empty => exact .nil
  | @push l a f _ le _ avail _ ih =>
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at sub
    exact .snoc (ih ((List.subset_append_left _ _).trans sub)) le
      (drive_actual d ((List.subset_append_right _ _).trans sub) (by simp) avail)

theorem drive_after (d : Nonneg A) (sub : l ⊆ A)
    (hx : x ∈ depot :: A) : ∀ v ∈ drive x t l, t ≤ v.stamp := by
  induction l generalizing x t with
  | nil => simp [drive]
  | cons y ys ih =>
    have hy : y ∈ depot :: A := List.mem_cons.mpr (.inr (sub (by simp)))
    have hxy := d _ hx _ hy
    have hl : ys ⊆ A := fun _ h => sub (List.mem_cons.mpr (.inr h))
    intro v hv
    rw [drive] at hv
    rcases List.mem_cons.mp hv with e|e
    · subst v; change t ≤ t + dist x y; grind
    · have := ih (t:=t + dist x y) hl hy v e
      grind

def byTime (t : Rat) (fs : List Trip) :=
  (records fs).filter (fun v => decide (v.stamp ≤ t))

theorem trim (fs : List Trip) (d : Nonneg A) (sub : fs.flatMap Trip.order ⊆ A) :
    byTime t fs = byTime t (visible t fs) := by
  unfold byTime records visible
  induction fs with
  | nil => simp
  | cons f l ih =>
    rw [List.flatMap_cons] at sub
    have hl := ih ((List.subset_append_right _ _).trans sub)
    have hf := (List.subset_append_left _ _).trans sub
    by_cases b : f.start ≤ t
    · simp only [List.filter_cons,decide_eq_true_eq,b,↓reduceIte,List.flatMap_cons,
        List.filter_append,hl]
    · have none : f.records.filter (fun v => decide (v.stamp ≤ t)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro v hv
        have := drive_after (x:=depot) (t:=f.start) d hf (by simp) v hv
        simp; grind
      simp only [List.filter_cons,decide_eq_true_eq,b,↓reduceIte,List.flatMap_cons,
        List.filter_append,none,List.nil_append,hl]

-- The offline benchmark below is not evaluated by the online policy.
-- This finite enumeration is used only to express attainment.
def earliest (z : Job) (a : Rat) : List Job → Rat
  | [] => a + dist z depot
  | j :: js => earliest j (max j.time (a + dist z j)) js

theorem attain (l : List Job) (x : Job) (t : Rat) :
    Timed (earliest x t l) x t l := by
  induction l generalizing x t with
  | nil => exact .done (Rat.le_refl)
  | cons y l ih =>
    rw [earliest]
    exact .serve (by grind) (by grind) (ih _ _)

theorem no_faster (h : Timed C x t l) (ht : u ≤ t) :
    earliest x u l ≤ C := by
  induction h generalizing u with
  | done => rw [earliest]; grind
  | serve _ _ _ ih => rw [earliest]; apply ih; grind

def words (A : List Job) : Nat → List (List Job)
  | 0 => [[]]
  | n+1 => A.flatMap (fun x => (words A n).map (x :: ·))

theorem contains (s : l ⊆ A) : l ∈ words A l.length := by
  induction l with
  | nil => simp [words]
  | cons x xs ih =>
    obtain ⟨hx,hl⟩ := List.cons_subset.mp s
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨xs,ih hl,rfl⟩⟩

def perms (A : List Job) := (words A A.length).filter (fun l => decide (l.Perm A))

theorem all_orders : l ∈ perms A ↔ l.Perm A := by
  simp only [perms,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.length_eq ▸ contains h.subset,h⟩⟩

def OPT (A : List Job) : Rat := ((perms A).map (earliest depot 0)).min?.getD 0

theorem optimum (A : List Job) :
    (∃ l, l.Perm A ∧ Timed (OPT A) depot 0 l) ∧
    ∀ l, l.Perm A → ∀ C, Timed C depot 0 l → OPT A ≤ C := by
  have mem : earliest depot 0 A ∈ (perms A).map (earliest depot 0) :=
    List.mem_map.mpr ⟨A,all_orders.mpr (.refl _),rfl⟩
  unfold OPT
  cases h : ((perms A).map (earliest depot 0)).min? with
  | none =>
    rw [List.min?_eq_none_iff.mp h] at mem
    contradiction
  | some v =>
    obtain ⟨hv,lo⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨l,hl,e⟩ := List.mem_map.mp hv
    subst v
    refine ⟨⟨l,all_orders.mp hl,attain _ _ _⟩,?_⟩
    intro y py c off
    have low := lo _ (List.mem_map.mpr ⟨y,all_orders.mpr py,rfl⟩)
    exact Rat.le_trans low (no_faster off Rat.le_refl)

theorem closed (M : Calendar A) (p : 1 ≤ r) (s : Static r F A) :
    Executed (run r F A).log (run r F A).home ∧
    ((records (run r F A).log).map Visit.job).Perm A ∧
    (run r F A).log.length ≤ A.length ∧
    (run r F A).home ≤ (1+r)*OPT A := by
  obtain ⟨l,hl,ht⟩ := (optimum A).1
  obtain ⟨tr,perm,budget⟩ := controller p M.rows.ids.2 M.ordered M.origin M.valid s hl ht
  exact ⟨tr.executed M.valid perm.subset,by rw [record_all]; exact perm,
    perm.length_eq ▸ count tr,budget⟩

theorem service_causal (M : Calendar A) (M' : Calendar (A ++ B))
    (p : 1 ≤ r) (s : Static r F A) (s' : Static r F (A ++ B))
    (h : ∀ y ∈ B, t < y.time) :
    byTime t (run r F (A ++ B)).log = byTime t (run r F A).log := by
  have a := (closed M p s).2.1
  have b := (closed M' p s').2.1
  rw [record_all] at a b
  exact (trim _ M'.valid b.subset).trans
    (by rw [causal A B h]; exact (trim _ M.valid a.subset).symm)

#print axioms closed
#print axioms service_causal
#print axioms optimum
#print axioms read_row
end UnknownLocations
