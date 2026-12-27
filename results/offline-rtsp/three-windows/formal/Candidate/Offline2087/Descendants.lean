import Candidate.Offline2087.Marginals

/-! All descendancy computations refer to the chosen oriented row.
The helper forest sweep is used here only for directed reachability. -/
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network Offer Price

variable {V : Type} [DecidableEq V]

def below (g : Graph V) (x : V) : V → Bool :=
  Split.reached (Growth.single x) (Split.graft (Growth.single x) g)

theorem here (g : Graph V) (x : V) : below g x x=true :=
  Split.root_hit _ _ (decide_eq_true rfl)

theorem going {g : Graph V} {x y : V} (m : (x,y) ∈ g) (a : V) (h : below g a x=true) :
    below g a y=true := (Split.graft_spec ..).2.2 _ m h

theorem close_down {g : Graph V} {x : V} (S : V → Bool) (k : S x=true)
    (s : Split.closed S g) {y : V} (m : below g x y=true) : S y=true := by
  obtain ⟨a,p,_⟩ := Split.graft_spec (Growth.single x) g
  exact a.arise (fun w h => by rw [show w=x from of_decide_eq_true h];exact k)
    (fun _ u => s _ (p u)) m

theorem lower_closure {g f : Graph V} (sub : g ⊆ f)
    {a x y : V} (k : below f a x=true) (m : below g x y=true) : below f a y=true := by
  apply close_down _ k _ m
  exact fun _ u => (Split.graft_spec ..).2.2 _ (sub u)

def chosen (vs : List V) (g : Graph V) (q : V → Rat) (v : V) :=
  cheapest q v (vs.filter (below g v))
def low (vs : List V) (g : Graph V) (q : V → Rat) (v : V) :=
  q (chosen vs g q v)

variable {vs : List V} {g f : Graph V} {q r : V → Rat} {x y : V}

theorem reaches (vs : List V) (g : Graph V) (q : V → Rat) (x : V) :
    below g x (chosen vs g q x)=true := by
  have m : chosen vs g q x ∈ x::vs.filter (below g x) := cheapest_mem ..
  rcases List.mem_cons.mp m with t|d
  · rw [t];exact here ..
  · exact (List.mem_filter.mp d).2

theorem low_cost (all : ∀ v, v ∈ vs) (q : V → Rat) (m : below g x y=true) :
    low vs g q x ≤ q y :=
  cheapest_le q x _ (.tail _ (List.mem_filter.mpr ⟨all _,m⟩))

theorem low_mono (all : ∀ v, v ∈ vs) (sub : f ⊆ g) (h : ∀ z, q z ≤ r z)
    (k : below g x y=true) : low vs g q x ≤ low vs f r y :=
  Rat.le_trans (low_cost all q (lower_closure sub k (reaches _ _ r _))) (h _)

theorem descending (all : ∀ v, v ∈ vs) (u : low vs g q x < q x) :
    ∃ e ∈ g, e.1=x ∧ low vs g q e.2 ≤ low vs g q x := by
  let last := chosen vs g q x
  have ne : last ≠ x := by
    intro e
    change q last < q x at u
    rw [e] at u;grind
  apply Classical.byContradiction
  intro ref
  let S := fun v => decide (v=x ∨ low vs g q x < low vs g q v)
  have h : Split.closed S g := by
    intro e m k
    apply decide_eq_true
    rcases (show e.1=x ∨ low vs g q x < low vs g q e.1 from of_decide_eq_true k) with a|a
    · exact .inr (by
        have t : ¬ low vs g q e.2 ≤ low vs g q x := fun b => ref ⟨_,m,a,b⟩
        grind)
    · have t : low vs g q e.1 ≤ low vs g q e.2 :=
        low_mono all (fun _ m => m) (fun _ => Rat.le_refl) (going m _ (here ..))
      exact .inr (by grind)
  have k := close_down S (x:=x) (decide_eq_true (.inl rfl)) h (reaches vs g q x)
  have hit : last=x ∨ low vs g q x < low vs g q last := of_decide_eq_true k
  have v : low vs g q last ≤ low vs g q x := low_cost all q (here ..)
  grind

def late (a : Tape V) (j : Nat) :=
  (a.filter (fun i => decide (j<i.1.tag))).map orient

omit [DecidableEq V] in
theorem late_mem {a : Tape V} {j : Nat} {e : Edge V} :
    e ∈ late a j ↔ ∃ t ∈ a, j<t.1.tag ∧ orient t=e := by
  simp only [late,List.mem_map,List.mem_filter,decide_eq_true_eq];grind

omit [DecidableEq V] in
theorem fewer (a : Tape V) {j k : Nat} (p : j≤k) : late a k ⊆ late a j := by
  intro e m;obtain ⟨t,z,q,h⟩ := late_mem.mp m
  exact late_mem.mpr ⟨t,z,by omega,h⟩

def first (i : Nat) (m : Vector3) :=
  if 0<i ∧ 0<m 0 then 0 else if 1<i ∧ 0<m 1 then 1 else if 2<i ∧ 0<m 2 then 2 else i

theorem first_spec (i : Nat) (h : i≤3) (m : Vector3) :
    first i m ≤ i ∧
    (∀ j < first i m, m j ≤ 0) ∧
    (first i m < i → 0<m (first i m)) := by
  have k : first i m ≤ i := by unfold first;split <;> grind
  refine ⟨k,?_,?_⟩
  · intro j q
    have d : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases d with rfl|rfl|rfl <;> unfold first at * <;> grind
  · unfold first;split <;> grind

end Offline2087.Channel
