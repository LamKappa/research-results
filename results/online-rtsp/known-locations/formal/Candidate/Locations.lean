import Candidate.Transfer

namespace OnlineRTSP

variable {n : Nat}

theorem distance_zero_left (d : Data n) {x y : Site n} (h : d.dist x y = 0) (z : Site n) :
    d.dist x z = d.dist y z := by
  have h₁ := d.tri x y z
  have h₂ := d.tri y x z
  have h₃ := d.symm y x
  grind

theorem distance_zero_right (d : Data n) {x y : Site n} (h : d.dist x y = 0) (z : Site n) :
    d.dist z x = d.dist z y := by
  rw [d.symm z x, d.symm z y, distance_zero_left d h]

def representatives (d : Data n) : List (Fin n) → List (Fin n)
  | [] => []
  | i::l =>
    let tail := representatives d l
    if d.dist (some i) none = 0 ∨ tail.any (fun j => decide (d.dist (some i) (some j) = 0))
    then tail else i::tail

def HitsAll (d : Data n) (l k : List (Fin n)) : Prop :=
    ∀ i ∈ l, d.dist (some i) none = 0 ∨ ∃ j ∈ k, d.dist (some i) (some j) = 0

theorem reps_spec (d : Data n) (l : List (Fin n)) :
    HitsAll d l (representatives d l) ∧
    (∀ i ∈ representatives d l, d.dist (some i) none ≠ 0) ∧
    (representatives d l).Pairwise (fun i j => d.dist (some i) (some j) ≠ 0) ∧
    (representatives d l).length ≤ l.length := by
  induction l with
  | nil => simp [HitsAll,representatives]
  | cons i is ih =>
    obtain ⟨a,b,c,e⟩ := ih
    simp only [representatives, List.any_eq_true,decide_eq_true_eq]
    split
    · refine ⟨?_,b,c,by simp;omega⟩
      intro j hj
      rcases List.mem_cons.mp hj with eq|hj
      · subst j;assumption
      · exact a _ hj
    · rename_i fresh
      refine ⟨?_,?_,?_,by simp;omega⟩
      · intro j hj
        rcases List.mem_cons.mp hj with eq|hj
        · subst j;exact .inr ⟨i,List.mem_cons_self ..,d.diag _⟩
        · rcases a j hj with h|⟨k,mem,eq⟩
          · exact .inl h
          · exact .inr ⟨k,.tail _ mem,eq⟩
      · intro j hj
        rcases List.mem_cons.mp hj with eq|hj
        · subst j;grind
        · exact b _ hj
      · apply List.pairwise_cons.mpr
        exact ⟨fun j hj h => fresh (.inr ⟨j,hj,h⟩),c⟩

def centres (d : Data n) := representatives d (List.finRange n)
def size (d : Data n) := (centres d).length
def centre (d : Data n) (i : Fin (size d)) : Fin n := (centres d).get i
def expandSite (d : Data n) (x : Site (size d)) : Site n := Option.map (centre d) x

def Strict (d : Data n) : Prop := ∀ x y, d.dist x y = 0 → x = y

theorem size_le (d : Data n) : size d ≤ n := by
  simpa only [size,centres,List.length_finRange] using (reps_spec d (List.finRange n)).2.2.2

theorem centres_ne (d : Data n) (i j : Fin (size d))
    (h : d.dist (some (centre d i)) (some (centre d j)) = 0) : i = j := by
  have pw := List.pairwise_iff_getElem.mp (reps_spec d (List.finRange n)).2.2.1
  have less : ¬ i.val < j.val := fun p => pw _ _ i.isLt j.isLt p h
  have more : ¬ j.val < i.val := fun p => pw _ _ j.isLt i.isLt p
    ((d.symm _ _).trans h)
  exact Fin.ext (by omega)

theorem centre_far (d : Data n) (i : Fin (size d)) :
    d.dist (some (centre d i)) none ≠ 0 :=
  (reps_spec d (List.finRange n)).2.1 _ (List.get_mem ..)

def reduced (d : Data n) : Data (size d) where
  dist x y := d.dist (expandSite d x) (expandSite d y)
  work _ := 0
  diag x := d.diag _
  nonneg x y := d.nonneg _ _
  symm x y := d.symm _ _
  tri x y z := d.tri _ _ _
  work_nonneg := by intro;grind

theorem reduced_strict (d : Data n) : Strict (reduced d) := by
  intro x y h
  cases x <;> cases y
  · rfl
  · rename_i j
    exact False.elim (centre_far d j ((d.symm ..).trans h))
  · rename_i i
    exact False.elim (centre_far d i h)
  · exact congrArg some (centres_ne d _ _ h)

def locate (d : Data n) (i : Fin n) : Site (size d) :=
  (List.finRange (size d)).find? fun j => decide (d.dist (some i) (some (centre d j)) = 0)

theorem locate_eq (d : Data n) (i : Fin n) :
    d.dist (some i) (expandSite d (locate d i)) = 0 := by
  unfold locate
  cases e : List.find? _ _ with
  | some j =>
    have bit := List.find?_some e
    exact of_decide_eq_true bit
  | none =>
    rcases (reps_spec d (List.finRange n)).1 i (List.mem_finRange i) with z|⟨k,hk,h⟩
    · exact z
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hk
    exact False.elim (List.find?_eq_none.mp e j (List.mem_finRange _) (decide_eq_true h))

theorem locate_centre (d : Data n) (i : Fin (size d)) :
    locate d (centre d i) = some i := by
  apply reduced_strict
  exact (d.symm ..).trans (locate_eq d _)

def cluster (d : Data n) (x : Site (size d)) :=
  (List.finRange n).filter fun i => decide (locate d i = x)

theorem mem_cluster (d : Data n) (i : Fin n) (x : Site (size d)) :
    i ∈ cluster d x ↔ locate d i = x := by simp [cluster,List.mem_finRange]

theorem cluster_unique (d : Data n) (x : Site (size d)) : (cluster d x).Nodup :=
  List.Pairwise.filter _ (List.nodup_finRange n)

theorem cluster_zero (d : Data n) {i : Fin n} {x : Site (size d)}
    (h : i ∈ cluster d x) : d.dist (some i) (expandSite d x) = 0 := by
  rw [←(mem_cluster ..).mp h]
  exact locate_eq d _

end OnlineRTSP
