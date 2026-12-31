import DD.Scale.Classes
namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {x y : V} {w : E → ℚ} {es : List E} {U' : List V}

def check (G : Network V E) (w : E → ℚ) (es : List E) (r : ℚ) (x y : V) :=
  (Distance.shortest G es w x y).any fun q => decide (q.1 ≤ r)

def pairs (G : Network V E) (w : E → ℚ) (es : List E) (U : List V) (r : ℚ) :=
  (U.product U).filter fun s => check G w es r s.1 s.2

def index (G : Network V E) (w : E → ℚ) (es : List E) (U : List V) (r : ℚ) :=
  Partition.labels (matrix V) (pairs G w es U r)

theorem checked (hw : ∀ i, 0 ≤ w i) (r : ℚ) :
    check G w es r x y ↔ Close G (fee w) es.toFinset x y r := by
  rw [check]
  constructor
  · cases h : Distance.shortest G es w x y with
    | none => simp
    | some q =>
      intro m
      have q1 : q.1 ≤ r := of_decide_eq_true m
      exact (found hw h).relax (by exact_mod_cast q1)
  · intro k
    obtain ⟨q,s,m⟩ := least hw k
    rw [s]
    exact decide_eq_true (show q.1 ≤ r by exact_mod_cast m)

theorem present (hw : ∀ i, 0 ≤ w i) (r : ℚ) :
    (x,y) ∈ (pairs G w es U' r).toFinset ↔
    hop G (fee w) U'.toFinset es.toFinset r x y := by
  simp [pairs,hop,checked hw,and_assoc]

theorem indexed (G : Network V E) (hw : ∀ i, 0 ≤ w i) (es : List E) (U : List V) (r : ℚ) :
    Level G (fee w) U.toFinset es.toFinset r (index G w es U r) := by
  refine ⟨name_fix _ _,?_,?_⟩
  · intro x u y v h
    rw [index,Partition.labels_iff]
    exact step ((present hw _).mpr ⟨u,v,h⟩) (Or.inl rfl)
  intro x y e
  rw [index,Partition.labels_iff] at e
  induction e with
  | refl => exact .refl
  | @tail x y _ d ih =>
    apply ih.tail
    obtain ⟨i,c,l⟩ := d
    have m : i ∈ (pairs G w es U r).toFinset := of_decide_eq_true c
    change i = (x,y) ∨ i = (y,x) at l
    rcases l with rfl|rfl
    · exact (present hw r).mp m
    · obtain ⟨u,v,h⟩ := (present hw r).mp m
      exact ⟨v,u,h.flip⟩

end
end DD.Scale
