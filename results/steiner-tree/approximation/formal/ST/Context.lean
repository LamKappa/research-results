import ST.Tracks
/-! Entry data for a subtree inside one completed ordinary/star layout.
A possible override of its own fork is separate from exterior IDs. -/
namespace ST.Branch
open KSum
variable {V : Type}

structure World (V : Type) where
  map : MapOn V
  links : Finset V
  rows : Finset V

variable [DecidableEq V]

def World.board (w : World V) : Sheet V V := ⟨w.rows,ink w.map⟩
def World.live (w : World V) : LiveSet V V := ⟨w.links,wire w.map⟩
def World.on (w : World V) (r : V) : Finset V := users w.board w.live r

def Away (D : MapOn V) (t : Branch V) (i : V) : Prop :=
  (D i).pair.1 ∉ t.leaves ∧ (D i).pair.2 ∉ t.leaves
def Enters (D : MapOn V) (t : Branch V) (i : V) : Prop :=
  ((D i).pair.1 = t.anchor ∧ (D i).pair.2 ∉ t.leaves) ∨
  ((D i).pair.1 ∉ t.leaves ∧ (D i).pair.2 = t.anchor)

structure Entry (w : World V) (t : Branch V) (up : V) (b : Option V) (A : Finset V) : Prop where
  fresh : t.Fresh
  legal : t.Legal
  built : Built w.map t up b
  ok : ∀ y, b=some y → t.ready ∧ t.Fork ∧ y ∉ t.leaves
  inside : ∀ i ∈ t.names, (i ∈ w.links ↔ i ∈ t.forks)
  rows : t.edges ⊆ w.rows
  uniform : ∀ i ∈ w.rows, i ∉ t.edges → ∀ x ∈ t.leaves, ∀ y ∈ t.leaves,
    ink w.map i x = ink w.map i y
  incoming : A ⊆ w.links
  dis : Disjoint A t.names
  touch : ∀ i ∈ A, Enters w.map t i
  other : ∀ i ∈ w.links, i ∉ t.forks → i ∉ A → Away w.map t i

variable {w : World V} {v u : V} {l r t : Branch V} {b : Option V} {A : Finset V}
    {m : Mark} {p q : ℝ}

theorem Entry.initial {D : MapOn V} (h : t.Fresh) (e : t.Legal) (s : Built D t u none) :
    Entry ⟨D,t.forks,t.edges⟩ t u none ∅ :=
  ⟨h,e,s,by simp,fun _ _ => Iff.rfl,Finset.Subset.refl _,
   fun _ hi hu => (hu hi).elim,Finset.empty_subset _,by simp,
   by simp,fun _ hi ho => (ho hi).elim⟩

theorem Entry.fork (e : Entry w t u b A) (h : t.Fork) : t.root ∈ w.links :=
  (e.inside _ t.root_in).mpr (fork_in h)

theorem Entry.nofork (e : Entry w t u b A) (h : ¬ t.Fork) : t.root ∉ w.links :=
  fun k => h (in_fork ((e.inside _ t.root_in).mp k))

theorem Entry.used (e : Entry w (node v m l p r q) u b A) : v ∈ w.links := e.fork trivial

theorem Entry.split (e : Entry w (node v m l p r q) u b A) :
    (∀ i ∈ l.names, (i ∈ w.links ↔ i ∈ l.forks)) ∧
    (∀ i ∈ r.names, (i ∈ w.links ↔ i ∈ r.forks)) := by
  constructor
  · intro i hi
    have n : i ≠ v := fun h => e.fresh.left (h ▸ hi)
    have k : i ∉ r.forks := fun h =>
      Finset.disjoint_left.mp e.fresh.split hi (r.forks_sub h)
    rw [e.inside i (Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)),forks]
    simp [n,k]
  intro i hi
  have n : i ≠ v := fun h => e.fresh.right (h ▸ hi)
  have k : i ∉ l.forks := fun h =>
    Finset.disjoint_right.mp e.fresh.split hi (l.forks_sub h)
  rw [e.inside i (Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)),forks]
  simp [n,k]

theorem Entry.unif (e : Entry w (node v m l p r q) u b A) :
    (∀ i ∈ w.rows, i ∉ l.edges → ∀ x ∈ l.leaves, ∀ y ∈ l.leaves,
      ink w.map i x = ink w.map i y) ∧
    (∀ i ∈ w.rows, i ∉ r.edges → ∀ x ∈ r.leaves, ∀ y ∈ r.leaves,
      ink w.map i x = ink w.map i y) := by
  constructor
  · intro i hi hn x hx y hy
    by_cases k : i∈l.names
    · rw [names_eq] at k
      have a := (Finset.mem_insert.mp k).resolve_right hn
      rw [a,e.built.left.ink,e.built.left.ink,decide_eq_true hx,decide_eq_true hy]
    by_cases j : i∈r.names
    · rw [e.built.right.off j (Finset.disjoint_left.mp e.fresh.sep hx),
        e.built.right.off j (Finset.disjoint_left.mp e.fresh.sep hy)]
    exact e.uniform i hi (fun h => (Finset.mem_union.mp h).elim k j)
      x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)
  intro i hi hn x hx y hy
  by_cases k : i∈r.names
  · rw [names_eq] at k
    have a := (Finset.mem_insert.mp k).resolve_right hn
    rw [a,e.built.right.ink,e.built.right.ink,decide_eq_true hx,decide_eq_true hy]
  by_cases j : i∈l.names
  · rw [e.built.left.off j (Finset.disjoint_right.mp e.fresh.sep hx),
      e.built.left.off j (Finset.disjoint_right.mp e.fresh.sep hy)]
  exact e.uniform i hi (fun h => (Finset.mem_union.mp h).elim j k)
    x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)

theorem Entry.from_sibling (e : Entry w (node v m l p r q) u b A)
    {i} (h : i ∈ A) : Enters w.map l i ∧ Away w.map r i := by
  have k := e.touch i h
  simp only [Enters,Away,leaves,anchor,Finset.mem_union,not_or] at k ⊢
  have out := e.fresh.l_out
  grind

theorem Entry.missing (e : Entry w t u b A) : t.root ∉ A :=
  Finset.disjoint_right.mp e.dis t.root_in

theorem Entry.fell (e : Entry w t u b A) (i : V) :
    i ∈ w.on t.root ↔ i ∈ A ∨ (i=t.root ∧ b.isSome = true) := by
  have test (x) : ink w.map t.root x = true ↔ x∈t.leaves := by rw [e.built.ink];simp
  have use : i ∈ w.on t.root ↔ i ∈ w.links ∧
      decide ((w.map i).pair.1 ∈ t.leaves) ≠ decide ((w.map i).pair.2 ∈ t.leaves) := by
    rw [World.on,mem_users,uses]
    change _ ∧ ink w.map _ _ ≠ ink w.map _ _ ↔ _
    rw [e.built.ink,e.built.ink]
    rfl
  rw [use]
  by_cases h : i ∈ A
  · rw [iff_true_intro (e.incoming h)]
    have path := e.touch i h
    rcases path with ⟨a,n⟩|⟨n,a⟩ <;> simp [h,a,n,t.anchor_in]
  by_cases live : i ∈ w.links
  · by_cases inner : i∈t.forks
    · obtain ⟨l,r⟩ := e.built.inside i inner
      rcases l with l|⟨v,eq⟩
      · by_cases self : i=t.root
        · cases b with
          | none => simp [l,r,h]
          | some y =>
            have j := e.ok y rfl
            subst i
            cases t with
            | leaf => simp [forks] at inner
            | node =>
              rw [root,e.built.pair] at l
              exact (j.2.2 l).elim
        simp [l,r,h,self]
      have z := (e.ok _ v).2.2
      subst i; simp [z,r,live,v]
    have n := e.other i live inner h
    have non : i=t.root → b.isSome = false := by
      intro a;subst i
      cases b with
      | none => rfl
      | some y => exact (inner (fork_in (e.ok _ rfl).2.1)).elim
    simp only [live,n.1,n.2,h,decide_false,false_or,ne_eq,not_true_eq_false,
      true_and]
    grind
  have non : i=t.root → b.isSome = false := by
    intro a;subst i
    cases b with
    | none => rfl
    | some y => exact (live (e.fork (e.ok _ rfl).2.1)).elim
  simp only [live,h,false_and,false_or]
  grind
end ST.Branch
