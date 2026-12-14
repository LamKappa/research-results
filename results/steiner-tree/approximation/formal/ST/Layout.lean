import ST.Names
import ST.ExchangeTheorem
/-! Constant-size wires over port names. The only change to the
ordinary pair table is at the unpreferred child of a static star. -/
namespace ST
open KSum
structure Cell (V : Type) where
  up : V
  terminals : Finset V
  pair : V × V

abbrev MapOn (V : Type) := V → Cell V

namespace Branch
variable {V : Type} [DecidableEq V]

def divert (m : Mark) (y : V) : Option V := if m = .star then some y else none

/-- The parent of the global root is unused. -/
def Built (D : MapOn V) : Branch V → V → Option V → Prop
  | .leaf x,w,_ => (D x).up = w ∧ (D x).terminals = {x}
  | .node x m l _ r _,w,bend =>
    (D x).up = w ∧ (D x).terminals = l.leaves ∪ r.leaves ∧
    (D x).pair = (bend.getD l.anchor,r.anchor) ∧
    Built D l x none ∧ Built D r x (divert m l.anchor)

variable {D L : MapOn V} {t l r : Branch V} {v w : V} {bend : Option V}
    {a b : ℝ} {m : Mark}

theorem Built.up (q : Built D t w bend) : (D t.root).up = w := by cases t <;> exact q.1
theorem Built.term (q : Built D t w bend) : (D t.root).terminals = t.leaves := by
  cases t
  · exact q.2
  exact q.2.1

theorem Built.left (q : Built D (node v m l a r b) w bend) : Built D l v none := q.2.2.2.1
theorem Built.right (q : Built D (node v m l a r b) w bend) :
    Built D r v (divert m l.anchor) := q.2.2.2.2
theorem Built.pair (q : Built D (node v m l a r b) w bend) :
    (D v).pair = (bend.getD l.anchor,r.anchor) := q.2.2.1

theorem Built.adapt (q : Built D t w bend) (h : ∀ i ∈ t.names, L i = D i) :
    Built L t w bend := by
  induction t generalizing w bend with
  | leaf v => rw [Built,h v (Finset.mem_singleton_self _)];exact q
  | node v m l a r b il ir =>
    rw [Built,h v (Finset.mem_insert_self ..)]
    exact ⟨q.1,q.2.1,q.pair,il q.left (fun i hi =>
      h i (Finset.mem_insert_of_mem (Finset.mem_union_left _ hi))),
      ir q.right (fun i hi => h i (Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)))⟩

theorem Fresh.build (h : t.Fresh) (w : V) (bend : Option V) : ∃ D, Built D t w bend := by
  induction t generalizing w bend with
  | leaf v => exact ⟨fun i => ⟨w,{i},(i,i)⟩,rfl,rfl⟩
  | node v m l a r b il ir =>
    obtain ⟨P,p⟩ := il h.1 v none
    obtain ⟨Q,q⟩ := ir h.2.1 v (divert m l.anchor)
    let D := fun i => if i=v then
      Cell.mk w (l.leaves ∪ r.leaves) (bend.getD l.anchor,r.anchor)
      else if i ∈ l.names then P i else Q i
    have d : D v = ⟨w,l.leaves ∪ r.leaves,(bend.getD l.anchor,r.anchor)⟩ := by simp [D]
    refine ⟨D,?_⟩
    rw [Built,d]
    refine ⟨rfl,rfl,rfl,p.adapt ?_,q.adapt ?_⟩
    · intro i hi
      have ne : i≠v := fun e => h.left (e ▸ hi)
      simp [D,ne,hi]
    intro i hi
    have ne : i≠v := fun e => h.right (e ▸ hi)
    simp [D,ne,Finset.disjoint_right.mp h.split hi]

theorem Built.sub (q : Built D t w bend) {i} (h : i∈t.names) : (D i).terminals ⊆ t.leaves := by
  induction t generalizing w bend with
  | leaf v =>
    have : i=(leaf v).root := Finset.mem_singleton.mp h
    rw [this,q.term]
  | node v m l a r b il ir =>
    rcases Finset.mem_insert.mp h with rfl|s
    · rw [q.2.1,leaves]
    exact (Finset.mem_union.mp s).elim
      (fun p => (il q.left p).trans Finset.subset_union_left)
      (fun p => (ir q.right p).trans Finset.subset_union_right)

def wire (D : MapOn V) : Network V V := ⟨fun i => (D i).pair⟩
def treeMap (D : MapOn V) : Network V V := ⟨fun i => ((D i).up,i)⟩
def ink (D : MapOn V) (i v : V) := decide (v∈(D i).terminals)
def sheet (D : MapOn V) (t : Branch V) : Sheet V V := ⟨t.edges,ink D⟩
def startSet (D : MapOn V) (t : Branch V) : LiveSet V V := ⟨t.forks,wire D⟩
noncomputable def price (D : MapOn V) (q : V → V → ℝ) (i : V) : ℝ := q (D i).up i

theorem Built.off (q : Built D t w bend) {i x} (h : i ∈ t.names) (out : x ∉ t.leaves) :
    ink D i x = false := decide_eq_false (fun hu => out (q.sub h hu))

theorem Built.ink (q : Built D t w bend) (x) : Branch.ink D t.root x = decide (x ∈ t.leaves) :=
  by rw [Branch.ink,q.term]

theorem Built.head (q : Built D t w bend) : Branch.ink D t.root t.anchor = true :=
  by rw [q.ink];exact decide_eq_true t.anchor_in

theorem Built.inside (q : Built D t w bend) :
    ∀ i ∈ t.forks, ((D i).pair.1 ∈ t.leaves ∨ bend=some (D i).pair.1 ∧ i=t.root)
      ∧ (D i).pair.2 ∈ t.leaves := by
  induction t generalizing w bend with
  | leaf => simp [forks]
  | node v m l a r b il ir =>
    intro i hi
    rcases Finset.mem_insert.mp hi with e|h
    · subst i;rw [q.pair,leaves,root]
      cases bend with
      | none => exact ⟨.inl (Finset.mem_union_left _ l.anchor_in),Finset.mem_union_right _ r.anchor_in⟩
      | some => exact ⟨.inr ⟨rfl,rfl⟩,Finset.mem_union_right _ r.anchor_in⟩
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨k,n⟩ := il q.left i h
      exact ⟨.inl (Finset.mem_union_left _ (k.resolve_right (by simp))),Finset.mem_union_left _ n⟩
    obtain ⟨k,n⟩ := ir q.right i h
    refine ⟨.inl ?_,Finset.mem_union_right _ n⟩
    rcases k with y | ⟨y,_⟩
    · exact Finset.mem_union_right _ y
    unfold divert at y
    split at y
    · exact Finset.mem_union_left _ ((Option.some.inj y) ▸ l.anchor_in)
    contradiction

theorem Built.normal (q : Built D t w none) : internal (wire D) t.forks t.leaves :=
  fun i hi => ⟨(q.inside i hi).1.resolve_right (by simp),(q.inside i hi).2⟩

end Branch
end ST
