import ST.Initial
/-! Nodes are occurrence names in an abstract port set. The assignment to
physical vertices need not be injective, even on adjacent internal nodes. -/
namespace ST.Branch
open KSum

variable {V : Type} [DecidableEq V]

def names : Branch V → Finset V
  | .leaf v => {v}
  | .node v _ l _ r _ => insert v (l.names ∪ r.names)

def leaves : Branch V → Finset V
  | .leaf v => {v}
  | .node _ _ l _ r _ => l.leaves ∪ r.leaves

def forks : Branch V → Finset V
  | .leaf _ => ∅
  | .node v _ l _ r _ => insert v (l.forks ∪ r.forks)

/-- Charged rows, identified by their child endpoint. -/
def edges : Branch V → Finset V
  | .leaf _ => ∅
  | .node _ _ l _ r _ => l.names ∪ r.names

def Fresh : Branch V → Prop
  | .leaf _ => True
  | .node v _ l _ r _ =>
    l.Fresh ∧ r.Fresh ∧ v ∉ l.names ∧ v ∉ r.names ∧ Disjoint l.names r.names

def Prices (q : V → V → ℝ) : Branch V → Prop
  | .leaf _ => True
  | .node v _ l a r b =>
    a = q v l.root ∧ b = q v r.root ∧ l.Prices q ∧ r.Prices q

variable {v : V} {m : Mark} {l r t t' : Branch V} {a b : ℝ} {q : V → V → ℝ}

theorem names_eq (t : Branch V) : t.names = insert t.root t.edges := by
  cases t <;> rfl

theorem root_in (t : Branch V) : t.root ∈ t.names := by rw [names_eq];simp

theorem edges_sub (t : Branch V) : t.edges ⊆ t.names := by
  rw [names_eq];exact Finset.subset_insert ..

theorem leaves_sub (t : Branch V) : t.leaves ⊆ t.names := by
  induction t with
  | leaf => exact Finset.Subset.refl _
  | node _ _ _ _ _ _ il ir =>
    exact (Finset.union_subset_union il ir).trans (Finset.subset_insert ..)

theorem forks_sub (t : Branch V) : t.forks ⊆ t.names := by
  induction t with
  | leaf => exact Finset.empty_subset _
  | node _ _ _ _ _ _ il ir => exact Finset.insert_subset_insert _ (Finset.union_subset_union il ir)

theorem anchor_in (t : Branch V) : t.anchor ∈ t.leaves := by
  induction t with
  | leaf => exact Finset.mem_singleton_self _
  | node _ _ _ _ _ _ il _ => exact Finset.mem_union_left _ il

theorem anchor_name (t : Branch V) : t.anchor ∈ t.names := t.leaves_sub t.anchor_in

theorem fork_in (h : t.Fork) : t.root ∈ t.forks := by
  cases t
  · exact h.elim
  exact Finset.mem_insert_self ..

theorem in_fork (h : t.root ∈ t.forks) : t.Fork := by
  cases t
  · exact (Finset.notMem_empty _ h).elim
  exact trivial

theorem Similar.names_eq (e : t.Similar t') : t.names = t'.names := by
  induction e with
  | leaf => rfl
  | node _ _ x y => rw [names,names,x,y]
  | swap _ _ x y => rw [names,names,x,y,Finset.union_comm]

theorem Similar.leaves_eq (e : t.Similar t') : t.leaves = t'.leaves := by
  induction e with
  | leaf => rfl
  | node _ _ x y => rw [leaves,leaves,x,y]
  | swap _ _ x y => rw [leaves,leaves,x,y,Finset.union_comm]

omit [DecidableEq V] in
theorem Similar.root_eq (e : t.Similar t') : t.root = t'.root := by cases e <;> rfl

theorem Similar.fresh (e : t.Similar t') (h : t.Fresh) : t'.Fresh := by
  induction e with
  | leaf => exact trivial
  | node f g x y =>
    obtain ⟨l,r,a,b,d⟩ := h
    rw [Fresh,←f.names_eq,←g.names_eq]
    exact ⟨x l,y r,a,b,d⟩
  | swap f g x y =>
    obtain ⟨l,r,a,b,d⟩ := h
    rw [Fresh,←f.names_eq,←g.names_eq]
    exact ⟨y r,x l,b,a,d.symm⟩

omit [DecidableEq V] in
theorem Similar.prices (e : t.Similar t') (h : t.Prices q) : t'.Prices q := by
  induction e with
  | leaf => exact trivial
  | node f g x y =>
    rw [Prices,←f.root_eq,←g.root_eq]
    exact ⟨h.1,h.2.1,x h.2.2.1,y h.2.2.2⟩
  | swap f g x y =>
    rw [Prices,←f.root_eq,←g.root_eq]
    exact ⟨h.2.1,h.1,y h.2.2.2,x h.2.2.1⟩

omit [DecidableEq V] in
theorem Prices.pos (e : t.Prices q) (h : ∀ x y, 0 ≤ q x y) : t.Pos := by
  induction t with
  | leaf => exact trivial
  | node _ _ _ _ _ _ x y =>
    rw [Pos,e.1,e.2.1]
    exact ⟨x e.2.2.1,h _ _,y e.2.2.2,h _ _⟩

namespace Fresh
theorem left (h : (node v m l a r b).Fresh) : v ∉ l.names := h.2.2.1
theorem right (h : (node v m l a r b).Fresh) : v ∉ r.names := h.2.2.2.1
theorem split (h : (node v m l a r b).Fresh) : Disjoint l.names r.names := h.2.2.2.2
theorem sep (h : (node v m l a r b).Fresh) : Disjoint l.leaves r.leaves :=
  h.split.mono l.leaves_sub r.leaves_sub
theorem fork_sep (h : (node v m l a r b).Fresh) : Disjoint l.forks r.forks :=
  h.split.mono l.forks_sub r.forks_sub
theorem l_out (h : (node v m l a r b).Fresh) : l.anchor ∉ r.leaves :=
  Finset.disjoint_left.mp h.sep l.anchor_in
theorem r_out (h : (node v m l a r b).Fresh) : r.anchor ∉ l.leaves :=
  Finset.disjoint_right.mp h.sep r.anchor_in
theorem root_out (h : t.Fresh) : t.root ∉ t.edges := by
  cases t with
  | leaf => exact Finset.notMem_empty _
  | node => exact fun u => (Finset.mem_union.mp u).elim h.left h.right

theorem size (h : t.Fresh) : t.forks.card+1=t.leaves.card := by
  induction t with
  | leaf => simp [leaves,forks]
  | node v m l a r b il ir =>
    have n : v ∉ l.forks ∪ r.forks :=
      fun z => (Finset.mem_union.mp z).elim
        (fun u => h.left (l.forks_sub u)) (fun u => h.right (r.forks_sub u))
    rw [forks,Finset.card_insert_of_notMem n,Finset.card_union_of_disjoint h.fork_sep,
      leaves,Finset.card_union_of_disjoint h.sep]
    have L := il h.1
    have R := ir h.2.1
    omega

end Fresh
end ST.Branch
