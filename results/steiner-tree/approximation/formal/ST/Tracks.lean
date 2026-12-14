import ST.Layout
/-! Both kinds of connection: the marked links span the sheet's leaves;
every pair of leaves is routed on its xor set of physical copies. -/
namespace ST
open KSum Physical

variable {V I R : Type} [DecidableEq I] [DecidableEq R]

def Covers (s : Sheet V R) (A : Network V R) (T : Finset V) :=
  ∀ F : Finset R, ∀ x ∈ T, ∀ y ∈ T,
    (∀ i ∈ s.rows, s.ink i x ≠ s.ink i y → i ∈ F) → Reach A F x y

def activeRows (s : Sheet V R) (g : LiveSet V I) :=
  s.rows.filter (fun r => (users s g r).Nonempty)

omit [DecidableEq I] [DecidableEq R] in
theorem active_sub (s : Sheet V R) (g : LiveSet V I) : activeRows s g ⊆ s.rows :=
  Finset.filter_subset ..

omit [DecidableEq I] in
theorem Covers.actual {s : Sheet V R} {A : Network V R} {T : Finset V}
    (h : Covers s A T) {g : LiveSet V I} (inside : internal g.net g.used T) :
    ∀ i ∈ g.used, Reach A (activeRows s g) (g.net.ends i).1 (g.net.ends i).2 := by
  intro i hi
  exact h _ _ (inside i hi).1 _ (inside i hi).2
    (fun r hr p => Finset.mem_filter.mpr ⟨hr,⟨i,mem_users.mpr ⟨hi,p⟩⟩⟩)

omit [DecidableEq I] [DecidableEq R] in
theorem active_bill (s : Sheet V R) (g : LiveSet V I) (c : R → ℝ) :
    ∑ r ∈ activeRows s g, c r = billed s g c := Finset.sum_filter ..

namespace Branch
variable [DecidableEq V] {D : MapOn V} {t : Branch V} {w : V} {bend : Option V}

theorem Built.gather (q : Built D t w bend) {J : Finset V} (sub : t.forks ⊆ J)
    (ext : ∀ x, bend=some x → Reach (wire D) J x t.anchor) :
    ∀ x ∈ t.leaves, Reach (wire D) J t.anchor x := by
  induction t generalizing w bend with
  | leaf v =>
    intro x hx
    rw [Finset.mem_singleton.mp hx];exact .refl
  | node v m l a r b il ir =>
    have arc : Reach (wire D) J (D v).pair.1 (D v).pair.2 :=
      step (G:=wire D) (sub (Finset.mem_insert_self v _))
    rw [q.pair] at arc
    have yz : Reach (wire D) J l.anchor r.anchor := by
      cases bend with
      | none => exact arc
      | some u => exact (rev (ext _ rfl)).trans arc
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact il q.left (fun _ z => sub (Finset.mem_insert_of_mem (Finset.mem_union_left _ z)))
        (by simp) x h
    refine yz.trans (ir q.right
      (fun _ z => sub (Finset.mem_insert_of_mem (Finset.mem_union_right _ z))) ?_ x h)
    intro u e
    unfold divert at e
    split at e
    · rwa [←Option.some.inj e]
    contradiction

theorem Built.spans (q : Built D t w none) : KSum.spans (wire D) t.forks t.leaves :=
  fun x hx y hy =>
    (rev (q.gather (Finset.Subset.refl _) (by simp) x hx)).trans
      (q.gather (Finset.Subset.refl _) (by simp) y hy)

theorem Built.arborescence (q : Built D t w none) (h : t.Fresh) :
    Forest (wire D) t.forks := by
  exact (spans_rank ⟨_,t.anchor_in⟩ q.normal (by have := h.size;omega)).mpr q.spans

theorem Built.down (q : Built D t w bend) {F : Finset V} {x y}
    (hx : x∈t.leaves) (hy : y∉t.leaves)
    (all : ∀ i ∈ t.names, Branch.ink D i x ≠ Branch.ink D i y → i ∈ F) :
    Reach (treeMap D) F w x := by
  induction t generalizing w bend with
  | leaf v =>
    have e : x = v := Finset.mem_singleton.mp hx
    have m := all _ (leaf v).root_in (by rw [q.ink,q.ink];simp [hx,hy])
    have a := step (G:=treeMap D) m
    change Reach (treeMap D) F (D (leaf v).root).up (leaf v).root at a
    rw [q.up] at a
    rwa [e]
  | node v m l a r b il ir =>
    have mem := all _ (node v m l a r b).root_in (by rw [q.ink,q.ink];simp [hx,hy])
    have edge : Reach (treeMap D) F w v := by
      rw [←q.up]; exact step (G:=treeMap D) mem
    apply edge.trans
    rcases Finset.mem_union.mp hx with j|j
    · exact il q.left j (fun h => hy (Finset.mem_union_left _ h))
        (fun i u => all i (Finset.mem_insert_of_mem (Finset.mem_union_left _ u)))
    exact ir q.right j (fun h => hy (Finset.mem_union_right _ h))
      (fun i u => all i (Finset.mem_insert_of_mem (Finset.mem_union_right _ u)))

theorem Built.covers (q : Built D t w bend) (h : t.Fresh) :
    Covers (sheet D t) (treeMap D) t.leaves := by
  intro F x hx y hy all
  induction t generalizing w bend with
  | leaf =>
    have eq := (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
    rw [eq]
  | node v m l a r b il ir =>
    have L := fun i (hi : i∈l.names) => all i (Finset.mem_union_left _ hi)
    have R := fun i (hi : i∈r.names) => all i (Finset.mem_union_right _ hi)
    rcases Finset.mem_union.mp hx with xl|xr <;> rcases Finset.mem_union.mp hy with yl|yr
    · exact il q.left h.1 xl yl fun i hi => L i (l.edges_sub hi)
    · exact (rev (q.left.down xl (Finset.disjoint_right.mp h.sep yr) L)).trans
        (q.right.down yr (Finset.disjoint_left.mp h.sep xl) (fun i hi k => R i hi k.symm))
    · exact (rev (q.right.down xr (Finset.disjoint_left.mp h.sep yl) R)).trans
        (q.left.down yl (Finset.disjoint_right.mp h.sep xr) (fun i hi k => L i hi k.symm))
    exact ir q.right h.2.1 xr yr fun i hi => R i (r.edges_sub hi)
end Branch
end ST
