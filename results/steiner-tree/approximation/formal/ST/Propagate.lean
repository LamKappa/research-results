import ST.Context
namespace ST.Branch
variable {V : Type} [DecidableEq V]
    {w : World V} {v u : V} {l r t : Branch V} {b : Option V} {A : Finset V}
    {m : Mark} {p q : ℝ}

def leftIn (v z : V) (m : Mark) (b : Option V) (A : Finset V) : Finset V :=
  let K := if b.isSome then A else insert v A
  if m=.star then insert z K else K

theorem left_mem {i z : V} :
    i ∈ leftIn v z m b A ↔ i∈A ∨ (i=v ∧ b=none) ∨ (i=z ∧ m=.star) := by
  unfold leftIn;cases b <;> by_cases e : m=.star <;> simp [e] <;> grind

namespace Entry
variable (e : Entry w (node v m l p r q) u b A)
include e

theorem star {k : Mark} (s : m=k) (h : k=.star) : r.Fork ∧ r.ready := by
  have i := e.legal.2.2.2
  rw [s,h] at i
  exact ⟨i.2.2,i.2.1⟩

theorem bent (h : b.isSome) : m=.ordinary := by
  cases b with
  | none => contradiction
  | some y => exact (e.ok y rfl).1.1

theorem offroot : (w.map v).pair.1 ∉ r.leaves := by
  rw [e.built.pair]
  cases b with
  | none => exact e.fresh.l_out
  | some y => exact fun t => (e.ok y rfl).2.2 (Finset.mem_union_right _ t)

theorem right : Entry w r v (divert m l.anchor) {v} := by
  have out := e.fresh.right
  have f := e.fresh
  refine ⟨f.2.1,e.legal.2.1,e.built.right,?_,e.split.2,
    r.edges_sub.trans (Finset.subset_union_right.trans e.rows),e.unif.2,
    Finset.singleton_subset_iff.mpr e.used,by simpa,?_,?_⟩
  · intro y h
    unfold divert at h
    split at h
    · rename_i s
      have z := e.star rfl s
      exact ⟨z.2,z.1,(Option.some.inj h) ▸ f.l_out⟩
    contradiction
  · intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact .inr ⟨e.offroot,by rw [e.built.pair]⟩
  intro i hi unused n
  by_cases il : i ∈ l.forks
  · obtain ⟨a,k⟩ := e.built.left.normal i il
    exact ⟨Finset.disjoint_left.mp f.sep a,Finset.disjoint_left.mp f.sep k⟩
  by_cases ext : i ∈ A
  · exact (e.from_sibling ext).2
  have h : i ∉ (node v m l p r q).forks := by
    simpa [forks,unused,il] using n
  have t := e.other i hi h ext
  exact ⟨fun a => t.1 (Finset.mem_union_right _ a),fun b => t.2 (Finset.mem_union_right _ b)⟩

theorem left_dis : Disjoint (leftIn v r.root m b A) l.names := by
  apply Finset.disjoint_left.mpr
  intro i hi k
  rcases left_mem.mp hi with z|⟨rfl,_⟩|⟨rfl,_⟩
  · exact Finset.disjoint_left.mp e.dis z (Finset.mem_insert_of_mem (Finset.mem_union_left _ k))
  · exact e.fresh.left k
  exact Finset.disjoint_right.mp e.fresh.split r.root_in k

theorem left_touch {i} (inp : i∈leftIn v r.root m b A) :
    i∈w.links ∧ Enters w.map l i := by
  rcases left_mem.mp inp with z|⟨rfl,h⟩|⟨rfl,h⟩
  · exact ⟨e.incoming z,(e.from_sibling z).1⟩
  · exact ⟨e.used,.inl (by rw [e.built.pair,h];exact ⟨rfl,e.fresh.r_out⟩)⟩
  have fork := (e.star rfl h).1
  refine ⟨e.right.fork fork,.inl ?_⟩
  have y := e.built.right
  rw [divert,ite_eq_left h] at y
  have nr := y.inside r.root (fork_in fork)
  refine ⟨?_,Finset.disjoint_right.mp e.fresh.sep nr.2⟩
  cases r with
  | leaf => exact fork.elim
  | node => rw [root,y.pair]; rfl

theorem left : Entry w l v none (leftIn v r.root m b A) := by
  refine ⟨e.fresh.1,e.legal.1,e.built.left,by simp,e.split.1,
    l.edges_sub.trans (Finset.subset_union_left.trans e.rows),e.unif.1,
    fun _ h => (e.left_touch h).1,e.left_dis,fun _ h => (e.left_touch h).2,?_⟩
  intro i hi unused no
  rw [left_mem] at no
  by_cases self : i=v
  · subst i
    have n : b≠none := fun h => no (.inr (.inl ⟨rfl,h⟩))
    rw [Away,e.built.pair]
    cases b with
    | none => contradiction
    | some y => exact ⟨fun a => (e.ok _ rfl).2.2 (Finset.mem_union_left _ a),e.fresh.r_out⟩
  by_cases z : i∈r.forks
  · obtain ⟨a,d⟩ := e.built.right.inside i z
    refine ⟨?_,Finset.disjoint_right.mp e.fresh.sep d⟩
    rcases a with a | ⟨h,k⟩
    · exact Finset.disjoint_right.mp e.fresh.sep a
    unfold divert at h
    split at h
    · exact (no (.inr (.inr ⟨k,by assumption⟩))).elim
    contradiction
  have h : i ∉ (node v m l p r q).forks := by simp [forks,unused,z,self]
  have t := e.other i hi h (fun a => no (.inl a))
  exact ⟨fun a => t.1 (Finset.mem_union_left _ a),fun b => t.2 (Finset.mem_union_left _ b)⟩

theorem card_left {k : ℕ} (h : A.card = k+b.isSome.toNat) :
    (leftIn v r.root m b A).card = m.leftLoad k := by
  have nv : v ∉ A := e.missing
  have nr : r.root ∉ A := Finset.disjoint_right.mp e.dis
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ r.root_in))
  have ne : r.root ≠ v := fun eq => e.fresh.right (eq ▸ r.root_in)
  cases b <;> by_cases z : m=.star <;>
    simp [leftIn,Mark.leftLoad,z,Finset.card_insert_of_notMem,nv,ne,nr] at h ⊢ <;> omega

end Entry
end ST.Branch
