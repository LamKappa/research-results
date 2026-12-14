import ST.Fund

/-! The prefix of an anchor path is a literal list of witness IDs.
It is preserved across branches with repeated physical vertices. -/
namespace ST.Branch
variable {V : Type}

def trail : Branch V → List V
  | .leaf v => [v]
  | .node v _ l _ _ _ => v::l.trail

def runners : Branch V → List V
  | .leaf _ => []
  | .node v _ l _ _ _ => v::l.runners

def alternate : Branch V → V
  | .leaf v => v
  | .node _ _ _ _ r _ => r.anchor

def halo : Branch V → List V
  | .leaf v => [v]
  | .node v _ l _ r _ => v::(l.trail ++ r.trail)

def guards (i : ℕ) : Branch V → List V
  | .leaf _ => []
  | .node _ _ _ _ r _ => r.runners.take i

variable [DecidableEq V] {w : World V} {D : MapOn V} {l r t : Branch V}
    {u v : V} {m : Mark} {x : V} {b : Option V}

theorem alt_in (t : Branch V) : t.alternate ∈ t.leaves := by
  cases t
  · exact Finset.mem_singleton_self _
  exact Finset.mem_union_right _ (anchor_in _)

theorem alt_name (t : Branch V) : t.alternate ∈ t.names := t.leaves_sub t.alt_in

theorem trail_in (h : x ∈ t.trail) : x∈t.names := by
  induction t with
  | leaf => exact List.mem_singleton.mp h ▸ Finset.mem_singleton_self _
  | node v _ l _ r _ il _ =>
    rw [names,Finset.mem_insert]
    exact (List.mem_cons.mp h).imp_right fun z => Finset.mem_union_left _ (il z)

theorem halo_in (h : x∈t.halo) : x∈t.names := by
  cases t with
  | leaf => exact Finset.mem_singleton.mpr (List.mem_singleton.mp h)
  | node v _ l _ r _ =>
    rw [names,Finset.mem_insert]
    rcases List.mem_cons.mp h with h|h
    · exact .inl h
    exact .inr (Finset.mem_union.mpr ((List.mem_append.mp h).imp trail_in trail_in))

theorem runner_in (h : x∈t.runners) : x∈t.forks := by
  induction t with
  | leaf => simp [runners] at h
  | node v _ l _ r _ il _ =>
    rw [forks,Finset.mem_insert]
    exact (List.mem_cons.mp h).imp_right fun z => Finset.mem_union_left _ (il z)

theorem Fresh.trail_nd (h : t.Fresh) : t.trail.Nodup := by
  induction t with
  | leaf => simp [trail]
  | node v m l a r b il _ =>
    exact List.nodup_cons.mpr ⟨fun z => h.left (trail_in z),il h.1⟩

theorem Fresh.halo_nd (h : t.Fresh) : t.halo.Nodup := by
  cases t with
  | leaf => simp [halo]
  | node v m l a r b =>
    apply List.nodup_cons.mpr
    refine ⟨fun z => ?_,List.nodup_append.mpr ⟨h.1.trail_nd,h.2.1.trail_nd,?_⟩⟩
    · rcases List.mem_append.mp z with z|z
      · exact h.left (trail_in z)
      exact h.right (trail_in z)
    intro i hi j h' eq; subst j
    exact Finset.disjoint_left.mp h.split (trail_in hi) (trail_in h')

omit [DecidableEq V] in
theorem guards_le (i) (t : Branch V) : (t.guards i).length ≤ i := by
  cases t <;> simp [guards]

theorem Built.away_trail (z : Built D t u b) (h : t.Fresh) (hx : x ∈ t.names) :
    Branch.ink D x t.anchor = true ↔ x∈t.trail := by
  induction t generalizing u b with
  | leaf v =>
    have e : x=(leaf v).root := Finset.mem_singleton.mp hx
    rw [e,z.head];simp [trail,root]
  | node v m l a r d il _ =>
    rw [trail,List.mem_cons,anchor]
    rcases Finset.mem_insert.mp hx with eq|hx
    · subst x
      exact iff_of_true z.head (Or.inl rfl)
    rcases Finset.mem_union.mp hx with k|k
    · rw [il z.left h.1 k,or_iff_right (show x≠v from fun e => h.left (e ▸ k))]
    rw [z.right.off k h.l_out]
    have n : x≠v := fun e => h.right (e ▸ k)
    have nt : x∉l.trail := fun e => Finset.disjoint_right.mp h.split k (trail_in e)
    simp [n,nt]

theorem Built.out_halo (z : Built D t u b) (h : t.Fresh)
    (hx : x ∈ t.names) (n : x∉t.halo) :
    Branch.ink D x t.anchor = false ∧ Branch.ink D x t.alternate = false := by
  cases t with
  | leaf v =>
    exact (n (List.mem_singleton.mpr (Finset.mem_singleton.mp hx))).elim
  | node v m l a r d =>
    rw [halo,List.mem_cons,List.mem_append,not_or,not_or] at n
    rw [anchor,alternate]
    rcases Finset.mem_union.mp ((Finset.mem_insert.mp hx).resolve_left n.1) with k | k
    · exact ⟨Bool.eq_false_iff.mpr (mt (z.left.away_trail h.1 k).mp n.2.1),z.left.off k h.r_out⟩
    exact ⟨z.right.off k h.l_out,Bool.eq_false_iff.mpr (mt (z.right.away_trail h.2.1 k).mp n.2.2)⟩
end ST.Branch
