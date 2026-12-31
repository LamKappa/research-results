import DD.Shorten
/-! Put the nearest child first, preferring a leaf at a tied fork.
Sums, the simultaneous table and the multiset of labels are preserved. -/
namespace DD.Twig
open KSum Finset
variable {V : Type}

def Before (i : BTree V) (a : ℝ) (j : BTree V) (b : ℝ) :=
  a+i.near ≤ b+j.near ∧ (a+i.near = b+j.near → Inner i → Inner j)

def Sorted : BTree V → Prop
  | .tip _ => True
  | .fork _ i a j b => Sorted i ∧ Sorted j ∧ Before i a j b

theorem before_cases (i : BTree V) (a : ℝ) (j : BTree V) (b : ℝ) :
    Before i a j b ∨ Before j b i a := by
  rcases lt_trichotomy (a+i.near) (b+j.near) with h|h|h
  · exact Or.inl ⟨h.le,fun e => (h.ne e).elim⟩
  · by_cases e : Inner j
    · exact Or.inl ⟨h.le,fun _ _ => e⟩
    · exact Or.inr ⟨h.ge,fun _ hj => (e hj).elim⟩
  exact Or.inr ⟨h.le,fun e => (h.ne e).elim⟩

theorem near_first {v : V} {i j : BTree V} {a b : ℝ} (h : Sorted (.fork v i a j b)) :
    (BTree.fork v i a j b).near = a+i.near := min_eq_left h.2.2.1

theorem rep_first {v : V} {i j : BTree V} {a b : ℝ} (h : Sorted (.fork v i a j b)) :
    (BTree.fork v i a j b).rep = i.rep := by
  rw [BTree.rep,ite_eq_left h.2.2.1]

variable [DecidableEq V]
theorem sort (t : BTree V) (h : t.Nonneg) :
    ∃ t' : BTree V, Sorted t' ∧ t'.Nonneg ∧ t'.labels.Perm t.labels ∧
      t'.cost = t.cost ∧ ∀ R U, table R U t' = table R U t := by
  induction t with
  | tip v => exact ⟨.tip v,trivial,trivial,.refl _,rfl,fun _ _ => rfl⟩
  | fork v i a j b il ir =>
    obtain ⟨hi,ha,hj,hb⟩ := h
    obtain ⟨l,sl,hl,pl,cl,tl⟩ := il hi
    obtain ⟨r,sr,hr,pr,cr,tr⟩ := ir hj
    rcases before_cases l a r b with le|le
    · refine ⟨.fork v l a r b,⟨sl,sr,le⟩,⟨hl,ha,hr,hb⟩,pl.append pr,?_,?_⟩
      · simp [BTree.cost,cl,cr]
      · intro R U; rw [table,table,tl,tr]
    · refine ⟨.fork v r b l a,⟨sr,sl,le⟩,⟨hr,hb,hl,ha⟩,
        (pr.append pl).trans List.perm_append_comm,?_,?_⟩
      · simp only [BTree.cost,cl,cr];ring
      · intro R U; rw [table,table,tr,tl,Port.join_comm]
end DD.Twig
