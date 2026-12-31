import RP.SF165.Rate.Graph.Boundary

namespace R65.Rate.Graph.Zone
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e : E}
  {Z : Zone G h} {r : Bool} {S : Finset V}

def Half (Z : Zone G h) (r : Bool) (S : Finset V) (e : E) : Prop :=
  e ∈ Z.ports r ∧ e ≠ h ∧ Z.attached r S = {e}

theorem port_h {Z : Zone G h} (he : h ∈ Z.ports r) : Z.ports r = {h} := by
  rcases Z.port_form r with eq|⟨s,_,eq⟩
  · exact eq
  simp [eq] at he

theorem port_partner (c : Code G v) (he : e ∈ Z.ports r) (hn : e ≠ h) :
    ∃ j,e ≠ j ∧ Z.ports r = {e,j} ∧ v e + v j = v h := by
  rcases Z.port_form r with eq|⟨s,hs,eq⟩
  · exact (hn (mem_singleton.mp (eq ▸ he))).elim
  rw [eq] at he ⊢
  exact c.wall_partner hs he

theorem other_half (c : Code G v) (hp : Z.Half r S e) :
    ∃ j, Z.Half r (Z.nodes \ S) j ∧ v e + v j = v h := by
  obtain ⟨j,hj,hu,he⟩ := port_partner c hp.1 hp.2.1
  refine ⟨j,⟨by rw [hu]; simp,(c.buddy_sep he).2.1,?_⟩,he⟩
  rw [Z.side_split c,hu,hp.2.2]
  ext i
  simp only [mem_sdiff,mem_singleton,mem_insert]
  by_cases hi : i=e
  · subst i; simp [hj]
  simp [hi]

theorem port_cases (Z : Zone G h) (r : Bool) (S : Finset V) :
    Z.attached r S = ∅ ∨ Z.attached r S = Z.ports r ∨ ∃ e,Z.Half r S e := by
  by_cases he : Z.attached r S = ∅
  · exact .inl he
  by_cases hf : Z.attached r S = Z.ports r
  · exact .inr (.inl hf)
  have hn := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hs := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨show Z.attached r S ⊆ Z.ports r from filter_subset ..,hf⟩)
  have hc : (Z.attached r S).card = 1 := by
    rcases Z.port_count r with h|h <;> omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hc
  have hu := (mem_attached.mp (show i ∈ Z.attached r S by rw [hi];simp)).1
  refine .inr (.inr ⟨i,hu,?_,hi⟩)
  intro e; subst i;exact hf (hi.trans (port_h hu).symm)

theorem opp_distinct (c : Code G v) (he : e ∈ Z.ports r) (hn : e ≠ h)
    (ho : e ∈ Z.ports (!r)) : False := by
  cases r
  · exact Z.separate c hn ((Z.left_mem hn).mp he) ((Z.right_mem hn).mp ho)
  exact Z.separate c hn ((Z.left_mem hn).mp ho) ((Z.right_mem hn).mp he)

theorem split_card (Z : Zone G h) (c : Code G v) (r : Bool) (S : Finset V) :
    (Z.attached r (Z.nodes \ S)).card + (Z.attached r S).card = (Z.ports r).card := by
  rw [Z.side_split c]
  exact card_sdiff_add_card_eq_card (filter_subset ..)

theorem connected (c : Code G v) (hs : S ⊆ Z.nodes)
    (h₁ : S.Nonempty) (h₂ : (Z.nodes \ S).Nonempty) : (Z.along S).Nonempty := by
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  have hxy := Z.nodes_sub (hs hx)
  have hy' := Z.nodes_sub (mem_sdiff.mp hy).1
  have h₃ := c.mincut ⟨x,hxy,hx⟩ ⟨y,hy',(mem_sdiff.mp hy).2⟩
  have h₄ := c.mincut (S:=Z.nodes \ S) ⟨y,hy',hy⟩ ⟨x,hxy,by simp [hx]⟩
  have h₅ := h₃.trans (card_le c hs)
  have h₆ := h₄.trans (card_le c sdiff_subset)
  rw [Z.along_flip] at h₆
  have hl := Z.split_card c false S
  have hr := Z.split_card c true S
  have a := Z.port_count false
  have b := Z.port_count true
  apply card_pos.mp
  omega

theorem if_H (c : Code G v) (he : ∑ i ∈ Z.along S,v i = v h) :
    3 ≤ (Z.along S).card := by
  by_contra! hlt
  rcases (Z.along S).eq_empty_or_nonempty with h₀|hne
  · rw [h₀,sum_empty] at he; exact c.nonzero _ he.symm
  have hp := card_pos.mpr hne
  rcases (show (Z.along S).card = 1 ∨ (Z.along S).card = 2 by omega) with h₁|h₂
  · obtain ⟨i,hi⟩ := card_eq_one.mp h₁
    rw [hi,sum_singleton] at he
    exact (mem_inside.mp (mem_along.mp (show i ∈ Z.along S by rw [hi];simp)).1).1 (c.unique he)
  obtain ⟨i,j,hn,hi⟩ := card_eq_two.mp h₂
  rw [hi,sum_pair hn] at he
  have hx := (mem_along.mp (show i ∈ Z.along S by rw [hi];simp)).1
  exact inside_not c hx (mem_rim.mpr (.inr ⟨j,he⟩))

theorem if_port (c : Code G v) (hp : e ∈ Z.ports r)
    (he : ∑ i ∈ Z.along S, v i = v e) : 2 ≤ (Z.along S).card := by
  by_contra! hlt
  rcases (Z.along S).eq_empty_or_nonempty with h₀|hne
  · rw [h₀,sum_empty] at he; exact c.nonzero _ he.symm
  have hn := card_pos.mpr hne
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (Z.along S).card = 1 by omega)
  rw [hi,sum_singleton] at he
  have hx := (mem_along.mp (show i ∈ Z.along S by rw [hi];simp)).1
  exact inside_not c hx ((c.unique he).symm ▸ port_rim c hp)

end
end R65.Rate.Graph.Zone
