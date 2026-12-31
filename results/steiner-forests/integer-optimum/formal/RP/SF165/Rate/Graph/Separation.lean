import RP.SF165.Rate.Graph.Kinds
import RP.SF165.Rate.Graph.Internal

namespace R65.Rate.Graph.Zone
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e i j : E}
  {Z : Zone G h} {r : Bool} {S : Finset V}

theorem across_not (c : Code G v) (ha : i ∈ Z.ports r) (hb : j ∈ Z.ports (!r)) :
    v i + v j ≠ v h := by
  intro he
  obtain ⟨hu,hv,_⟩ := c.buddy_sep he
  obtain ⟨k,_,hk,hm⟩ := port_partner c ha hu
  have e := c.unique (add_left_cancel (hm.trans he.symm))
  subst k
  exact opp_distinct c (show j ∈ Z.ports r by rw [hk];simp) hv hb

theorem full_flip (Z : Zone G h) (c : Code G v) (hl : Z.attached r S=∅) :
    Z.attached r (Z.nodes \ S) = Z.ports r := by rw [Z.side_split c,hl,sdiff_empty]
theorem empty_flip (Z : Zone G h) (c : Code G v) (hl : Z.attached r S=Z.ports r) :
    Z.attached r (Z.nodes \ S) = ∅ := by rw [Z.side_split c,hl,sdiff_self]; rfl

theorem split_or (c : Code G v) (hs : S ⊆ Z.nodes)
    (he : ∑ e ∈ Z.along S,v e = v h) :
    Z.Split S ∨ Z.Split (Z.nodes \ S) := by
  have ht := (accounts c hs).symm.trans he
  rcases Z.port_cases false S with a|a|⟨i,a⟩
  · rw [a,sum_empty,zero_add] at ht
    rcases Z.port_cases true S with b|b|⟨j,b⟩
    · rw [b,sum_empty] at ht; exact (c.nonzero h ht.symm).elim
    · exact .inr ⟨sdiff_subset,Z.full_flip c a,Z.empty_flip c b⟩
    rw [b.2.2,sum_singleton] at ht
    exact (b.2.1 (c.unique ht)).elim
  · rw [a,Z.port_sum c] at ht
    rcases Z.port_cases true S with b|b|⟨j,b⟩
    · exact .inl ⟨hs,a,b⟩
    · rw [b,Z.port_sum c,bits_add] at ht; exact (c.nonzero h ht.symm).elim
    rw [b.2.2,sum_singleton] at ht
    exact ((c.buddy_sep ht).1 rfl).elim
  rw [a.2.2,sum_singleton] at ht
  rcases Z.port_cases true S with b|b|⟨j,b⟩
  · rw [b,sum_empty,add_zero] at ht; exact (a.2.1 (c.unique ht)).elim
  · rw [b,Z.port_sum c] at ht; exact ((c.buddy_sep ht).2.1 rfl).elim
  rw [b.2.2,sum_singleton] at ht
  exact (across_not c a.1 b.1 ht).elim

theorem bridge_sides (c : Code G v) (hs : S ⊆ Z.nodes) (he : Z.along S = {e}) :
    ∃ i j,Z.Half false S i ∧ Z.Half true S j ∧ v e = v i+v j := by
  have hi := (mem_along.mp (show e ∈ Z.along S by rw [he];simp)).1
  have hn := inside_not c hi
  have ht := accounts c hs
  rw [he,sum_singleton] at ht
  have h₀ : v e ≠ 0 := c.nonzero _
  have h₁ : v e ≠ v h := fun t => hn (mem_rim.mpr (.inl (c.unique t)))
  have h₂ {i : E} {r : Bool} (hp : i ∈ Z.ports r) : v e ≠ v i :=
    fun t => hn ((c.unique t).symm ▸ port_rim c hp)
  have h₃ {i : E} {r : Bool} (hp : i ∈ Z.ports r) (hne : i ≠ h) : v e ≠ v h+v i := by
    obtain ⟨j,_,hj,hu⟩ := port_partner c hp hne
    rw [← hu,add_comm (v i+v j),add_self_cancel]
    exact h₂ (show j ∈ Z.ports r by rw [hj];simp)
  rcases Z.port_cases false S with a|a|⟨i,a⟩
  · rw [a,sum_empty,zero_add] at ht
    rcases Z.port_cases true S with b|b|⟨j,b⟩
    · rw [b,sum_empty] at ht; contradiction
    · rw [b,Z.port_sum c] at ht; contradiction
    rw [b.2.2,sum_singleton] at ht
    exact (h₂ b.1 ht).elim
  · rw [a,Z.port_sum c] at ht
    rcases Z.port_cases true S with b|b|⟨j,b⟩
    · rw [b,sum_empty,add_zero] at ht; contradiction
    · rw [b,Z.port_sum c,bits_add] at ht; contradiction
    rw [b.2.2,sum_singleton] at ht
    exact (h₃ b.1 b.2.1 ht).elim
  rw [a.2.2,sum_singleton] at ht
  rcases Z.port_cases true S with b|b|⟨j,b⟩
  · rw [b,sum_empty,add_zero] at ht; exact (h₂ a.1 ht).elim
  · rw [b,Z.port_sum c,add_comm] at ht; exact (h₃ a.1 a.2.1 ht).elim
  rw [b.2.2,sum_singleton] at ht
  exact ⟨i,j,a,b,ht⟩

end
end R65.Rate.Graph.Zone
