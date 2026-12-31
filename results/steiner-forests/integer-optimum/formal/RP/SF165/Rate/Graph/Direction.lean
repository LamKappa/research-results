import RP.SF165.Rate.Graph.Orders

/-! A local cut whose label is one complementary direction isolates
precisely that port, possibly after complementing the local shore. -/
namespace R65.Rate.Graph.Zone
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {X E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq X]
  [DecidableEq E] [Fintype E] {G : Ends X E} {v : E → M}
  {h i j k : E} {Z : Zone G h} {r : Bool} {S : Finset X}

theorem Half.buddy (hs : Z.Half r S i) (c : Code G v) : Buddy v h i := by
  obtain ⟨j,_,_,he⟩ := port_partner c hs.1 hs.2.1
  exact ⟨j,he⟩

theorem to_isolated (c : Code G v) (hs : S ⊆ Z.nodes) (hi : Z.Half r S i)
    (hk : Buddy v h k) (he : ∑ e ∈ Z.along S,v e = v k) :
    ∃ T,Z.Isolated r k T ∧ Z.along T = Z.along S := by
  rcases Z.port_cases (!r) S with ho|ho|⟨j,hj⟩
  · have hx : Z.Isolated r i S := ⟨hs,hi,ho⟩
    have eq := c.unique ((hx.label c).symm.trans he)
    subst k
    exact ⟨S,hx,rfl⟩
  · obtain ⟨j,hj,_⟩ := other_half c hi
    have hx : Z.Isolated r j (Z.nodes \ S) := ⟨sdiff_subset,hj,Z.empty_flip c ho⟩
    have ht := hx.label c
    rw [Z.along_flip,he] at ht
    have eq := c.unique ht
    subst j
    exact ⟨_,hx,Z.along_flip _⟩
  obtain ⟨f,_,hw,_⟩ := c.toggle h
  have hp := hw i (hi.buddy c)
  have hq := hw j (hj.buddy c)
  have hh := congrArg f ((accounts c hs).symm.trans he)
  have h₁ := hi.2.2
  have h₂ := hj.2.2
  cases r <;> simp only [Bool.not_false,Bool.not_true] at h₂
  · rw [h₁,h₂,sum_singleton,sum_singleton,map_add,hp,hq,hw _ hk,bits_add] at hh
    exact (zero_ne_one hh).elim
  rw [h₂,h₁,sum_singleton,sum_singleton,map_add,hp,hq,hw _ hk,bits_add] at hh
  exact (zero_ne_one hh).elim

theorem isolate_direction (c : Code G v) (hs : S ⊆ Z.nodes) (hk : Buddy v h k)
    (he : ∑ e ∈ Z.along S,v e = v k) :
    ∃ r T,Z.Isolated r k T ∧ Z.along T = Z.along S := by
  have he' := (accounts c hs).symm.trans he
  have h₀ : (0:M) ≠ v k := Ne.symm (c.nonzero k)
  have h₁ : v h ≠ v k := by
    obtain ⟨_,hu⟩ := hk
    exact fun he => (c.buddy_sep hu).1 (c.unique he.symm)
  rcases Z.port_cases false S with a|a|⟨i,a⟩
  · rw [a,sum_empty,zero_add] at he'
    rcases Z.port_cases true S with b|b|⟨j,b⟩
    · rw [b,sum_empty] at he';contradiction
    · rw [b,Z.port_sum c] at he';contradiction
    exact ⟨true,to_isolated c hs b hk he⟩
  · rw [a,Z.port_sum c] at he'
    rcases Z.port_cases true S with b|b|⟨j,b⟩
    · rw [b,sum_empty,add_zero] at he';contradiction
    · rw [b,Z.port_sum c,bits_add] at he';contradiction
    exact ⟨true,to_isolated c hs b hk he⟩
  exact ⟨false,to_isolated c hs a hk he⟩

end
end R65.Rate.Graph.Zone
