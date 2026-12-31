import RP.SF165.Rate.Graph.Orders
import RP.SF165.Rate.Graph.LocalCuts

/-! C18 quota, first alternative. The four distinct labels actually
constitute a cut. A cut through h with no wall edge and at most three
other edges has three non-bridge edges on one separating minimum cut. -/
namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {X E M : Type} [AddCommGroup M] [Module Bit M]
  [DecidableEq X] [DecidableEq E] [Fintype E] {G : Ends X E} {v : E → M}
  {h i j k : E} {W : Submodule Bit M} {Ask : M → Prop} {p : Selection G h}

theorem Strong.outside (hs : Strong G h i) (c : Code G v) :
    v i ∉ whole v h := by
  obtain ⟨Z,hz⟩ := hs
  exact fun hi => Zone.no_bridge_high c ⟨hz.inner,hi⟩ hz

theorem Strong.admitted (hs : Strong G h i) : Admissible G h v W p i := by
  obtain ⟨Z,hz⟩ := hs
  exact ⟨Z,.inl hz⟩

theorem Strong.share (hs : Strong G h i) : shares G h i=2 :=
  ite_eq_left hs

theorem share_min (G : Ends X E) (h i : E) : 1 ≤ shares G h i := by
  unfold shares
  split <;> decide

omit [Fintype E] [DecidableEq E] in
theorem triangle_distinct (h₁ : i ≠ h) (h₂ : j ≠ h) (h₃ : k ≠ h)
    (c : Function.Injective v) (he : v i + v j + v k = v h) :
    i ≠ j ∧ j ≠ k ∧ i ≠ k := by
  constructor
  · intro e;subst j;rw [bits_add,zero_add] at he
    exact h₃ (c he)
  constructor
  · intro e;subst k;rw [add_assoc,bits_add,add_zero] at he
    exact h₁ (c he)
  intro e;subst k;rw [add_comm,add_self_cancel] at he
  exact h₂ (c he)

theorem Code.bare_triple (c : Code G v) (h₁ : i ≠ h) (h₂ : j ≠ h) (h₃ : k ≠ h)
    (he : v i + v j + v k = v h)
    (hi : ¬Buddy v h i) (hj : ¬Buddy v h j) (hk : ¬Buddy v h k) :
    Strong G h i ∧ Strong G h j ∧ Strong G h k := by
  obtain ⟨hij,hjk,hik⟩ := triangle_distinct h₁ h₂ h₃ c.unique he
  have hm : h ∉ ({i,j,k} : Finset E) := by simp [Ne.symm h₁,Ne.symm h₂,Ne.symm h₃]
  have hm' : i ∉ ({j,k} : Finset E) := by simp [hij,hik]
  have hz : ∑ e ∈ ({h,i,j,k} : Finset E),v e=0 := by
    rw [sum_insert hm,sum_insert hm',sum_pair hjk,← add_assoc (v i),he,bits_add]
  obtain ⟨S,_,hc⟩ := c.cuts hz
  have hb : Bare v h (G.cut S) := by
    intro e he'
    rw [hc,mem_insert,mem_insert,mem_insert,mem_singleton] at he'
    rcases he' with rfl|rfl|rfl|rfl
    · exact fun ⟨_,h'⟩ => (c.buddy_sep h').1 rfl
    · exact hi
    · exact hj
    exact hk
  have ha : visible v h (G.cut S) ⊆ ({i,j,k} : Finset E) := by
    intro e he'
    have hx := (visible_mem.mp he').1
    rw [hc,mem_insert] at hx
    exact hx.resolve_left (fun t => visible_not_rim he' (mem_rim.mpr (.inl t)))
  have hq : ({i,j,k} : Finset E).card=3 := by rw [card_insert_of_notMem hm',card_pair hjk]
  obtain ⟨hm'',hw⟩ := bare_h c hb ((card_le_card ha).trans_eq hq)
    (hc.symm ▸ mem_insert_self ..)
  have hv := eq_of_subset_of_card_le ha (hq.trans hm''.symm).le
  rw [hv] at hw
  exact ⟨hw _ (by simp),hw _ (by simp),hw _ (by simp)⟩

end
end R65.Rate.Graph
