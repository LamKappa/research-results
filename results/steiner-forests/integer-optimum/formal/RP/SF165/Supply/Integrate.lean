import RP.SF165.Supply.Forks
import RP.SF165.Supply.Stars

/-! Integrate arbitrary binary jumps on a forest. The result after
pruning need agree with the input colors only on the fixed marks. -/
namespace R65.Supply.Activation
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Net (tag)
open scoped Classical

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E]
    {g : Net V E D} {F K T A B : Finset E} {w : E → ℕ}
    {e e₁ e₂ : E} {x y z : V} {U W X S : Finset V} {l : V → Bit}

omit [Fintype V] [DecidableEq V] in
theorem integrate (hf : g.forest F) (σ : E → Bit) :
    ∃ l : V → Bit,∀ e ∈ F,g.jump l e=σ e := by
  choose! l hl he using fun e h => g.forest_test hf (show e ∈ F from h)
  refine ⟨fun x => ∑ e ∈ F,σ e*l e x,?_⟩
  intro e h
  unfold R67.Net.jump
  rw [←sum_sub_distrib,sum_eq_single_of_mem e h]
  · rw [←mul_sub,show l e (g.ends e).1-l e (g.ends e).2=1 from he _ h,mul_one]
  intro f h' hn
  rw [hl _ h' _ (mem_erase.mpr ⟨hn.symm,h⟩),sub_self]

namespace Stem
variable (h : Stem g F T X)
include h

theorem extend (hl : g.closed T l) :
    ∃ m,g.closed F m ∧ ∀ x ∈ X,m x=l x := by
  refine ⟨fun x => Pins.paint X l (g.block F x),?_,?_⟩
  · intro e he
    exact congrArg _ (g.block_eq.mpr (g.walk_edge he))
  intro x hx
  have he : (X ∩ g.block F x).Nonempty := ⟨x,mem_inter.mpr ⟨hx,g.block_self ..⟩⟩
  change Pins.paint X l (g.block F x)=l x
  rw [Pins.paint,dite_eq_left he]
  obtain ⟨h₁,h₂⟩ := mem_inter.mp he.choose_spec
  exact g.walk_const (h.joins _ h₁ _ hx (g.in_block.mp h₂)) hl

theorem agree (σ : E → Bit) (hl : ∀ e ∈ T,g.jump l e=σ e) :
    ∃ m, (∀ e ∈ F,g.jump m e=σ e) ∧ ∀ x ∈ X,m x=l x := by
  obtain ⟨k,hk⟩ := integrate h.parent σ
  have he : g.closed T (l-k) := by
    intro e ht
    have he := (hl _ ht).trans (hk _ (h.sub ht)).symm
    apply sub_eq_zero.mp
    rw [Pi.sub_apply,Pi.sub_apply]
    calc
      _ = g.jump l e-g.jump k e := by unfold R67.Net.jump;abel
      _ = 0 := sub_eq_zero.mpr he
  obtain ⟨m,hm,hs⟩ := h.extend he
  refine ⟨m+k,?_,fun _ hx => ?_⟩
  · intro e he
    simp only [R67.Net.jump,Pi.add_apply,hm _ he,add_sub_add_left_eq_sub]
    exact hk _ he
  rw [Pi.add_apply,hs _ hx,Pi.sub_apply,sub_add_cancel]

end Stem

omit [DecidableEq E] [Fintype V] in
theorem vertices_bound (g : Net V E D) (F : Finset E) :
    (g.vertices F).card ≤ 2*F.card :=
  (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)

end
end R65.Supply.Activation
