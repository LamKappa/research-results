import BOne.JoinCost
namespace BOne.Join
open Finset
theorem select_iff {A : Type} [Fintype A] {f : A → Prop} {h : DecidablePred f} {x : A} :
    x ∈ @Finset.filter A f h Finset.univ ↔ f x := by
  let _ : DecidablePred f := h
  exact mem_filter.trans (and_iff_right (mem_univ x))

theorem equal_choice {A : Type} {P Q : Prop} {a b : A} {h : Decidable P} {g : Decidable Q}
    (p : P ↔ Q) : @ite _ P h a b = @ite _ Q g a b := by
  cases propext p
  rw [Subsingleton.elim h g]
end BOne.Join
