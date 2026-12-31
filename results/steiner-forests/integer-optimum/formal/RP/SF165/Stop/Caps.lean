import RP.SF165.Stop.Leads

/-! Charge each new class to a witness for a maximizing member.
One listed price can be charged at most once since all of its assigned
vertices are connected in the new declaration graph. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F H Z : Finset E} {L B M S U : Finset V} {x y : V}
    {p q : V → ℚ} {a b σ : ℚ}

namespace Lead
variable [QCode V]

theorem transport {I : Type} [DecidableEq I] (C : Finset I) (cost : I → ℚ)
    (nn : ∀ i ∈ C, 0 ≤ cost i) (touch : V → I → Prop)
    (hp : ∀ x, 0 ≤ q x)
    (covers : ∀ v ∈ M, ∃ i ∈ C, touch v i ∧ q v ≤ cost i)
    (joins : ∀ i ∈ C, ∀ v ∈ M, ∀ u ∈ M, touch v i → touch u i → g.walk Z v u)
    (p : V → ℚ) :
    (∑ x ∈ roster g Z M p, peak q (group g Z M x)) ≤ ∑ i ∈ C, cost i := by
  let R := roster g Z M p
  have ex (x : ↥R) :
      ∃ i ∈ C, peak q (group g Z M x.val) ≤ cost i ∧
        ∃ v ∈ M, g.walk Z v x.val ∧ touch v i := by
    have hx := sub g Z M p x.property
    obtain ⟨v,hv,he⟩ := peak_owner hp (show (group g Z M x.val).Nonempty from
      ⟨x.val,self g Z hx⟩)
    obtain ⟨hm,hw⟩ := mem_inter.mp hv
    obtain ⟨i,hi,ht,hc⟩ := covers _ hm
    exact ⟨i,hi,he.symm.trans_le hc,v,hm,g.in_block.mp hw,ht⟩
  choose f hf using ex
  have inj : Set.InjOn f R.attach := by
    intro x _ y _ he
    obtain ⟨i,hi,hix,ht⟩ := (hf x).2.2
    obtain ⟨j,hj,hjy,hu⟩ := (hf y).2.2
    rw [he] at ht
    have hw := joins (f y) (hf y).1 i hi j hj ht hu
    exact Subtype.ext (independent g Z M p _ x.property _ y.property
      (g.walk_trans (g.walk_symm hix) (g.walk_trans hw hjy)))
  have sub' : R.attach.image f ⊆ C := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact (hf x).1
  rw [← sum_attach]
  exact sum_le_sum_of_injOn f inj sub' (fun x _ => (hf x).2.1) (fun _ hi _ => nn _ hi)

end Lead

end
end R65.Stop
