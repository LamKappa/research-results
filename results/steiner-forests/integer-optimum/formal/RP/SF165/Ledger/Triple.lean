import RP.SF165.Ledger.Residual

/-! A single set of at most twelve further coordinates suffices for both
two-crossing tests belonging to one primary row and one other basic row.
No assumption that the complement is a basic row or a real edge. -/
namespace R65.Test
open R67 R67.Guard Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {v : E → Mask D}
    {u l : E × E} {e j : E} {a b d : D} {x y : Mask D} {J : Finset V}
    {R S : Finset D}
    (hm : g.Minimal P F) (hr : g.Routing P F v)

variable [DecidableEq D] {z : Mask D}

def Rule (F : Finset E) (v : E → Mask D) (R : Finset D) (x : Mask D) :=
  ∀ e ∈ F,agrees R (v e) x → covers x (v e)

omit [DecidableEq E] [DecidableEq D] [Fintype V] [DecidableEq V] in
theorem Rule.lift (h : Rule F v R x) (hs : R ⊆ S) : Rule F v S x :=
  fun _ he hu => h _ he (restrict hu hs)

omit [DecidableEq E] [DecidableEq D] [Fintype V] [DecidableEq V] in
theorem finish (ha : Rule F v S x) (hb : Rule F v S y)
    (he : Detected F v R x y) (hs : R ⊆ S) : Exact F v S x y :=
  fun e hu f hv hx h₁ h₂ => he e hu f hv hx (restrict h₁ hs) (restrict h₂ hs)
    (ha _ hu h₁) (hb _ hv h₂)

omit [DecidableEq E] [DecidableEq D] [Fintype V] [DecidableEq V] in
theorem shared_with (hx : flag R z) (he : z = x+y) :
    Overlap R x z ∨ Overlap R y z := by
  obtain ⟨d,hd,hn⟩ := hx
  by_cases hu : x d ≠ 0
  · exact Or.inl ⟨_,hd,hu,hn⟩
  right
  refine ⟨_,hd,?_,hn⟩
  intro h
  have hh := congrFun he d
  rw [Pi.add_apply,not_ne_iff.mp hu,h,add_zero] at hh
  exact hn hh

include hm hr in
theorem tests (hx : Local g P F J x) (hy : Local g P F J y) (hz : Local g P F J z)
    (ha : flag R x) (hb : flag R y) (hc : flag R z)
    (hu : differ R x z) (hv : differ R y z) (he : z = x+y) :
    ∃ A B : Finset D, A.card + B.card ≤ 6 ∧ Named g P F J A ∧ Named g P F J B ∧
      Detected F v (R ∪ A) x z ∧ Detected F v (R ∪ B) y z := by
  rcases shared_with hc he with h|h
  · obtain ⟨A,hA,h₁,h₂⟩ := oriented hm hr ha hc hu hx hz (.inr ⟨h,le_rfl⟩)
    obtain ⟨B,hB,h₃,h₄⟩ := oriented hm hr hb hc hv hy hz (.inl le_rfl)
    exact ⟨A,B,by omega,h₁,h₃,h₂,h₄⟩
  · obtain ⟨A,hA,h₁,h₂⟩ := oriented hm hr ha hc hu hx hz (.inl le_rfl)
    obtain ⟨B,hB,h₃,h₄⟩ := oriented hm hr hb hc hv hy hz (.inr ⟨h,le_rfl⟩)
    exact ⟨A,B,by omega,h₁,h₃,h₂,h₄⟩

omit [DecidableEq V] in
theorem Named.merge (h : Named g P F J R) (ht : Named g P F J S) :
    Named g P F J (R ∪ S) :=
  fun d hd => (mem_union.mp hd).elim (h d) (ht d)

include hm hr in
theorem joint (hx : Local g P F J x) (hy : Local g P F J y) (hz : Local g P F J z)
    (ha : flag R x) (hb : flag R y) (hc : flag R z)
    (hu : differ R x z) (hv : differ R y z) (he : z = x+y) :
    ∃ S : Finset D,S.card ≤ 12 ∧ Named g P F J S ∧
      Exact F v (R ∪ S) x z ∧ Exact F v (R ∪ S) y z := by
  obtain ⟨A,hA,a₁,a₂⟩ := guard hm hr ha hx
  obtain ⟨B,hB,b₁,b₂⟩ := guard hm hr hb hy
  obtain ⟨C,hC,c₁,c₂⟩ := guard hm hr hc hz
  obtain ⟨H,K,h₀,h₁,h₂,h₃,h₄⟩ := tests hm hr hx hy hz ha hb hc hu hv he
  let S := ((A ∪ B) ∪ C) ∪ (H ∪ K)
  have hs : S.card ≤ 12 := by
    have h₅ := card_union_le A B
    have h₆ := card_union_le (A ∪ B) C
    have h₇ := card_union_le H K
    exact (card_union_le ..).trans (by omega)
  have hA' : R ∪ A ⊆ R ∪ S := union_subset_union (Subset.refl _)
    (subset_union_left.trans (subset_union_left.trans subset_union_left))
  have hB' : R ∪ B ⊆ R ∪ S := union_subset_union (Subset.refl _)
    (subset_union_right.trans (subset_union_left.trans subset_union_left))
  have hC' : R ∪ C ⊆ R ∪ S := union_subset_union (Subset.refl _)
    (subset_union_right.trans subset_union_left)
  have hint := Rule.lift (x:=z) c₂ hC'
  exact ⟨S,hs,((a₁.merge b₁).merge c₁).merge (h₁.merge h₂),
    finish (Rule.lift a₂ hA') hint h₃ (union_subset_union (Subset.refl _)
      (subset_union_left.trans subset_union_right)),
    finish (Rule.lift b₂ hB') hint h₄ (union_subset_union (Subset.refl _)
      (subset_union_right.trans subset_union_right))⟩

end
end R65.Test
