import RP.SF167.BandList
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {q : V → V → ℚ} {m n k : ℕ} {d : Table g N p L}

variable [Fintype V]

/-- Finite simultaneous checking. Stop at the first successful witness.
No test over all connected comparison subgraphs is used here. -/
theorem checkAll {I : Type} [Fintype I] {W : Prop} {P : I → Prop}
    (h : ∀ i, W ∨ P i) : W ∨ ∀ i, P i := by
  classical
  suffices hh : ∀ A : Finset I, W ∨ ∀ i ∈ A, P i from
    (hh univ).imp_right (fun hh i => hh i (mem_univ _))
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A _ ih =>
    rcases h i with h1|h1
    · exact .inl h1
    rcases ih with h2|h2
    · exact .inl h2
    right
    intro j hj
    rcases mem_insert.mp hj with rfl|h'
    · exact h1
    · exact h2 j h'

theorem checkTable (hp : ∀ v, 0 ≤ p v) (q : V → V → ℚ)
    (h : ∀ x y, g.walk N x y → Hit g N p ∨ Packed g N p L x {x,y} (q x y)) :
    Hit g N p ∨ ∃ d : Table g N p L, d.toll = q := by
  let R x y := g.walk N x y → Packed g N p L x {x,y} (q x y) ∧ -peak p L ≤ q x y
  have ok (x y : V) : Hit g N p ∨ R x y := by
    by_cases hw : g.walk N x y
    · rcases h _ _ hw with hit|hc
      · exact .inl hit
      exact (hc.inspect hp).imp_right (fun h' _ => ⟨hc,h'⟩)
    exact .inr (fun hn => (hw hn).elim)
  rcases checkAll (fun x => checkAll (ok x)) with hit|hh
  · exact .inl hit
  exact .inr ⟨⟨q,fun x y h => (hh x y h).1,fun x y h => (hh x y h).2⟩,rfl⟩

theorem usePlan (hp : ∀ v, 0 ≤ p v) (hb : peak p L ≤ b) (hd : Disjoint L H)
    (ha : a ∈ planPrices g N (d.arc b) p H x y n) :
    Hit g N p ∨ Packed g N p (L ∪ H) x {x,y} a := by
  obtain ⟨⟨S,c⟩,h',rfl⟩ := mem_image.mp ha
  obtain ⟨h1,h2⟩ := mem_filter.mp h'
  obtain ⟨k,_,he⟩ := plans_spec.mp h1
  rcases d.deploy hp hb he (Packed.self _ _ _ _ _) with hit|hw
  · exact .inl hit
  have hxy : {x,y} ⊆ S := insert_subset (he.contains (mem_singleton_self _))
    (singleton_subset_iff.mpr h2)
  have hL := hw.award (hd.mono_right inter_subset_right) (inter_subset_left (s₁:=S))
  refine .inr (((hL.grow (union_subset_union (Subset.refl _) inter_subset_right)).sub hxy).bump ?_)
  simp [net]

def tempCost (d : Table g N p L) (H : Finset V) (b : ℚ) (n : ℕ) (x y : V) :=
  let X := planPrices g N (d.arc b) p H x y n
  (insert (d.toll x y) X).min' (insert_nonempty _ _)

theorem temporary (hp : ∀ v, 0 ≤ p v) (hb : peak p L ≤ b) (hd : Disjoint L H)
    (d : Table g N p L) (n : ℕ) :
    Hit g N p ∨ ∃ u : Table g N p (L ∪ H), u.toll = tempCost d H b n := by
  apply checkTable hp
  intro x y hw
  have h1 : tempCost d H b n x y ∈ insert (d.toll x y) (planPrices g N (d.arc b) p H x y n) :=
    min'_mem _ _
  rcases mem_insert.mp h1 with he|he
  · rw [he]
    exact .inr ((d.has x y hw).grow subset_union_left)
  · exact usePlan hp hb hd he


end Band
end
end R67.Net
