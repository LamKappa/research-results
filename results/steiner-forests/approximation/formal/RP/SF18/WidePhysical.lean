import RP.SF18.WideData
namespace RSF.Net
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {part : R → Finset E} {m : R → ℚ}
    {lead : Finset V → Mask D}

namespace Many
variable [DecidableEq V] (c : g.Many P F s Z T part m lead)
include c

theorem inj (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F)
    {j : R} (hj : j ∈ alive T part G s) :
    Set.InjOn (reprOf F (shortRow s G)) (part j) := by
  intro x hx y hy he
  apply c.uniq _ (mem_filter.mp hj).1 hx hy
  exact (c.mapped h hr hg hj hx).2.1.symm.trans ((congrArg _ he).trans
    (c.mapped h hr hg hj hy).2.1)

theorem links (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F) :
    rows (Wide.whole s (coreParts F G s part)) (alive T part G s)
      ≤ rows (fun i => g.sig (Z i).cut) T ⊔ rows s G := by
  apply rows_le.mpr
  intro j hj
  have ht := (mem_filter.mp hj).1
  have hx : Wide.whole s (coreParts F G s part) j - Wide.whole s part j ∈ rows s G := by
    unfold Wide.whole coreParts
    rw [Finset.sum_image (c.inj h hr hg hj),←sum_sub_distrib]
    exact Submodule.sum_mem _ (fun x h1 => (Submodule.Quotient.eq (rows s G)).mp
      (repr_spec (shortRow s G) (c.real _ ht _ h1).1).2)
  rw [c.matchRow _ ht] at hx
  exact Submodule.mem_sup.mpr ⟨_,row_mem _ ht,_,hx, by abel⟩

theorem account [Nonempty E] (h : g.Minimal P F) (hr : g.Routing P F s)
    (hg : G ⊆ F) (price : g.Funded P Z A) (sub : T ⊆ A) :
    ∃ lo : R → E,
      Wide.Data (shortRow s G) (g.owner P F) (reps F (shortRow s G))
        (g.markedReps P F G s lead) (alive T part G s)
        (coreParts F G s part) lo (g.classOrder F G s) ∧
      Wide.Schedule (alive T part G s) (coreParts F G s part) lo
        (g.markedReps P F G s lead) (g.classPrice F G s) (fun i => (Z i).len) m := by
  let B := alive T part G s
  let ps := coreParts F G s part
  let f := g.classOrder F G s
  have hh (j : R) : ∃ e, j ∈ B → e ∈ ps j ∧ ∀ i ∈ ps j, f e ≤ f i := by
    by_cases hj : j ∈ B
    · have hne : (ps j).Nonempty := (c.has j (mem_filter.mp hj).1).image _
      obtain ⟨e,he,hmin⟩ := exists_min_image _ f hne
      exact ⟨e,fun _ => ⟨he,hmin⟩⟩
    · exact ⟨Classical.arbitrary _,fun h0 => (hj h0).elim⟩
  choose lo hlo using hh
  have edge (j) (hj : j ∈ B) :
      ∃ e ∈ classIDs F s (rows s G) (s (lo j)), g.jump (Z j).cut e ≠ 0 := by
    obtain ⟨e,he,h₀⟩ := mem_image.mp (hlo j hj).1
    obtain ⟨hf,hj⟩ := c.real j (mem_filter.mp hj).1 _ he
    refine ⟨e,?_,hj⟩
    rw [←h₀]
    exact mem_filter.mpr ⟨hf,(repr_spec (shortRow s G) hf).2.symm⟩
  have hf := g.factors h hr (reps_subset F (shortRow s G)) hg (reps_out _ _ _)
    (fun _ h => reps_nonzero h) (reps_inj _ _)
  refine ⟨lo,⟨hf,g.marked_unique _ _ _ _ _,?_,fun _ h => (hlo _ h).1,
    fun _ h' => c.active h hr hg h',?_⟩,⟨fun _ _ => (Stamp.pos _).le,?_,?_,?_,?_⟩⟩
  · intro j hj i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact (c.mapped h hr hg hj he).1
  · intro j hj i hi hne
    apply lt_of_le_of_ne ((hlo j hj).2 _ hi)
    intro he
    exact hne (g.data.codeE.sep (Prod.mk.inj (toLex.injective he)).2.symm)
  · intro j hj i hi
    rcases Prod.Lex.le_iff.mp ((hlo j hj).2 _ hi) with hp|hp
    · exact le_of_lt hp
    · exact hp.1.le
  · intro j hj
    obtain ⟨e,he,hv⟩ := edge j hj
    exact (Z j).pos.trans_le (g.funded_single price _ (sub (mem_filter.mp hj).1) he hv)
  · intro i _
    apply g.funded_assign price
    · exact fun _ h' => sub (mem_filter.mp (mem_filter.mp h').1).1
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    rw [←he]
    exact edge _ hj
  · exact fun _ hj => c.live_fee h hr hg hj

end Many
end
end RSF.Net

