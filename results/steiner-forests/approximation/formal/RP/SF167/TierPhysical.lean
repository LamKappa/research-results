import RP.SF167.TierSort
namespace R67.Net
noncomputable section
open Finset Submodule Contacts
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {a b : R → E} {m : R → ℚ}
    {lead : Finset V → Mask D}


variable [DecidableEq V]

theorem token (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F)
    {x : E} (hx : x ∈ F) (hn : shortRow s G x ≠ 0) :
    let i := reprOf F (shortRow s G) x
    g.owner P F i = g.owner P F x ∧ i ∈ reps F (shortRow s G) ∧
      g.hitWord P F s lead x ≤
      if i ∈ g.markedReps P F G s lead then (1:ℚ) else 0 := by
  intro i
  have eq : shortRow s G i = shortRow s G x := (repr_spec _ hx).2
  have he := (g.owner_preserved h hr hg hx (repr_spec _ hx).1 hn eq.symm).symm
  have hm : i ∈ reps F (shortRow s G) := repr_mem hx hn
  refine ⟨he,hm,?_⟩
  unfold hitWord
  split
  · next ha =>
    have hi : i ∈ g.markedReps P F G s lead := by
      refine mem_filter.mpr ⟨hm,?_⟩
      rw [eq,he]
      exact congrArg (rows s G).mkQ ha
    rw [ite_eq_left hi]
  split <;> norm_num

namespace TaggedPairs
variable (c : g.TaggedPairs P F s Z T a b m lead)
include c

omit [DecidableEq V] in
theorem pins (j : R) (hj : j ∈ livePairs T a b G s) :
    representative F G s a j ∈ reps F (shortRow s G) ∧
    representative F G s b j ∈ reps F (shortRow s G) := by
  obtain ⟨ht,ha,hb⟩ := mem_filter.mp hj
  exact ⟨repr_mem (c.left _ ht).1 ha,repr_mem (c.right _ ht).1 hb⟩

theorem separate (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F)
    {j : R} (hj : j ∈ livePairs T a b G s) :
    g.owner P F (representative F G s a j) ≠ g.owner P F (representative F G s b j) ∧
    m j ≤ 4*Tier.rate (Tier.tag (g.markedReps P F G s lead)
      (representative F G s a) (representative F G s b) j) := by
  obtain ⟨ht,ha,hb⟩ := mem_filter.mp hj
  obtain ⟨h1,_,h2⟩ := token (lead:=lead) h hr hg (c.left _ ht).1 ha
  obtain ⟨h3,_,h4⟩ := token (lead:=lead) h hr hg (c.right _ ht).1 hb
  constructor
  · simp only [representative,Function.comp_apply,h1,h3]
    exact c.distinct _ ht
  exact (c.billed j ht).trans
    (mul_le_mul_of_nonneg_left (Tier.rate_mono (add_le_add h2 h4)) (by norm_num))

variable (o : ∀ i ∈ T, g.classOrder F G s (representative F G s a i) ≤
          g.classOrder F G s (representative F G s b i))
include o

theorem traced (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F) :
    Tier.Across (shortRow s G) (g.owner P F) (reps F (shortRow s G))
      (g.markedReps P F G s lead) (livePairs T a b G s)
      (representative F G s a) (representative F G s b) (g.classOrder F G s) := by
  have hf := g.factors h hr (reps_subset F (shortRow s G)) hg (reps_out _ _ _)
    (fun _ h => reps_nonzero h) (reps_inj _ _)
  refine ⟨hf,g.marked_unique _ _ _ _ _,c.pins,fun _ hj => (c.separate h hr hg hj).1,?_⟩
  intro j hj
  refine lt_of_le_of_ne (o _ (mem_filter.mp hj).1) ?_
  intro he
  have hh := Prod.mk.inj (toLex.injective he)
  exact (c.separate h hr hg hj).1 (congrArg _ (g.data.codeE.sep hh.2))

theorem cost (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F)
    (price : g.Funded P Z A) (sub : T ⊆ A) :
    Tier.Schedule (livePairs T a b G s) (representative F G s a) (representative F G s b)
      (g.markedReps P F G s lead) (g.classPrice F G s) (fun i => (Z i).len) m := by
  have hid (j) (hj : j ∈ livePairs T a b G s) :
      a j ∈ classIDs F s (rows s G) (s (representative F G s a j)) := by
    have he := (c.left _ (mem_filter.mp hj).1).1
    exact mem_filter.mpr ⟨he,(repr_spec (shortRow s G) he).2.symm⟩
  refine ⟨?_,?_,fun _ _ => (Stamp.pos _).le,fun _ hj => (c.separate h hr hg hj).2,?_⟩
  · intro j hj
    exact (Z j).pos.trans_le (g.funded_single price _ (sub (mem_filter.mp hj).1)
      (hid _ hj) (c.left _ (mem_filter.mp hj).1).2)
  · intro j hj
    rcases Prod.Lex.le_iff.mp (o j (mem_filter.mp hj).1) with h'|h'
    · exact le_of_lt h'
    exact le_of_eq h'.1
  intro i _
  apply g.funded_assign price
  · exact fun _ hj => sub (mem_filter.mp (mem_filter.mp hj).1).1
  intro j hj
  obtain ⟨h1,h2⟩ := mem_filter.mp hj
  exact ⟨_,h2 ▸ hid j h1,(c.left _ (mem_filter.mp h1).1).2⟩

end TaggedPairs
end
end R67.Net
