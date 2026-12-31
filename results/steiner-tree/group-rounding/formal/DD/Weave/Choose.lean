import DD.Weave.Binary
namespace DD.Weave
open KSum Twig Budget Early Tile Tile.Kind
noncomputable section

theorem use_split (r : Role) (b : Geo) :
    chooseDirection r b = 2 ↔ r.dual ∧ together b := by
  unfold chooseDirection;split_ifs <;> simp_all

theorem rule (r : Role) (b : Geo) (i j : ℕ)
    (measure : Signal.Measured (clause r b i j) b)
    (notLeaf : ¬ r.unary) : Signal.Twin (clause r b i j) b := by
  let k := clause r b i j
  have sw : k.split ↔ r.dual ∧ together b :=
    (show (chooseDirection r b == 2) = true ↔ _ from beq_iff_eq.trans (use_split r b))
  refine ⟨measure,notLeaf,fun _ d => (sw.mp d).2,?_,?_,?_⟩
  · intro m h
    by_contra! p
    exact h (sw.mpr ⟨m,p.1.le,p.2.1.le,p.2.2.le⟩)
  · intro f
    have g : ¬(r.dual ∧ together b) := mt sw.mpr f
    change (if chooseDirection r b == 0 then (Job.mk r 0 false 0 0).pivot b ≤ 0
           else 0 ≤ (Job.mk r 0 false 0 0).pivot b)
    rw [chooseDirection,ite_eq_right g]
    split
    · exact ‹_›
    · exact le_of_not_ge ‹_›
  · intro m
    let s := (Job.mk r 0 false 0 0).tgt b
    have p : k.special ↔ s ≤ 2*Job.clip b :=
      by
        change (k.handler k.way && decide (s ≤ 2*Job.clip b)) = true ↔ _
        rw [Bool.and_eq_true,and_iff_right m,decide_eq_true_eq]
    change if k.special then s ≤ 2*Job.clip b else 2*Job.clip b ≤ s
    split
    · exact p.mp ‹_›
    · exact le_of_not_ge (mt p.mpr ‹_›)

variable {V ι : Type} [DecidableEq V] {A : World V ι}
    {c : Site V} {p L : ℝ} {n : Note}
namespace Twins
variable (m : Twins A c)
include m

theorem output (ok : Legal A p c.tree c.w L n) :
    Signal.Twin (splitJob A p c n) (projected c n) := by
  have leaf : ¬(category A p c n).unary := fun e => tag_inner _ _ m.i (beq_iff_eq.mp e)
  have g := ok.within
  have nn := add_nonneg m.head.x0 m.head.z0
  apply rule _ _ _ _ _ leaf
  exact ⟨m.head.gen _,mul_le_mul_of_nonneg_right g.2.2.1 nn,
    mul_le_mul_of_nonneg_right g.2.2.2 nn,fun z => (leaf z).elim⟩

theorem apply_row (N : Nominal) (ok : Legal A p c.tree c.w L n) :
    Price.margin * c.right ≤ (splitJob A p c n).dualValue (projected c n) :=
  N.2 _ _ (m.legal ok) (m.output ok)
end Twins
end
end DD.Weave
