import RP.SF167.PeelOrder
namespace R67.ForestDP
variable {V E R : Type} [DecidableEq V] [DecidableEq E]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {x y v : V} {i : E} {cost : V → R}

open Finset
variable {a : Input V E R} {f : Unary V R} {w : Leaf V E} {l : List (Leaf V E)}
    {F : Finset E} {S : Finset V} {z : V → V}


namespace CanPeel
variable (h : CanPeel a S F w) (ha : Valid a)
include h ha

omit [IsOrderedAddMonoid R] in
theorem add_price (f : Unary V R) (z : V → V) :
    energy a (S.erase w.x) (F.erase w.edge) (update f w (tab a f w)) z =
    energy a (S.erase w.x) (F.erase w.edge) f z + (row a f w (z w.y)).2 := by
  have hy : w.y ∈ S.erase w.x := mem_erase.mpr ⟨h.different.symm,h.parent⟩
  unfold energy update
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left hy,tab_correct _ _ _ _ (ha.full _)]
  ac_rfl

omit [IsOrderedAddMonoid R] in
theorem extension (f : Unary V R) (z : V → V) :
    energy a S F f (readRow w (tab a f w) z) =
    energy a (S.erase w.x) (F.erase w.edge) (update f w (tab a f w)) z := by
  rw [h.separate,h.skipped,h.add_price ha]
  have hx : readRow w (tab a f w) z w.x = (row a f w (z w.y)).1 := by
    simp only [readRow,tab_correct _ _ _ _ (ha.full _),ite_true]
  have hy : readRow w (tab a f w) z w.y = z w.y := by
    simp [readRow,h.different.symm]
  rw [hx,hy]
  rfl

theorem lower (f : Unary V R) (z : V → V) (hz : admissible a S z) :
    energy a (S.erase w.x) (F.erase w.edge) (update f w (tab a f w)) z ≤
      energy a S F f z := by
  rw [h.separate,h.add_price ha]
  exact add_le_add le_rfl ((minimum (fee a f w (z w.y)) _ _).2.2 _ (hz _ h.active))

theorem assemble (hz : optimal a (S.erase w.x) (F.erase w.edge) (update f w (tab a f w)) z) :
    optimal a S F f (readRow w (tab a f w) z) := by
  constructor
  · intro v hv
    by_cases he : v=w.x
    · subst v
      simp only [readRow,tab_correct a w f _ (ha.full _),ite_true,row]
      rcases (minimum (fee a f w (z w.y)) (a.allowed w.x) w.x).1 with he|he
      · rw [he];exact ha.default _
      exact he
    simp only [readRow,ite_eq_right he]
    exact hz.1 v (mem_erase.mpr ⟨he,hv⟩)
  intro d hd
  rw [h.extension ha]
  exact (hz.2 d (fun v hv => hd _ (mem_erase.mp hv).2)).trans (h.lower ha f d hd)
end CanPeel

theorem solve_correct (ha : Valid a) (h : Order a S F l) (f : Unary V R) :
    optimal a S F f (solve a l f) := by
  induction h generalizing f with
  | nil =>
    rw [solve]
    constructor
    · intro v _
      change argmin (f v) (a.allowed v) v ∈ _
      rcases (minimum (f v) (a.allowed v) v).1 with he|he
      · rw [he];exact ha.default _
      exact he
    intro d hd
    unfold energy
    exact add_le_add (sum_le_sum fun _ hv => (minimum _ _ _).2.2 _ (hd _ hv)) (by simp)
  | step h _ ih =>
    rw [solve]
    exact h.assemble ha (ih _)
end R67.ForestDP
