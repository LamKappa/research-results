import RP.SF165.Stop.Paid
import RP.SF165.Stop.Caps

/-! An untouched old root keeps its own charge. Each touched old root
and each fresh claim are paid by a new column. A repeated incidence is
permitted, but no column needs to pay two distinct resulting classes. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [QCode V] {p q : V → ℚ} {x y : V}


namespace Domain
variable {d : Domain V E D} {s : State V E} {t : ℕ}
    {L : List (Contract V E)} {w : Contract V E}

def anchor (d : Domain V E D) (s : State V E) (v : V) :=
  if v ∈ s.1.2 then d.who s v else v

omit [DecidableEq E] in
theorem connected (d : Domain V E D) (s : State V E) (v : V) :
    d.g.jobGraph.walk s.2.1 v (d.anchor s v) := by
  unfold anchor
  split
  next hv => exact (Lead.leader_ok d.g.jobGraph _ _ hv).2.1
  exact d.g.jobGraph.walk_self _ _

omit [DecidableEq E] in
theorem anchor_le (d : Domain V E D) (s : State V E) (v : V) :
    d.p v ≤ d.p (d.anchor s v) := by
  unfold anchor
  split
  next hv => exact (Lead.leader_ok d.g.jobGraph s.2.1 d.p hv).2.2 _ hv (walk_self ..)
  exact le_rfl

def owner (d : Domain V E D) (s : State V E) (L : List (Contract V E))
    (v : V) : V ⊕ Fin L.length → Prop
  | .inl u => d.anchor s v = u
  | .inr i => d.anchor s v ∈ (L.get i).1.2

theorem owners_linked (d : Domain V E D) (s : State V E) (L : List (Contract V E))
    (i : V ⊕ Fin L.length) (hx : d.owner s L x i) (hy : d.owner s L y i) :
    d.g.jobGraph.walk (d.applyBatch s L).2.1 x y := by
  have hw (v) : d.g.jobGraph.walk (d.applyBatch s L).2.1 v (d.anchor s v) :=
    d.g.jobGraph.lift_walk (d.connected s _) subset_union_left
  refine d.g.jobGraph.walk_trans (hw x)
    (d.g.jobGraph.walk_trans ?_ (d.g.jobGraph.walk_symm (hw y)))
  cases i with
  | inl u =>
    rw [owner] at hx hy
    rw [hx,hy]
    exact d.g.jobGraph.walk_self _ _
  | inr i => exact in_class (L.get_mem i) hx hy

theorem allocated {a : V → ℚ} {b : Contract V E → ℚ} (hq : ∀ v, 0 ≤ q v)
    (ha : ∀ v ∈ d.roots s, 0 ≤ a v) (hb : ∀ w ∈ L, 0 ≤ b w)
    (old : ∀ v ∈ s.1.2, d.who s v ∉ seen L → q v ≤ a (d.who s v))
    (new : ∀ v, ∀ w ∈ L, d.anchor s v ∈ w.1.2 → q v ≤ b w) :
    (∑ v ∈ d.roots (d.applyBatch s L), peak q (d.clan (d.applyBatch s L) v)) ≤
    (∑ v ∈ d.roots s \ seen L, a v) + Units.total b L := by
  let C := (d.roots s \ seen L).disjSum (univ : Finset (Fin L.length))
  let cost := Sum.elim a (fun i => b (L.get i))
  have hc : (∑ i ∈ C, cost i) =
      (∑ v ∈ d.roots s \ seen L, a v) + Units.total b L := by
    simp only [C,cost,sum_disjSum,Sum.elim_inl,Sum.elim_inr,Net.sum_get,Units.total]
  rw [← hc]
  refine Lead.transport C cost ?_ (d.owner s L) hq ?_ ?_ d.p
  · rintro (v|i) hi
    · exact ha _ (mem_sdiff.mp (inl_mem_disjSum.mp hi)).1
    exact hb _ (L.get_mem i)
  · intro v hv
    by_cases ht : d.anchor s v ∈ seen L
    · obtain ⟨w,hw,hv'⟩ := Units.in_covered.mp ht
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
      exact ⟨.inr i,inr_mem_disjSum.mpr (mem_univ _),hv',new v _ (L.get_mem i) hv'⟩
    have hm : v ∈ s.1.2 := by
      by_contra hn
      rw [anchor,ite_eq_right hn] at ht
      exact ht ((mem_union.mp hv).resolve_left hn)
    rw [anchor,ite_eq_left hm] at ht
    exact ⟨.inl (d.who s v),inl_mem_disjSum.mpr
      (mem_sdiff.mpr ⟨Lead.member d.g.jobGraph _ _ hm,ht⟩),ite_eq_left hm,old _ hm ht⟩
  · exact fun i _ _ _ _ _ hx hy => d.owners_linked s L i hx hy

end Domain

end
end R65.Stop
