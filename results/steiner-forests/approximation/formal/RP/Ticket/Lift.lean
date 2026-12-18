import RP.Ticket.Selection
namespace Tickets
open Finset
variable {I : Type} [DecidableEq I] [QCode I]
    {F : Fam I} {A X C Y : Finset I} {z : Stage I} {k m l r : ℕ}
    {t u : Selection I}

theorem detects_merge (hz : Good A F z m) (ht : Useful A (z.cores k) t l)
    (hu : Useful A (z.right F k) u r) :
    Detects F (merge z F k t u) := by
  intro M _ g hoff htest
  have hin {i} (hi : g i ≠ 0) : i ∈ (merge z F k t u).kept :=
    Classical.byContradiction fun hn => hi (hoff i hn)
  have hh {i} (hi : g i ≠ 0) : i ∈ z.held :=
    (mem_inter.mp (mem_inter.mp (hin hi)).1).1
  have hl {i} (hi : g i ≠ 0) : i ∈ t.kept :=
    (mem_inter.mp (mem_inter.mp (hin hi)).1).2
  have hr {i} (hi : g i ≠ 0) : i ∈ u.kept := (mem_inter.mp (hin hi)).2
  have core : ∀ C ∈ z.cores k, (∑ i ∈ C,g i)=0 := by
    apply ht.sees M g (fun i hi => Classical.byContradiction fun hn => hi (hl hn))
    intro i hi hs C hc
    obtain ⟨_,sub,out⟩ := Stage.real hz (ht.check _ hi _ hc).1
    rw [sum_subset sub (show ∀ j ∈ z.lifts F C, j ∉ C → g j=0 from
      fun j hj hn => Classical.byContradiction fun ng => out j (mem_sdiff.mpr ⟨hj,hn⟩) (hh ng))]
    exact htest _ (hin hs) hs _ (mem_union.mpr (.inl (mem_union.mpr (.inr
      (mem_image_of_mem (z.lifts F) hc)))))
  have pieces : ∀ Y ∈ z.right F k, (∑ i ∈ Y,g i)=0 := by
    apply hu.sees M g (fun i hi => Classical.byContradiction fun hn => hi (hr hn))
    intro i hi hs Y hy
    obtain ⟨_,ho,he⟩ := Stage.owner_spec (hu.check _ hi _ hy).1
    obtain ⟨h₁,h₂⟩ := Stage.rule ho
    have eq := sum_sdiff h₂ (f:=g)
    rw [core _ h₁,add_zero] at eq
    rw [←he]
    apply eq.trans
    exact htest _ (hin hs) hs _ (mem_union.mpr (.inr (mem_image_of_mem _ hy)))
  intro X hX
  by_cases he : (z.options k X).Nonempty
  · obtain ⟨h₁,h₂⟩ := Stage.rule he
    have h : z.residual k X ∈ z.right F k :=
      mem_image_of_mem _ (mem_filter.mpr ⟨hX,he⟩)
    have eq := sum_sdiff h₂ (f:=g)
    rw [← eq,core _ h₁,add_zero]
    exact pieces _ h
  by_cases h : ∃ i ∈ X, g i ≠ 0
  · obtain ⟨i,hi,hn⟩ := h
    exact htest _ (hin hn) hn _ (mem_union.mpr (.inl
      (mem_union.mpr (.inl (mem_filter.mpr ⟨hX,hi,he⟩)))))
  exact sum_eq_zero fun i hi => Classical.byContradiction fun hn => h ⟨i,hi,hn⟩

theorem useful_merge (hb : bounded F (k+1)) (hz : Good A F z m)
    (ht : Useful A (z.cores k) t l) (hu : Useful A (z.right F k) u r) :
    Useful A F (merge z F k t u) (m+l+r) := by
  refine ⟨fun _ hi => hz.subset (mem_inter.mp (mem_inter.mp hi).1).1,?_,
    fun _ hi _ hx => real_lift hz ht hu hi hx,detects_merge hz ht hu⟩
  intro i hi
  have ht' := (mem_inter.mp hi)
  obtain ⟨ha,hb'⟩ := mem_inter.mp ht'.1
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (Stage.few_direct hz hb ha)
      (card_image_le.trans (ht.size _ hb'))))
    (card_image_le.trans (hu.size _ ht'.2)))
end Tickets
