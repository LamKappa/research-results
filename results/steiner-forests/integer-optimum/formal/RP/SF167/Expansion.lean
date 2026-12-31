import RP.SF167.BoostBill
import RP.SF167.WidePublic
namespace R67.Net
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype D] [DecidableEq R]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {a b : R → E} {m : R → ℚ}
    {part : R → Finset E} {lead : Finset V → Mask D}
    {hist : History E} {f : Mask D → Finset (Mask D)}


/-- Every requested extra row has smaller support, lives in the same
public history and earns no separate revenue. -/
structure Extension (g : Net V E D) (P : Finset E) (hist : History E)
    (f : Mask D → Finset (Mask D)) : Prop where
  main : ∀ i,i ∈ f i
  kept : ∀ i ∈ g.labels P hist,f i ⊆ g.labels P hist
  support : ∀ i,∀ j ∈ f i,∀ d,i d=0 → j d=0

def fullRate (s : E → Mask D) (w : R → Mask D) (part : R → Finset E) (m : R → ℚ)
    (f : Mask D → Finset (Mask D)) (i : R) :=
  if ∃ e ∈ part i,s e ∈ f (w i) then 4 else Wide.bonus (m i)

theorem visible_real {K : Finset (Mask D)} (hK : K ⊆ g.labels P hist) :
    Hierarchy.Exposed g P hist (rows s (F.filter fun e => s e ∈ K)) := by
  let G := F.filter fun e => s e ∈ K
  have he : rows s G = rows id (G.image s) := by
    apply le_antisymm
    · exact rows_le.mpr (fun i hi => row_mem id (mem_image_of_mem s hi))
    apply rows_le.mpr
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact row_mem s he
  change Hierarchy.Exposed g P hist (rows s G)
  rw [he]
  apply Hierarchy.exposed_of_visible
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact hK (mem_filter.mp he).2

namespace GeneralRows
variable {K : Mask D → Finset R} {l r : Mask D → Mask D}
    (h : g.GeneralRows P F s Z A U T part m lead K l r)
include h

omit [DecidableEq R] [DecidableEq V] in
theorem fullRate_bound (f : Mask D → Finset (Mask D)) (j : R) (hj : j ∈ T) :
    0 ≤ fullRate s (g.word Z) part m f j ∧ fullRate s (g.word Z) part m f j ≤ 4 := by
  unfold fullRate
  split
  · norm_num
  exact Wide.bonus_closed (h.nm _ hj) (h.cn.cap _ hj)

omit [DecidableEq R] [DecidableEq V] in
theorem fullRate_range (f : Mask D → Finset (Mask D)) (key : Mask D → D) (j : Mask D) :
    let n := fullRate s (g.word Z) part m f
    0 ≤ letterPay A U T (g.word Z) (duration Z) n key K j ∧
    letterPay A U T (g.word Z) (duration Z) n key K j ≤
      ∑ i ∈ fiber A (g.word Z) j, (Z i).len := by
  refine Tier.full_bounds key K j h.su h.st h.dis (fun i _ => (Z i).pos.le)
    (h.fullRate_bound f) (h.hit j) ?_
  intro i hi hu
  exact h.exclusive j ⟨_,hi⟩ i hu (mem_filter.mp (h.hit _ hi)).2

end GeneralRows
end
end R67.Net
