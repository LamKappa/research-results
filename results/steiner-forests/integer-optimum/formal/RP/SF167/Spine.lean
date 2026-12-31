import RP.SF167.LineOrder
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}


def onNames (A : Finset D) (Q : Finset E) :=
  ∀ d ∈ A, g.walk Q (g.ask d).1 (g.ask d).2

def important (A₀ : Finset D) :=
  A₀.image (fun d => (g.ask d).1) ∪ A₀.image (fun d => (g.ask d).2)

structure Principal (A₀ : Finset D) (Q : Finset E) : Prop where
  on : g.onNames A₀ Q
  acyclic : g.forest Q
  each : ∀ i ∈ Q, ∃ d ∈ A₀, i ∈ g.path Q (g.ask d).1 (g.ask d).2

structure Spine (A₀ : Finset D) (Q : Finset E) : Prop extends g.Principal A₀ Q where
  best : ∀ R, g.onNames A₀ R → g.bill Q ≤ g.bill R

omit [Fintype V] [DecidableEq E] in
theorem important_ends (hd : d₀ ∈ A₀) : (g.ask d₀).1 ∈ g.important A₀ ∧
    (g.ask d₀).2 ∈ g.important A₀ :=
  ⟨mem_union_left _ (mem_image_of_mem _ hd),mem_union_right _ (mem_image_of_mem _ hd)⟩

omit [Fintype V] [DecidableEq E] in
theorem important_bound (A₀ : Finset D) : (g.important A₀).card ≤ 2*A₀.card :=
  (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)

omit [Fintype V] [DecidableEq V] in
theorem principal_exists (hh : g.onNames A₀ T) : ∃ Q ⊆ T, g.Principal A₀ Q := by
  let S := T.powerset.filter (g.onNames A₀)
  obtain ⟨Q,hq,hm⟩ := exists_min_image S card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hh⟩⟩
  obtain ⟨hq',hg⟩ := mem_filter.mp hq
  have hs := mem_powerset.mp hq'
  have hn (i) (hi : i ∈ Q) : ¬ g.onNames A₀ (Q.erase i) := by
    intro h
    have hl := hm _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset i Q).trans hs),h⟩)
    exact hl.not_gt (card_lt_card (erase_ssubset hi))
  refine ⟨Q,hs,hg,?_,?_⟩
  · intro i hi hw
    exact hn _ hi fun d hd => g.bypass hw (hg d hd)
  intro i hi
  have hu := hn i hi
  unfold onNames at hu
  push Not at hu
  obtain ⟨d,hd,h⟩ := hu
  exact ⟨d,hd,g.in_path.mpr ⟨hi,h⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem spine_exists [Fintype E] (hh : g.onNames A₀ T) : ∃ Q, g.Spine A₀ Q := by
  let S := univ.filter (g.onNames A₀)
  obtain ⟨M,hm,hbest⟩ := exists_min_image S g.bill ⟨T,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
  obtain ⟨Q,hq,hg⟩ := g.principal_exists (mem_filter.mp hm).2
  exact ⟨Q,hg,fun R h => (g.bill_mono hq).trans (hbest R (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

end
end R67.Net
