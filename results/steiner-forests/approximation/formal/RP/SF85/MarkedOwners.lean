import RP.SF85.LongSubrow
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}


variable [tune : Precision]
namespace Scene
variable (a : Scene g P F h Y T)

def doublesAt (g : Net V E D) (P F : Finset E) (r : Era V E) (i : Mask D) :=
  (owners g P F i).filter fun J => count g P F r J=2

def amount2 (g : Net V E D) (P F : Finset E) (r : Era V E) (i : Mask D) :=
  (doublesAt g P F r i).card

def amount3 (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (r : Era V E) (i : Mask D) :=
  ((owners g P F i).filter fun J => late3 g P F T r J).card

omit tune in
theorem amount2_le {r : Era V E} : amount2 g P F r i ≤ (owners g P F i).card :=
  card_le_card (filter_subset _ _)

include a
theorem locked (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    g.closed P (Net.tag U) :=
  fun _ he => g.active_closed hu _ ((a.clock.origin _ hr).2.1 he)

theorem accounted (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    owners g P F (word g U) ⊆ (g.crossingSet F (Net.tag U)).image (g.owner P F) := by
  intro J hj
  obtain ⟨d,hd,rfl⟩ := owner_iff.mp hj
  obtain ⟨j,hj,he⟩ := Net.touched_by a.minimal (a.locked hr hu) hd
  exact mem_image.mpr ⟨j,hj,he.symm⟩

theorem matched (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (he : g.width F (Net.tag U) = (owners g P F (word g U)).card) :
    Set.InjOn (g.owner P F) (g.crossingSet F (Net.tag U)) ∧
       (g.crossingSet F (Net.tag U)).image (g.owner P F)=owners g P F (word g U) := by
  have hs := a.accounted hr hu
  have hb : (g.crossingSet F (Net.tag U)).card=(owners g P F (word g U)).card := he
  exact ⟨card_image_iff.mp (le_antisymm card_image_le (hb.le.trans (card_le_card hs))),
    (eq_of_subset_of_card_le hs (card_image_le.trans hb.le)).symm⟩

theorem field_at {i' : E} (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (he : g.width F (Net.tag U) = (owners g P F (word g U)).card)
    (hi : i' ∈ g.crossingSet F (Net.tag U)) :
    g.isolate P F (g.owner P F i') (word g U) = a.paths i' := by
  let D := g.crossingSet F (Net.tag U)
  have h₀ : word g U = ∑ i ∈ D,a.paths i := by
    have hx := Net.sum_crossed (Z:=fun _ : Unit => r.stamp U) (i:=())
      a.routing (a.locked hr hu)
    exact hx.symm
  rw [h₀,map_sum,sum_eq_single_of_mem i' hi]
  · rw [g.isolate_row a.minimal a.routing (mem_filter.mp hi).1,ite_eq_left rfl]
  · intro j hj hn
    have hne : g.owner P F j ≠ g.owner P F i' :=
      fun hx => hn ((a.matched hr hu he).1 hj hi hx)
    rw [g.isolate_row a.minimal a.routing (mem_filter.mp hj).1,ite_eq_right hne]

theorem how_many (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (he : g.width F (Net.tag U) = (owners g P F (word g U)).card) :
    (g.crossingSet F (Net.tag U) \ Board.heads a).card + amount2 g P F r (word g U) ≤
      (owners g P F (word g U)).card := by
  have h₀ : (g.crossingSet F (Net.tag U) \ Board.heads a).image (g.owner P F) ⊆
      owners g P F (word g U) \ doublesAt g P F r (word g U) := by
    intro J hj
    obtain ⟨e,he',rfl⟩ := mem_image.mp hj
    obtain ⟨hi,hn⟩ := mem_sdiff.mp he'
    have hj : g.owner P F e ∈ owners g P F (word g U) := by
      rw [←(a.matched hr hu he).2]
      exact mem_image_of_mem _ hi
    refine mem_sdiff.mpr ⟨hj,fun hd => hn ?_⟩
    simp only [Board.heads,Net.chosenMark,mem_filter]
    exact ⟨(mem_filter.mp hi).1,
      (a.field_at hr hu he hi).symm.trans (two_rows a.clock hr hu hj (mem_filter.mp hd).2)⟩
  have hc := card_le_card h₀
  have hi := (a.matched hr hu he).1.mono (show
      (↑(g.crossingSet F (Net.tag U) \ Board.heads a) : Set E) ⊆ g.crossingSet F (Net.tag U)
      from fun _ h => sdiff_subset h)
  rw [card_image_of_injOn hi] at hc
  exact (Nat.add_le_add_right hc _).trans_eq (card_sdiff_add_card_eq_card (filter_subset _ _))


theorem width_floor (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    (owners g P F (word g U)).card ≤ g.width F (Net.tag U) :=
  owner_count a.minimal (a.locked hr hu)

theorem wide_edge (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    1 ≤ g.width F (Net.tag U) :=
  (card_pos.mpr (owner_nonempty (P:=P) (F:=F) hu)).trans_le (a.width_floor hr hu)
end Scene

end Season
end Era
end
end R85
