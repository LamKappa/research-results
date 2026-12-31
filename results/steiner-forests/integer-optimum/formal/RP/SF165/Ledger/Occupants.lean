import RP.SF165.Public.Frame
import RP.SF167.OwnerChambers

namespace R65.Ledger
noncomputable section
open R67 R67.Era Finset R65.Public R65.Public.Meter
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ}
    {T : Finset (Era V E)} {r q : Era V E} {U W J K C S : Finset V} {x y : V} {d : D}
    {m : V → ℚ} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}
    {Z : Finset (TrialID V E)}

theorem alive_part (hj : 0 < Era.count g P F r J) : J ∈ g.parts (P ∪ F) := by
  obtain ⟨d,rfl,_⟩ := occupied_iff.mp hj
  exact g.mem_parts _ _

theorem present_part (hj : J ∈ presentOwners g P F r C) : J ∈ g.parts (P ∪ F) :=
  alive_part (present_at.mp hj).1

theorem present_two (hj : J ∈ presentOwners g P F r C) : 2 ≤ Era.count g P F r J :=
  occupied_two (present_at.mp hj).1

theorem rows_in (hc : ActualClock g P F h Y T) (hr : r ∈ T)
    (hj : J ∈ presentOwners g P F r C) :
    traffic g P F r J ⊆ localRows g r C := by
  intro U hu
  obtain ⟨hu,hi⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hu,(post_owner hc hr hu hi).2.symm.trans (present_at.mp hj).2⟩

theorem local_person (hc : ActualClock g P F h Y T) (hr : r ∈ T)
    (hu : U ∈ localRows g r C) :
    owners g P F (word g U) ⊆ presentOwners g P F r C := by
  obtain ⟨hu',rfl⟩ := mem_filter.mp hu
  exact beneath hc hr hu'

theorem occupies (hu : U ∈ g.active r.old) (hj : J ∈ owners g P F (word g U)) :
    U ∈ traffic g P F r J := mem_filter.mpr ⟨hu,hj⟩

variable (c : Public.Scene g P F h S m ρ Y T Z)
include c

theorem people_exact (hr : r ∈ T) (C : Finset V) :
    ∑ J ∈ presentOwners g P F r C,heldAt r J = (localRows g r C).card := by
  let B := (presentOwners g P F r C).biUnion fun J => r.names ∩ J
  have hd : (presentOwners g P F r C : Set (Finset V)).PairwiseDisjoint
      (fun J => r.names ∩ J) := by
    intro J hJ K hK hne
    apply disjoint_left.mpr
    intro x hx hy
    exact hne (((g.eq_of_in_part (present_part hJ) _).mp (mem_inter.mp hx).2).trans
      ((g.eq_of_in_part (present_part hK) _).mp (mem_inter.mp hy).2).symm)
  have eq : B.card = (localRows g r C).card := by
    have hb : B ⊆ r.names := by
      intro x hx
      obtain ⟨_,_,hu⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hu).1
    have hi : g.independent r.old B := fun _ hx _ hy he =>
      (c.clock.sound _ hr).1.sep _ (hb hx) _ (hb hy) he
    rw [←g.independent_card hi]
    congr 1
    ext U
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨J,hj,hx⟩ := mem_biUnion.mp hx
      exact rows_in c.clock hr hj (c.in_row hr (present_part hj)
        (mem_inter.mp hx).2 (mem_inter.mp hx).1)
    intro hu
    obtain ⟨d,hd⟩ := user (mem_filter.mp hu).1
    obtain ⟨hv,_,hw⟩ := knows (c.clock.sound _ hr) hu hd
    obtain ⟨x,hx,hp,_⟩ := local_end (c.clock.sound _ hr) hv hw
    obtain ⟨y,hy,hxy⟩ := (c.clock.sound _ hr).1.full _ hp
    have he : g.block r.old y = U := (g.block_eq.mpr (g.walk_symm hxy)).trans
      (((g.eq_of_in_part (parent_part (mem_filter.mp hu).1) _).mp hx).symm)
    have hj := (mem_filter.mp (c.in_row hr (g.mem_parts (P ∪ F) y)
      (g.block_self _ _) hy)).2
    rw [he] at hj
    exact mem_image.mpr ⟨y,mem_biUnion.mpr ⟨_,local_person c.clock hr hu hj,
      mem_inter.mpr ⟨hy,g.block_self _ _⟩⟩,he⟩
  rw [←eq]
  exact (card_biUnion hd).symm

end
end R65.Ledger
