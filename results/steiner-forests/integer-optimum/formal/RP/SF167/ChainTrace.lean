import RP.SF167.Cographic
import RP.SF167.Blocks
namespace R67.Hierarchy
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {V E D : Type} [DecidableEq V]
    {A H S G K R : Finset (Finset V)} {X Y : Finset V} {x : V}


def chain (R : Finset (Finset V)) :=
  ∀ X ∈ R,∀ Y ∈ R,X ⊆ Y ∨ Y ⊆ X
def laminar (H : Finset (Finset V)) :=
  ∀ x : V,chain (H.filter fun A => x ∈ A)

def along (H : Finset (Finset V)) (x : V) := H.filter fun U => x ∈ U
def below (H : Finset (Finset V)) (X : Finset V) := H.filter fun U => X ⊆ U
def above (H : Finset (Finset V)) (X : Finset V) := H.filter fun U => X ⊂ U
def diff (H : Finset (Finset V)) (t : Finset (Finset V) → Bit) (X : Finset V) :=
  t (below H X)-t (above H X)

omit [DecidableEq V] in
theorem least_member (hc : chain R) (he : R.Nonempty) :
    ∃ X ∈ R,∀ Y ∈ R,X ⊆ Y := by
  obtain ⟨X,hx,hm⟩ := exists_min_image _ card he
  refine ⟨X,hx,fun Y hy => ?_⟩
  rcases hc X hx Y hy with h|h
  · exact h
  exact (eq_of_subset_of_card_le h (hm Y hy)) ▸ h

theorem below_all (h : ∀ Y ∈ R,X ⊆ Y) : below R X=R := by
  ext Y
  exact mem_filter.trans ⟨And.left,fun h' => ⟨h',h Y h'⟩⟩

theorem above_all (h : ∀ Y ∈ R,X ⊆ Y) : above R X=R.erase X := by
  ext Y
  rw [mem_erase,above,mem_filter]
  exact ⟨fun hh => ⟨(Finset.ssubset_iff_subset_ne.mp hh.2).2.symm,hh.1⟩,
    fun hh => ⟨hh.2,Finset.ssubset_iff_subset_ne.mpr ⟨h _ hh.2,hh.1.symm⟩⟩⟩

theorem diff_erase (h : ∀ Y ∈ R,X ⊆ Y) (hy : Y ∈ R.erase X)
    (t : Finset (Finset V) → Bit) :
    diff R t Y=diff (R.erase X) t Y := by
  have ht (Z) (hne : Y ⊆ Z) : Z ≠ X := by
    rintro rfl
    exact (mem_erase.mp hy).1 (Subset.antisymm hne (h _ (mem_erase.mp hy).2))
  have hb : below R Y=below (R.erase X) Y := by
    ext Z
    simp only [below,mem_filter,mem_erase]
    exact ⟨fun hh => ⟨⟨ht Z hh.2,hh.1⟩,hh.2⟩,fun hh => ⟨hh.1.2,hh.2⟩⟩
  have ha : above R Y=above (R.erase X) Y := by
    ext Z
    simp only [above,mem_filter,mem_erase]
    exact ⟨fun hh => ⟨⟨ht Z hh.2.1,hh.1⟩,hh.2⟩,fun hh => ⟨hh.1.2,hh.2⟩⟩
  rw [diff,hb,ha]
  rfl

theorem telescope (hc : chain R) (t : Finset (Finset V) → Bit) :
    ∑ Y ∈ R,diff R t Y=t R-t ∅ := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty,sub_self]
    obtain ⟨X,hx,h⟩ := least_member hc he
    have hr : chain (R.erase X) := fun U hu W hw =>
      hc U (mem_erase.mp hu).2 W (mem_erase.mp hw).2
    rw [← add_sum_erase _ _ hx,sum_congr (rfl : R.erase X=R.erase X)
      (fun Y hy => diff_erase h hy t),ih _ (erase_ssubset hx) hr,diff,below_all h,above_all h]
    abel

theorem diff_along (hx : x ∈ X) (t : Finset (Finset V) → Bit) :
    diff H t X=diff (along H x) t X := by
  have hb : below H X=below (along H x) X := by
    ext U
    simp only [along,below,mem_filter]
    exact ⟨fun hh => ⟨⟨hh.1,hh.2 hx⟩,hh.2⟩,fun hh => ⟨hh.1.1,hh.2⟩⟩
  have ha : above H X=above (along H x) X := by
    ext U
    simp only [along,above,mem_filter]
    exact ⟨fun hh => ⟨⟨hh.1,hh.2.1 hx⟩,hh.2⟩,fun hh => ⟨hh.1.1,hh.2⟩⟩
  rw [diff,hb,ha]
  rfl

theorem walk_sum (hl : laminar H) (t : Finset (Finset V) → Bit) (x : V) :
    ∑ X ∈ along H x,diff H t X=t (along H x)-t ∅ :=
  (sum_congr rfl fun _ h => diff_along (mem_filter.mp h).2 t).trans (telescope (hl x) _)

end
end R67.Hierarchy
