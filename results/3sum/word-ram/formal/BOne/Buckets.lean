import BOne.Cells
import Word3.RankScore

/-! Position buckets and disjoint layers. The layer is a within-bucket
ordinal of a value key in increasing order. Source multiplicities and
signed weights enter through the separate value table. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne
open Word3.Rank Finset

structure Buckets (Z C : Type) where
  keys : Finset ℤ
  site : ℤ → Z
  label : ℤ → C

namespace Buckets
variable {Z C M : Type} [DecidableEq Z] (D : Buckets Z C)

def bounded (K : ℕ) := ∀ z, (fiber D.keys D.site z).card ≤ K
def below (x : ℤ) := (fiber D.keys D.site (D.site x)).filter (· < x)
def index (x : ℤ) := (D.below x).card
def atSite (i : ℕ) (z : Z) (x : ℤ) := D.index x = i ∧ D.site x = z

theorem strict {x y : ℤ} (hx : x ∈ D.keys) (he : D.site x = D.site y)
    (hlt : x < y) : D.index x < D.index y := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro u hu
    obtain ⟨hf,hl⟩ := mem_filter.mp hu
    rw [he] at hf
    exact mem_filter.mpr ⟨hf,hl.trans hlt⟩
  · intro h
    have ht := h (show x ∈ D.below y from
      mem_filter.mpr ⟨mem_filter.mpr ⟨hx,he⟩,hlt⟩)
    exact lt_irrefl x (mem_filter.mp ht).2

theorem unique {x y : ℤ} (hx : x ∈ D.keys) (hy : y ∈ D.keys)
    (he : D.site x = D.site y) (hi : D.index x = D.index y) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact ((D.strict hx he h).ne hi).elim
  · exact h
  · exact ((D.strict hy he.symm h).ne hi.symm).elim

variable {K : ℕ} {D}
theorem bounded.lt (h : D.bounded K) {x : ℤ} (hx : x ∈ D.keys) : D.index x < K := by
  refine lt_of_lt_of_le (card_lt_card ?_) (h (D.site x))
  refine ⟨filter_subset _ _,?_⟩
  intro he
  have hh := he (show x ∈ fiber D.keys D.site (D.site x) from mem_filter.mpr ⟨hx,rfl⟩)
  exact lt_irrefl x (mem_filter.mp hh).2

variable (D)
def fetch [AddCommMonoid M] (f : ℤ → M) (i : ℕ) (z : Z) :=
  ∑ x ∈ D.keys, if D.atSite i z x then f x else 0

theorem fetch_at [AddCommMonoid M] (f : ℤ → M) {i : ℕ} {z : Z} {x : ℤ}
    (hx : x ∈ D.keys) (he : D.atSite i z x) : D.fetch f i z = f x := by
  unfold fetch
  rw [sum_eq_single_of_mem x hx]
  · exact ite_eq_left he
  · intro y hy hn
    exact ite_eq_right fun hh =>
      hn (D.unique hy hx (hh.2.trans he.2.symm) (hh.1.trans he.1.symm))

def paint [AddCommMonoid C] := D.fetch D.label

theorem each (h : D.bounded K) (z : Z) (f : ℤ → ℤ) :
    (∑ i ∈ range K, D.fetch f i z) = ∑ x ∈ D.keys, if D.site x = z then f x else 0 := by
  unfold fetch
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_eq_single_of_mem (D.index x) (mem_range.mpr (h.lt hx))]
  · simp [atSite]
  · intro j _ hj;exact ite_eq_right (fun hv => hj hv.1.symm)

end Buckets
end BOne
