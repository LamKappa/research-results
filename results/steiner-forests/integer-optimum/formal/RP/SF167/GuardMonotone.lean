import RP.SF167.GuardPairs
namespace R67.Guard
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
  {g : Net V E D} {P F : Finset E} {v : E → Mask D} {r : E} {a b d : D}

def group (g : Net V E D) (P F : Finset E) (v : E → Mask D) (r : E)
    (a b : D) (k : Code) :=
  (F ×ˢ F).filter fun u => paired F v r a b u ∧ code g P F r a b k u
def size (g : Net V E D) (P F : Finset E) (a : D) (u : E × E) :=
  (branch g P F a u.1).card
def active (v : E → Mask D) (u : E × E) (d : D) := v u.1 d ≠ 0

variable (hm : g.Minimal P F) (hr : g.Routing P F v) (ht : r ∈ F) (ha : v r a ≠ 0)
include hm hr ht ha

theorem varying (b : D) (k : Code) (d : D) :
    forward (group g P F v r a b k) (size g P F a) (active v) d ∨
    backward (group g P F v r a b k) (size g P F a) (active v) d := by
  have hf {u : E × E} (hu : paired F v r a b u) :
      active v u d ↔ across (branch g P F a u.1) (g.ask d).1 (g.ask d).2 :=
    description hm hr hu.1 (g.owned hm hr hu.1 hu.2.2.2.1) d
  have hsub {u l : E × E} (hu : paired F v r a b u) (hl : paired F v r a b l)
      (hs : size g P F a u ≤ size g P F a l) :
      branch g P F a u.1 ⊆ branch g P F a l.1 :=
    nested_of_size hm hr hu.1 hu.2.2.2.1 hl.1 hl.2.2.2.1 hs
  by_cases he : v r d = 0
  · by_cases hs : k.2.2 = true
    · right
      intro u hu l hl hz hh
      obtain ⟨h₁,_,_,h₁'⟩ := (mem_filter.mp hu).2
      obtain ⟨h₂,_,h₂',_⟩ := (mem_filter.mp hl).2
      have hw := side_in hm hr ht ha h₂ h₁.1 h₁.2.2.2.1 h₂' (h₁'.mpr hs)
      exact (hf h₁).mpr (inside (hsub h₁ h₂ hz) hw ((hf h₂).mp hh)
        (both_cross hm hr ht ha h₂ he hh))
    left
    intro u hu l hl hz hh
    obtain ⟨h₁,_,h₁',_⟩ := (mem_filter.mp hu).2
    obtain ⟨h₂,_,_,h₂'⟩ := (mem_filter.mp hl).2
    have hw := side_out hm hr ht ha h₁ h₂.1 h₂.2.2.2.1 h₁' (fun h => hs (h₂'.mp h))
    exact (hf h₂).mpr (outside (hsub h₁ h₂ hz) hw ((hf h₁).mp hh)
      (both_cross hm hr ht ha h₁ he hh))
  have hc := (description hm hr ht (g.owned hm hr ht ha) d).mp he
  by_cases hi : k.1 = true
  · left
    intro u hu l hl hz hh
    obtain ⟨h₁,_⟩ := (mem_filter.mp hu).2
    obtain ⟨h₂,h₂',_⟩ := (mem_filter.mp hl).2
    rw [ite_eq_left hi] at h₂'
    exact (hf h₂).mpr (middle (hsub h₁ h₂ hz) h₂' ((hf h₁).mp hh) hc)
  right
  intro u hu l hl hz hh
  obtain ⟨h₁,h₁',_⟩ := (mem_filter.mp hu).2
  obtain ⟨h₂,_⟩ := (mem_filter.mp hl).2
  rw [ite_eq_right hi] at h₁'
  exact (hf h₁).mpr (middle h₁' (hsub h₁ h₂ hz) hc ((hf h₂).mp hh))

variable [DecidableEq D]
theorem eight_groups (b : D) (x : Mask D) :
    ∃ R : Finset D, R.card ≤ 16 ∧
      ∀ u : E × E, paired F v r a b u → agrees R (v u.1) x → v u.1 = x := by
  let Q := fun (k : Code) (S : Finset D) =>
    ∀ i ∈ group g P F v r a b k, agrees S (v i.1) x → v i.1 = x
  have hex : ∀ k, ∃ S : Finset D, S.card ≤ 2 ∧ Q k S := fun k =>
    detectors _ (size g P F a) (fun i => v i.1) x (varying hm hr ht ha b k)
  obtain ⟨R,hR,he⟩ := combine Q _ hex
  refine ⟨R,?_,?_⟩
  · simpa [Code] using hR
  intro u hu hh
  obtain ⟨k,hk⟩ := coded hm hr ht ha hu
  obtain ⟨S,hS,hh'⟩ := he k
  exact hh' _ (mem_filter.mpr ⟨mem_product.mpr ⟨hu.1,hu.2.1⟩,hu,hk⟩) (restrict hh hS)

end
end R67.Guard
