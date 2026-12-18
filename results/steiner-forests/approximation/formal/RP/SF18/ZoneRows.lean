import RP.SF18.StaticZone
namespace RSF
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}

variable {Z₀ : Finset (Finset V)}

def fits (g : Net V E D) (P F : Finset E) (m : Finset V → ℕ)
    (Z₀ : Finset (Finset V)) (r : Era V E) (U : Finset V) :=
  ∀ J ∈ owners g P F (word g U), J ∈ Z₀ ∧ count g P F r J ≤ m J

def reached (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (m : Finset V → ℕ)
    (Z₀ : Finset (Finset V)) :=
  univ.filter fun σ => ∃ r ∈ T, ∃ U ∈ g.active r.old, word g U=σ ∧ fits g P F m Z₀ r U

def zones (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (s : ℚ) (l : Shift) :=
  univ.image (zone g P F T s l)

def coveredBy (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (m : Finset V → ℕ)
    (s : ℚ) (l : Shift) (A : Finset (Mask D)) :=
  ∀ Z₀ ∈ zones g P F T s l, reached g P F T m Z₀ ⊆ A

def usual (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (r : Era V E)
    (C : Finset V) :=
  ∀ J, 0 < count g P F r J → chamber g r J = C →
    count g P F r J ≤ baseRank ∧ age g P F T J ≤ side*r.finish

variable {A : Finset (Mask D)}

theorem cover_row (h : coveredBy g P F T m s l A) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (h0 : fits g P F m (zone g P F T s l J) r U) : word g U ∈ A :=
  h _ (mem_image_of_mem _ (mem_univ J)) (mem_filter.mpr ⟨mem_univ _,r,hr,U,hu,rfl,h0⟩)

include hc
theorem owner_group (hr : r ∈ T) (hu : U ∈ localRows g r C)
    (hj : J ∈ owners g P F (word g U)) :
    0 < count g P F r J ∧ chamber g r J = C := by
  obtain ⟨d,hd,rfl⟩ := owner_iff.mp hj
  obtain ⟨h1,h2,_⟩ := knows (hc.sound _ hr) hu hd
  exact ⟨occupied_iff.mpr ⟨d,rfl,h1⟩,(chamber_group hc hr _).trans h2⟩

theorem only_zone (hr : r ∈ T) (d : D) :
    traffic g P F r (g.target P F d) ⊆ localRows g r (place g r d) := by
  intro W hw
  obtain ⟨e,he,h1,h2⟩ := owner_row.mp hw
  rw [← owner_place hc hr he]
  exact own_rows (hc.sound _ hr) h1 h2

theorem mark_covered (hm : ∀ J, baseRank ≤ m J) (h : coveredBy g P F T m s l A)
    (hr : r ∈ T) (ha : Solo g P F r d) : label g r d ∈ A := by
  have hs := hc.sound _ hr
  obtain ⟨U,hu⟩ := (show (positions g r d).Nonempty from ⟨_,mem_insert_self _ _⟩)
  have he := ha.rows hs (own_rows hs ha.1 hu)
  have h1 : count g P F r (g.target P F d) ≤ 2 :=
    (card_le_card (only_zone hc hr d)).trans_eq ha.2.1
  rw [← he]
  refine cover_row (J:=g.target P F d) h hr (at_site ha.1 hu).1 ?_
  intro K hK
  obtain ⟨e,hd,hk⟩ := owner_iff.mp hK
  rw [he] at hd
  rw [← hk,← ha.owner hd]
  exact ⟨zone_self _ _ _ _ _ _ _,h1.trans ((show 2 ≤ baseRank by decide).trans (hm _))⟩

end Era
end
end RSF

