import RP.SF167.VarZoneRows
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era.Season
variable [tune : Precision]
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}

variable {A : Finset (Mask D)}

include hc
theorem fixed_pure (hm : ∀ J, baseRank ≤ m J) (h : coveredBy g P F T m s l A)
    (hr : r ∈ T) (hu : U ∈ localRows g r C) (hs : usual g P F T r C)
    (hp : ¬g.multiOwner P F (word g U)) : word g U ∈ A := by
  obtain ⟨d,hd⟩ := user (mem_filter.mp hu).1
  refine cover_row (J:=g.target P F d) h hr (mem_filter.mp hu).1 ?_
  intro K hK
  obtain ⟨h1,h2⟩ := owner_group hc hr hu hK
  have h3 := (hs K h1 h2).1.trans (hm K)
  obtain ⟨e,he,hk⟩ := owner_iff.mp hK
  have h4 : g.target P F d = g.target P F e := by
    by_contra hn
    exact hp ⟨d,e,hd,he,hn⟩
  rw [h4,hk]
  exact ⟨zone_self _ _ _ _ _ _ _,h3⟩

theorem match_band (hs : Floor T s) (hr : r ∈ T) (hu : U ∈ localRows g r C)
    (h : usual g P F T r C) (hx : ¬ broken s l r.finish)
    (hj : J ∈ owners g P F (word g U)) : J ∈ roster g P F T s l r C := by
  obtain ⟨h1,h2⟩ := owner_group hc hr hu hj
  have he := owner_age hc hr h1
  have ht := (h J h1 h2).2
  exact mem_filter.mpr ⟨mem_univ _,(hs.2 _ hr).trans he,
    (band_near hs.1 (hs.2 _ hr) he ht hx).symm,h2⟩

theorem if_small (hs : Floor T s) (hm : ∀ J, baseRank ≤ m J)
    (h : coveredBy g P F T m s l A) (hr : r ∈ T) (hu : U ∈ localRows g r C)
    (ht : usual g P F T r C) (hx : ¬ broken s l r.finish)
    (hc' : (roster g P F T s l r C).card ≤ limit) : word g U ∈ A := by
  obtain ⟨d,hd⟩ := user (mem_filter.mp hu).1
  have hk := match_band hc hs hr hu ht hx
    (show g.target P F d ∈ owners g P F (word g U) from owner_iff.mpr ⟨d,hd,rfl⟩)
  refine cover_row (J:=g.target P F d) h hr (mem_filter.mp hu).1 ?_
  intro J hJ
  obtain ⟨he,ho⟩ := owner_group hc hr hu hJ
  have eq := zone_from_population hc hr hk (match_band hc hs hr hu ht hx hJ) hc'
  rw [eq]
  exact ⟨zone_self _ _ _ _ _ _ _,(ht _ he ho).1.trans (hm _)⟩

omit hc in
theorem oversized_pop (hs : Floor T s) (hr : r ∈ T)
    (hj : J ∈ roster g P F T s l r C) :
    r.finish ≤ side^widePeriods * age g P F T J ∧ chamber g r J=C := by
  obtain ⟨_,h1,h2,h3⟩ := mem_filter.mp hj
  exact ⟨band_equal hs.1 (hs.2 _ hr) h1 h2.symm,h3⟩

omit hc in
theorem exception_item (h : ¬ usual g P F T r C) :
    ∃ J, chamber g r J=C ∧
      (baseRank < count g P F r J ∨ side*r.finish < age g P F T J) := by
  unfold usual at h
  push Not at h
  obtain ⟨J,_,he,hh⟩ := h
  refine ⟨J,he,?_⟩
  by_cases h' : count g P F r J ≤ baseRank
  · exact Or.inr (hh h')
  exact Or.inl (lt_of_not_ge h')

end Era.Season
end
end R67
