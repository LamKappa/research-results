import RP.SF167.PairSpan

namespace R67.Binary
open Finset Submodule Module
open scoped Classical
noncomputable section
variable {V D E : Type} [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {v : E → Mask D}
    {r : E} {a : D} {x y : E}

/-- Orient each pair by the coordinate a. Repetition of the same vector
is harmless. -/
def axis (F : Finset E) (v : E → Mask D) (r : E) (a : D) (e : E) :=
  e ∈ F ∧ v e ≠ 0 ∧ v e a=0 ∧ ∃ j ∈ F,v j=v e+v r

omit [DecidableEq E] in
theorem annihilate {T : Finset E} (ht : ∀ i ∈ T, v i a=0) :
    rows v T ≤ (LinearMap.proj (R:=Bit) (φ:=fun _ : D => Bit) a).ker :=
  rows_le.mpr fun i hi => ht i hi

variable [Fintype D] (hm : g.Minimal P F) (hr : g.Routing P F v)
   (ht : r ∈ F) (ha : v r a ≠ 0)
include hm hr ht ha

theorem triple_failure {A : Finset E} {z : E} (hz : axis F v r a z)
    (all : ∀ i ∈ A, axis F v r a i)
    (hi : ∀ B ⊂ A,v z ∉ rows v B) (hs : v z ∈ rows v A)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) : False := by
  let G := (A.erase x).erase y
  let L := (rows v G).mkQ
  have hsub : G ⊆ A := (erase_subset ..).trans (erase_subset ..)
  have hg : G ⊆ F := fun _ h => (all _ (hsub h)).1
  have hp := contracted hm hr hg
  have h₀ : rows v G ≤ (LinearMap.proj (R:=Bit) (φ:=fun _ : D => Bit) a).ker :=
    annihilate fun _ h => (all _ (hsub h)).2.2.1
  let φ := (rows v G).liftQ (LinearMap.proj (R:=Bit) (φ:=fun _ : D => Bit) a) h₀
  obtain ⟨h₁,h₂,h₃⟩ := minimum_pair hi hs hx hy hne
  obtain ⟨hc,hn,hd⟩ := plane_triple h₁ h₂ h₃
  let T := ({L (v x),L (v y),L (v z)} : Finset _)
  have hw : ∀ q ∈ T, ∃ i, axis F v r a i ∧ q = L (v i) := by
    intro q hq
    simp only [T,mem_insert,mem_singleton] at hq
    rcases hq with h|h|h
    · exact ⟨x,all x hx,h⟩
    · exact ⟨y,all y hy,h⟩
    exact ⟨z,hz,h⟩
  apply no_seven hp T hc hn (L (v r)) φ ha
  · intro q hq
    obtain ⟨i,h,rfl⟩ := hw q hq
    exact h.2.2.1
  · intro q hq
    obtain ⟨i,h,rfl⟩ := hw q hq
    exact ⟨i,h.1,rfl⟩
  · intro q hq
    rcases mem_insert.mp hq with h|h
    · rw [h,zero_add]
      exact ⟨r,ht,rfl⟩
    obtain ⟨i,hwit,rfl⟩ := hw q h
    obtain ⟨j,hj,hv⟩ := hwit.2.2.2
    exact ⟨j,hj, (congrArg L hv).trans (map_add L _ _)⟩
  exact (dim_mono hd).trans ((dim_sup_le ..).trans
    (Nat.add_le_add (dim_one_le _) (dim_one_le _)))

theorem no_dependence {B : Finset E} {z : E} (hz : axis F v r a z)
    (all : ∀ i ∈ B, axis F v r a i) (hs : v z ∈ rows v B) :
    ∃ i ∈ B,v i=v z := by
  let S := B.powerset.filter fun A => v z ∈ rows v A
  obtain ⟨A,hA,hmn⟩ := S.exists_min_image Finset.card
    ⟨B,mem_filter.mpr ⟨mem_powerset_self _,hs⟩⟩
  obtain ⟨hsub,hmem⟩ := mem_filter.mp hA
  have hh := mem_powerset.mp hsub
  have hi : ∀ U ⊂ A, v z ∉ rows v U := by
    intro U hu hx
    exact (card_lt_card hu).not_ge
      (hmn _ (mem_filter.mpr ⟨mem_powerset.mpr (hu.1.trans hh),hx⟩))
  have hc : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact Classical.byContradiction (triple_failure hm hr ht ha hz (fun _ h => all _ (hh h)) hi
      hmem hx hy)
  obtain h|⟨i,hi'⟩ := A.eq_empty_or_nonempty
  · rw [h,rows_empty,Submodule.mem_bot] at hmem
    exact (hz.2.1 hmem).elim
  have he : A = {i} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi')
    (by simpa using hc) |>.symm
  rw [he,singleton] at hmem
  exact ⟨i,hh hi',((unique_span hmem).resolve_left hz.2.1).symm⟩

end
end R67.Binary
