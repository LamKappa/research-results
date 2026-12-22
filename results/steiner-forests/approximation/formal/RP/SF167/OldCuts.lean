import RP.SF167.PublicRank
import RP.SF167.Dictionary
namespace R67.Hierarchy
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {V E D : Type} [DecidableEq V]
    {A H S G K R : Finset (Finset V)} {X Y : Finset V} {x : V}

variable [Fintype V] [DecidableEq E] {g : Net V E D} {h : History E}
    {P Q : Finset E} {t : ℚ}

def regions (g : Net V E D) : History E → Finset E → Finset (Finset V)
  | .done,_ => ∅
  | .tick e _ h,P => g.active P ∪ regions g h (insert e P)
theorem appears (hX : X ∈ regions g h P) :
    ∃ B,P ⊆ B ∧ X ∈ g.parts B := by
  induction h generalizing P with
  | done => simp [regions] at hX
  | tick e r h ih =>
    rw [regions] at hX
    rcases mem_union.mp hX with hu|hu
    · exact ⟨_,Subset.rfl,(mem_filter.mp hu).1⟩
    obtain ⟨B,hb,hx⟩ := ih hu
    exact ⟨_,(subset_insert ..).trans hb,hx⟩

theorem grows (hX : X ∈ g.parts P) (hY : Y ∈ g.parts Q)
    (he : P ⊆ Q) (hx : x ∈ X) (hy : x ∈ Y) : X ⊆ Y := by
  rw [(g.eq_of_in_part hX _).mp hx,(g.eq_of_in_part hY _).mp hy]
  exact fun _ hv => g.in_block.mpr (g.lift_walk (g.in_block.mp hv) he)

theorem nested (g : Net V E D) (P : Finset E) (h : History E) : laminar (regions g h P) := by
  induction h generalizing P with
  | done => simp [regions,laminar,chain]
  | tick e r h ih =>
    rw [regions]
    intro x X hX Y hY
    obtain ⟨hX,hx⟩ := mem_filter.mp hX
    obtain ⟨hY,hy⟩ := mem_filter.mp hY
    rcases mem_union.mp hX with ha|ha <;> rcases mem_union.mp hY with hb|hb
    · exact .inl (grows (mem_filter.mp ha).1 (mem_filter.mp hb).1 Subset.rfl hx hy)
    · obtain ⟨_,h₁,h₂⟩ := appears hb
      exact .inl (grows (mem_filter.mp ha).1 h₂ ((subset_insert ..).trans h₁) hx hy)
    · obtain ⟨_,h₁,h₂⟩ := appears ha
      exact .inr (grows (mem_filter.mp hb).1 h₂ ((subset_insert ..).trans h₁) hy hx)
    exact ih _ x X (mem_filter.mpr ⟨ha,hx⟩) Y (mem_filter.mpr ⟨hb,hy⟩)

theorem region_of_record {z : Stamp V} (hz : z ∈ g.records h P t) :
    ∃ X ∈ regions g h P,Net.tag X=z.cut := by
  induction h generalizing P t with
  | done => simp [Net.records] at hz
  | tick e r h ih =>
    rw [regions]
    rw [Net.records,List.mem_append] at hz
    rcases hz with hz|hz
    · unfold Net.batch at hz
      split at hz
      · obtain ⟨X,hx,rfl⟩ := List.mem_map.mp hz
        let _ := g.data.codeV
        exact ⟨X,mem_union_left _ (mem_serial.mp hx),rfl⟩
      contradiction
    obtain ⟨X,hX,hx⟩ := ih hz
    exact ⟨X,mem_union_right _ hX,hx⟩

variable [Fintype D]
theorem realizes {σ : Mask D} (hs : σ ∈ g.labels P h) :
    ∃ X ∈ regions g h P,vector g X=σ := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  obtain ⟨X,hX,hx⟩ := region_of_record ((g.records h P 0).get_mem i)
  exact ⟨X,hX,congrArg g.sig hx⟩

def Exposed (g : Net V E D) (P : Finset E) (h : History E) (U : Submodule Bit (Mask D)) :=
  ∃ G ⊆ regions g h P,U=rows (vector g) G

theorem exposed_of_visible {L : Finset (Mask D)} (hl : L ⊆ g.labels P h) :
    Exposed g P h (rows id L) := by
  let A := (regions g h P).filter (fun X => vector g X ∈ L)
  refine ⟨A,filter_subset ..,le_antisymm ?_ ?_⟩
  · apply rows_le.mpr
    intro i hi
    obtain ⟨X,hx,rfl⟩ := realizes (hl hi)
    exact row_mem (vector g) (mem_filter.mpr ⟨hx,hi⟩)
  exact rows_le.mpr (fun i hi => row_mem id (mem_filter.mp hi).2)

theorem count {U : Submodule Bit (Mask D)} (he : Exposed g P h U)
    {ι : Type} (T : Finset ι) (w : ι → (Mask D ⧸ U))
    (hw : ∀ i ∈ T,∃ j ∈ g.labels P h,U.mkQ j=w i)
    (hn : ∀ i ∈ T,w i ≠ 0) (hi : Set.InjOn w T) :
    T.card ≤ 3*dim (rows w T) := by
  obtain ⟨G,hg,hu⟩ := he
  refine represented (nested g P h) hg hu T w ?_ hn hi
  intro i hi
  obtain ⟨σ,hσ,hσ'⟩ := hw i hi
  obtain ⟨X,hX,rfl⟩ := realizes hσ
  exact ⟨X,hX,hσ'⟩
end
end R67.Hierarchy
