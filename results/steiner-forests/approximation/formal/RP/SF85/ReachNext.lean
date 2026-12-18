import RP.SF85.Patch
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable [Fintype E] {ι : Type} {Z Z₁ Z₂ : Finset ι}
   {r s vₜ : ι → V} {y₀ m : ι → ℚ} {D₀ D₁ R δ α β : ℚ} {i₀ j₀ : ι}

variable [DecidableEq ι] {y b₀ : ι → ℚ} {levels seen : Finset ℚ} {γ δ₀ κ ρ : ℚ}
  {root : Finset E} {X₀ : Finset V} {ℓ : ι → ℚ}

variable {g} {q q' : Patch V E}
namespace Deployment
variable (a₀ : Deployment g Z r U (fun i => κ*y i) D₀ R)


def extra (z : ι → V) := Z.image fun i => (a₀.stop i,z i)

def patch (z : ι → V) : Patch V E :=
  ⟨a₀.frame,a₀.marks ∪ Z.image a₀.stop ∪ Z.image z,a₀.hooks ∪ a₀.extra z⟩

def endsAt (z : ι → V) (X : Finset V) (ρ : ℚ) :=
  ∀ i ∈ Z,z i ∈ X ∧ g.within (a₀.stop i) (z i) (ρ*y i)

include a₀ in
omit [DecidableEq ι] in
theorem nearby_turn (hx : x ∈ g.sites a₀.frame (Z.image r)) :
    ∃ i ∈ Z,g.shortIn a₀.frame x (a₀.bend i) (κ*y i-g.metric (a₀.bend i) (a₀.stop i)) := by
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨e,he,hh⟩ := g.mem_vertices.mp hx
    obtain ⟨i,hi,h⟩ := a₀.placed _ he
    obtain ⟨hv,hb⟩ := a₀.forward i hi
    have hc := g.path_contact a₀.guard.forest hv h
    have hm : g.walk (a₀.part i) x (r i) := hh.elim (fun h => h.symm ▸ hc.1) (fun h => h.symm ▸ hc.2)
    exact ⟨i,hi,a₀.part i,g.path_sub ..,g.walk_trans hm (g.path_walk a₀.guard.forest hv),
      le_sub_iff_add_le.mpr hb⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨i,hi,a₀.paths i hi⟩

omit [DecidableEq ι] in
theorem marked (z : ι → V) : a₀.marks ⊆ (a₀.patch z).marks :=
  subset_union_left.trans subset_union_left

omit [DecidableEq ι] in
theorem fits (he : a₀.endsAt s X ρ) : g.Fits (a₀.patch s) Z r y κ := by
  refine ⟨?_,?_,?_,a₀.part,?_,?_⟩
  · calc
      _ ≤ (a₀.marks ∪ Z.image a₀.stop).card+(Z.image s).card := card_union_le ..
      _ ≤ (20*Z.card+Z.card)+Z.card :=
        Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add a₀.size card_image_le)) card_image_le
      _ = 22*Z.card := by omega
  · rintro _ hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact a₀.marked s (a₀.starts _ hi)
  · intro e he'
    rcases mem_union.mp he' with hh|hh
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
      exact a₀.reaches i hi
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    exact (he _ hi).2.raw
  · intro i hi
    obtain ⟨hw,hc⟩ := a₀.forward i hi
    have hl := (le_add_of_nonneg_right (g.metric_nn ..)).trans hc
    refine ⟨hl,fun e hh v hv => ?_⟩
    have hm := g.path_contact a₀.guard.forest hw hh
    exact ⟨_,hv.elim (fun h => h.symm ▸ hm.1) (fun h => h.symm ▸ hm.2),hl⟩
  intro e he'
  obtain ⟨i,hi,h⟩ := a₀.placed _ he'
  exact mem_biUnion.mpr ⟨i,hi,h⟩

omit [DecidableEq ι] in
theorem paid (he : a₀.endsAt s X ρ) :
    g.fare (a₀.patch s).legs ≤ g.fare a₀.hooks + ρ*∑ i ∈ Z,y i := by
  rw [mul_sum]
  exact (g.fare_union _ _).trans (add_le_add le_rfl
    (g.cost_pairs (f:=fun i => (a₀.stop i,s i)) (fun _ h => (he _ h).2)))

end Deployment

end
end R85.Net

