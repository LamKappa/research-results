import RP.SF167.BridgeBand
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
    {ι : Type} [DecidableEq ι] {Z Z₁ Z₂ : Finset ι} {f : ι → Pouch D} {r : ι → V}
    {vₜ : ι × Arm → V} {i₀ j₀ : ι} {z₀ : ι × Arm} {y₀ b₀ u₀ tax : ι → ℚ}
    {b₁ t₀ D₀ R₀ h₁ h₂ δ₀ : ℚ} {r₀ k n m N₀ : ℕ}
    {pkg : Patch V E}
open Parcel

namespace Stops
variable (s : g.Stops f Z U X q t c) (st : g.Posts F X)

def priorTo (g : Net V E D) (F : Finset E) (a x y : V) := g.path F a x ⊆ g.path F a y

/-- A layout ready for erasing one older interval. The forward order is
the inclusion order on prefixes, so zero-length edges require no tie in length. -/
structure InOrder (s : g.Stops f Z U X q t c) (a b : V) (I : Finset ι) (S : Finset ι) (F : Finset E) (k : ℕ) (r : ℚ) : Prop where
  here : I ⊆ Z
  labels : I ⊆ S
  nodes : ∀ z ∈ s.yards I,g.between F a z b
  first : ∀ J ⊆ I,J.Nonempty → ∃ A ⊆ J,A.Nonempty ∧ A.card ≤ k ∧
    (∀ x ∈ s.yards A,∀ y ∈ s.yards A, room g f r x y A) ∧
    (∀ x ∈ s.yards A,∀ y ∈ s.yards (J \ A),x ≠ y ∧ priorTo g F a x y)

omit [DecidableEq ι] in
theorem yards_sub (h : Z₁ ⊆ Z₂) : s.yards Z₁ ⊆ s.yards Z₂ :=
  image_mono _ (tips_sub h)

omit [DecidableEq ι] in
theorem yards_nonempty (h : Z₁.Nonempty) : (s.yards Z₁).Nonempty := by
  obtain ⟨i,hi⟩ := h
  exact ⟨_,mem_image_of_mem s.site (tip_iff.mpr hi : (i,headArm) ∈ tips Z₁)⟩

omit [DecidableEq ι] in
theorem yards_marked (h : Z₁ ⊆ Z) : s.yards Z₁ ⊆ X := by
  intro w hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
  exact s.mark j (tips_sub h hj)

omit [DecidableEq ι] in
theorem sites_max (hf : g.forest F) (hw : g.walk F a b)
    (h : ∀ z ∈ s.yards Z₁,g.between F a z b) (hn : Z₁.Nonempty) :
    ∃ x ∈ s.yards Z₁,∃ y ∈ s.yards Z₁,
      priorTo g F a x y ∧ g.walk F x y ∧ ∀ z ∈ s.yards Z₁,g.between F x z y := by
  obtain ⟨x,hx,h₁⟩ := exists_min_image _ (fun v => (g.path F a v).card) (s.yards_nonempty hn)
  obtain ⟨y,hy,h₂⟩ := exists_max_image _ (fun v => (g.path F a v).card) (s.yards_nonempty hn)
  have hx' := g.between_walk (h x hx)
  have hy' := g.between_walk (h y hy)
  exact ⟨x,hx,y,hy,g.path_sort hw (h _ hx) (h _ hy) (h₁ _ hy),
    g.walk_trans (g.walk_symm hx') hy',fun z hz =>
      g.mid_walk hf hx' (g.path_sort hw (h _ hx) (h _ hz) (h₁ _ hz))
        (g.path_sort hw (h _ hz) (h _ hy) (h₂ _ hz)) (g.between_walk (h _ hz)) hy'⟩

omit [Fintype V] [Fintype E] in
theorem split_price (st : g.Posts F X) (hf : g.forest F) (hw : g.walk F a b)
    (hx : g.between F a x b) (hy : g.between F a y b) (hxy : priorTo g F a x y) :
    st.tollOf q (g.path F x y) + st.tollOf q (g.path F y b) = st.tollOf q (g.path F x b) := by
  have hb := g.walk_trans (g.walk_symm (g.between_walk hx)) hw
  have hz := g.mid_walk hf (g.between_walk hx) hxy (g.between_sub hy) (g.between_walk hy) hw
  rw [g.path_delete hf (g.between_walk hz) hb (g.between_sub hz)]
  unfold Posts.tollOf
  rw [add_comm]
  exact sum_sdiff (g.between_sub hz)

end Stops

end
end R67.Net
