import RP.SF85.ActualStops
namespace R85.Net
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

omit [DecidableEq ι] in
theorem arm (hf : g.forest F) (hx : x ∈ X) (ha : Z₁ ⊆ Z)
    (hse : ∀ z ∈ s.yards Z₁,g.between F x z y) (hi : z₀ ∈ tips Z₁) :
    g.jobGraph.walk (st.jobs (g.path F x y) ∪ (s.yards Z₁).biUnion s.links)
      x (g.endsAt f z₀) := by
  obtain ⟨_,hm,hs⟩ := s.stopsAt ha hi
  have h1 := st.all_jobs hf hx hm (hse _ hs) (g.path_sub _ _ _)
  exact g.jobGraph.walk_trans (g.jobGraph.lift_walk h1 subset_union_left)
    (g.jobGraph.lift_walk (g.jobGraph.walk_symm (s.via ha hi)) subset_union_right)

omit [DecidableEq ι] in
theorem furnish (hf : g.forest F) (hq : Ruler g q)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : g.walk F x y)
    (ha : Z₁ ⊆ Z) (hsub : Z₁ ⊆ Z₂) (hn : Z₁.Nonempty) (hk : Z₁.card ≤ k)
    (hse : ∀ z ∈ s.yards Z₁,g.between F x z y)
    (hr : room g f b₁ x y Z₁) :
    Bundle g f Z₂ q b₁ k x y Z₁ (st.tollOf q (g.path F x y)+s.allowance Z₁) := by
  let H := st.jobs (g.path F x y) ∪ (s.yards Z₁).biUnion s.links
  refine ⟨hsub,hn,hk,hr,H,?_,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with h|h
    · exact st.jobs_supply _ _ h
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp h
    exact s.clear v _ hv
  · intro z hz
    rcases mem_insert.mp hz with h|h
    · rw [h];exact g.jobGraph.lift_walk (st.travels hf hx hy hxy) subset_union_left
    have hw (i) (hi : i ∈ Z₁) (z : Arm) :=
      s.arm st hf hx ha hse (z₀:=(i,z)) (tip_iff.mpr hi)
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact hw i.1 (mem_product.mp hi).1 (i.2,false)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hw i.1 (mem_product.mp hi).1 (i.2,true)
  exact (hq.combine ..).trans (add_le_add (st.amount_tasks hq _) (s.paid hq _))

theorem unit_price (hf : g.forest F) (hq : Ruler g q)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : g.walk F x y)
    (ha : Z₁ ⊆ Z) (hsub : Z₁ ⊆ Z₂) (hn : Z₁.Nonempty) (hk : Z₁.card ≤ k)
    (hse : ∀ z ∈ s.yards Z₁,g.between F x z y)
    (hr : room g f b₁ x y Z₁) (u tax : ι → ℚ) :
    PathBill g f Z₂ q u tax b₁ k x y Z₁
      (st.tollOf q (g.path F x y)+s.allowance Z₁+discount u tax Z₁) :=
  .unit (s.furnish st hf hq hx hy hxy ha hsub hn hk hse hr)

end Stops

end
end R85.Net

