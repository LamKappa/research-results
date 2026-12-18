import RP.SF85.CoordinateCell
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
variable {s : g.Stops f Z U X q t c} {h : g.Posts K A}


def sameBlock (s : g.Stops f Z U X q t c) (K : Finset E) (A : Finset V)
    (i : ι) := g.strandAt K A (s.site (i,headArm))

def slot (s : g.Stops f Z U X q t c) (h : g.Posts K A) (n m : ℕ) (d : ℚ)
    (i : ι) := h.location n m d (s.site (i,headArm))

structure Stays (s : g.Stops f Z U X q t c) (h : g.Posts K A)
    (Z₁ : Finset ι) (k n : ℕ) (d b₁ : ℚ) : Prop where
  sub : Z₁ ⊆ Z
  scale : 0 < d
  cycles : 0 < n
  small : t+(n:ℚ)*d ≤ b₁
  vertex : ∀ z ∈ tips Z₁,s.site z ∈ g.vertices K
  same : ∀ z ∈ tips Z₁,g.strandAt K A (s.site z)=s.sameBlock K A z.1
  far : ∀ z ∈ tips Z₁,∀ z' ∈ tips Z₁,z.1=z'.1 → h.addrOf (s.site z)-h.addrOf (s.site z') ≤ d
  pack : ∀ I ⊆ Z₁,(∀ x ∈ s.yards I,∀ y ∈ s.yards I,g.within x y ((n:ℚ)*d)) →
     I.card ≤ k

structure Cohort (s : g.Stops f Z U X q t c) (h : g.Posts K A)
    (Z₁ : Finset ι) (k n m : ℕ) (d b₁ : ℚ) : Prop extends s.Stays h Z₁ k n d b₁ where
  located : ∀ z ∈ tips Z₁, h.location n m d (s.site z)=s.slot h n m d z.1

theorem Stays.keep (h₀ : s.Stays h Z₁ k n d b₁)
    (hn : ∀ i ∈ Z₁,0 ≤ y₀ i) (hn' : 1 ≤ (n:ℚ)*prec) :
    ∃ j < n,∃ I ⊆ Z₁,s.Cohort h I k n j d b₁ ∧
      ∑ i ∈ Z₁ \ I,y₀ i ≤ prec*∑ i ∈ Z₁,y₀ i := by
  let r (z : Arm) (i : ι) := h.markAt d (s.site (i,z))
  have hx (x y : Arm) (i) (hi : i ∈ Z₁) : r x i ≤ r y i + 1 :=
    h.index_near h₀.scale (h₀.far (i,x) (tip_iff.mpr hi) (i,y) (tip_iff.mpr hi) rfl)
  have ne : (univ : Finset Arm).Nonempty := ⟨headArm,mem_univ _⟩
  choose lo hlo using fun i => exists_min_image _ (fun b => r b i) ne
  choose hi hhi using fun i => exists_max_image _ (fun b => r b i) ne
  obtain ⟨j,hj,I,hs,hl,hc⟩ := shifted_cells (u:=fun i => r (hi i) i) (v:=fun i => r (lo i) i)
    h₀.cycles (fun i he => hx _ _ i he) (fun i he => hx _ _ i he) hn
  have ht := tips_sub hs
  refine ⟨j,hj,I,hs,⟨⟨hs.trans h₀.sub,h₀.scale,h₀.cycles,h₀.small,fun _ h => h₀.vertex _ (ht h),
    fun _ h => h₀.same _ (ht h),fun _ h _ h' => h₀.far _ (ht h) _ (ht h'),
    fun _ h => h₀.pack _ (h.trans hs)⟩,?_⟩,?_⟩
  · rintro ⟨i,b⟩ hb
    have hw : i ∈ I := tip_iff.mp hb
    have hu (z : Arm) : shifted n j (r z i) = shifted n j (r (lo i) i) := by
      have h1 : r (lo i) i ≤ r z i := (hlo i).2 z (mem_univ _)
      have h2 : r z i ≤ r (hi i) i := (hhi i).2 z (mem_univ _)
      have h3 := hx (hi i) (lo i) i (hs hw)
      rcases (show r z i=r (lo i) i ∨ r z i=r (hi i) i by omega) with he|he
      · rw [he]
      rw [he];exact hl i hw
    exact (hu b).trans (hu headArm).symm
  have hp : (0:ℚ) < n := by exact_mod_cast h₀.cycles
  exact hc.trans ((div_le_iff₀' hp).mpr (by rw [←mul_assoc];exact le_mul_of_one_le_left (sum_nonneg hn) hn'))

namespace Cohort
variable (batch : s.Cohort h Z₁ k n m d b₁)
include batch

omit [DecidableEq ι] in
theorem stamped (hi : i₀ ∈ Z₁) (z : Arm) :
    g.strandAt K A (s.site (i₀,z)) = s.sameBlock K A i₀ ∧
    h.location n m d (s.site (i₀,z)) = s.slot h n m d i₀ :=
  ⟨batch.same _ (tip_iff.mpr hi),batch.located _ (tip_iff.mpr hi)⟩

omit [DecidableEq ι] in
theorem road (he : x ∈ s.yards (cellFor Z₁ (s.sameBlock K A) W₁)) :
    g.strandAt K A x=W₁ ∧ x ∈ g.vertices K := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp he
  obtain ⟨hi,hh⟩ := mem_filter.mp (tip_iff.mp hz)
  exact ⟨(batch.same z (tip_iff.mpr hi)).trans hh,batch.vertex z (tip_iff.mpr hi)⟩

end Cohort

end Stops

end
end R85.Net

