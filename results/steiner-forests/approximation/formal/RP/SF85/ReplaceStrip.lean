import RP.SF85.LightCell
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

variable {lamp : Gauge} {h : g.Posts K A} {β β₀ : ℚ}


def allowanceRate (y : ι → ℚ) (i : ι) := prec*y i

theorem net_moved (hsub : Z₁ ⊆ Z) (hn : ∀ i ∈ Z,0 ≤ y₀ i)
    (hu : ∀ i ∈ Z,u₀ i ≤ y₀ i)
    (hl : (∑ i ∈ Z \ Z₁,y₀ i) ≤ c+prec*∑ i ∈ Z,y₀ i) :
    discount u₀ (allowanceRate y₀) Z₁ ≤ c+2*prec*(∑ i ∈ Z,y₀ i)-∑ i ∈ Z,u₀ i := by
  have ht := sum_sdiff hsub (f:=u₀)
  have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun _ hi _ => hn _ hi)
  have h2 := sum_le_sum (s:=Z \ Z₁) (fun i hi => hu _ (mem_sdiff.mp hi).1)
  unfold discount allowanceRate
  rw [sum_sub_distrib,←mul_sum]
  linarith only [hl,ht,h2,mul_le_mul_of_nonneg_left h1 (show 0 ≤ prec from prec_pos.le)]

theorem Surface.remove (field : g.Surface f y₀ Z K A t R₀ β lamp)
    (h : g.Posts K A) (st : g.Posts F X) (hf : g.forest F) (hk : K ⊆ F)
    (hx : h.ends ⊆ X) (hu : U ⊆ g.sites K A)
    (s : g.Stops f Z U X q (lamp.lift*t) c)
    (hbound : β*lamp.density ≤ k) (hsub : Z ⊆ Z₂)
    (hp : ∀ i ∈ Z,u₀ i ≤ y₀ i)
    (he : Promotes g f Z₂ q q' u₀ (allowanceRate y₀) (lamp.radius*t) k) :
    h.tollOf q' K ≤ st.tollOf q K+c+lamp.error*t*A.card+
       2*prec*(∑ i ∈ Z,y₀ i)-∑ i ∈ Z,u₀ i := by
  obtain ⟨I,hI,ho,hc⟩ := field.organized s h hu hbound hf hk hsub
  have h1 := ho.total st hf hk hx he
  have h2 := net_moved hI (fun _ hi => (field.weight _ hi).1.le) hp hc
  have h3 : ((g.labelsOf K A).card:ℚ) ≤ 2*(A.card:ℚ) := by
    exact_mod_cast g.strand_count field.geometry.forest field.geometry.seen
  have h4 := mul_le_mul_of_nonneg_right h3
    (show 0 ≤ 4*(lamp.radius*t) from mul_nonneg (by norm_num) (mul_pos lamp.radius_pos field.positive).le)
  unfold Gauge.error
  linarith only [h1,h2,h4]

theorem Surface.turn (field : g.Surface f y₀ Z K A t R₀ β lamp)
    (h : g.Posts K A) (st : g.Posts F X) (hf : g.forest F)
    (heq : F=K ∪ pkg.body) (hd : Disjoint K pkg.body)
    (hx : h.ends ⊆ X) (hb : pkg.marks ⊆ X) (hu : U ⊆ g.sites K A)
    (hfit : g.Fits pkg (tips Z) (g.endsAt f) (twice y₀) lamp.walk)
    (hup : g.linkedUp pkg (tips Z) (g.endsAt f) U (lamp.lift*t))
    (hbound : β*lamp.density ≤ k) (hsub : Z ⊆ Z₂)
    (hp : ∀ i ∈ Z,u₀ i ≤ y₀ i)
    (he : Promotes g f Z₂ q q' u₀ (allowanceRate y₀) (lamp.radius*t) k) :
    h.tollOf q' K ≤ st.tollOf q F+R85.p*g.fare pkg.legs+lamp.error*t*A.card+
       2*prec*(∑ i ∈ Z,y₀ i)-∑ i ∈ Z,u₀ i := by
  subst F
  obtain ⟨s⟩ := Stops.build st he.prior hf hfit hup subset_union_right hb
  have h1 := field.remove h st hf subset_union_left hx hu s hbound hsub hp he
  have h2 : st.tollOf q (K ∪ pkg.body) = st.tollOf q K+st.tollOf q pkg.body :=
    sum_union hd
  linarith only [h1,h2]

end
end R85.Net

