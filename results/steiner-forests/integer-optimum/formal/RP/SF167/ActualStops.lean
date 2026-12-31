import RP.SF167.ActualLinks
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


omit [DecidableEq ι] in
theorem Stops.build (st : g.Posts F X) (hq : Ruler g q) (hf : g.forest F)
    (hfit : g.Fits pkg (tips Z) (g.endsAt f) (twice y₀) b₁)
    (hup : g.linkedUp pkg (tips Z) (g.endsAt f) U t)
    (hb : pkg.body ⊆ F) (hx : pkg.marks ⊆ X) :
    Nonempty (g.Stops f Z U X q t (st.tollOf q pkg.body + R67.p*g.fare pkg.legs)) := by
  let W := st.jobs pkg.body ∪ pkg.legs
  have hs : Supplied g univ W := fun _ h =>
    (mem_union.mp h).elim (st.jobs_supply _ _) (hfit.serves _)
  have ht (j) (hj : j ∈ tips Z) :
      g.pairNet.nearRoot W (U ∩ X) (g.endsAt f j) t := by
    obtain ⟨y,hy,h1,h2⟩ := hup _ (mem_union_right _ (mem_image_of_mem _ hj))
    have hm := hfit.listed (mem_image_of_mem _ hj)
    rw [insert_eq_of_mem hm] at h1 h2
    refine ⟨y,mem_inter.mpr ⟨hy,hx h1⟩,h2 W subset_union_right ?_⟩
    intro x hx' z hz c hc
    exact (st.carries_at hf hb x (hx hx') z (hx hz) c hc).more subset_union_left
  exact stops_exist hq hs ht ((hq.combine _ _).trans
    (add_le_add (st.amount_tasks hq _) (expense_cap hq hfit.serves)))

namespace Stops
variable (s : g.Stops f Z U X q t c)

def yards (I : Finset ι) := (tips I).image s.site
def side (v : V) := expense q (s.links v)
def allowance (I : Finset ι) := ∑ v ∈ s.yards I,s.side v

omit [DecidableEq ι] in
theorem stopsAt (h : Z₁ ⊆ Z) (hz : z₀ ∈ tips Z₁) :
    s.site z₀ ∈ U ∧ s.site z₀ ∈ X ∧ s.site z₀ ∈ s.yards Z₁ :=
  ⟨s.high _ (tips_sub h hz),s.mark _ (tips_sub h hz),mem_image_of_mem _ hz⟩

omit [DecidableEq ι] in
theorem via (h : Z₁ ⊆ Z) (hz : z₀ ∈ tips Z₁) :
    g.jobGraph.walk ((s.yards Z₁).biUnion s.links) (g.endsAt f z₀) (s.site z₀) :=
  g.jobGraph.lift_walk (s.route _ (tips_sub h hz))
    (subset_biUnion_of_mem _ (s.stopsAt h hz).2.2)

omit [DecidableEq ι] in
theorem paid (hq : Ruler g q) (I : Finset ι) :
    expense q ((s.yards I).biUnion s.links) ≤ s.allowance I :=
  hq.family _ _

omit [DecidableEq ι] in
theorem total_pay (hq : Ruler g q) (I : Finset ι) :
    s.allowance I ≤ c :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hq.nonnegative _)).trans s.total

theorem add_pay (h : Disjoint (s.yards Z₁) (s.yards Z₂)) :
    s.allowance (Z₁ ∪ Z₂)=s.allowance Z₁+s.allowance Z₂ := by
  unfold allowance
  rw [show s.yards (Z₁ ∪ Z₂) = s.yards Z₁ ∪ s.yards Z₂ by rw [yards,tips_union,image_union];rfl,
    sum_union h]

end Stops

end
end R67.Net
