import RP.SF167.SideScale
import RP.SF167.PruneFresh
namespace R67.Net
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


def shellFor (F : Finset E) (U : Finset V) (levels : Finset ℚ) (κ t : ℚ) :=
  g.shell F U (κ * before levels t) (κ*t)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem shell_disjoint_all (F : Finset E) (U : Finset V) (h₀ : 0 ≤ κ) :
    (levels : Set ℚ).PairwiseDisjoint (g.shellFor F U levels κ) := by
  intro t ht u hu h
  rcases lt_or_gt_of_ne h with h|h
  · exact g.shell_disjoint (mul_le_mul_of_nonneg_left (before_le ht h) h₀)
  exact (g.shell_disjoint (mul_le_mul_of_nonneg_left (before_le hu h) h₀)).symm

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem shell_price (F : Finset E) (U : Finset V) (h₀ : 0 ≤ κ)
    (w : Net V E D) :
    ∑ t ∈ levels,w.bill (g.shellFor F U levels κ t) ≤ w.bill F := by
  unfold bill
  rw [← sum_biUnion (g.shell_disjoint_all _ _ h₀)]
  exact w.bill_mono (biUnion_subset.mpr fun _ _ => filter_subset _ _)

omit [DecidableEq V] [Fintype E] [DecidableEq ι] in
theorem shell_unit (h₀ : 0 ≤ κ) (hD : 1 ≤ D₀) (hs : SideScale Z y b₀ levels γ)
    (hγ : D₀*κ*γ ≤ 1) (hi : i₀ ∈ binAt b₀ Z t)
    (hh : g.nearRoot H U (r i₀) (κ*y i₀)) :
    ∃ G, D₀*g.bill G ≤ y i₀ ∧
      g.connectedTo (g.shellFor H U levels κ t ∪ G) U (r i₀) := by
  obtain ⟨hi',heq⟩ := bin_iff.mp hi
  subst t
  obtain ⟨v,hv,hx⟩ := hh
  obtain ⟨G,hg,hw⟩ := g.deploy_shell (H:=H) (U:=U) (x:=r i₀)
    ⟨v,hv,hx.mono (mul_le_mul_of_nonneg_left (hs.covers _ hi') h₀)⟩
    (mul_nonneg h₀ (before_nn levels (b₀ i₀)))
  refine ⟨G,?_,hw⟩
  have hd := zero_le_one.trans hD
  calc
    _ ≤ D₀*(κ*before levels (b₀ i₀)) := mul_le_mul_of_nonneg_left hg hd
    _ ≤ D₀*(κ*(γ*y i₀)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs.left hi') h₀) hd
    _ = (D₀*κ*γ)*y i₀ := by ring
    _ ≤ y i₀ := mul_le_of_le_one_left (hs.positive _ hi').le hγ

omit [Fintype E] [DecidableEq ι] in
theorem shell_batch (h₀ : 0 ≤ κ) (hD : 1 ≤ D₀) (hs : SideScale Z y b₀ levels γ)
    (hγ : D₀*κ*γ ≤ 1) (hh : ∀ i ∈ Z,g.nearRoot H U (r i) (κ*y i)) (F : Finset E) (t : ℚ) :
    ∃ G, g.routesTo G ((binAt b₀ Z t).image r) U ∧
      (g.boosted F D₀ hD).bill G ≤ (g.boosted F D₀ hD).bill (g.shellFor H U levels κ t) +
        ∑ i ∈ binAt b₀ Z t,y i := by
  let N := binAt b₀ Z t
  let w := g.boosted F D₀ hD
  let C := g.shellFor H U levels κ t
  choose! G hp hl using fun i (hi : i ∈ N) =>
    g.shell_unit h₀ hD hs hγ hi (hh i ((bin_iff.mp hi).1))
  refine ⟨C ∪ N.biUnion G,?_,(w.union_le ..).trans (add_le_add le_rfl ?_)⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,hv⟩ := hl i hi
    exact ⟨u,hu,g.lift_walk hv (union_subset_union (Subset.refl _) (subset_biUnion_of_mem _ hi))⟩
  exact (w.bill_family N G).trans (sum_le_sum fun i hi =>
    (g.raised_bound _ _ _).2.1.trans (hp _ hi))

end
end R67.Net
