import RP.SF85.SingleLayer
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

variable {γ : ℚ} {levels L₁ L₂ : Finset ℚ} {Q₀ : Rack V E} {X₀ : Finset V} {root : Finset E}
    {mapQ : ℚ → V → V → ℚ} {pr : V × V → ℚ} {T₀ : ℚ} {A₁ : Finset D} 


def Published (g : Net V E D) (q : V → V → ℚ) (pr : V × V → ℚ) (d : ℚ) :=
  ∀ e : V × V,g.walk univ e.1 e.2 → pr e ≤ q e.1 e.2 + d

theorem Posts.root_job (st : g.Posts F X)
    (hf : g.forest F) (hc : g.coversEdges F X)
    (hs : g.onNames A₁ F) (hx : g.important A₁ ⊆ X)
    (hp : Ruler g q) (hd : 0 ≤ d) (hu : g.Published q pr d) :
    g.Job pr A₁ (2*X.card) (st.tollOf q F+2*(X.card:ℚ)*d) := by
  have hs' := st.jobs_supply F
  have h1 := st.jobs_count hf hc F
  refine ⟨st.jobs F,⟨hs',h1,?_⟩,?_⟩
  · have he := sum_le_sum (s:=st.jobs F) (fun _ h => hu _ (hs' _ h))
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
    exact he.trans (add_le_add (st.amount_tasks hp F)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hd))
  intro i hi
  obtain ⟨h₁,h₂⟩ := g.important_ends hi
  exact st.all_jobs hf (hx h₁) (hx h₂) (hs i hi) (Subset.refl _)

namespace Tower
variable (P₀ : g.Tower f y₀ b₀ u₀ Z levels lamp γ β mapQ)
include P₀

theorem increments (Q₀ : Rack V E) :
    ∑ t ∈ levels,increment g Q₀ Z y₀ b₀ u₀ t =
      R85.p*g.hooksBill levels Q₀+3*prec*(∑ i ∈ Z,y₀ i) - ∑ i ∈ Z,u₀ i := by
  unfold increment hooksBill
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,P₀.scale.weight_bins,
    P₀.scale.weight_bins]

theorem root_jobs [Nonempty V]
    (i₁ : g.LadderInput f y₀ b₀ Z levels lamp root (g.important A₁) R₀ Q₀ n)
    (hr : g.onNames A₁ root)
    (hpr : g.Published (mapQ (peak id levels)) pr (4*(lamp.radius*peak id levels))) :
    g.Job pr A₁ (2*(g.important A₁).card)
      (R85.p*(g.bill (raw root levels Q₀)+g.hooksBill levels Q₀)-
        (∑ i ∈ Z,u₀ i)+3*prec*(∑ i ∈ Z,y₀ i) +
          (2*lamp.error+8*lamp.radius)*peak id levels*(g.important A₁).card) := by
  have hv := P₀.down i₁ (Subset.refl _) (fun _ _ _ h _ => h)
  rw [sdiff_self, P₀.increments] at hv
  have h0 := (Fabric.stack i₁.built).control ∅ (empty_subset _)
  unfold CappedAt at hv
  have hb : (⊥ : Finset ℚ)=∅ := rfl
  rw [hb] at hv
  have h1 : raw root ∅ Q₀=root := by simp [raw]
  have h2 : postsAt (g.important A₁) ∅ Q₀=g.important A₁ := by simp [postsAt]
  rw [h1,h2] at h0 hv
  obtain ⟨st⟩ := g.posts_exist h0.forest h0.seen
  have ha := hv _ (Subset.refl _) st
  have he := st.root_job h0.forest h0.seen hr (Subset.refl _) P₀.last
    (mul_nonneg (by norm_num) (mul_nonneg lamp.radius_pos.le (peak_nn _ _))) hpr
  refine he.relax (Subset.refl _) le_rfl ?_
  linarith only [ha]
end Tower

end
end R85.Net

