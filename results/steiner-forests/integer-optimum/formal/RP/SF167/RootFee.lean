import RP.SF167.StrandPosts
import RP.SF167.Spread
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

def retains (F G : Finset E) (B : Finset V) :=
  ∀ x ∈ B,∀ y ∈ B,g.walk F x y → g.walk G x y

def objective (F : Finset E) (X : Finset V) (fee₀ : ℚ) :=
  g.bill F+fee₀*(g.spread F X : ℚ)

structure Core (Q : Finset E) (A₀ : Finset D) (fee₀ : ℚ) : Prop where
  nonneg : 0 ≤ fee₀
  on : g.onNames A₀ Q
  acyclic : g.forest Q
  span : g.coversEdges Q (g.important A₀)
  optimal : ∀ T, g.onNames A₀ T →
    g.objective Q (g.important A₀) fee₀ ≤ g.objective T (g.important A₀) fee₀

omit [Fintype V] [DecidableEq V] in
theorem retains.sub (hs : F ⊆ G) (X : Finset V) : g.retains F G X :=
  fun _ _ _ _ hw => g.lift_walk hw hs

theorem reduced (ht : g.retains Q G X) (hs : G ⊆ Q) :
    g.spread G X = g.spread Q X :=
  g.spread_eq fun _ hx _ hy => ⟨ht _ hx _ hy,fun hw => g.lift_walk hw hs⟩

omit [Fintype V] [DecidableEq V] in
theorem covers_root (he : i ∈ Q) (hn : ¬ g.retains Q (Q.erase i) X) :
    (g.usersOf Q X i).Nonempty := by
  unfold retains at hn
  push Not at hn
  obtain ⟨x,hx,y,hy,hw,hn⟩ := hn
  exact ⟨(x,y),(g.users_mem hx hy hw).mpr (g.in_path.mpr ⟨he,hn⟩)⟩

omit [Fintype V] [DecidableEq V] in
theorem root_trim (Q : Finset E) (X : Finset V) :
    ∃ H ⊆ Q, g.retains Q H X ∧ g.forest H ∧ g.coversEdges H X := by
  let s := Q.powerset.filter fun H => g.retains Q H X
  obtain ⟨H,hH,hmin⟩ := exists_min_image s card
    ⟨Q,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),retains.sub g (Subset.refl _) X⟩⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hH
  have hs := mem_powerset.mp h₁
  have ht (i) (hi : i ∈ H) : ¬ g.retains H (H.erase i) X := by
    intro hr
    exact (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs),
      fun x hx y hy hw => hr x hx y hy (h₂ x hx y hy hw)⟩)).not_gt (card_lt_card (erase_ssubset hi))
  exact ⟨H,hs,h₂,fun i hi h => ht i hi (fun _ _ _ _ => g.bypass h),
    fun _ h => g.covers_root h (ht _ h)⟩

theorem core_exists [Fintype E] (hs : g.onNames A₀ F) (hn : 0 ≤ fee₀) :
    ∃ Q,g.Core Q A₀ fee₀ := by
  let X := g.important A₀
  let s := univ.filter (g.onNames A₀)
  obtain ⟨G,hG,hmin⟩ := exists_min_image s (fun H => g.objective H X fee₀)
    ⟨F,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨Q,hq,hr,hf,hc⟩ := g.root_trim G X
  refine ⟨Q,hn,?_,hf,hc,?_⟩
  · intro d hd
    obtain ⟨hx,hy⟩ := g.important_ends hd
    exact hr _ hx _ hy ((mem_filter.mp hG).2 d hd)
  intro H hH
  apply le_trans _ (hmin H (mem_filter.mpr ⟨mem_univ _,hH⟩))
  unfold objective
  rw [g.reduced hr hq]
  exact add_le_add (g.bill_mono hq) le_rfl

end
end R67.Net
