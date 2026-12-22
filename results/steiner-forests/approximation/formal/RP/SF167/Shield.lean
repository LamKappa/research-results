import RP.SF167.RoadGuard
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

omit [Fintype V] [DecidableEq E] in
theorem vertices_mono (hs : C ⊆ F) : g.vertices C ⊆ g.vertices F :=
  union_subset_union (image_mono _ hs) (image_mono _ hs)

variable {g} {D₀ R : ℚ} {hm : 1 ≤ D₀}

omit [Fintype V] in
theorem bestOn.taut (h : (g.boosted S D₀ hm).bestOn F X) (hf : g.forest F)
    (hr : g.RunIn F X K a b) (hx : x ∈ g.vertices K) (hy : y ∈ g.vertices K)
    (hh : g.within x y t) : g.shortIn K x y (D₀*t) := by
  obtain ⟨T,ht,he⟩ := g.raise_path S hm hh
  have hxy := hr.along hf hx hy
  have hw := g.lift_walk hxy hr.sub
  have hs := g.path_min hxy hr.sub
  have hb := h.straight hf hr.same hw hs ht
  exact ⟨_,hs,g.path_walk hf hw,(g.raised_bound _ _ hm).1.trans (hb.trans he)⟩

omit [Fintype V] in
theorem bestOn.closed_end (h : (g.boosted S D₀ hm).bestOn F X) (hf : g.forest F)
    (hr : g.RunIn F X K a b) (hx : x ∈ g.vertices K)
    (hw : g.walk F x y) (hex : g.between F x a y ∨ g.between F x b y)
    (hh : g.within x y t) : g.onRim x a b (D₀*t) := by
  obtain ⟨T,ht,he⟩ := g.raise_path S hm hh
  obtain ⟨ha,hb,h1,h2⟩ := hr.halves hf hx
  have h0 (v) (hv : g.walk F x v) (hp : g.path F x v ⊆ K)
      (he' : g.between F x v y) : g.within x v (D₀*t) :=
    ⟨_,g.path_walk hf hv,(g.raised_bound _ _ hm).1.trans ((h.prefix hf hw he' hr.same hp ht).trans he)⟩
  exact hex.imp (h0 _ ha h1) (h0 _ hb h2)

theorem bestOn.shield (h : (g.boosted S D₀ hm).bestOn F X)
    (hf : g.forest F) (hc : g.coversEdges F X)
    (hnew : ∀ K a b,g.RunIn F X K a b → ∀ x ∈ g.vertices K,∀ y ∈ g.vertices F,
      ∀ t,t ≤ R → g.within x y t → ¬g.walk F x y → g.onRim x a b (D₀*t)) :
    g.Guard F X D₀ R := by
  refine ⟨hf,hc,fun _ _ _ hr _ hx _ hy _ hh => h.taut hf hr hx hy hh,?_⟩
  intro K a b hr C u v hs hd x hx y hy t htr ht
  left
  by_cases hw : g.walk F x y
  · exact h.closed_end hf hr hx hw (hr.exit_other hf hc hx hw hy hs.sub hd) ht
  exact hnew _ _ _ hr _ hx _ (g.vertices_mono hs.sub hy) _ htr ht hw

theorem Core.shield (s : (g.boosted S D₀ hm).Core F A₀ fee₀) (hfee : D₀*R < fee₀) :
    g.Guard F (g.important A₀) D₀ R := by
  apply s.best.shield s.acyclic s.span
  intro K a b hr x hx y hy t ht hh hn
  have hw := s.fusion (mem_union_left _ (g.vertices_mono hr.sub hx))
    (mem_union_left _ hy) (g.raise_path S hm hh)
    ((mul_le_mul_of_nonneg_left ht (zero_le_one.trans hm)).trans_lt hfee)
  exact (hn hw).elim

end
end R67.Net
