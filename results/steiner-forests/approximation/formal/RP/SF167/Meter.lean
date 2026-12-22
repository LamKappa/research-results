import RP.SF167.Diameter
import RP.SF167.Carrier
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} {R D₀ t₀ : ℚ} {st : g.Posts F X}


def meter (g : Net V E D) (d : ℚ) (hd : 0 ≤ d) : Net V E D :=
  {g with cost := fun i => min (g.cost i) d
          nn := fun _ => le_min (g.nn _) hd}

omit [Fintype V] in
theorem Posts.runIn (st : g.Posts F X) (h : W₁ ∈ g.labelsOf F X) :
    g.RunIn F X (g.strand F X W₁) (st.head W₁) (st.tail W₁) :=
  ⟨st.ready _ h,st.line _ h,g.same_strand _ _ _⟩

omit [Fintype V] in
theorem Guard.intrinsic (h : g.Guard F X D₀ R) (r : g.RunIn F X K a b)
    (hx : x ∈ g.vertices K) (hy : y ∈ g.vertices K) (hw : g.within x y t) :
    g.bill (g.path F x y) ≤ D₀*t := by
  obtain ⟨H,hH,h₁,h₂⟩ := h.short _ _ _ r _ hx _ hy _ hw
  exact (g.bill_mono (g.path_min h₁ (hH.trans r.sub))).trans h₂

theorem Guard.segment_bill (h : g.Guard F X D₀ R) (r : g.RunIn F X K a b)
    (hD : 0 ≤ D₀) (hd : 0 ≤ d) (hc : 0 ≤ c) (z : V) (hs : H ⊆ K)
    (hx : ∀ i ∈ H,∃ x,g.edgeEnd i x ∧ g.within x z c) :
    (g.meter d hd).bill H ≤ D₀*(2*c)+2*d := by
  let w (i : E) := if i ∈ H then min (g.cost i) d else 0
  have hw : (∑ i ∈ K,w i) = (g.meter d hd).bill H := by
    unfold w
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs];rfl
  rw [←hw]
  have hfirst (i : E) (_ : i ∈ K) : 0 ≤ w i ∧ w i ≤ d ∧ w i ≤ g.cost i := by
    unfold w
    split
    · exact ⟨le_min (g.nn _) hd,min_le_right ..,min_le_left ..⟩
    exact ⟨le_rfl,hd,g.nn _⟩
  have hpt (i : E) (h : 0 < w i) : i ∈ H := by
    by_contra hn
    simp [w,hn] at h
  apply g.edge_diameter h.forest r.walk r.path (mul_nonneg hD (by positivity)) hd hfirst
  intro i hi hp j hj hq
  obtain ⟨x,he,hx'⟩ := hx i (hpt _ hp)
  obtain ⟨y,hf,hy'⟩ := hx j (hpt _ hq)
  exact ⟨x,y,he,hf,h.intrinsic r (g.mem_vertices.mpr ⟨_,hi,he⟩)
    (g.mem_vertices.mpr ⟨_,hj,hf⟩) ((hx'.trans hy'.symm).mono (two_mul c).symm.le)⟩

end
end R67.Net
