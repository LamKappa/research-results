import RP.SF165.Rate.Graph.Rigid
import RP.SF165.Rate.Graph.TightMerge

/-! Odd-cut domination on finite undirected multigraphs. This proof needs
neither a numerical LP solver nor a pre-existing T-join theorem. -/
namespace R65.Rate.Graph.Ends
open R67 Finset
noncomputable section
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]

theorem joins (G : Ends V E) (b : E → Bit) (y : E → ℚ) (hy : G.Feasible b y) :
    G.Dominated b y := by
  refine Poly.reduce (G.system_bounded b)
    (fun _ _ _ ht hu => dominated_mix ht hu) ?_ (system_good.mpr hy)
  intro x hx hr
  have hf := system_good.mp hx
  by_cases h₁ : G.Fractional x
  · by_cases h₂ : G.Lone b x
    · exact rigid_fractional hf h₂ h₁ hr
    obtain ⟨S,hs,ht,hh,hu⟩ := split_tight h₂
    obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) hh)
    obtain ⟨c,hc⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) hu)
    have hA := (mem_sdiff.mp ha).2
    have hC := (mem_sdiff.mp hc).2
    exact merge_dominated hA hC hs ht
      (joins (G.restrictTo S a) b x (hf.rename _))
      (joins (G.restrictTo Sᶜ c) b x (hf.rename _))
  unfold Fractional at h₁
  push Not at h₁
  obtain ⟨e,he,he'⟩ := h₁
  exact unfold_dominated he (le_antisymm (hf.hi e) he')
    (joins (G.rename (fold (G.a e) (G.b e))) b x (hf.rename _))
termination_by G.verts.card
decreasing_by
  · exact G.shrink S a hh
  · exact G.shrink Sᶜ c hu
  · exact G.merge_smaller (G.a_mem e) (G.b_mem e) he

end
end R65.Rate.Graph.Ends
