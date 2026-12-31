import RP.SF165.Rate.Graph.Degree
import RP.SF165.Rate.Graph.Support

namespace R65.Rate.Graph.Ends
open R67 Finset
noncomputable section
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Ends V E} {b : E → Bit} {y : E → ℚ}

theorem rigid_fractional (hx : G.Feasible b y) (hl : G.Lone b y) (hf : G.Fractional y)
    (hr : (G.joinSystem b).Rigid y) : G.Dominated b y := by
  obtain ⟨c,hc,hc₀⟩ := join_supported hx
  let z := fun e => 2*oneBit (c e)-1
  let d := fun e => if e ∈ G.live y then z e else 0
  have hz : d = 0 := by
    apply rigid_zero hx hl hf hr
    · intro e he; simp [d,he]
    intro x h
    have hs : ∑ e ∈ G.degSet (G.live y) x, c e = 1 := by
      have he : ∑ e ∈ G.cut {x}, c e = 1 := (hc {x}).trans (mem_filter.mp h).2.1
      rw [← he]
      apply sum_subset inter_subset_left
      exact fun i hi hn => hc₀ i fun hh => hn (mem_inter.mpr ⟨hi,hh⟩)
    have he : ∑ e ∈ G.cut {x}, d e = ∑ e ∈ G.degSet (G.live y) x,z e := by
      simp [d,degSet]
    obtain ⟨i,j,hij,hm⟩ := card_eq_two.mp (degree_two hx hl hf hr h)
    rw [hm,sum_pair hij] at hs
    rw [he,hm,sum_pair hij]
    have he₁ : c j=c i+1 := by
      calc
        _ = c i+(c i+c j) := (add_self_cancel ..).symm
        _ = _ := by rw [hs]
    unfold z
    rw [he₁]
    linarith only [bit_unit (c i)]
  have hnone (i : E) : i ∉ G.live y := by
    intro h
    have he : 2*oneBit (c i)-1=0 := by simpa only [d,h,ite_true,z,Pi.zero_apply] using congrFun hz i
    unfold oneBit at he
    split at he <;> norm_num at he
  refine ⟨Law.point c,Law.point_support hc,?_⟩
  intro i
  rw [Law.point_avg,hc₀ i (hnone i)]
  exact hx.lo i

end
end R65.Rate.Graph.Ends
