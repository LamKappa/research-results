import RP.SF165.Rate.Graph.TwoSides
import RP.SF165.Rate.Graph.SingleCut

namespace R65.Rate.Graph.Ends
open R67 Finset
noncomputable section
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {G : Ends V E} {S : Finset V} {x z : V} {b : E → Bit} {y : E → ℚ}

theorem merge_dominated (hx : x ∉ S) (hz : z ∉ Sᶜ)
    (h₁ : G.parity S b = 1) (h₂ : ∑ i ∈ G.cut S,y i = 1)
    (hp : (G.restrictTo S x).Dominated b y)
    (hq : (G.restrictTo Sᶜ z).Dominated b y) :
    G.Dominated b y := by
  obtain ⟨p,ha,hu⟩ := hp
  obtain ⟨q,hc,hv⟩ := hq
  have hw : (G.cut S).Nonempty := by
    by_contra! e
    simp [e] at h₂
  obtain ⟨i,hi⟩ := hw
  have hP : TightOn p (G.cut S) y := by
    apply tight_on h₂ _ hu
    intro j hj
    have h := ha j hj S
    rw [parity,parity,G.cut_same hx (Subset.refl _)] at h
    exact h.trans h₁
  have hQ : TightOn q (G.cut S) y := by
    apply tight_on h₂ _ hv
    intro j hj
    have h := hc j hj Sᶜ
    rw [parity,parity,G.cut_same hz (Subset.refl _),complement] at h
    exact h.trans h₁
  obtain ⟨r,hr,hs,ht⟩ := couple_tight hP hQ i
  refine ⟨r.map (fun a => G.paste S a.1 a.2),?_,?_⟩
  · intro j hj
    obtain ⟨h₃,h₄,h₅⟩ := ht _ _ ha hc j hj
    exact paste_join hx hz h₃ h₄ h₅
  intro e
  rw [Law.map_avg]
  by_cases he : G.a e ∈ S
  · simpa only [paste,he,ite_true] using (hr (fun a => oneBit (a e))).trans_le (hu e)
  simpa only [paste,he,ite_false] using (hs (fun a => oneBit (a e))).trans_le (hv e)

end
end R65.Rate.Graph.Ends
