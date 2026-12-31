import RP.SF165.Rate.Graph.Assignment

namespace R65.Rate.Graph.Zone
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h i j : E}
  {Z : Zone G h} {r : Bool} {S : Finset V} {f : Bool → E}

theorem both_partial (c : Code G v) (hs : S ⊆ Z.nodes)
    (hl : Z.Half false S i) (hr : Z.Half true S j) :
    1 ≤ (Z.along S).card := by
  have he := accounts c hs
  rw [hl.2.2,hr.2.2,sum_singleton,sum_singleton] at he
  apply card_pos.mpr
  by_contra! hn
  rw [hn,sum_empty] at he
  have eq := c.unique (opposite.mp he.symm)
  subst j
  exact opp_distinct c hl.1 hl.2.1 hr.1

theorem balance (c : Code G v) (hf : Z.Order f) (hs : S ⊆ Z.nodes) :
    Z.load f false S - Z.load f true S ≤ ((Z.along S).card:ℤ) := by
  have he := accounts c hs
  have h₀ := load_bound c hf false S
  have h₁ := load_bound c hf true S
  rcases Z.port_cases false S with ha|ha|⟨i,ha⟩
  · rw [empty_load ha];omega
  · rw [full_load c hf ha]
    rw [ha,Z.port_sum c] at he
    rcases Z.port_cases true S with hb|hb|⟨i,hb⟩
    · rw [hb,sum_empty,add_zero] at he
      have h₂ := if_H c he
      omega
    · rw [full_load c hf hb];omega
    rw [hb.2.2,sum_singleton] at he
    obtain ⟨j,_,hu,hj⟩ := port_partner c hb.1 hb.2.1
    have he' : ∑ e ∈ Z.along S,v e = v j := by
      rw [he,← hj,add_comm (v i+v j),add_self_cancel]
    have h₂ := if_port c (show j ∈ Z.ports true by rw [hu];simp) he'
    have h₃ := hb.bounds f
    omega
  have hm := ha.bounds f
  rcases Z.port_cases true S with hb|hb|⟨j,hb⟩
  · rw [hb,sum_empty,add_zero,ha.2.2,sum_singleton] at he
    have h₂ := if_port c ha.1 he
    omega
  · rw [full_load c hf hb];omega
  have hh := both_partial c hs ha hb
  have hn := hb.bounds f
  omega

structure Stream (Z : Zone G h) (f : Bool → E) (g : E → ℤ) : Prop where
  assigned : Z.Order f
  bound : Fits Z.inside g
  billed : ∀ S, ∑ x ∈ S,G.divergence Z.inside g x = Z.load f false S - Z.load f true S

theorem Stream.cut_value {g : E → ℤ} (h : Z.Stream f g) (S : Finset V) :
    ∑ i ∈ Z.along S,G.outward g S i = Z.load f false S - Z.load f true S := by
  rw [← h.billed,G.div_cut]
  rfl

theorem stream_exists [Fintype V] (c : Code G v) (hf : Z.Order f) :
    ∃ g,Z.Stream f g := by
  have hz : ∑ x,Z.supply f x = 0 := by
    rw [supply_set]
    simp only [load,attached,mem_univ,filter_true,supply_three c hf,sub_self]
  have hc (S : Finset V) : ∑ x ∈ S,Z.supply f x ≤ ((Z.inside ∩ G.cut S).card:ℤ) := by
    have h' := balance c hf (inter_subset_left : Z.nodes ∩ S ⊆ Z.nodes)
    rw [Z.load_inside c,Z.load_inside c,Z.along_restrict] at h'
    rw [supply_set]
    exact h'
  obtain ⟨g,hg,hh⟩ := G.integral_flow Z.inside (Z.supply f) hz hc
  exact ⟨g,hf,hg,fun S => (sum_congr rfl (fun _ _ => hh _)).trans (Z.supply_set f S)⟩

end
end R65.Rate.Graph.Zone
