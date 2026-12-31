import RP.SF165.Stop.Embed

/-! Instantiate the common comparison board directly from the true
completion and the original certified ordinary grouping. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

namespace Transfer
variable {P : Finset E} {h : History E} {Z : Finset (TrialID V E)}

omit [Fintype V] in
theorem real_value (hr : g.Roster P h S p) (hw : g.Wood P F H) :
    (weighted g P h).bill (realIds V H) = g.bill F := by
  rw [weighted_bill hr,g.shipped,ship,show (realIds V H).toLeft = H by ext;simp]
  have h0 : g.ghostBill h P (realIds V H) = 0 := by
    rw [ghostBill,realIds,sum_map]
    exact sum_eq_zero fun _ _ => rfl
  rw [h0,add_zero,hw.unpaid]

theorem temp_value (hi : Interface g P F h S p rank o Z a)
    (hw : g.Wood P F H) :
    (weighted g P h).bill Z + (weighted g P h).rent (realIds V H ∪ Z) p = o.G := by
  have h0 : g.realBill P Z = 0 := by
    apply sum_eq_zero
    intro i hh
    have hr := (g.group_dates hi.history _ hh).1
    cases i with
    | inl => contradiction
    | inr => rfl
  rw [weighted_bill (g.group_roster hi.history),h0,zero_add,rent]
  change g.ghostBill h P Z + (∑ U ∈ g.overlay.parts (realIds V H ∪ Z), peak p U) = _
  rw [replace hw]
  exact g.group_price hi.history

theorem earlier (_hi : Interface g P F h S p rank o Z a) (hw : g.Wood P F H)
    (he : reaches (weighted g P h) (realIds V H) Z U W b) : met g P F h Z U W b := by
  obtain ⟨x,hx,y,hy,hxy⟩ := he
  refine ⟨x,hx,y,hy,g.overlay.lift_walk hxy (union_subset_union (real_subset V hw.sub) ?_)⟩
  intro i hh
  obtain ⟨hz,hl⟩ := mem_filter.mp hh
  change g.physicalFee P i + max 0 (g.virtualFee h P i) < b at hl
  exact mem_filter.mpr ⟨hz,(le_max_right _ _).trans_lt
    ((le_add_of_nonneg_left (g.physical_nn P i)).trans_lt hl)⟩

variable [Fintype E]
theorem board (hi : Interface g P F h S p rank o Z a) (hw : g.Wood P F H) :
    Board (weighted g P h) (g.menu P h p) (realIds V H) Z p rank a (g.bill F) o := by
  have h0 := g.group_roster hi.history
  have hp := (g.prize_balance h0).1
  have he : (weighted g P h).parts (realIds V H) = g.parts (P ∪ F) := same_parts hw
  refine ⟨hp,?_,forest hw hi,?_,real_value h0 hw,temp_value hi hw,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (union_subset_union (real_subset V hw.sub) (Subset.refl Z)).trans
      (g.ready_iff.mp (g.original_trial hi.history).1)
  · apply disjoint_left.mpr
    intro i hh hz
    have ht := (g.group_dates hi.history _ hz).1
    cases i with
    | inl => contradiction
    | inr => exact fake_not_real hh
  · intro i hz
    have ht := g.group_dates hi.history i hz
    have hu := (ht.2.2.2.2 ht.1).2
    have hneg : g.physicalFee P i = 0 := by
      have hh := ht.1
      cases i with
      | inl => contradiction
      | inr => rfl
    change g.physicalFee P i + max 0 (g.virtualFee h P i) ≤ _ ∧
      g.physicalFee P i + max 0 (g.virtualFee h P i) ≤ _
    rw [hneg,zero_add,max_eq_right (g.ghost_nn h0 i)]
    exact hu
  · rw [he]
    intro U hu
    have c := hi.owners _ hu
    refine ⟨c.s_nn,c.s_le,c.lead_nn,c.lead_le,c.head,?_,c.solo⟩
    intro hx
    obtain ⟨h₁,h₂,h₃,_,h₄,h₅,h₆⟩ := c.active hx
    exact ⟨h₁,h₂,h₃,mem_filter.mpr ⟨mem_univ _,h₄⟩,h₄,h₅,h₆⟩
  · rw [he];exact hi.first
  · rw [he];exact hi.second
  · rw [he];exact hi.rank_gap
  · rw [he];exact hi.two
  · rw [he];exact hi.unprotected
  · rw [he]
    exact fun _ hu _ hv hn h' => hi.unique _ hu _ hv hn (earlier hi hw h')
  rw [he]
  exact fun _ hu _ hv hn hs hm h' => hi.solitary _ hu _ hv hn hs hm (earlier hi hw h')

theorem from_input (hi : Interface g P F h S p rank o Z a) (hf : g.Minimal P F) :
    let d := problem g P h p rank
    ∃ R K, Board d.net d.stock R K p rank a (g.bill F) o := by
  intro d
  obtain ⟨H,hw⟩ := g.wood_of_minimal hf
  exact ⟨_,_,lift_board (d:=d) (board hi hw)⟩

end Transfer

end
end R65.Stop
