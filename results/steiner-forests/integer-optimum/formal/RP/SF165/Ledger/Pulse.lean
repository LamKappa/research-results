import RP.SF165.Public.Frame
import RP.SF165.Ledger.Payees
import RP.SF167.OwnerChambers

namespace R65.Ledger
noncomputable section
open R67 R67.Era Finset R65.Public R65.Public.Meter
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ}
    {T : Finset (Era V E)} {r q : Era V E} {U W J K C S : Finset V} {x y : V} {d : D}
    {m : V → ℚ} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}
    {Z : Finset (TrialID V E)}

def bonus (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (ρ : D → ℕ)
    (b : Finset V → Stop.Crown V) (J : Finset V) (r : Era V E) :=
  (if isX J r then Cfg.doc else 0) +
  (if isEp g P F T ρ b J r then 2*Cfg.doc else 0) +
  (if isEa g P F T ρ b J r then 2*Cfg.rate else 0) +
  (if isH2 b J r then 2*Cfg.rate else 0) +
  (if isH3 b J r then min (3*Cfg.rate) (2*Cfg.due) else 0)

def listDue (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (ρ : D → ℕ)
    (b : Finset V → Stop.Crown V) (J : Finset V) (r : Era V E) :=
  (if Leads g P F ρ J r then 2*Cfg.a else 0) + bonus g P F T ρ b J r

omit [Fintype D] in
theorem volume_dot (A : Finset V → Era V E → Prop) (p : ℚ) :
    ∑ r ∈ T,r.len*(∑ J ∈ g.parts (P ∪ F),if A J r then p else 0) =
      p * Meter.volume g P F T A / 2 := by
  unfold Meter.volume height
  rw [mul_sum,div_eq_mul_inv,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_filter,sum_mul]
  apply sum_congr rfl
  intro r _
  split <;> ring

theorem listDue_sum (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (ρ : D → ℕ)
    (b : Finset V → Stop.Crown V) :
    (∑ r ∈ T,r.len*∑ J ∈ g.parts (P ∪ F),listDue g P F T ρ b J r) =
      (Meter.read g P F T ρ b).award := by
  simp only [listDue,bonus,sum_add_distrib,mul_add]
  rw [volume_dot,volume_dot,volume_dot,volume_dot,volume_dot,volume_dot]
  unfold Exposure.award Exposure.tracks Meter.read
  dsimp only
  ring

variable (c : Public.Scene g P F h S m ρ Y T Z)
    (u : Public.Allocation g P F S m ρ T b)
include c

theorem has_lead (hr : r ∈ T) (hC : C ∈ clusters g r) :
    ∃ J ∈ presentOwners g P F r C,Leads g P F ρ J r := by
  obtain ⟨d,he,hd⟩ := c.winner hr hC
  exact ⟨_,present_at.mpr ⟨occupied_iff.mpr ⟨d,rfl,hd.1⟩,(chamber_group c.clock hr d).trans he⟩,d,rfl,hd⟩

theorem first_private (hr : r ∈ T) (hp : privateTime g P F r J) :
    Leads g P F ρ J r := by
  obtain ⟨K,hK,hL⟩ := has_lead c hr (as_group c.clock hr
    (mem_filter.mpr ⟨mem_univ J,(private_iff.mp hp).1⟩))
  exact mem_singleton.mp (hp ▸ hK) ▸ hL

theorem held_first (hr : r ∈ T) (hJ : Rebate.Hold g P F h T J)
    (hn : ¬Leads g P F ρ J r) :
    ∃ q ∈ T,q.finish < r.finish ∧ Public.alone g P F J q := by
  obtain ⟨⟨q,hq,ha⟩,_⟩ := hJ
  exact ⟨q,hq,lt_of_not_ge fun h => hn (c.lower_lead J _ hq _ hr h (first_private c hq ha.1)),ha⟩

theorem held_two (hr : r ∈ T) (hJ : Rebate.Hold g P F h T J)
    (hn : ¬Leads g P F ρ J r) (hj : 0 < Era.count g P F r J) :
    Era.count g P F r J = 2 := by
  obtain ⟨q,hq,h,_,h₂⟩ := held_first c hr hJ hn
  exact le_antisymm ((count_mono (c.clock.nested hq hr h.le).1).trans_eq h₂) (occupied_two hj)

include u in
theorem secured_pair (hr : r ∈ T) (hJ : Rebate.Hold g P F h T J)
    (hn : ¬Leads g P F ρ J r) (hj : J ∈ g.parts (P ∪ F)) (he : live J 2 r) :
    isEp g P F T ρ b J r := by
  obtain ⟨q,hq,hq',ha⟩ := held_first c hr hJ hn
  have h₀ := c.leading hq (first_private c hq ha.1) (u.valid J hj)
  have hle := c.owned_count hq hj
  have hm : (r.names ∩ J) = (q.names ∩ J) := by
    apply eq_of_subset_of_card_le (inter_subset_inter (c.earlier hr hq hq'.le) (Subset.refl _))
    exact (hle.trans_eq ha.2).trans he
  refine ⟨he,hn,?_,fun e => e.2 q hq hq'.le ha⟩
  have hb := u.valid J hj
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (q.names ∩ J).card from
    lt_of_lt_of_le (by decide : 0<2) h₀.1)
  have hk := hb.active ((c.alive hq (mem_inter.mp hx).1).trans_le (Net.le_peak m (mem_inter.mp hx).2))
  exact (mem_inter.mp (hm.symm ▸ (mem_inter.mpr ⟨h₀.2,(mem_erase.mp hk.2.2.1).2⟩ :
    (b J).u ∈ q.names ∩ J))).1

end
end R65.Ledger
