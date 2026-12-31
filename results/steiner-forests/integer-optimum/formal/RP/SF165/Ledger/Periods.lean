import RP.SF165.Ledger.Occupants
import RP.SF165.Ledger.PulseCash

namespace R65.Ledger
noncomputable section
open R67 R67.Era Finset R65.Public R65.Public.Meter
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ}
    {T : Finset (Era V E)} {r q : Era V E} {U W J K C S : Finset V} {x y : V} {d : D}
    {m : V → ℚ} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}
    {Z : Finset (TrialID V E)}


variable (c : Public.Scene g P F h S m ρ Y T Z)
include c

theorem chosen_cell (hr : r ∈ T) (hC : C ∈ clusters g r) :
    ∑ J ∈ presentOwners g P F r C,(if Leads g P F ρ J r then 2*Cfg.a else 0) = 2*Cfg.a := by
  obtain ⟨J,hJ,hl⟩ := has_lead c hr hC
  rw [sum_eq_single_of_mem J hJ,ite_eq_left hl]
  intro W hW hw
  exact ite_eq_right (fun hm => hw (c.solitary_leader hr hm hl
    ((present_at.mp hW).2.trans (present_at.mp hJ).2.symm)))

theorem active_due (hr : r ∈ T) :
    ∑ J ∈ aliveOwners g P F r,listDue g P F T ρ b J r =
    ∑ J ∈ g.parts (P ∪ F),listDue g P F T ρ b J r := by
  apply sum_subset (fun _ hJ => alive_part (mem_filter.mp hJ).2)
  intro J hJ he
  have hz : Era.count g P F r J = 0 := Nat.eq_zero_of_not_pos fun h =>
    he (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hn : ¬Leads g P F ρ J r := by
    rintro ⟨d,hd,hv⟩
    exact (occupied_iff.mpr ⟨d,hd,hv.1⟩).ne' hz
  rw [listDue,ite_eq_right hn,zero_add]
  exact no_bonus (Nat.eq_zero_of_le_zero ((c.owned_count hr hJ).trans_eq hz))

omit c in
theorem offset_integral (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (adj : Finset V → ℚ) :
    ∑ r ∈ T,r.len*(∑ J ∈ aliveOwners g P F r, 2*adj J) =
      ∑ J,adj J*(2*age g P F T J) := by
  simp only [age,aliveOwners,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro J _
  apply sum_congr rfl
  intro r _
  split <;> ring

def targetDue (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (ρ : D → ℕ)
    (b : Finset V → Stop.Crown V) (adj : Finset V → ℚ) (r : Era V E) (C : Finset V) :=
  2*Cfg.a + ∑ J ∈ presentOwners g P F r C,(bonus g P F T ρ b J r + 2*adj J)

theorem chamber_integral (adj : Finset V → ℚ) :
    (∑ r ∈ T,r.len*∑ C ∈ clusters g r,targetDue g P F T ρ b adj r C) =
     (Meter.read g P F T ρ b).award + ∑ J,adj J*(2*age g P F T J) := by
  rw [←listDue_sum,←offset_integral,←sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [←mul_add,←active_due c hr,←sum_add_distrib,←split_chambers c.clock hr]
  apply congrArg (r.len*·)
  refine sum_congr rfl fun C hC => ?_
  simp only [listDue,targetDue,add_assoc,sum_add_distrib,chosen_cell c hr hC]

end
end R65.Ledger
