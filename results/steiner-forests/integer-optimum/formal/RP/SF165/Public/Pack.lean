import RP.SF165.Public.Stream

namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode Tempo.Sweep
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {g : Net V E D} {P Q I F : Finset E} {h : History E} {s t : ℚ}
  {w : E → ℚ} {x y z : V} {d e f : D} {S U B : Finset V} {i : E}
  {l : List (Line E)} {ρ : D → ℕ} {p : V → ℚ}
variable {T : Finset (Era V E)} {r q : Era V E} {Y : ℚ}
    {Z L K : Finset (TrialID V E)} {a : TrialID V E} {W J : Finset V}

variable [Fintype D]
open Stop

open Meter

/- Every submitted rate, apart from the first owner's base, is read on
a disjoint class of the same positions. -/
namespace Scene
variable (c : Scene g P F h S p ρ Y T K)
  {b : Finset V → Crown V} (u : Allocation g P F S p ρ T b)
include c u

theorem b_decompose (hU : U ∈ g.parts (P ∪ F)) :
    (b U).b p U =
      height T (Leads g P F ρ U) +
      height T (isEp g P F T ρ b U) + height T (isEa g P F T ρ b U) +
      height T (isH2 b U) + height T (isH3 b U) := by
  rw [c.b_eq (u.valid _ hU)]
  simp only [layers,← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  have h := c.leading (U:=U) hr (hb:=u.valid U hU)
  by_cases hl : Leads g P F ρ U r
  · obtain ⟨hn,ha⟩ := h hl
    simp [isEp,isEa,isH2,isH3,hl,hn,ha]
  by_cases h₂ : live U 2 r
  · by_cases ha : hasU (b U) r
    · by_cases ht : bare g P F T U r <;>
        simp [isEp,isEa,isH2,isH3,hl,h₂,ha,ht]
    · have hn : 2 ≤ heldAt r U := h₂
      rcases eq_or_lt_of_le hn with he|he
      · simp [isEp,isEa,isH2,isH3,hl,h₂,ha,he.symm]
      · simp [isEp,isEa,isH2,isH3,hl,h₂,ha,show 3 ≤ heldAt r U from he,ne_of_gt he]
  · have ht : ¬bare g P F T U r := fun hp => h₂ hp.1
    have hn : ¬ 2 ≤ heldAt r U := h₂
    simp [isEp,isEa,isH2,isH3,ht,hl,h₂,show heldAt r U ≠ 2 by omega,
      show ¬3 ≤ heldAt r U by omega]

theorem second_total :
    ∑ U ∈ g.parts (P ∪ F), (b U).b p U = (read g P F T ρ b).S2 := by
  rw [sum_congr rfl (fun U hU => c.b_decompose u (U:=U) hU)]
  simp only [sum_add_distrib,Exposure.S2,Exposure.S1,Exposure.D,Meter.read,Meter.volume]
  ring

theorem first_total :
    ∑ U ∈ g.parts (P ∪ F), peak p U = (read g P F T ρ b).S1 := by
  rw [sum_congr rfl (fun U hU => c.single_split u (U:=U) hU),sum_add_distrib,c.second_total u]
  change (read g P F T ρ b).X + (read g P F T ρ b).S2 = _
  rw [Exposure.S2]
  ring

theorem bridge : Interface g P F h S p (rank g ρ) (read g P F T ρ b) K b := by
  refine ⟨?_,fun _ hU => c.owner_legal u hU,c.first_total u,c.second_total u,?_,?_,?_,?_,?_⟩
  · have h₀ : (read g P F T ρ b).G = Y := c.integrate
    rw [h₀]
    exact c.timeline
  · rw [sum_congr rfl (fun U hU => c.gap_split u (U:=U) hU),sum_add_distrib]
    rfl
  · exact sum_congr rfl fun U hU => c.just_two (u.valid U hU)
  · apply le_trans (sum_le_sum (fun U hU => c.loose u (U:=U) hU))
    change _ ≤ Meter.volume g P F T (isEa g P F T ρ b) + Meter.volume g P F T (isH2 b) + Meter.volume g P F T (isH3 b)
    unfold Meter.volume
    rw [← sum_add_distrib,← sum_add_distrib]
    apply le_of_eq
    apply sum_congr rfl
    intro U hU
    rw [add_sub_assoc,c.gap_split u hU,← add_assoc]
  · intro U hU W hW hN
    rw [u.tenure,u.tenure]
    exact c.unique hU hW hN
  · intro U hU W hW hN
    rw [u.cutoff]
    exact c.isolated hU hW hN (u.valid U hU)

end Scene
end
end R65.Public
