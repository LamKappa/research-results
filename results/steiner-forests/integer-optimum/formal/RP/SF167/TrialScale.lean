import RP.SF167.ComparisonFee
import RP.SF167.LevelEnd
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {P Q H K : Finset E} {h : History E}
variable {Z L K' U' : Finset (TrialID V E)} {i' : TrialID V E}
variable (hr : g.Roster P h S p) {Y : ℚ} {n : ℕ}

omit [DecidableEq V] [Fintype V] in
theorem physical_nn (P : Finset E) (j : TrialID V E) : 0 ≤ g.physicalFee P j := by
  rcases j with e|j
  · rw [physicalFee]; split <;> first | exact le_rfl | exact g.nn _
  · exact le_rfl

omit [Fintype V] in
theorem ghost_nn (hr : g.Roster P h S p) (j : TrialID V E) : 0 ≤ g.virtualFee h P j := by
  rcases j with e|⟨x,y⟩
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (g.wait_nonneg hr x y)

/-- Only costs change. Physical reachability and all vertex prizes are fixed. -/
def scaled (hr : g.Roster P h S p) (n : ℕ) : Net V (TrialID V E) D where
  data := g.overlay.data
  ends := g.overlay.ends
  ask := g.ask
  cost j := g.physicalFee P j / rateAt n + g.virtualFee h P j
  nn j := add_nonneg (div_nonneg (g.physical_nn _ _) (rateAt_pos _).le) (g.ghost_nn hr j)

omit [Fintype V] in
theorem scaled_bill (n : ℕ) (Z : Finset (TrialID V E)) :
    (g.scaled hr n).bill Z = g.realBill P Z / rateAt n + g.ghostBill h P Z := by
  simp only [bill,scaled,realBill,ghostBill,div_eq_mul_inv,sum_add_distrib,sum_mul]

theorem scaled_score (n : ℕ) (Z : Finset (TrialID V E)) :
    (g.scaled hr n).score Z p = g.realBill P Z / rateAt n + g.trialFee h P p Z := by
  rw [score,g.scaled_bill,add_assoc]
  rfl

theorem scaled_next (n : ℕ) (Z : Finset (TrialID V E)) :
    (g.scaled hr (n+1)).score Z p ≤ (g.scaled hr n).score Z p := by
  rw [g.scaled_score,g.scaled_score]
  apply add_le_add_left
  apply div_le_div_of_nonneg_left
  · rw [shipped]
    exact g.bill_nn _
  · exact rateAt_pos _
  · rw [rateAt_step]
    exact le_add_of_nonneg_right (by norm_num [Δ])

theorem scaled_return (n : ℕ) (Z L : Finset (TrialID V E)) :
    (g.scaled hr n).score Z p ≤ (g.scaled hr n).score L p →
    g.realBill P Z + rateAt n * g.trialFee h P p Z ≤
      g.realBill P L + rateAt n * g.trialFee h P p L := by
  rw [g.scaled_score,g.scaled_score]
  intro hh
  have hh' := mul_le_mul_of_nonneg_left hh (rateAt_pos n).le
  rw [mul_add,mul_add,mul_div_cancel₀ _ (rateAt_pos _).ne',mul_div_cancel₀ _ (rateAt_pos _).ne'] at hh'
  exact hh'

variable [Fintype E]

def menu (P : Finset E) (h : History E) (p : V → ℚ) :=
  (univ : Finset (TrialID V E)).filter (g.usable P h p)
def vMenu (P : Finset E) (h : History E) (p : V → ℚ) :=
  (g.menu P h p).filter fun j => j.isRight

omit [DecidableEq V] in
theorem ready_iff : g.ready P h p Z ↔ Z ⊆ g.menu P h p := by
  simp only [ready,subset_iff,menu,mem_filter,mem_univ,true_and]

theorem marked_menu (n : ℕ) : (g.scaled hr n).Marked (g.vMenu P h p) p := by
  intro j hj
  obtain ⟨ha,hR⟩ := mem_filter.mp hj
  have hh := ((mem_filter.mp ha).2 hR).2
  have hz : g.physicalFee P j = 0 := by
    rcases j with e|q
    · contradiction
    rfl
  change g.physicalFee P j / rateAt n + g.virtualFee h P j ≤ _ ∧
    g.physicalFee P j / rateAt n + g.virtualFee h P j ≤ _
  rw [hz,zero_div,zero_add]
  exact hh

theorem marked_price (n : ℕ) (hz : Z ⊆ g.menu P h p) :
    (g.scaled hr n).bill (Z ∩ g.vMenu P h p) = g.ghostBill h P Z := by
  have he : Z ∩ g.vMenu P h p = Z.filter fun j => j.isRight := by
    ext j
    by_cases hj : j ∈ Z
    · simp [vMenu,hj,hz hj]
    · simp [hj]
  rw [he,bill,sum_filter]
  apply sum_congr rfl
  intro j _
  rcases j with e|⟨x,y⟩ <;> simp [scaled,physicalFee,virtualFee]

end
end R67.Net
