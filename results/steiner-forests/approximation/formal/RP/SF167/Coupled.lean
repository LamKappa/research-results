import RP.SF167.EarlyIncome
namespace R67.Price
noncomputable section
open Finset
open scoped Classical

namespace Stats
variable {b : Stats} {k : Kind} {j : State} {t : Base} {s f : ℚ} {z : Action}

/-- A single choice of each whole-row cap works for both corner schedules. -/
theorem forecast (hb : b.valid) (ha : 0 ≤ alert k s) (hu : Paid k s f t j z) :
    0 ≤ b.ordinaryCost s z.v (transferAt k j t s f)+b.supportCash k j s f := by
  obtain ⟨qa,he⟩ := b.pitch_eq k j t s
  obtain ⟨qb,hq⟩ := b.how_long (support k j s f)
  let sh := decide (b.active k j f ≤ b.lift (support k j s f))
  have hx : (if sh then b.active k j f else b.lift (support k j s f)) =
      min (b.lift (support k j s f)) (b.active k j f) := by
    unfold sh
    split
    next h => exact (min_eq_right (of_decide_eq_true h)).symm
    next h => exact (min_eq_left (le_of_not_ge fun hu => h (decide_eq_true hu))).symm
  have hv := hu.early_ok sh qa qb
  have ht := from_tests ha hb hv
  have hl := from_times (f:=f) b hv.1
  rw [hx] at hl
  rw [he,hq] at ht
  have hn : 0 ≤ if j.hit then t.D j else 0 := by
    obtain ⟨_,_,h₁,_,h₂,_⟩ := hu.valid
    unfold Base.D
    split
    · split <;> assumption
    exact le_rfl
  have hm := mul_nonneg hn (add_nonneg hb.2.1 (add_nonneg hb.2.2.1 hb.2.2.2))
  unfold ordinaryCost total at ht
  dsimp only [ordinaryCost,supportCash,transferAt,total] at hl ⊢
  linarith only [hm,hl,ht]

end Stats

/-- Weighted budgets can be compared after taking the better of two
admissible estimates on each owner. No common schedule is required. -/
theorem mix_budgets {W G V D H y z : ℚ}
    (hg : H ≤ G) (hv : H ≤ V) (hy : z ≤ y) (hy' : y ≤ omega₀)
    (hz : z+short ≤ omega₀) :
    (1-Q)*W + β*G + (omega₀-short)*D + short*H ≤
      β*(W+G)+(omega₀-y)*(W+max G D)+(y-z)*(W+max V D)+z*(W+D) := by
  have hh : H ≤ max H D := le_max_left ..
  have hi : max H D ≤ max G D := max_le_max hg le_rfl
  have hf : max H D ≤ max V D := max_le_max hv le_rfl
  have h₀ := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hy')
  have h₁ := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hy)
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right H D)
    (show 0 ≤ omega₀-z-short by linarith only [hz])
  have h₃ := mul_le_mul_of_nonneg_left hh (by norm_num [short,grid] : 0 ≤ short)
  have h₄ : Q+omega₀+β=1 := constants.2.2.2.2.1
  linarith only [h₀,h₁,h₂,h₃,congrArg (·*W) h₄]

end
end R67.Price
