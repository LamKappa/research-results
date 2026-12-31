import RP.SF165.Ledger.Periods
import RP.SF165.Ledger.Overruns

namespace R65.Ledger
noncomputable section
open R67 R67.Era Finset R65.Public R65.Public.Meter
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ}
    {T : Finset (Era V E)} {r q : Era V E} {U W J K C S : Finset V} {x y : V} {d : D}
    {m : V → ℚ} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}
    {Z : Finset (TrialID V E)}

open R67.Era.Season
variable [prec : Season.Precision] {a : Season.Scene g P F h Y T}
    {i j : Mask D} {o : Occ V E}


def errorDue (a : Season.Scene g P F h Y T) (r : Era V E) (C : Finset V) :=
    3*Season.gap g P F T a.scale a.shift r C +
      ∑ J ∈ presentOwners g P F r C,(stub g P F h T r J+oversized a r J)

theorem error_pos (a : Season.Scene g P F h Y T) (r : Era V E) (C : Finset V) :
    0 ≤ errorDue a r C := by
  apply add_nonneg
  · unfold Season.gap
    split <;> norm_num
  exact sum_nonneg fun J _ => add_nonneg (stub_nn r J) (big_nn ..)

theorem error_total (a : Season.Scene g P F h Y T) :
    (∑ r ∈ T,r.len*∑ C ∈ clusters g r,errorDue a r C) ≤
      (Cfg.δ+10*Season.tiny)*g.bill F := by
  have hh : (∑ r ∈ T,r.len*∑ C ∈ clusters g r,errorDue a r C) ≤
      ∑ r ∈ T,(3*(∑ C ∈ clusters g r,Season.gap g P F T a.scale a.shift r C*r.len) +
        (∑ J,stub g P F h T r J)*r.len+(∑ J,oversized a r J)*r.len) := by
    apply sum_le_sum
    intro r hr
    unfold errorDue
    rw [sum_add_distrib,←mul_sum,split_chambers a.clock hr,←sum_mul]
    have hz := sum_le_sum_of_subset_of_nonneg (subset_univ (aliveOwners g P F r))
      (fun J _ _ => add_nonneg (stub_nn (g:=g) (P:=P) (F:=F) (h:=h) (T:=T) r J) (big_nn a r J))
    rw [sum_add_distrib (s:=univ)] at hz
    linarith only [mul_le_mul_of_nonneg_right hz r.pos.le]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at hh
  have hg := a.missed
  unfold Season.totalGap at hg
  linarith only [hh,hg,big_budget a,stub_budget a]

def Across (a : Season.Scene g P F h Y T) (ρ : D → ℕ) (b : Finset V → Stop.Crown V)
    (adj : Finset V → ℚ) (f : Occ V E → ℚ) :=
  ∀ r ∈ T,∀ C ∈ clusters g r,
    targetDue g P F T ρ b adj r C ≤
    (∑ U ∈ localRows g r C,f ⟨r,U⟩)+errorDue a r C

theorem integrated (c : Public.Scene g P F h S m ρ Y T Z)
    {adj : Finset V → ℚ} {f : Occ V E → ℚ} (ha : Across a ρ b adj f) :
    (Meter.read g P F T ρ b).award + (∑ J,adj J*(2*age g P F T J)) ≤
      total (book g T) f+(Cfg.δ+10*Season.tiny)*g.bill F := by
  rw [←chamber_integral c,total.over]
  apply le_trans _ (add_le_add le_rfl (error_total a))
  unfold sumOver
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro r hr
  have hc := sum_le_sum fun C hc => ha r hr C hc
  rw [sum_add_distrib,sum_locally (a.clock.sound _ hr) (fun U => f ⟨r,U⟩)] at hc
  rw [←sum_mul]
  linarith only [mul_le_mul_of_nonneg_right hc r.pos.le]

end
end R65.Ledger
