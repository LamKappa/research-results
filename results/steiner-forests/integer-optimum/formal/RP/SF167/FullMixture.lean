import RP.SF167.PeriodBudget
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)
open Price (Stats Mode SlotType)
variable (R : Roots a B.v) {m : Mode}

open Price (Q β b₃ omega₀)
variable (D₀ : Comparison a cfg)

omit [Fintype E] [DecidableEq D] tune in
theorem mix_full {m n l z : ℚ}
    (h₁ : m ≤ l) (h₂ : n ≤ l) (h₃ : m ≤ z) (h₄ : n ≤ z) :
    (1-omega₀-b₃)*m+b₃*n ≤ Q*l+β*z := by
  have hc := Price.massQ
  rcases le_total l z with h|h
  · have hh := add_le_add (mul_le_mul_of_nonneg_left h₁ Price.firstMass)
      (mul_le_mul_of_nonneg_left h₂ Price.b0.le)
    linarith only [hh,mul_le_mul_of_nonneg_left h Price.posβ,congrArg (·*l) hc]
  have hh := add_le_add (mul_le_mul_of_nonneg_left h₃ Price.firstMass)
    (mul_le_mul_of_nonneg_left h₄ Price.b0.le)
  linarith only [hh,mul_le_mul_of_nonneg_left h Price.Qpos.le,congrArg (·*z) hc]

theorem available_funds [Nonempty V] :
    (1-omega₀-b₃)*(incomeKnown a a.baseGroups B.s+B.surplus)+
      b₃*(incomeKnown a D₀.other B.s+B.surplus) ≤
      Q*((∑ J,(B.capital R J-B.unrestricted R J))+2*ε*g.bill F)+
      β*((∑ J,(B.capital R J-(B.totals R J+B.raised R J)))+2*ε*g.bill F) := by
  have h₀ (J : Finset V) : B.offer R false (fun _ => true) J=B.capital R J-B.unrestricted R J :=
    congrArg (B.capital R J-·) (B.three_modes R J).1
  have h₁ (J : Finset V) : B.offer R true (fun _ => true) J=
      B.capital R J-(B.totals R J+B.raised R J) :=
    congrArg (B.capital R J-·) (B.three_modes R J).2.1
  apply mix_full
  · simpa only [h₀] using B.full_bound R D₀.base false (fun _ => true)
  · simpa only [h₀] using B.full_bound R D₀.matchRows.group false (fun _ => true)
  · simpa only [h₁] using B.full_bound R D₀.base true (fun _ => true)
  simpa only [h₁] using B.full_bound R D₀.matchRows.group true (fun _ => true)

def quoted (J : Finset V) :=
  Q*B.unrestricted R J + β*(B.totals R J+B.raised R J) +
    B.baseTime J * B.smooth R J + B.exposure J * B.capital R J

theorem full_cost [Nonempty V] :
    (∑ i ∈ g.labels P h,B.anchorRevenue D₀ i*g.publicTime P h i) +
      (∑ J,B.quoted R J) ≤ (∑ J,B.capital R J)+4*ε*g.bill F := by
  have hh := B.available_funds R D₀
  have hx := B.partial_market R D₀
  rw [B.anchor_identity]
  have he (J) : B.quoted R J =
      B.capital R J - Q*(B.capital R J-B.unrestricted R J) -
        β*(B.capital R J-(B.totals R J+B.raised R J)) -
        B.baseTime J*(B.capital R J-B.smooth R J) := by
    unfold quoted baseTime
    linarith only [congrArg (·*B.capital R J) Price.massQ]
  simp only [he,sum_sub_distrib,←mul_sum] at *
  have hc : Q+β ≤ 1 := by linarith only [Price.massQ,Price.posω]
  linarith only [hh,hx,mul_le_mul_of_nonneg_right hc (mul_nonneg eps_pos.le (g.bill_nn F))]

theorem balance_early (J) :
    B.wholeEarly R J+(1-Q)*slack a J ≤
      Q*B.unrestricted R J+β*(B.totals R J+B.raised R J) +
      (omega₀-(B.phase J).y)*B.smooth R J+
       B.biasTime J*B.oddSmooth R J+(B.phase J).z*(B.totals R J+B.reserve R J) := by
  have hh := B.timing J
  have hl : B.joint R J ≤ B.raised R J := sum_le_sum fun _ _ => min_le_left ..
  have he : B.joint R J ≤ B.gain R J := sum_le_sum fun _ _ => min_le_right ..
  have hx := Price.mix_budgets (W:=B.totals R J) (D:=B.reserve R J)
      hl he hh.sub (by linarith only [hh.x,hh.total]) hh.variableTime
  rw [B.combine_early R]
  unfold smooth biasTime oddSmooth
  linarith only [hx]
end Brief
end
end R67.Era.Season.Scene
