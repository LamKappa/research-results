import RP.SF165.Supply.Settlement

/-! Aggregate the in-use transport, unclaimed material and actually
earned rows. A single real edge, in a single ordinary record, has only
one unit available to all the idle charges together. -/
namespace R65.Supply.Transport
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize prec prec_pos prec_eq ε p p_pos
open R67.Era (word sumOver sums nonnegative_sum)
open R67.Net (tag)
open scoped Classical
variable {V E D E₀ D₀ : Type} [DecidableEq V] [Fintype V]
    [DecidableEq E] [DecidableEq E₀] [DecidableEq D] [Fintype D₀]
    {o : Net V E₀ D₀} {T : Finset (Era V E₀)}
    {g : Net V E D} {F H : Finset E} {y : Mask D₀ → ℚ}
    {i j : Mask D₀} {I I' c : Finset (Mask D₀)}
    {U S : Finset V} {x v z : V} {e e₁ e₂ : E} {d : D} {r : Era V E₀}


namespace Frame
variable (a : Frame o T g F y)


def spare (I : Finset (Mask D₀)) (U : Finset V) : ℚ :=
  if a.enabled U then (a.unused I U:ℚ) else 0

theorem spare_nn (I : Finset (Mask D₀)) (U : Finset V) :
    0 ≤ a.spare I U := by unfold spare; split <;> [exact Nat.cast_nonneg _; exact le_rfl]

theorem spare_total (I : Finset (Mask D₀)) :
    sumOver o T (fun _ U => a.spare I U) ≤ g.bill (F \ a.goods I) := by
  unfold R67.Net.bill
  apply le_trans _ (sum_le_sum fun e he => a.physical e (mem_sdiff.mp he).1)
  apply le_of_eq
  unfold sumOver
  rw [sum_comm (s:= F \ a.goods I)]
  apply sum_congr rfl
  intro r _
  rw [sum_comm (s:= F \ a.goods I)]
  apply sum_congr rfl
  intro U _
  rw [←sum_mul]
  by_cases he : a.enabled U
  · simp [spare,unused,he,R67.Net.width_sum]
  simp [spare,he]

def cashValue (I : Finset (Mask D₀)) (r : Era V E₀) (U : Finset V) :=
  Cfg.phys*a.spare I U + a.claimCost I r U

theorem cashValue_nn (I : Finset (Mask D₀)) (r : Era V E₀) (U : Finset V) :
    0 ≤ a.cashValue I r U :=
  add_nonneg (mul_nonneg phys_pos.le (a.spare_nn ..)) (a.claim_bound ..).1

theorem cash_total (I : Finset (Mask D₀)) :
    sumOver o T (a.cashValue I) =
      Cfg.phys*sumOver o T (fun _ U => a.spare I U) + sumOver o T (a.claimCost I) := by
  simp only [sumOver,cashValue,add_mul,mul_assoc,sum_add_distrib,←mul_sum]

theorem one_budget (v : Mask D₀ → ℚ) (I : Finset (Mask D₀)) :
    a.bill v I + sumOver o T (a.cashValue I) + (∑ i ∈ I,v i) ≤
      (Cfg.phys + 2*Cfg.ε)*g.bill F := by
  have he := mul_le_mul_of_nonneg_left (a.spare_total I) phys_pos.le
  have hw := congrArg (fun q : ℚ => Cfg.phys*q) (g.bill_diff (a.sub I))
  rw [a.cash_total,bill]
  linarith only [he,hw]


end Frame
end
end R65.Supply.Transport
