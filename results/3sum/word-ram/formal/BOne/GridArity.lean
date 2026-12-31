import BOne.GridRows

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.GridLemma
open Word3 Word3.Ram BOne.Seven

/-! Exact units for the four domains. M=210000000m in the notation
of B1. No rounding is used in this cardinality calculation. -/
variable {κ p m J b w s : ℕ} [Fact p.Prime] {T : Size.Parameters κ p m J b}

theorem power_id (p a m s k h : ℕ) (e : a*k=unit*h) :
    (p^(a*m*s))^k = (Size.largest p m s)^h := by
  rw [Size.largest,←pow_mul,←pow_mul]
  apply congrArg (fun n : ℕ => p^n)
  rw [show a*m*s*k = a*k*(m*s) by ring,e]
  ring

theorem letters (p m s a : ℕ) [Fact p.Prime] :
    Fintype.card (Fin s → Binary.Dg p (a*m)) = p^(a*m*s) := by
  simp only [Fintype.card_fun,Fintype.card_fin,Binary.Dg,ZMod.card,←pow_mul]

theorem units (p m s : ℕ) [Fact p.Prime] :
    Fintype.card (Size.GridHigh p m s)^1000000 = (Size.largest p m s)^628823 ∧
    Fintype.card (Size.GridSite p m s)^1000000 = (Size.largest p m s)^371177 ∧
    Fintype.card (Size.GridFront p m s)^1000000 = (Size.largest p m s)^185584 ∧
    Fintype.card (Size.GridTail p m s)^1000000 = (Size.largest p m s)^185593 := by
  unfold Size.GridHigh Size.GridSite Size.GridFront Size.GridTail H E U Seven.C
  simp only [letters]
  exact ⟨power_id _ _ _ _ _ _ (by decide +kernel),power_id _ _ _ _ _ _ (by decide +kernel),
    power_id _ _ _ _ _ _ (by decide +kernel),power_id _ _ _ _ _ _ (by decide +kernel)⟩


end BOne.GridLemma
