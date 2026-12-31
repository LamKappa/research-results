import BOne.GridAccess

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.GridLemma
open Word3 Word3.Ram BOne.Seven

/-! A fixed bijection labels every query (z,y), and every site
is decoded by the inverse of the input numbering. -/
variable {κ p m J b w s : ℕ} [Fact p.Prime] {T : Size.Parameters κ p m J b}
open Emitter

def labels (p m s : ℕ) [Fact p.Prime] :
    (PairSite p m s × Size.GridHigh p m s) ≃ Fin (Emitter.card p m s) where
  toFun u := Emitter.numbering p m s (Emitter.pack u.1 u.2)
  invFun j := let v := (Emitter.numbering p m s).symm j
              (Emitter.loc v,Emitter.high v)
  left_inv u := by simp only [Equiv.symm_apply_apply];rfl
  right_inv j := by
    change Emitter.numbering p m s ((Emitter.numbering p m s).symm j)=_
    exact Equiv.apply_symm_apply ..

def Answers (d : Seven.Data p m s) (y : Store) :=
  ∀ (z : PairSite p m s) (h : Size.GridHigh p m s),
    y (Size.largest p m s + (labels p m s (z,h)).val) =
      ∑ j : Size.GridSite p m s, if d.F (z-(h,j)) + d.G (h,j)=d.D z then
        d.A (z-(h,j))*d.B (h,j) else 0

theorem installed {d : Seven.Data p m s} {y : Store}
    (h : Fill.Installed y (Size.largest p m s) (Emitter.raw d)) :
    Answers d y := by
  intro z i
  rw [h]
  have e := Emitter.exact d z i
  simp only [Cells.raw] at e
  refine e.trans (Finset.sum_congr rfl ?_)
  intro j _
  split_ifs <;> rfl

end BOne.GridLemma
