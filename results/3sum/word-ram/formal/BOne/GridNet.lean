import BOne.GridCharges
import BOne.NetCost

/-! The same physical program writes the signed dense result,
obtains every actual correction, then subtracts at each query. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Size.Plan
open Word3 Word3.Ram BOne.Seven BOne.Arrays
variable {κ p m J b : ℕ} [hp : Fact p.Prime] {T : Parameters κ p m J b} (A : Plan T)
open BOne.Emitter
variable {X : Type} {B : Context X} {s n : X → ℕ}
  {D : (x : X) → Seven.Data p m (s x)}

variable {A}
theorem net {P : (x : X) → Certificate.Dye p m (s x)} (h : Readable B p m s D)
    (pos : ∀ x, 0 < s x)
    (e : Paid B (Join.cells p m s) (gridFee p m s) (M:=widthAt p m s)
      (fun x => Emitter.dense T.design (D x) (P x)))
    (g : Adds B (Join.cells p m s) (testCost p m s) (M:=widthAt p m s)
      (fun x => debt T.design (D x) (P x))) :
    Paid B (fun x => 4*Join.cells p m s x) (gridFee p m s) (M:=widthAt p m s)
      (fun x => Emitter.raw (D x)) := by
  have l (x : X) : widthAt p m s x ≤ gridFee p m s x :=
    (width_tables (p:=p) (m:=m) (s:=s) x).trans
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2))
        (by decide : memBits+2 ≤ timeBits+3))
  have c := difference (width_fast p m h.length) (cells_fast p m h.length) e g
    (width_tables (p:=p) (m:=m) (s:=s)) (fee_test p m s) l
  exact c.replace (g:=fun x => Emitter.raw (D x)) (fun x => Emitter.subtract T.design (pos x) (D x) (P x))

variable (A)
include A in
theorem use_selected (h : Readable B p m s D)
    (align : ∀ x, s x = A.depth (n x)) (big : ∀ x, 100 ≤ level p m (s x))
    (pos : ∀ x, 0 < s x) :
    Consume T.design B s (fun x => 4*Join.cells p m s x) (gridFee p m s) (M:=widthAt p m s)
      D (fun x => Emitter.raw (D x)) := by
  intro Y E π u gain paint
  have v := h.pull u
  have e := A.dense_run (n:=fun y => n (π y)) (s:=s ∘ π) (D:=fun y => D (π y)) (P:=fun y => T.design.maps (D (π y))) v paint (fun y => align (π y)) (fun y => big (π y))
  have g := Join.emission T.design (s:=s ∘ π) (D:=fun y => D (π y)) (le_trans (by decide) T.size) T.positive
    (fun y => pos (π y)) (fun y => big (π y)) v paint gain
  exact net (D:=fun y => D (π y)) (T:=T) (s:=s ∘ π) (P:=fun y => T.design.maps (D (π y)))
    v (fun y => pos (π y)) e g

end BOne.Size.Plan
