import BOne.ScanBounds
import BOne.CellAdapter
import BOne.ActualBound

/-! Put the selected positional coordinates on the same axes as the
dense transform. At the last stage, newly added low coordinates precede
the previously chosen position coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 8192
open scoped Classical
namespace BOne.Size
open Seven Word3 Word3.Rank Word3.Grouped Word3.Labels
variable {p m s q n κ w d k B : ℕ} [Fact p.Prime] {x : Instance}

def lastPart (p l t : ℕ) : Dig p (l+t) →+ Dig p t where
  toFun x i := x ⟨i.val,by omega⟩
  map_add' _ _ := rfl
  map_zero' := rfl

def mainPart (p l t : ℕ) : Dig p (l+t) →+ Dig p l where
  toFun x i := x ⟨t+i.val,by omega⟩
  map_add' _ _ := rfl
  map_zero' := rfl

omit [Fact p.Prime] in
theorem separated {l t : ℕ} {u v : Dig p (l+t)}
    (h : mainPart p l t u = mainPart p l t v) (e : lastPart p l t u = lastPart p l t v) :
    u = v := by
  funext i
  by_cases hi : i.val < t
  · exact congrFun e ⟨i.val,hi⟩
  · let j : Fin l := ⟨i.val-t,by omega⟩
    have he : (⟨t+j.val,by omega⟩ : Fin (l+t)) = i := by ext;dsimp [j];omega
    have hv := congrFun h j
    change u ⟨t+j.val,by omega⟩ = v ⟨t+j.val,by omega⟩ at hv
    rwa [he] at hv

abbrev GridHigh (p m s : ℕ) := Fin s → Seven.H p m
abbrev GridSite (p m s : ℕ) := Fin s → Seven.E p m
abbrev GridFront (p m s : ℕ) := Fin s → Seven.U p m
abbrev GridTail (p m s : ℕ) := Fin s → Seven.C p m
abbrev LH (p m s : ℕ) := Dig p (high m s)
abbrev LL (p m s : ℕ) := Dig p (middle m s+rest m s)

def paintAxis (p m s : ℕ) :
    Dig p (rest m s) ≃+ GridFront p m s × GridTail p m s := by
  have hr : rest m s = colorBits*m*s+tailBits*m*s := by
    unfold rest;rw [←Nat.add_mul,←Nat.add_mul];rfl
  rw [hr]
  exact (divide p _ _).trans ((flatten p _ _).symm.prodCongr (flatten p _ _).symm)

def adapter (p m s : ℕ) :
    Adapter (LH p m s) (LL p m s) (GridHigh p m s) (GridSite p m s)
      (GridFront p m s) (GridTail p m s) where
  hi := (flatten p _ _).symm.toAddMonoidHom
  lo := (flatten p _ _).symm.toAddMonoidHom.comp (mainPart p (middle m s) (rest m s))
  tint := (paintAxis p m s).toAddMonoidHom.comp (lastPart p (middle m s) (rest m s))
  hi_inj := (flatten p _ _).symm.injective
  inj := by
    intro a b he ht
    exact separated (l:=middle m s) (t:=rest m s) ((flatten p (siteBits*m) s).symm.injective he)
      ((paintAxis p m s).injective ht)

def mapPosition (p m s : ℕ) : (LH p m s × Dig p (middle m s)) ≃+
    Site (GridHigh p m s) (GridSite p m s) :=
  (flatten p _ _).symm.prodCongr (flatten p _ _).symm

theorem complete_axis (D : Word3.Rank.Data ℤ p (d+1)) (m s k : ℕ)
    (q : Carry.Pattern d) (v : Dig p (d+1)) :
    let x := D.middle k (high m s) (middle m s)
    let y := (D.finish k (high m s) (middle m s) (empty p d q) (rest m s)).1
    (adapter p m s).loc (y.full v) = mapPosition p m s (x.full v) := by
  intro x y
  obtain ⟨he,hm,_⟩ := D.finish_nested (empty p d q) k (high m s) (middle m s) (rest m s)
  refine Prod.ext ?_ ?_
  · have h : y.high = x.high := he.trans (D.middle_high _ _ _).symm
    exact congrArg (flatten p _ _).symm (congrArg (fun f : Dig p (d+1) →ₗ[ZMod p] LH p m s => f v) h)
  · exact congrArg (flatten p _ _).symm
      (congrArg (fun f : Dig p (d+1) →ₗ[ZMod p] Dig p (middle m s) => f v) hm)

end BOne.Size
