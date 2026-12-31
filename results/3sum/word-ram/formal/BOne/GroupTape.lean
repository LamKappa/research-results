import BOne.Equalities
import BOne.PairLoop

/-! Interleave five signed dictionary records per original input
position. All actual keys are bounded before building the directory. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {n : X → ℕ} {a : X → Single} 
namespace Corrections
variable {i : (x : X) → (a x).Pos}

theorem code_read {z : X → ℤ} {r : X → Fin 5}
    (h : NatFast C (fun x => (r x).val)) (v : Ram.Fast C z) :
    NatFast C (fun x => code (r x) (z x)) := by
  have neg := ((Ram.Fast.const C 0).sub v).change (g:=fun x => -z x) fun _ => zero_sub _
  have up := Pockets.nonnegative v
  have down := Pockets.nonnegative neg
  have c := NatFast.const C 2
  have val := ((c.mul up).add (c.mul down)).add (v.lt (.const C 0))
  exact (val.mul (.const C 5)).add h

theorem key_read (h : Source C n a κ w)
    (k : NatFast C (fun x => (i x).val)) {r : X → Fin 5}
    (j : NatFast C (fun x => (r x).val)) :
    NatFast C (fun x => code (r x) (key (a x) (r x) (i x))) := by
  have b := h.value C.self i k
  exact code_read (r:=r) j (Ram.Fast.ite (P:=fun x => (r x).val<2)
    (j.lt (.const _ 2)) ((Ram.Fast.const C 2).mul b) b)

theorem weight_read (h : Source C n a κ w)
    (k : NatFast C (fun x => (i x).val)) {r : X → Fin 5}
    (j : NatFast C (fun x => (r x).val)) :
    Ram.Fast C (fun x => weight (a x) (r x) (i x)) := by
  have f := h.f C.self i k
  have g := h.g C.self i k
  have eq (c : ℕ) : Tests C (fun x => (r x).val=c) := j.eq (.const C c)
  exact Ram.Fast.ite (eq 0) (.const _ 1) (Ram.Fast.ite (eq 1) (f.mul g)
    (Ram.Fast.ite (eq 2) (.const _ 1) (Ram.Fast.ite (eq 3) g f)))

def records (a : X → Single) (x : X) := (a x).len*5
def space (κ : ℕ) (n : X → ℕ) (a : X → Single) :=
  Dict.room (records a) (fun x => dim κ (n x))

theorem prepared (h : Source C n a κ w) :
    Dict.Input C (fun x => dim κ (n x)) (N:=records a)
      (fun x => ids (a x)) (fun x => weights (a x)) := by
  refine ⟨h.length.mul (.const _ 5),h.width.left (κ+6),?_,?_,?_⟩
  · intro Y E π e j hj
    let q := fun y => (finProdFinEquiv (m:=(a (π y)).len) (n:=5)).symm (j y)
    exact key_read (i:=fun y => (q y).1) (r:=fun y => (q y).2)
      (h.pull e) (hj.div (.const _ 5)) (hj.mod (.const _ 5) fun _ => by decide)
  · intro Y E π e j hj
    let q := fun y => (finProdFinEquiv (m:=(a (π y)).len) (n:=5)).symm (j y)
    exact weight_read (i:=fun y => (q y).1) (r:=fun y => (q y).2)
      (h.pull e) (hj.div (.const _ 5)) (hj.mod (.const _ 5) fun _ => by decide)
  · intro x j
    let q := (finProdFinEquiv (m:=(a x).len) (n:=5)).symm j
    apply fits (z:=key (a x) q.2 q.1)
    have t : ((a x).val q.1).natAbs ≤ n x^κ := (h.valid x).valuesA q.1
    unfold key
    split <;> omega

end Corrections
end BOne.Single
