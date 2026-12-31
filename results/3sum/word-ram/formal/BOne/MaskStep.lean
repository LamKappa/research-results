import BOne.SavedPair

/-! Every masked step tests the count word and copies both
witness words from that same successful child. -/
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
namespace Child
variable (A : Child κ w)

def pairSize (a : X → Single) (x : X) := (a x).len*2
def four (a : X → Single) (x : X) := 4*(a x).len
def maskSpace (n : X → ℕ) (a : X → Single) (x : X) :=
  pairSize a x + (four a x+A.arena (n x))

variable {j : (x : X) → Fin (qty (n x))}

theorem step_entry (h : Single.Source C n a κ w)
    (hj : NatFast C (fun x => (j x).val))
    (prev : Fill.Local C (pairSize a) (fun x => A.pairsOf (n x) (a x) ((j x).val+1)))
    (child : Fill.Local C (four a)
      (fun x => A.fields (n x) ((a x).paint (jobAt (j x)))))
    (z : (x : X) → Fin (pairSize a x)) (hz : NatFast C (fun x => (z x).val)) :
    Ram.Fast C (fun x => A.pairsOf (n x) (a x) (j x).val (z x)) := by
  let k := fun x => (finProdFinEquiv (m:=(a x).len) (n:=2)).symm (z x)
  have first : NatFast C (fun x => (k x).1.val) := hz.div (.const C 2)
  have last : NatFast C (fun x => (k x).2.val) := hz.mod (.const C 2) (fun _ => by decide)
  let q := fun x => (⟨4*(k x).1.val,by
    have t := (k x).1.isLt;unfold four;omega⟩ : Fin (four a x))
  let addr := fun x => (⟨4*(k x).1.val+2+(k x).2.val,by
    have t := (k x).1.isLt;have r := (k x).2.isLt;unfold four;omega⟩ : Fin (four a x))
  have base := (NatFast.const C 4).mul first
  have v := numbered h.width j hj
  have test := v.check (k:=fun x => (k x).1) h.width first
  have found : Tests C (fun x => A.masked (n x) (a x) (jobAt (j x)) (4*(k x).1.val) = 0) :=
    (child C.self q base).eq (.const C 0)
  have chosen := child C.self addr ((base.add (.const C 2)).add last)
  exact (Ram.Fast.ite (test.and found.not) chosen (prev C.self z hz)).change
    fun x => (A.step (a x) (j x) (z x)).symm

theorem step_run (h : Single.Source C n a κ w)
    (hj : NatFast C (fun x => (j x).val))
    (prev : Fill.Local C (pairSize a) (fun x => A.pairsOf (n x) (a x) ((j x).val+1))) :
    Paid C (A.maskSpace n a) (fun x => A.time (n x)+pairSize a x)
      (M:=pairSize a) (fun x => A.pairsOf (n x) (a x) (j x).val) := by
  have g := masked_read h (numbered h.width j hj)
  have r := A.compiled g (fun x => (a x).admissible (h.valid x) _)
  refine r.map (N:=pairSize a) (h.length.mul (.const C 2)) ?_
  intro Y E π e rows Z H ρ u z hz
  have b := e.chain u
  exact A.step_entry (j:=fun y => j (π (ρ y))) (h.pull b) (b.nat hj)
    (fun i => prev (b.chain i)) (fun i => rows (u.chain i)) z hz

end Child
end BOne.Single
