import BOne.AssembleRow

/-! A single invocation for the unfiltered pairs, the streaming
mask loop, the signed dictionary and final emission. No subcall
returns an uncharged summary. -/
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

def endSpace (κ : ℕ) (n : X → ℕ) (a : X → Single) (x : X) :=
  four a x + (0+Corrections.space κ n a x)
def storage (n : X → ℕ) (a : X → Single) (x : X) :=
  endSpace κ n a x + A.saved n a x + A.band n (fun x => (a x).input) x

theorem end_fast (h : Single.Source C n a κ w) : NatFast C (endSpace κ n a) :=
  h.basic.length.add ((NatFast.const _ 0).add
    (Dict.size_fast (Corrections.prepared h).count (Corrections.prepared h).depth))

theorem saved_fast (h : Single.Source C n a κ w) : NatFast C (A.saved n a) :=
  let u := h.length.mul (NatFast.const C 2)
  u.add (u.add (A.band_fast h.basic))

theorem storage_fast (h : Single.Source C n a κ w) : NatFast C (A.storage n a) :=
  ((end_fast h).add (A.saved_fast h)).add (A.band_fast h.basic)

theorem end_pass (h : Single.Source C n a κ w)
    (u : Fill.Local C (four a) (A.plain n a)) (f : Fill.Local C (pairSize a) (A.pairs n a)) :
    Paid C (endSpace κ n a) (A.time ∘ n) (M:=four a) (A.answerVec n a) := by
  have t : NatFast C (four a) := h.basic.length
  have run : Adds C (fun x => 0+Corrections.space κ n a x)
      (fun x => Corrections.records a x + four a x) (M:=four a) (A.answerVec n a) := by
    refine (Corrections.prepared h).use (S:=fun _ => 0) (T:=four a) (.const C 0) t ?_
    intro Y E π e j
    refine insert_vector (e.nat t) ?_
    intro Z H ρ v z hz
    have b := e.chain v
    exact A.read_result (h.pull b) (fun i => u (b.chain i))
      (fun i => f (b.chain i)) (j.pull v) z hz
  refine (run.pay t).factor 13 ?_
  intro x
  have g : (a x).len ≤ A.time (n x) :=
    (h.valid x).lengthA.trans ((Nat.le_add_right ..).trans ((A.lower _).trans (A.bigger _)))
  dsimp only [four,Corrections.records,Function.comp_apply]
  omega

theorem program (h : Single.Source C n a κ w) :
    Paid C (A.storage n a) (A.time ∘ n) (M:=four a) (A.answerVec n a) := by
  have g := A.compiled h.basic (fun x => (a x).widen (h.valid x))
  refine Paid.factor (T:=fun x => A.time (n x)+(A.time (n x)+A.time (n x))) ?_ 3
    (fun x => by dsimp only [Function.comp_apply];omega)
  refine g.use (W:=fun x => endSpace κ n a x+A.saved n a x)
    (L:=fun x => A.time (n x)+A.time (n x)) ((end_fast h).add (A.saved_fast h)) ?_
  intro Y E π e base
  refine ((A.loop h).pull e).use (W:=endSpace κ n a ∘ π)
    (L:=fun y => A.time (n (π y))) (e.nat (end_fast h)) ?_
  intro Z H ρ k masks
  exact A.end_pass (h.pull (e.chain k)) (fun i => base (k.chain i)) masks

end Child
end BOne.Single
