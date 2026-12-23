import StaticCore.EncodedBranch
import StaticCore.EllipsoidBits
namespace OnlineRTSP.Bit
open Stack Polytope
variable {I J : Type} {n : I → Nat} {s : I → Expr} {D : I → Type}
    [cd : ∀ i, Codec (D i)]
    {vs l : ∀ i, List (D i)} {x y : ∀ i, Vec (D i)}
    {M : ∀ i, Matrix (D i)} {R B K : I → Rat} {a : ∀ i, Ellipsoid (D i)}
    {u v : ∀ i, D i}

variable [dd : ∀ i, DecidableEq (D i)] [fd : ∀ i, Faithful (D i)]

theorem EllData.update (h : EllData n s vs a) (pool : Pool n s vs) (k : Ready n s K)
    (u : Apply n s x) :
    EllData n s vs (fun i => advance (a i) (K i) (x i)) := by
  apply EllData.pack pool.data
  · intro J z p v ctx t
    have y := ((h.center pool) p v ctx t).use
    exact (y.ratSub ((k.pull p ctx).ratMul (u p v ctx t).use)).calc
  · unfold Surface;intro J z p v ctx e
    have m := ((h.matrix pool).pull p ctx).entry e.fst e.snd
    have b := k.pull p ctx
    have g := (b.const 1).ratAdd (((b.const 16).ratMul b).ratMul b)
    have shrink := b.ratDiv (b.const 2)
    have f := u.pull p ctx
    have r := (shrink.ratMul (f.atArg e.fst).use).ratMul (f.atArg e.snd).use
    exact ((g.ratMul m).ratSub r).calc

theorem EllData.motion (h : EllData n s vs a) (pool : Pool n s vs)
    (d : Calc n s l) (r : Ready n s R) (u : Apply n s x) :
    Calc n s (fun i => (Polytope.cutStep (l i) (R i) (a i) (x i)).map (shapeBits (vs i))) := by
  have q := h.matrix pool
  have cost := q.quad d u
  have k := d.length.pace
  have dir := q.axis d u (r.root cost) (k.ratMul r)
  have test := ((r.ratMul r).ratLe cost).and (q.test d dir r k)
  have next := h.update pool k dir
  have noneStep : Calc n s (fun i => (none :
      Option (Stored.Table (D i) Rat × Stored.Grid (D i) Rat))) := PT.const d.input .tip
  apply (Calc.ifThen test (Calc.some next) noneStep).same
  intro i
  simp only [Polytope.cutStep,Bool.and_eq_true,decide_eq_true_eq]
  split <;> split <;> (try split) <;> first | rfl | grind

end OnlineRTSP.Bit
