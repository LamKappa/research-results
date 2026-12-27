import Candidate.Offline2087.PowerProgram
import Candidate.Offline2087.QuotaWalk
namespace Offline2087.Program
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Growth Quota


structure Given {I : Type} (n : I → Nat) (s : I → Expr) (V : I → Type)
    [∀ i, Codec (V i)] (q : ∀ i, Request (V i)) : Prop where
  points : Pool n s (fun i => (q i).vs)
  distinct : ∀ i, (q i).vs.Nodup
  root : Calc n s (fun i => (q i).root)
  metric : Apply n s (fun i => Network.fare (q i).d)
  budget : Calc n s (fun i => (q i).F)
  score : Apply n s (fun i => (q i).p)
  amount : Apply n s (fun i => (q i).y)
  diameter : Ready n s (fun i => (q i).D)

namespace Given
variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {q : ∀ i, Request (V i)}

omit dv fv in
theorem pull (t : Given n s V q) {J : Type} {y : J → Expr} (k : J → I)
    (ctx : Ready (fun j => n (k j)) y (fun j => s (k j))) :
    Given (fun j => n (k j)) y (fun j => V (k j)) (fun j => q (k j)) :=
  ⟨t.points.pull k ctx,fun _ => t.distinct _,t.root.pull k ctx,t.metric.pull k ctx,
    t.budget.pull k ctx,t.score.pull k ctx,t.amount.pull k ctx,t.diameter.pull k ctx⟩

omit dv fv in
theorem paid (h : Given n s V q) : Apply n s (fun i => (q i).paid) :=
  h.points.data.scaled h.score

omit dv fv in
theorem scaled (h : Given n s V q) : Apply n s (fun i => (q i).scaled) :=
  fun ⦃_ _⦄ k x ctx a => (h.paid k x ctx a).use.ofNat.calc

omit dv fv in
theorem target (h : Given n s V q) : Ready n s (fun i => (q i).target) := by
  apply h.points.data.sumOn (f:=fun i v => (q i).p v*(q i).y v)
  intro J z k x ctx a
  exact ((h.score k x ctx a).use.ratMul (h.amount k x ctx a).use).calc

omit dv fv in
theorem promised (h : Given n s V q) : Ready n s (fun i => (q i).promised) := by
  apply h.points.data.sumOn (f:=fun i v => (q i).scaled v*(q i).y v)
  intro J z k x ctx a
  exact ((h.scaled k x ctx a).use.ratMul (h.amount k x ctx a).use).calc

omit dv fv in
theorem traffic (h : Given n s V q) : Ready n s (fun i => Growth.traffic (q i).F) :=
  h.budget.sumOn (f:=fun _ => Prod.snd) (fun ⦃_ _⦄ _ _ _ v => v.snd)

omit dv fv in
theorem sum (h : Given n s V q) : Ready n s (fun i => (q i).total) :=
  wordSum h.points.data h.paid

omit dv fv in
theorem K (h : Given n s V q) : Ready n s (fun i => (q i).K) := by
  have p := h.diameter
  have k : Unary n s (fun i => 20*((q i).vs.length+1)) :=
    Unary.times (u:=fun _ => 20) (p.const (List.replicate 20 ()))
      (h.points.unary.plus (v:=fun _ => 1) (p.const [()]))
  exact k.powTwo.mul ((p.const 1).add h.sum)

omit dv fv in
theorem radix (h : Given n s V q) : Ready n s (fun i => (q i).R) := by
  have len := h.points.data.graph.length
  have v := h.K.add (len.const 1)
  have t := ((len.const 10).mul (len.add (len.const 1))).mul (v.mul v)
  exact ((t.add (t.const 2)).add (major h.traffic)).same
    (fun i => by simp only [Request.R,Request.edges,Nat.pow_two])

omit dv fv in
theorem U (h : Given n s V q) : Ready n s (fun i => (q i).U) :=
  (h.points.data.graph.common h.metric).mul (power h.radix h.points.graph.unary)

omit dv fv in
theorem mesh (h : Given n s V q) : Ready n s (fun i => (q i).mesh) := by
  have t := h.U.mul h.K
  exact (((t.mul t).add t).add (((t.const 2).mul h.U).mul h.sum)).add (t.const 2)

omit dv fv in
theorem top (h : Given n s V q) : Ready n s (fun i => (q i).top) :=
  h.mesh.mul ((((h.mesh.const 2).mul h.points.data.length).mul (major h.diameter)).add
      (h.mesh.const 1))

omit dv fv in
theorem sample (h : Given n s V q) {j : I → Nat} (x : Ready n s j) :
    Ready n s (fun i => Growth.sample (q i).mesh (j i)) :=
  ((x.ofNat.ratMul h.mesh.ofNat).ratAdd (x.const 1)).ratDiv
    (h.mesh.ofNat.ratMul h.mesh.ofNat)

theorem price (h : Given n s V q) : Apply n s (fun i => (q i).changed) :=
  changed h.points.data.graph h.metric h.radix

omit dv fv in
theorem light (h : Given n s V q) : Ready n s (fun i => (q i).illuminated) := by
  apply h.points.data.graph.any (fun i e => decide (0 < (q i).X e))
  intro z e ctx
  have t := (h.metric.pull Visit.i ctx).atArg e
  exact (ctx.const 0).ratLt t.use

end Given
end Offline2087.Program
