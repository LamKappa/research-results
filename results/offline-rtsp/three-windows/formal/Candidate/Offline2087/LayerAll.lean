import Candidate.Offline2087.LayerBound
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Offer Distribution

namespace Source
variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {a : ∀ i, Layers (V i)} {t : I → Slot}
omit dv fv in
theorem need (h : Source n s V a) (p : Calc n s t) :
    Apply n s (fun i => (a i).demand (t i)) := by
  intro J y k v ctx x
  have out := (h.demand.pull k ctx).atArg ((p.pull k ctx).pair x)
  exact out

theorem precision (h : Source n s V a) : Ready n s (fun i => (a i).scale) := by
  have r : Calc n s (fun i => (a i).slots.flatMap (a i).listAt) := by
    apply h.labels.calc.flatMap (fun i => (a i).listAt)
    intro y x ctx
    have p := h.pull Visit.i ctx
    have u := p.vertices.data.vector (p.need x)
    exact u.append (p.vertices.graph.data.vector (p.directed x))
  exact r.common (f:=fun _ => id) (fun ⦃_ _⦄ _ _ _ x => x)

theorem size (h : Source n s V a) :
    Bounded n (fun i => Layers.ceilingSize (Bit.width (a i).slots)
      (Bit.width (Network.complete (a i).vs)) (a i).vs.length (a i).slots.length
        (Network.complete (a i).vs).length (digits (a i).scale)) := by
  let c := Bounded.const n 1
  have p := h.vertices.unary.bound
  have g := h.vertices.graph.unary.bound
  have w := (h.vertices.graph.bound.plus (Bounded.const n 3)).plus c
  have u := ((((h.labels.calc.bound.plus w).plus c).plus c).times p).plus c
  have l := c.plus (h.labels.calc.asDisplay.num.bound.times (p.times (g.plus p)))
  exact Distribution.tablePoly u l h.precision.digits

theorem all (h : Source n s V a) (good : ∀ i, (a i).Good) :
    Calc n s (fun i => (a i).all) := by
  let S := fun i k => (a i).make ((a i).suffix k)
  have none : Calc n s (fun i => ([] : Tape (V i))) := PT.const h.vertices.data.input .tip
  have empty : Calc n s (fun i => ([] : Distribution.Table (Tape (V i)))) :=
    PT.const h.vertices.data.input .tip
  have init : Calc n s (fun i => S i 0) := by
    apply ((none.pair (h.labels.const (1:Rat)).calc).cons empty).same
    intro i
    simp only [S,Layers.suffix,Nat.sub_zero,List.drop_length,Layers.make]
  have steps := h.labels.calc.asDisplay.num
  have r : Calc n s (fun i => S i (a i).slots.length) := by
    apply steps.walk S init h.size (fun i k _ => Layers.cap (good i) k)
    intro J y f k p ctx idx prev
    let j := fun u => (a (f u)).slots.length-(k u+1)
    have atJ (u) : j u < (a (f u)).slots.length := by unfold j;have := p u;omega
    let name := fun u => (a (f u)).slots[j u]'(atJ u)
    let r := h.pull f ctx
    have pos : Ready (fun u => n (f u)) y j :=
      r.labels.calc.length.sub (idx.add (idx.const 1))
    have cur : Calc (fun u => n (f u)) y name := by
      apply Calc.unwrap
      exact (r.labels.calc.index pos).same (fun u => List.getElem?_eq_getElem (atJ u))
    have sub : Calc (fun u => n (f u)) y (fun u => (a (f u)).suffix (k u)) :=
      Program.drop r.labels.calc (r.labels.calc.length.sub idx)
    have step (u) : (a (f u)).suffix (k u+1)=name u::(a (f u)).suffix (k u) := by
      unfold Layers.suffix name
      rw [List.drop_eq_getElem_cons (atJ u),show j u+1=(a (f u)).slots.length-k u by
        unfold j;have := p u;omega]
    have e (u) := (a (f u)).decomposes (k u+1)
    have inp (u) := ((good (f u)).campaign ((a (f u)).decomposes (k u))).input
      (good _) ((e u).trans (by rw [step u]))
    exact (r.one sub cur prev inp).same (fun u => by simp only [S,step u,Layers.make])
  exact r.same (fun i => by simp only [S,Layers.all,Layers.suffix,Nat.sub_self,List.drop_zero])
end Source
end Offline2087.Channel
