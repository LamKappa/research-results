import Candidate.Offline2087.DirectionBound
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Offer Distribution

namespace Source
variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {a : ∀ i, Layers (V i)} {t : I → Slot}

    {l : I → List Slot}
omit dv fv in
theorem costAt (h : Source n s V a) (p : Calc n s t) :
    Apply n s (fun i => (a i).price (t i)) := by
  intro J y k v ctx x
  have out := (h.price.pull k ctx).atArg ((p.pull k ctx).pair x)
  exact out

theorem stageOne {old : ∀ i, Distribution.Table (Tape (V i))}
    (h : Source n s V a) (u : Calc n s l) (p : Calc n s t) (data : Calc n s old)
    (good : ∀ i, Split.Inputs (a i).vs (a i).root ((a i).base (t i::l i)) (old i)
        ((a i).target (t i::l i)) ((a i).demand (t i)) ((a i).price (t i))) :
    Calc n s (fun i => (a i).next (t i) (l i) (old i)) := by
  have need : Apply n s (fun i => (a i).demand (t i)) :=
    by
      intro J y k x ctx v
      have out := (h.demand.pull k ctx).atArg ((p.pull k ctx).pair v)
      exact out
  have z := Split.Code.extend h.vertices h.root (h.rootProgram (p.cons u)) data
    (h.costAt p) (h.target (p.cons u)) need good
  unfold Layers.next Distribution.map
  apply z.map (fun i x => (Channel.append (a i).vs (t i) x.1,x.2))
  intro y v c
  have q := h.pull Visit.i c
  have x := p.pull Visit.i c
  have tags := v.fst.snd.map (fun j e => addr (a j.i).vs (t j.i) e)
    (fun e m => addr_code (q.vertices.pull Visit.i m) (x.pull Visit.i m) e)
  exact (tags.append v.fst.fst).pair v.snd


omit dv fv in
theorem places (h : Source n s V a) : Ready n s (fun i => (a i).scaleOf) := by
  have r : Calc n s (fun i => (a i).slots.flatMap (a i).pricesAt) := by
    apply h.labels.calc.flatMap (fun i => (a i).pricesAt)
    intro y x ctx
    have p := h.pull Visit.i ctx
    have u := p.vertices.data.vector (p.need x)
    exact u.append (p.vertices.graph.data.vector (p.costAt x))
  exact r.common (f:=fun _ => id) (fun ⦃_ _⦄ _ _ _ x => x)

omit dv fv in
theorem tableSize (h : Source n s V a) :
    Bounded n (fun i => Layers.ceilingSize (Bit.width (a i).slots)
      (Bit.width (Network.complete (a i).vs)) (a i).vs.length (a i).slots.length
        (Network.complete (a i).vs).length (digits (a i).scaleOf)) := by
  let c := Bounded.const n 1
  have p := h.vertices.unary.bound
  have g := h.vertices.graph.unary.bound
  have w := (h.vertices.graph.bound.plus (Bounded.const n 3)).plus c
  have u := ((((h.labels.calc.bound.plus w).plus c).plus c).times p).plus c
  have l := c.plus (h.labels.calc.asDisplay.num.bound.times (p.times (g.plus p)))
  exact Distribution.tablePoly u l h.places.digits

theorem directedRows (h : Source n s V a) (good : ∀ i, (a i).Balanced) :
    Calc n s (fun i => (a i).direct (a i).slots) := by
  let S := fun i k => (a i).direct ((a i).suffix k)
  have none : Calc n s (fun i => ([] : Tape (V i))) := PT.const h.vertices.data.input .tip
  have empty : Calc n s (fun i => ([] : Distribution.Table (Tape (V i)))) :=
    PT.const h.vertices.data.input .tip
  have init : Calc n s (fun i => S i 0) := by
    apply ((none.pair (h.labels.const (1:Rat)).calc).cons empty).same
    intro i
    simp only [S,Layers.suffix,Nat.sub_zero,List.drop_length,Layers.direct]
  have steps := h.labels.calc.asDisplay.num
  have r : Calc n s (fun i => S i (a i).slots.length) := by
    apply steps.walk S init h.tableSize (fun i k _ => Layers.cap_out (good i) k)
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
    have inp (u) := (good (f u)).step
      ((good (f u)).loop ((a (f u)).decomposes (k u))) ((e u).trans (by rw [step u]))
    exact (r.stageOne sub cur prev inp).same (fun u => by simp only [S,step u,Layers.direct])
  exact r.same (fun i => by simp only [S,Layers.suffix,Nat.sub_self,List.drop_zero])
theorem best (h : Source n s V a) (good : ∀ i, (a i).Balanced)
    {cost : ∀ i, Edge (V i) → Rat} (fees : Apply n s cost) :
    Calc n s (fun i => (a i).best (cost i)) := by
  have t := h.directedRows good
  have none : Calc n s (fun i => ([] : Tape (V i))) := PT.const h.vertices.data.input .tip
  have z := none.pair (h.labels.const (0:Rat)).calc
  apply t.cheapest (t.headD z) (c:=fun i x => Layers.actualCost (cost i) x.1)
  intro J y k x ctx p
  apply Ready.calc
  apply p.fst.sumOn (f:=fun j u => cost (k j) (orient u))
  intro K y' v u c p'
  exact ((fees.pull k ctx).pull v c).atArg (orientation p')

end Source
end Offline2087.Channel
