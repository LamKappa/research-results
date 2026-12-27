import Candidate.Offline2087.Hybrid

namespace Offline2087.LP
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Polytope OnlineRTSP.Bit OnlineRTSP.Stack
open Offline2087.Program
section
variable {V E : Type} [Indexed E]
def demandData (t : Demand V E) :=
  (t.customer,t.source,t.goal,Stored.save (universeOf E) t.link)
scoped instance demandCode [Codec V] [Codec E] : Codec (Demand V E) :=
  ⟨fun t => encode (demandData t)⟩
end

variable {I : Type} {n : I → Nat} {s : I → Expr} {V E : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    [ce : ∀ i, Codec (E i)] [de : ∀ i, DecidableEq (E i)] [fe : ∀ i, Faithful (E i)]
    [ip : ∀ i, Indexed (E i)]
    {d : ∀ i, Demand (V i) (E i)} {ds : ∀ i, List (Demand (V i) (E i))}
    {x : ∀ i, Vec (E i)} {vs : ∀ i, List (V i)}
    {P : ∀ i, List (Row (E i))} {seed : ∀ i, E i} {B : I → Nat}

omit dv fv de fe in
theorem describe (h : Calc n s d) : Calc n s (fun i => demandData (d i)) := h

omit dv fv de fe in
theorem store_demand (p : Universe n s E)
    (a : Calc n s (fun i => (d i).customer)) (r : Calc n s (fun i => (d i).source))
    (v : Calc n s (fun i => (d i).goal)) (b : Apply n s (fun i => (d i).link)) :
    Calc n s d :=
  a.pair (r.pair (v.pair (p.data.save b)))

theorem worst_program (points : Pool n s vs) (p : Universe n s E)
    (h : Calc n s d) (value : Apply n s x) :
    Calc n s (fun i => (d i).worst (vs i) (universeOf (E i)) (x i)) := by
  have recd := describe h
  have map := p.lookup (f:=fun i => (d i).link) recd.snd.snd.snd (recd.fst.pair recd.fst)
  have k : CutInput n s vs (fun i => universeOf (E i)) (fun i => (d i).network) x :=
    ⟨points,p.data,map,value⟩
  have row := k.cut recd.fst recd.snd.fst
  have side := points.lookup row (h.code.const false).calc
  let f := fun i => (d i).worst (vs i) (universeOf (E i)) (x i)
  refine store (p:=f) p ?_ (h.code.const 0)
  intro J z u a ctx q
  have goal := q.eq (recd.snd.snd.fst.pull u ctx)
  have lift := side.pull u ctx
  have e := map u a ctx q
  have b := (lift.atArg e.fst).use.xor (lift.atArg e.snd).use
  have z₀ := b.const (0:Int)
  exact ((goal.ite (b.const (2:Int)) z₀).intSub (b.ite (b.const (1:Int)) z₀)).calc.same
    (fun j => by simp only [f,Demand.worst,Demand.halfspace,Demand.bestSide,
      Demand.network,Join.cross,decide_eq_true_eq];rfl)

omit dv fv in
theorem planes_code (p : Universe n s E) (rows : Calc n s P) :
    Calc n s (fun i => (P i).map encodeRow) :=
  rows.map (fun _ => encodeRow) (fun r c => row_code (p.pull Visit.i c) r)

theorem separator_code (points : Pool n s vs) (p : Universe n s E)
    (rows : Calc n s P) (input : Calc n s ds) :
    SelectTime n s (fun i => universeOf (E i))
      (fun i => separate (vs i) (universeOf (E i)) (P i) (ds i)) := by
  intro J y k eps prices ctx e v
  have q := p.pull k ctx
  have w := points.pull k ctx
  have t : Calc (fun j => n (k j)) y
      (fun j => (ds (k j)).map (fun t => t.worst (vs (k j)) (universeOf (E (k j))) (prices j))) := by
    apply (input.pull k ctx).map
    intro z a c
    exact worst_program (w.pull Visit.i c) (q.pull Visit.i c) a (v.pull Visit.i c)
  have h := (planes_code q (rows.pull k ctx)).append t
  exact scan q h id eps prices (PT.id h.input) e v

theorem combined_program (points : Pool n s vs) (p : Universe n s E)
    (rows : Calc n s P) (input : Calc n s ds) (a : Calc n s seed) (cap : Ready n s B) :
    Calc n s (fun i => solveCuts (vs i) (universeOf (E i)) (P i) (ds i) (seed i) (B i)) :=
  point_program (separator_code points p rows input) p p.data a cap
    ((boundCode p (planes_code p rows)).add (cap.const 2))
end Offline2087.LP
