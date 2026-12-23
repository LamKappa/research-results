import StaticCore.BitPrune
import StaticCore.DetectTime
namespace OnlineRTSP.Bit
open Stack Stored Flow Join Network Polytope
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V E : I → Type}
    [cv : ∀ i, Codec (V i)] [ce : ∀ i, Codec (E i)]
    [dv : ∀ i, DecidableEq (V i)] [de : ∀ i, DecidableEq (E i)]
    [fv : ∀ i, Faithful (V i)] [fe : ∀ i, Faithful (E i)]
    {vs : ∀ i, List (V i)} {l : ∀ i, List (E i)}
    {p : ∀ i, Instance (V i) (E i)} {w : ∀ i, E i → Nat}
    {key : ∀ i, List (E i)} {B : I → Nat}
    {f : ∀ i, Current (E i)} {m : ∀ i, Frontier (V i) (E i)}
    {a b : ∀ i, V i} {j : ∀ i, E i}

variable {v : ∀ i, Vec (E i)}

omit dv de fv fe in
theorem cents_apply (h : Apply n s w) : Apply n s (fun i => cents (w i)) :=
  fun ⦃_ _⦄ z a ctx u => (h z a ctx u).use.ofNat.calc

omit dv de fv fe in
theorem Calc.radius (h : Calc n s l) (cost : Apply n s w) :
    Ready n s (fun i => Join.radius (l i) (w i)) :=
  (h.code.const 1).ratDiv ((h.code.const 8).ratMul
    ((h.code.const 1).ratAdd (h.sumOn (cents_apply cost))))

omit dv fv in
theorem Calc.unit (u : Calc n s j) : Apply n s (fun i => Polytope.unit (j i)) := by
  intro J z q x ctx e
  exact ((e.eq (u.pull q ctx)).ite (ctx.const (1:Rat)) (ctx.const 0)).calc.same
    (fun i => by simp [Polytope.unit,withEntry,zero])

omit dv fv de fe in
theorem Calc.scale (t : Ready n s (fun _ => (-1:Rat))) (g : Apply n s v) :
    Apply n s (fun i => Polytope.scale (-1) (v i)) :=
  fun ⦃_ _⦄ q x ctx a => ((t.pull q ctx).ratMul (g q x ctx a).use).calc

omit dv fv de fe in
theorem Atlas.rates (g : Atlas n s vs key p w) (e : Calc n s l) (h : Apply n s v) :
    CutInput n s vs l p v := ⟨g.vert,e,g.ends,h⟩

omit dv fv de fe in
theorem Atlas.crossing {c : ∀ i, Mask (V i)} (g : Atlas n s vs key p w) (h : Apply n s c) :
    Apply n s (fun i => cross (p i) (c i)) := by
  intro J z q x ctx arg
  have e := g.ends q x ctx arg
  have mask := h.pull q ctx
  exact ((mask.atArg e.fst).use.xor (mask.atArg e.snd).use).calc

omit dv fv in
theorem Atlas.vector {c : ∀ i, Mask (V i)} (g : Atlas n s vs key p w)
    (e : Calc n s l) (fallback : Calc n s j) (h : Apply n s c) :
    Apply n s (fun i => cutVector (l i) (p i) (c i) (j i)) := by
  have cost := g.crossing h
  have act := e.any (fun i => cross (p i) (c i)) (fun u ctx =>
    (cost Visit.i (fun v => v.a) ctx u).use)
  intro J z q x ctx arg
  have negative := (cost q x ctx arg).use.ite (ctx.const (-1:Rat)) (ctx.const 0)
  have base := (fallback.unit q x ctx arg).use
  apply ((act.pull q ctx).ite negative base).calc.same
  intro v
  simp only [cutVector];split <;> rfl

theorem Atlas.finalCut (g : Atlas n s vs key p w)
    (e : Calc n s l) (fallback : Calc n s j) (h : Apply n s v)
    (target : Calc n s (fun i => (p i).target)) :
    Calc n s (fun i => ((Flow.detect (vs i) (p i) (l i) (v i)).map
       (fun c => cutVector (l i) (p i) c (j i))).map (Stored.save (key i))) := by
  have detect := (g.rates e h).rational target
  have u := detect.transformOpt (fun i c => Stored.save (key i)
      (cutVector (l i) (p i) c (j i))) (by
    intro J z q x _ ctx table
    have gp := g.pull q ctx
    have c := gp.vert.lookup table (ctx.const false).calc
    exact gp.edges.data.save (gp.vector (e.pull q ctx) (fallback.pull q ctx) c))
  exact u.same (fun i => by simp only [Option.map_map];rfl)

end OnlineRTSP.Bit
