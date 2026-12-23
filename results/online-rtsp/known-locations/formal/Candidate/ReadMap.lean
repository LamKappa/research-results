import Candidate.PublicMap
import Candidate.StretchTime
import Candidate.ZeroSweepCode
namespace OnlineRTSP.Bit
open Stack Network Geo Dilation Controller
variable {I A : Type} {N n : I → Nat} {s : I → Expr} {m : ∀ i, MapData (n i)}
    {d : ∀ i, Data (n i)} {r : ∀ i, Calendar (n i)} {k u : I → Rat} {J : Nat}

structure ViewMap (N : I → Nat) (s : I → Expr) {n : I → Nat} (m : ∀ i, MapData (n i)) : Prop where
  raw : Ground N s (fun i => geometry (m i).data) (fun i => sites (n i)) (fun i => (m i).balls)
  low : Scan N s (fun i => (m i).balls) (fun i => (m i).start)
  high : Scan N s (fun i => (m i).balls) (fun i => (m i).stop)
  line : Calc N s (fun i => (m i).line)

theorem Access.publicMap (h : Access N s n d r) (J : Nat) :
    ViewMap N s (fun i => Controller.make (d i) J) := by
  let o := fun i => (none : Site (n i))
  have root : Calc N s o := PT.const h.dist.input .tip
  have v := h.dim.pool
  have e := h.dim.fares (d:=d) h.dist
  have p := v.dyadic root e J
  exact ⟨ground_seed v e (h.dist.const (sparseFactor J)),p.fst,p.snd,v.initialOrder e root J⟩

theorem Access.clock (h : Access N s n d r) : Apply N s (fun i => Geo.reveal (r i)) := by
  intro Z z p x ctx a
  apply a.option (fun i => Geo.reveal (r (p i)))
  · exact (ctx.const (0:Rat)).calc
  · intro L q k t _ c y
    exact ((h.pull p ctx).pull k c |>.date (x:=t) y).calc

namespace ViewMap
variable (h : ViewMap N s m)
include h

theorem root : Calc N s (fun i => (none : Site (n i))) :=
  PT.const h.line.input .tip

theorem pull (p : A → I) {z : A → Expr} (ctx : Ready (fun j => N (p j)) z (fun j => s (p j))) :
    ViewMap (fun j => N (p j)) z (fun j => m (p j)) :=
  ⟨h.raw.pull p ctx,h.low.pull p ctx,h.high.pull p ctx,h.line.pull p ctx⟩

theorem reindex (p : A → I) :
    ViewMap (fun j => N (p j)) (fun j => s (p j)) (fun j => m (p j)) :=
  h.pull p (PT.id (h.line.input.reindex p))

theorem routeCost : Ready N s (fun i => (m i).routeCost) :=
  h.raw.vertices.via h.root h.root h.line h.raw.metric

theorem price : Ready N s (fun i => (m i).price) := by
  apply (h.raw.labels h.high).sumOn (f:=fun i =>
    muAt (geometry (m i).data) (sites (n i)) (m i).balls (m i).stop)
  intro A z p t ctx a
  have g := h.raw.pull p ctx
  exact (g.vertices.price (g.cell (h.high.pull p ctx) a) g.metric).calc

theorem scaled (f : Ready N s k) (e : ∀ i,0<k i) :
    ViewMap N s (fun i => (m i).scaled (k i) (e i)) :=
  ⟨h.raw.grow_by f (fun i => scales _ (e i)),h.low.zoom f e,h.high.zoom f e,h.line⟩

theorem waitAll (v : Apply N s (fun i => Geo.reveal (r i))) :
    Calc N s (fun i => (m i).waitAll (Geo.reveal (r i))) :=
  h.raw.sweepAll h.high h.root h.line v

end ViewMap

end OnlineRTSP.Bit

