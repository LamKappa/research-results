import Candidate.LongEnding
import Candidate.BothRoutines
namespace OnlineRTSP.Bit
open Stack hiding Code
open Listing Enclose Deterministic Network
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}

variable {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool left : ∀ i, List (V i)} {o : ∀ i, V i} {d : ∀ i, Network.Space (V i)}
    {π : ∀ i, V i → Rat} {time delay K : I → Rat} {mode : I → Bool}
    {reads : I → Listing.Journal} {z : ∀ i, Refill.Payment (V i)}
    {out : ∀ i, Listing.Output (V i)}
variable {a0 : ∀ i, Listing.Station (V i)} {stops : ∀ i, List (Listing.Station (V i))}
    {x0 y0 : ∀ i, V i} {active : I → Bool} {ep : ∀ i, Refill.Episode (V i)}
    {token : ∀ i, Listing.Trip (V i)} {parts : ∀ i, V i → List (V i)}

variable {se : ∀ i, List (Geo.Ball (V i))} {lower upper : ∀ i, Geo.Stage (V i)}
    {line : ∀ i, List (V i)}

theorem Ground.wholeStation (g : Ground N s d pool se) (b : Scan N s se upper)
    (root : Calc N s o) (v : Calc N s x0) :
    Calc N s (fun i => Geo.stationAt (d i) (se i) (upper i) []
      (Geo.allRings (d i) (pool i) (se i) (upper i) (o i))
      (Geo.allBases (d i) (pool i) (se i) (upper i)) (x0 i)) := by
  let act := fun i (a : Geo.Ball (V i)) =>
    (Geo.firstRing (d i) (pool i) (se i) (upper i) (o i) a,
      3/2*Geo.muAt (d i) (pool i) (se i) (upper i) a,true)
  let pos := fun i (a : Option (Geo.Ball (V i))) =>
    (x0 i,(a.map (act i)).getD ([],0,true))
  have tube := g.house b v
  have body : Calc N s (fun i => pos i (Geo.house (d i) (se i) (upper i) (x0 i))) := by
    apply tube.option pos
    · have empty : Calc N s (fun i => ([]:List (V i))) := PT.const v.input .tip
      exact v.pair (empty.pair (v.code.const ((0:Rat),true)).calc)
    · intro J z pick _ _ ctx point
      have ga := g.pull pick ctx
      have now := b.pull pick ctx
      have center := root.pull pick ctx
      have ring := ga.initialRing now center point
      have charge := (ctx.const (3/2:Rat)).ratMul (ga.vertices.price (ga.cell now point) ga.metric)
      exact (v.pull pick ctx).pair (ring.pair (charge.pair (ctx.const true)).calc)
  apply body.same;intro i
  simp only [pos,act,Geo.stationAt,Geo.collectLeft,Geo.allRings,Geo.allBases]
  cases Geo.house (d i) (se i) (upper i) (x0 i) <;> rfl

theorem Ground.openAll (g : Ground N s d pool se) (b : Scan N s se upper)
    (root : Calc N s o) (route : Calc N s line) :
    Calc N s (fun i => Geo.longJobs (d i) (pool i) (se i) (upper i) (o i) (line i)) := by
  unfold Geo.longJobs Geo.inventoryList
  apply (root.cons route).map
  intro z a ctx
  exact (g.pull Visit.i ctx).wholeStation (b.pull Visit.i ctx) (root.pull Visit.i ctx) a

theorem Ground.longFinish (g : Ground N s d pool se) (b : Scan N s se upper)
    (root : Calc N s o) (route : Calc N s line) (dates : Apply N s π)
    {J : Nat} {g0 : Book} (book : ClosedBook g0)
    (strict : ∀ i x y,(d i).d x y=0 → x=y)
    (bounds : ∀ i, Geo.Geometry (d i) (pool i) (o i) (se i) (lower i) (upper i)
       (2*Geo.sparseFactor J))
    (near : ∀ i, Geo.Near (d i) (Geo.backbone (d i) (pool i) (se i) (upper i) (o i)) (o i) (line i)) :
    Calc N s (fun i => Geo.longResult g0 (d i) (pool i) (se i) (upper i) (o i) (line i) J (π i)) := by
  have jobs := g.openAll b root route
  have a := fun i => ((bounds i).long_support (g.vertices.full i) (near i)).1.ok
  have ready : Calc N s (fun i => Geo.longOptions (o i) (line i)) := by
    have blank : Calc N s (fun i => ([]:List (V i))) := PT.const route.input .tip
    exact route.pair (root.pair (blank.pair (route.append root.singleton)))
  exact g.vertices.wholeEnding g.metric dates root root jobs (route.code.const Geo.longClock)
    (route.code.const Geo.longCash) (route.code.const false)
    (parts:=fun i => Geo.partsAt (d i) (pool i) (se i) (upper i))
    a strict book ready J

end OnlineRTSP.Bit

