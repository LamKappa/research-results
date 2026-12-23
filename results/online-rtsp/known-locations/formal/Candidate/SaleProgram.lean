import Candidate.PaidBits
namespace OnlineRTSP.Bit
open Stack Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Branch.Trail (V i)} {idx : I → Nat}

variable {a : ∀ i, V i} {fixes need marks : ∀ i, List (V i)}
    {d : ∀ i, Space (V i)} {pending : ∀ i, V i → Bool}
    {rides : ∀ i, List (V i) × List (V i)}
variable {R q B cost bill : I → Rat} {st : ∀ i, List (V i × Rat)} {at0 : I → Rat}

variable {se : ∀ i, List (Geo.Ball (V i))} {lower upper : ∀ i, Geo.Stage (V i)}
    {label : ∀ i, Geo.Ball (V i)} {r : ∀ i, V i → Rat} {time K : I → Rat}
    {left : ∀ i, V i → List (V i)}


theorem Ground.offerHere (base : Ground n s d pool se)
    (a : Scan n s se lower) (b : Scan n s se upper) (root : Calc n s o)
    (notice : Apply n s (fun i => Geo.laterThan (r i) (time i))) (orders : Apply n s left)
    (data : ∀ i, Geo.Geometry (d i) (pool i) (o i) (se i) (lower i) (upper i) (K i))
    (roster : ∀ i, Geo.Inventory (d i) (pool i) (se i) (upper i) (o i) (left i)) (client : Calc n s x)
    (share : Ready n s idx) :
    Calc n s (fun i => Geo.offerHere (d i) (pool i) (se i) (lower i) (upper i)
      (o i) (r i) (time i) (left i) (x i) (idx i)) := by
  have z : Calc n s (fun i => ([] : List (V i))) := PT.const client.input .tip
  unfold Geo.offerHere
  apply (base.house b client).option (fun i item =>
    (item.map (fun j => Geo.purchase (d i) (pool i) (se i) (lower i) (upper i) (o i) j
      (r i) (time i) (left i) (idx i))).getD (0,[],[]))
  · exact (share.const (0:Rat)).calc.pair (z.pair z)
  · intro J z p x eq ctx v
    exact (base.pull p ctx).purchase (a.pull p ctx) (b.pull p ctx) (root.pull p ctx)
      (r:=fun j => r (p j)) (time:=fun j => time (p j)) (notice.pull p ctx) (orders.pull p ctx)
      v (share.pull p ctx) (fun _ => data _) (fun _ => roster _)
      (fun j => (data _).assembly.coarse.ok.label (eq j))

theorem Ground.quotations (base : Ground n s d pool se)
    (a : Scan n s se lower) (b : Scan n s se upper) (root : Calc n s o)
    (notice : Apply n s (fun i => Geo.laterThan (r i) (time i))) (orders : Apply n s left)
    (data : ∀ i, Geo.Geometry (d i) (pool i) (o i) (se i) (lower i) (upper i) (K i))
    (roster : ∀ i, Geo.Inventory (d i) (pool i) (se i) (upper i) (o i) (left i)) :
    Calc n s (fun i => Geo.storedSales (d i) (pool i) (se i) (lower i) (upper i)
      (o i) (r i) (time i) (left i)) := by
  apply base.vertices.data.save
  intro J z p x ctx client
  apply (ctx.const Route.shares).calc.save
  intro L w k y c share
  let v := fun j => p (k j)
  have u := ctx.pull k c
  exact (base.pull v u).offerHere (a.pull v u) (b.pull v u) (root.pull v u)
    (r:=fun j => r (v j)) (time:=fun j => time (v j)) (notice.pull v u) (orders.pull v u)
    (fun _ => data _) (fun _ => roster _) (client.pull k c) share.use

end OnlineRTSP.Bit
