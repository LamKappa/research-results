import Candidate.ClockFields
namespace OnlineRTSP.Bit
open Stack Network Deterministic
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

variable {done line X : ∀ i, List (V i)} {c : I → Cell}


theorem Ground.arrivalPlan (base : Ground n s d pool se)
    (a : Scan n s se lower) (b : Scan n s se upper) (root : Calc n s o)
    (m : Calc n s done) (road : Calc n s line) (param : Ready n s (fun i => settings (c i)))
    (now : Ready n s time) (notice : PendingBits n s r time) (orders : Apply n s left)
    (j : Nat)
    (data : ∀ i, Geo.Geometry (d i) (pool i) (o i) (se i) (lower i) (upper i)
      (2*Geo.sparseFactor j))
    (stock : ∀ i, Geo.Outstanding (d i) (pool i) (se i) (upper i) (o i) (done i) (left i))
    (unit : ∀ i, Geo.totalPrice (d i) (pool i) (se i) (upper i)=1) :
    Calc n s (fun i => Geo.arrivalPlan (d i) (pool i) (se i) (lower i) (upper i) (o i)
      (done i) (line i) (left i) (c i) (r i) (time i) j) := by
  have f : Apply n s (fun i => Geo.project (d i) (se i) (upper i) (o i)) :=
    fun ⦃_ _⦄ p _ ctx v => (base.pull p ctx).project (b.pull p ctx) (root.pull p ctx) v
  have active := base.vertices.data.survivors root f m
  have next := base.vertices.reconnect active root road base.metric j
  have first := base.vertices.via root root road base.metric
  have cut := base.vertices.via root root next base.metric
  have debt := base.balances b root active orders
  have clock := clock_fields param now first cut debt
  have selected := base.settled a b root m clock notice orders _ (Geo.scale_nonnegative j)
    data (fun i => (stock i).stock) unit (fun i => (stock i).shortened (data i))
  exact next.pair selected

end OnlineRTSP.Bit
