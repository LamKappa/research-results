import Candidate.ActionTable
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

variable {done : ∀ i, List (V i)} {A : I → Launch}

theorem Pool.readSale (h : Pool n s pool) (sales : Calc n s (fun i =>
    Geo.storedSales (d i) (pool i) (se i) (lower i) (upper i) (o i) (r i) (time i) (left i))) :
    TrialBits n s (fun i => Geo.actualTable (d i) (pool i) (se i) (lower i) (upper i)
      (o i) (r i) (time i) (left i)) := by
  intro k m J z p x ctx input
  have empty : Calc (fun j => n (p j)) z (fun j =>
      ([] : Stored.Table Nat (Geo.Sale (V (p j))))) := PT.const ctx.input .tip
  have row := (sales.pull p ctx).lookup empty input
  have no : Calc (fun j => n (p j)) z (fun j => ([] : List (V (p j)))) := PT.const ctx.input .tip
  have ticket := row.lookup ((ctx.const (0:Rat)).calc.pair (no.pair no)) (ctx.const k).calc
  exact ticket.fst.same (fun j => congrArg Prod.fst
    (Geo.read_sale (h.full (p j)) _ _ _ _ _ _ _ _ (x j) m))

theorem Ground.settled (base : Ground n s d pool se)
    (a : Scan n s se lower) (b : Scan n s se upper) (root : Calc n s o)
    (m : Calc n s done) (clock : Clocked n s A) (notice : PendingBits n s r time)
    (orders : Apply n s left) (K : Rat) (nn : 0 ≤ K)
    (data : ∀ i, Geo.Geometry (d i) (pool i) (o i) (se i) (lower i) (upper i) K)
    (roster : ∀ i, Geo.Inventory (d i) (pool i) (se i) (upper i) (o i) (left i))
    (unit : ∀ i, Geo.totalPrice (d i) (pool i) (se i) (upper i)=1)
    (short : ∀ i, Geo.Shortened (d i) (pool i) (se i) (upper i)
      (Geo.survivors (pool i) (o i) (Geo.project (d i) (se i) (upper i) (o i)) (done i)) (left i)) :
    Calc n s (fun i => Geo.settled (d i) (pool i) (se i) (lower i) (upper i) (o i)
      (done i) (A i) (r i) (time i) (left i) K nn) := by
  have sales := base.quotations a b root (r:=r) (time:=time) notice orders data roster
  have actual := base.vertices.readSale sales
  have result := base.answer b root m clock notice orders actual
    (fun i => Geo.notice_trusted (data i) (base.vertices.full i) (unit i) (short i) _ _ _) K nn
  exact sales.pair result

end OnlineRTSP.Bit
