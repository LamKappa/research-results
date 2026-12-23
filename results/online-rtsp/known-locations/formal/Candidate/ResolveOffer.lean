import Candidate.ReadNotice
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V]

def current (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (o : V)
    (done : List V) (r : V → Rat) (time : Rat) (left : V → List V) (table : V → Nat → Rat) :=
  notice d pool se t o (survivors pool o (project d se t o) done) r time left table

def answer (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (o : V)
    (done : List V) (A : Launch) (r : V → Rat) (time : Rat) (left : V → List V)
    (table : V → Nat → Rat) (K : Rat) (nn : 0 ≤ K) :=
  let rack := current d pool se t o done r time left table
  let v := remainingOffer d pool se t o done A r time rack K nn
  let groups := (backbone d pool se t o).filter (fun x => decide (0 < face d pool se t x))
  (v,delayCost d A groups v)

end OnlineRTSP.Geo
namespace OnlineRTSP.Bit
open Stack Network Route Deterministic
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool X Y : ∀ i, List (V i)} {d : ∀ i, Space (V i)}
    {P : ∀ i, Rules (V i)} {N M : I → Nat} {a b : ∀ i, V i}
    {legs paths : ∀ i, Series (V i)} {p : ∀ i, Leg (V i)} {ticket : ∀ i, Route.Record (V i)}
    {z y : ∀ i, Plan (V i)} {rows : ∀ i, List (Plan (V i))} {bundle : ∀ i, Bundle (V i)}

variable {profit : ∀ i, V i → Rat} {required : ∀ i, V i → Bool}
    {rack : ∀ i, V i → Tariff} {entry : ∀ i, V i × Plan (V i)}
    {project : ∀ i, V i → V i} {time rate : I → Rat} {A : I → Launch}
    {r : ∀ i, V i → Rat}

variable {se : ∀ i, List (Geo.Ball (V i))} {t : ∀ i, Geo.Stage (V i)}

variable {table : ∀ i, V i → Nat → Rat} {old : ∀ i, V i → List (V i)} {u : ∀ i, Geo.Ball (V i)}


theorem Ground.answer (h : Ground n s d pool se) (stage : Scan n s se t) (o : Calc n s a)
    (done : Calc n s Y) (clock : Clocked n s A) (mask : PendingBits n s r time)
    (l : Apply n s old) (bills : TrialBits n s table)
    (law : ∀ i v, (Geo.current (d i) (pool i) (se i) (t i) (a i) (Y i) (r i)
      (time i) (old i) (table i) v).Trusted)
    (K : Rat) (nn : 0 ≤ K) :
    Calc n s (fun i => Geo.answer (d i) (pool i) (se i) (t i) (a i) (Y i) (A i) (r i)
       (time i) (old i) (table i) K nn) := by
  have f : Apply n s (fun i => Geo.project (d i) (se i) (t i) (a i)) :=
    fun ⦃_ _⦄ k _ ctx v => (h.pull k ctx).project (stage.pull k ctx) (o.pull k ctx) v
  have x := h.vertices.data.survivors o f done
  have req := h.vertices.data.needBack f mask
  have cost := h.rates stage o x mask l bills law
  have groups := h.positiveCenters stage o
  have v := h.vertices.awarded h.metric clock groups x o req cost K nn
  exact v.pair ((h.vertices.delayRead h.metric clock groups).atArg v)

end OnlineRTSP.Bit
