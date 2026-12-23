import Candidate.PackMachine
namespace OnlineRTSP.Route
open Network

def offerWire (a : Tariff) :=
  (a.weight,a.trip,a.unseen,Stored.save shares a.bill)

structure PairInput where
  n : Nat
  data : Data n
  X : List (Site n)
  required : Site n → Bool
  profit : Site n → Rat
  rack : Site n → Tariff
  sound : ∀ v, (rack v).Trusted

def PairInput.readings (u : PairInput) :=
  (List.replicate u.n (),distances u.data,u.X,Stored.save (sites u.n) u.required,
    Stored.save (sites u.n) u.profit,Stored.save (sites u.n) (fun v => offerWire (u.rack v)))

def offers {V : Type} (P : Rules V) [DecidableEq V] (X : List V) (o : V) (spec : Accuracy) :=
  X.flatMap fun v => (pairBook P X o v spec).map (Prod.mk v)

def PairInput.delivery (u : PairInput) (spec : Accuracy) :=
  let d := geometry u.data
  (offers (bounty d u.X u.required u.profit) u.X none spec,
    offers (prices d u.X u.required u.rack) u.X none spec)

end OnlineRTSP.Route
namespace OnlineRTSP.Bit
open Stack Network Route

variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool X : ∀ i, List (V i)} {P : ∀ i, Rules (V i)} {a : ∀ i, V i}
    {tariffs : ∀ i, V i → Tariff}

theorem MenuTime.allPairs (h : MenuTime n s pool P (fun i => places (X i).length)
      (fun i => maxUnit (X i).length)) (x : Calc n s X) (o : Calc n s a) (spec : Accuracy) :
    Calc n s (fun i => Route.offers (P i) (X i) (a i) spec) := by
  unfold Route.offers
  apply x.flatMap
  intro z v ctx
  have g := h.pull Visit.i ctx
  have data := g.ground.pairBook (x.pull Visit.i ctx) (o.pull Visit.i ctx) v spec g
  apply data.map
  exact fun q u => (v.pull Visit.i u).pair q

theorem Pool.rateRead (h : Pool n s pool)
    (table : Calc n s (fun i => Stored.save (pool i) (fun v => offerWire (tariffs i v))))
    (valid : ∀ i v, (tariffs i v).Trusted) : Rates n s tariffs := by
  have vals := h.lookup (f:=fun i v => offerWire (tariffs i v)) table
    (table.code.const ((0:Rat),(0:Rat),(0:Rat),([] : Stored.Table Nat Rat))).calc
  intro J z p x ctx arg
  have v := vals p x ctx arg
  refine ⟨v.fst.use,v.snd.fst.use,v.snd.snd.fst.use,?_,fun _ => valid _ _⟩
  intro j hit
  have answer := v.snd.snd.snd.lookup (ctx.const (0:Rat)).calc (ctx.const j).calc
  exact answer.use.same (fun i => Stored.saved 0 hit (tariffs (p i) (x i)).bill)

def pairSize (u : PairInput) := width u.readings
def pairSrc (u : PairInput) := encode u.readings

theorem pair_code (spec : Accuracy) :
    Calc pairSize pairSrc (fun u => u.delivery spec) := by
  have data : Calc pairSize pairSrc PairInput.readings := Calc.identity _
  have size : Unary pairSize pairSrc PairInput.n := data.fst.use
  have dist := size.fares (d:=PairInput.data) data.snd.fst.use
  have pool := size.pool
  have x : Calc pairSize pairSrc PairInput.X := data.snd.snd.fst
  have req := pool.lookup (f:=PairInput.required) data.snd.snd.snd.fst (x.code.const false).calc
  have receipt := pool.lookup (f:=PairInput.profit) data.snd.snd.snd.snd.fst (x.code.const (0:Rat)).calc
  have tariff := pool.rateRead (tariffs:=PairInput.rack) data.snd.snd.snd.snd.snd PairInput.sound
  have root : Calc pairSize pairSrc (fun u => (none : Site u.n)) := PT.const x.input .tip
  have first := (pool.bounty dist x req receipt).allPairs x root spec
  have second := (pool.priced dist x req tariff).allPairs x root spec
  unfold PairInput.delivery
  exact first.pair second

theorem pair_machine (spec : Accuracy) :
    ∃ (vm : Machine) (q : Poly), ∀ u : PairInput, ∃ steps,
      vm.Sends (pack (encode u.readings)) steps (pack (encode (u.delivery spec))) ∧
      steps ≤ q.atN (pack (encode u.readings)).length :=
  (pair_code spec).machine

end OnlineRTSP.Bit
