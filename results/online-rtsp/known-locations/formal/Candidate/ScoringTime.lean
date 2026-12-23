import Candidate.BitCells
namespace OnlineRTSP.Bit
open Stack Network Geo
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool : ∀ i, List (V i)} {se : ∀ i, List (Ball (V i))}
    {d : ∀ i, Space (V i)} {o x y : ∀ i, V i} {u v : ∀ i, Ball (V i)}
    {g : ∀ i, Graph (V i)} {a b : ∀ i, Stage (V i)} {T delta : I → Rat}


def houseValue {W : Type} [DecidableEq W] (d : Space W) (pool : List W) (se : List (Ball W))
    (s : Stage W) (b : Option (Ball W)) :=
  match b with
  | none => (0:Rat)
  | some p => diameter d (cell d pool se s p)

theorem Ground.charge (h : Ground n s d pool se) (t : Scan n s se a)
    (u : Calc n s x) (v : Calc n s y) :
    Ready n s (fun i => Geo.charge (d i) (pool i) (se i) (a i) (x i) (y i)) := by
  have house := h.house t u
  have result := house.option (fun i => houseValue (d i) (pool i) (se i) (a i))
    (h.vertices.data.code.const (0:Rat)).calc (by
      intro J z p _ _ ctx f
      have data := h.pull p ctx
      exact ((data.cell (t.pull p ctx) f).diameter data.metric).calc)
  apply ((h.same t u v).ite (u.code.const 0) result.use).same
  intro i;unfold houseValue Geo.charge
  cases Geo.house (d i) (se i) (a i) (x i) <;> rfl

theorem Ground.charges (h : Ground n s d pool se) (t : Scan n s se a) (edges : Calc n s g) :
    Ready n s (fun i => Geo.charges (d i) (pool i) (se i) (g i) (a i)) := by
  unfold Geo.charges;apply edges.sumOn
  intro J z p _ ctx e
  have data := h.pull p ctx
  have stage := t.pull p ctx
  exact ((data.charge stage e.fst e.snd).ratAdd (data.charge stage e.snd e.fst)).calc

theorem Ground.inside (h : Ground n s d pool se) (t : Scan n s se a) (edges : Calc n s g) :
    Ready n s (fun i => Geo.interior (d i) (se i) (g i) (a i)) := by
  unfold Geo.interior;apply edges.sumOn
  intro J z p _ ctx e
  have data := h.pull p ctx
  have stay := data.together (t.pull p ctx) e.fst e.snd
  exact (stay.ite (data.metric.atArg e).use (ctx.const 0)).calc

theorem Ground.fee (h : Ground n s d pool se) (edges : Calc n s g)
    {q : ∀ i, Stage (V i) × Stage (V i)} (record : Calc n s (fun i => duo (se i) (q i))) :
    Ready n s (fun i => Geo.fee (d i) (pool i) (se i) (g i) (q i)) := by
  have a : Scan n s se (fun i => (q i).1) := record.fst
  have b : Scan n s se (fun i => (q i).2) := record.snd
  exact (((h.inside b edges).ratSub (h.inside a edges)).ratAdd (h.charges a edges)).ratAdd (h.charges b edges)

theorem Ground.winner (h : Ground n s d pool se) (edges : Calc n s g) (J : Nat) :
    Calc n s (fun i => duo (se i) (Geo.winner (d i) (pool i) (se i) (g i) J)) := by
  let start := fun i => (Geo.start (V i),Geo.start (V i))
  have seed : Calc n s (fun i => duo (se i) (start i)) :=
    Calc.pair (a:=fun i => frame (se i) (Geo.start (V i)))
      (b:=fun i => frame (se i) (Geo.start (V i))) (Scan.start h.seeds) (Scan.start h.seeds)
  have base := h.fee edges (q:=start) seed
  unfold Geo.winner
  refine (h.allBands J).getMin (fun i => Geo.fee (d i) (pool i) (se i) (g i))
    (v:=start) seed base ?_
  intro z a ctx
  have data := h.pull Visit.i ctx
  have graph := edges.pull Visit.i ctx
  have cost := data.fee graph (q:=fun j => j.a) a
  exact cost

end OnlineRTSP.Bit
