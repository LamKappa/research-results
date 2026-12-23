import Candidate.UponReturn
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


def settings (c : Cell) :=
  (basis c.target,c.wing.t,c.wing.e,proportion c.target,kappa c.target,c.wing.openY)

theorem clock_fields {D : I → Type} {u : ∀ i, GroupData (D i)} {v w : I → Rat}
    (a : Ready n s (fun i => settings (c i))) (t : Ready n s time) (x : Ready n s v) (y : Ready n s w)
    (bill : Ready n s (fun i => Geo.totals (u i))) :
    Clocked n s (fun i => fromReturn (u i) (c i) (v i) (w i) (time i)) := by
  unfold settings at a
  have b := a.fst
  have shift := a.snd.fst
  have rate := a.snd.snd.fst
  have part := a.snd.snd.snd.fst
  have k := a.snd.snd.snd.snd.fst
  have flag := a.snd.snd.snd.snd.snd
  have saved := flag.ite (x.ratSub y) (t.const (0:Rat))
  have excess := t.ratSub ((t.const 1).ratSub b)
  have limit := (t.const (3/2:Rat)).ratSub bill
  have minWork := part.ratMul ((shift.ratSub (rate.ratMul x)).ratSub saved)
  exact x.pair (saved.pair (y.pair (excess.pair (limit.pair
    (b.pair (minWork.pair (part.pair k)))))))

theorem Pool.reconnect (base : Pool n s pool) (active : Calc n s X) (center : Calc n s o)
    (road : Calc n s line) (metric : Apply n s (fun i => fare (d i))) (j : Nat) :
    Calc n s (fun i => Geo.reconnect (d i) (X i) (o i) (line i) j) := by
  have cut := (active.erase center).record road
  have near := base.near metric active center (Geo.method j)
  have u := base.via center center cut metric
  have v := base.via center center near metric
  exact (Calc.ifThen (u.ratLe v) cut near).same (fun i => by simp [Geo.reconnect])

theorem Ground.balances (base : Ground n s d pool se) (b : Scan n s se upper)
    (o0 : Calc n s o) (current : Calc n s X) (orders : Apply n s left) :
    Ready n s (fun i => Geo.totals (Geo.balanceBook (d i) (pool i) (se i)
      (upper i) (o i) (X i) (left i))) := by
  let u := fun i => Geo.balanceBook (d i) (pool i) (se i) (upper i) (o i) (X i) (left i)
  have groups : Calc n s (fun i => (u i).clients) := base.positiveCenters b o0
  have need : Apply n s (fun i => (u i).residual) := by
    intro J z p x ctx v
    have dist := (base.pull p ctx).ringCost (b.pull p ctx) (current.pull p ctx) (orders.pull p ctx) v
    exact dist.calc.same (fun j => (congrFun (Geo.fixed_remaining (d (p j)) (pool (p j)) (se (p j))
      (upper (p j)) (o (p j)) (X (p j)) (fun _ => 0) 0 (left (p j)) (fun _ _ => 0)) (x j)).symm)
  exact groups.sumOn need

end OnlineRTSP.Bit
